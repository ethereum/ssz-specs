"""Abstract bases for the SSZ type system."""

import io
import weakref
from abc import ABC, abstractmethod
from collections.abc import Iterator, Mapping, Sequence
from copy import copy as shallow_copy
from typing import IO, TYPE_CHECKING, Any, ClassVar, Final, Self, cast, final, overload, override

from pydantic import ConfigDict, Field, model_validator
from pydantic.annotated_handlers import GetCoreSchemaHandler
from pydantic_core import core_schema

from ssz import backend
from ssz.base import StrictBaseModel
from ssz.exceptions import SSZTypeError, SSZValueError, TypeFault, ValueFault
from ssz.lazy import LazyElements

if TYPE_CHECKING:
    # Wanted for one annotation, which is never evaluated.
    from ssz.chunks import Root

_CAPACITY_NAMES: Final = ("LENGTH", "LIMIT")
"""The class attributes a shape declares its element count with."""

_TYPE_PARAMETERS: Final = (*_CAPACITY_NAMES, "ELEMENT_TYPE", "ACTIVE_FIELDS", "OPTIONS")
"""Everything a declaration fixes its tree with, which a subclass may restate but not change."""

_COLD_CACHE: Final = {
    "_version": 0,
    "_root_memo": None,
    "_kept": None,
    "_links": None,
    "_tree": None,
}
"""What each cache slot holds before anything has touched it."""


def _as_written(value: Any) -> str:
    """A type parameter the way a declaration writes it, a type by name and a map by its entries."""
    if isinstance(value, type):
        return value.__name__
    if isinstance(value, Mapping):
        entries = ", ".join(f"{key}: {_as_written(option)}" for key, option in value.items())
        return f"{{{entries}}}"
    return repr(value)


def _narrowed_capacity(cls: type, name: str, declared: Any) -> int | None:
    """
    A declared capacity as the plain integer this library stores, compares and reports.

    None is the absence of a capacity, which a declaration may write rather than leave unsaid.

    Raises:
        SSZTypeError: A capacity that is not a whole number at or above zero.
        SSZTypeError: An exact count of zero, which pins a shape to holding nothing.
    """
    # Nothing to narrow, and the shape reads exactly as one that left the name out.
    if declared is None:
        return None

    if type(declared) is not int:
        # A boolean is a flag, not a count, so narrowing one would read True as a capacity of 1.
        if not isinstance(declared, int) or isinstance(declared, bool):
            raise SSZTypeError(
                TypeFault.NOT_AN_INTEGER,
                type=cls.__name__,
                field=name,
                got=type(declared).__name__,
            )

        declared = int(declared)
        setattr(cls, name, declared)

    # A capacity counts what a shape holds, and nothing is held a negative number of times.
    if declared < 0:
        raise SSZTypeError(TypeFault.CAPACITY_NEGATIVE, type=cls.__name__, field=name, got=declared)

    # An exact count of zero pins a shape to holding nothing, so it spans no bytes.
    # Any number of such values then sit at the same place in an encoding.
    #
    # A bound of zero is a different declaration, and a legal one: it admits the empty value.
    if name == "LENGTH" and declared == 0:
        raise SSZTypeError(TypeFault.VECTOR_EMPTY, type=cls.__name__)
    return declared


def hold_to_bases(cls: type, name: str, declared: Any) -> None:
    """
    Hold a type parameter to every value a base already fixed it to.

    Raises:
        SSZTypeError: When a base fixes this parameter to another value.
    """
    # Every base is asked, rather than the nearest one: two of them may disagree with each other.
    for base in cls.__mro__[1:]:
        # An absent parameter and an abstract base's None placeholder are both nothing fixed.
        fixed = base.__dict__.get(name)
        if fixed is not None and declared != fixed:
            raise SSZTypeError(
                TypeFault.REBOUND,
                type=cls.__name__,
                field=name,
                got=_as_written(declared),
                source=base.__name__,
                fixed=_as_written(fixed),
            )


class SSZType(ABC):
    """Abstract base for every SSZ-encodable type."""

    LENGTH: ClassVar[int | None] = None
    """Exact element count, or None where the shape declares none, left out or written."""

    LIMIT: ClassVar[int | None] = None
    """Maximum element count, read the same way: None means no count, never a count of zero."""

    UNIT: ClassVar[str] = "elements"
    """What this shape counts, where a refusal reports a count it would not admit."""

    KIND: ClassVar[str] = "type"
    """How a shape names itself where it is asked for a width it does not have."""

    @classmethod
    def __get_pydantic_core_schema__(
        cls, source_type: Any, handler: GetCoreSchemaHandler, /
    ) -> core_schema.CoreSchema:
        """Accept any SSZ value by membership, which is all an abstract field can check."""
        return core_schema.is_instance_schema(cls)

    @classmethod
    def declared_length(cls) -> int:
        """The exact element count this shape pins, or a definition error where it pins none."""
        if cls.LENGTH is None:
            raise SSZTypeError(TypeFault.UNDECLARED, type=cls.__name__, requirement="LENGTH")
        return cls.LENGTH

    @classmethod
    def declared_limit(cls) -> int:
        """The element count this shape bounds, or a definition error where it bounds none."""
        if cls.LIMIT is None:
            raise SSZTypeError(TypeFault.UNDECLARED, type=cls.__name__, requirement="LIMIT")
        return cls.LIMIT

    def __init_subclass__(cls, **kwargs: Any) -> None:
        """
        Narrow a declared capacity, refuse a root of the type's own, and hold every restatement.

        Raises:
            SSZTypeError: A capacity that is not a whole number at or above zero.
            SSZTypeError: A type that declares a root of its own.
            SSZTypeError: A type parameter changed from what a base already fixed it to.
        """
        super().__init_subclass__(**kwargs)

        # The resolved attribute covers a method, a property, or one inherited from outside.
        # A field of that name shadows only instances, so the annotations are read as well.
        if (
            cls.hash_tree_root is not SSZType.hash_tree_root
            or "hash_tree_root" in cls.__annotations__
        ):
            raise SSZTypeError(TypeFault.OWN_ROOT, type=cls.__name__)

        for name in _TYPE_PARAMETERS:
            if name in cls.__dict__:
                declared = cls.__dict__[name]
                if name in _CAPACITY_NAMES:
                    declared = _narrowed_capacity(cls, name, declared)

            # Nothing of its own leaves the MRO to pick which base's value the shape presents.
            else:
                declared = getattr(cls, name, None)

            # A shape merkleizes by these, so a second value for one of them is a second tree.
            hold_to_bases(cls, name, declared)

    @classmethod
    @abstractmethod
    def fixed_size(cls) -> int | None:
        """
        Bytes every instance encodes to, or None where that count varies.

        Returns:
            The width every instance shares, or None for a variable-size shape.
        """
        ...

    @classmethod
    def is_fixed_size(cls) -> bool:
        """
        Whether every instance encodes to the same number of bytes.

        Returns:
            True for fixed-size types, False for variable-size.
        """
        return cls.fixed_size() is not None

    @classmethod
    def get_byte_length(cls) -> int:
        """
        Fixed encoded byte length of this type.

        Returns:
            The constant byte width every instance encodes to.

        Raises:
            SSZTypeError: When the type is variable-size, so it has no width to give.
        """
        width = cls.fixed_size()
        if width is None:
            raise SSZTypeError(TypeFault.NOT_FIXED_SIZE, type=cls.__name__, kind=cls.KIND)
        return width

    @abstractmethod
    def serialize(self, stream: IO[bytes]) -> int:
        """
        Write the SSZ encoding to a binary stream.

        Args:
            stream: Output binary stream.

        Returns:
            Number of bytes written.
        """
        ...

    @classmethod
    @abstractmethod
    def deserialize(cls, stream: IO[bytes], scope: int) -> Self:
        """
        Read one value from a binary stream within a bounded byte budget.

        Args:
            stream: Source binary stream.
            scope: Number of bytes belonging to this value.

        Returns:
            A new instance reconstructed from the stream.
        """
        ...

    @classmethod
    def default(cls) -> Self:
        """
        Build the default value of this type, which every type but one has:

            uint, boolean                      zero, false
            fixed byte array                   every byte zero
            bitvector                          every bit clear
            vector                             the element default, once per position
            container                          one field default per field
            list, bitlist, progressive shapes  empty
            compatible union                   none, and asking for one is an error

        A composite builds from its parts, so a part with no default leaves it none.
        Only the total absence of input asks for a default, never an empty sequence.

        Construction with no argument gives the same value.
        This spelling exists because a type checker reads that as missing its arguments.

        Raises:
            SSZTypeError: When the type has no default value.
        """
        return cls()

    @classmethod
    def empty(cls) -> Self:
        """
        Build a value holding nothing, which is the default under another name.

        Raises:
            SSZTypeError: When the type has no default value.
        """
        return cls.default()

    def copy(self) -> Self:
        """
        An independent duplicate of this value, at every depth.

        An immutable value already satisfies that, so it hands itself back.

        Returns:
            A duplicate nothing can be written through to reach this value.
        """
        return self

    def __copy__(self) -> Self:
        """Answer the copy module with the value itself, where it would rebuild a subclass."""
        return self

    def __deepcopy__(self, memo: dict[int, Any]) -> Self:
        """Answer a deep copy with the value itself, there being no depth to descend into."""
        return self

    def is_zero(self) -> bool:
        """
        Whether this value equals the default of its own type.

        The spec calls such a value zeroed.

        Returns:
            True when the value is the default of its type.

        Raises:
            SSZTypeError: When the type has no default, leaving nothing to compare against.
        """
        # The runtime type, so a named subtype compares against its own default.
        return self == type(self).default()

    def encode_bytes(self) -> bytes:
        """
        Encode this value to its SSZ byte representation.

        Returns:
            Serialized bytes.
        """
        stream = io.BytesIO()
        self.serialize(stream)
        return stream.getvalue()

    @classmethod
    def decode_bytes(cls, data: bytes) -> Self:
        """
        Decode SSZ bytes into a new instance.

        Rejects trailing bytes, because a spec decoder accepts one encoding per value.

        Args:
            data: SSZ-encoded bytes containing exactly one value.

        Returns:
            A new instance reconstructed from the input.

        Raises:
            SSZValueError: If the input carries bytes past the decoded value.
        """
        # A backend may decode the input itself, answering None to leave it to the specification.
        if backend.decode is not None and (decoded := backend.decode(cls, data)) is not None:
            return cast("Self", decoded)
        stream = io.BytesIO(data)
        instance = cls.deserialize(stream, len(data))

        # Unread bytes mean the input either over-allocated or carries noise.
        leftover = len(data) - stream.tell()
        if leftover:
            raise SSZValueError(ValueFault.TRAILING_BYTES, leftover=leftover)
        return instance

    @final
    def hash_tree_root(self) -> "Root":
        """
        Merkle root of this value.

        The declared shape lays the tree out, so contents alone do not decide the root.
        The module-level function is what the spec defines, and it alone reaches plain bytes.

        Raises:
            SSZTypeError: A type with no registered merkleization rule.
        """
        # Merkleization imports this module, so the name is bound per call, not at import.
        from ssz.roots import hash_tree_root

        return hash_tree_root(self)


class SSZModel(StrictBaseModel, SSZType, ABC):
    """
    Pydantic-backed SSZ base used by containers, lists, vectors, and bitfields.

    A collection wraps its contents in one field; a container names one per struct field.
    """

    __slots__ = ("_kept", "_links", "_root_memo", "_tree", "_version")
    """
    The mutation counter and the remembered root, then what the native backend keeps.

    The native backend keeps a root, the parents that rely on it, and for a sequence its tree.

    Slots, because a field would serialize and a private attribute would join equality.
    """

    if TYPE_CHECKING:
        # Declared for the type checker only, and never run.
        # A real annotation here would become a Pydantic private attribute, not a slot.
        _version: ClassVar[int]
        _root_memo: ClassVar["tuple[object, Root] | None"]
        _kept: ClassVar[bytes | None]
        _links: ClassVar[Any]
        _tree: ClassVar[Any]

    MUTABLE: ClassVar[bool] = True
    """Whether instances accept mutation, and False on a subclass freezes it."""

    def __hash__(self) -> int:
        """
        Hash by Merkle tree root, which is what equality compares.

        A mutable value hashes differently once mutated, so a dict or set loses track of it.
        """
        return hash(self.hash_tree_root())

    def _begin_mutation(self, position: int | None = None) -> None:
        """
        Admit one mutation, refusing it outright on an immutable type.

        Every mutator passes here, so invalidation is one name to grep for.

        A mutator of a sequence names the position it writes, and None stands for any position.

        Raises:
            SSZTypeError: When the type declares itself immutable.
        """
        if not type(self).MUTABLE:
            raise SSZTypeError(TypeFault.IMMUTABLE, type=type(self).__name__)
        # Written past this class's own __setattr__, which is the door itself.
        object.__setattr__(self, "_version", self._version + 1)
        self._forget_kept(position)

    def _forget_kept(self, position: int | None) -> None:
        """
        Drop the root the native backend kept, and tell every parent that relied on it.

        A kept tree records the position, so its next root rehashes that path alone.
        A value whose root is already dropped told its parents then, so the walk stops there.
        The specification never keeps such a root, and this costs it two reads.
        """
        tree = self._tree
        if tree is not None:
            tree.touch(position)
        if self._kept is None:
            return
        object.__setattr__(self, "_kept", None)
        links = self._links
        if links is None:
            return
        # One parent is a pair; a value placed in several keeps a list of pairs.
        for parent_ref, parent_position in (links,) if type(links) is tuple else links:
            parent = parent_ref()
            if parent is not None:
                parent._forget_kept(parent_position)

    # Hidden from type checkers, which would otherwise stop checking field assignments.
    # A visible __getattr__ would also make every misspelled attribute resolve.
    # No branch, not no cover: the false arm never runs, but the bodies below run constantly.
    if not TYPE_CHECKING:  # pragma: no branch

        def __setattr__(self, name: str, value: Any) -> None:
            """Pass the mutation door, then assign and validate as usual."""
            self._begin_mutation()
            super().__setattr__(name, value)

        def __getattr__(self, name: str) -> Any:
            """Fill a cache slot on first read, leaving every other name to Pydantic."""
            # Only an unset slot reaches here, so a filled one costs nothing.
            if name in _COLD_CACHE:
                cold = _COLD_CACHE[name]
                object.__setattr__(self, name, cold)
                return cold
            return super().__getattr__(name)

    @override
    def copy(self) -> Self:  # ty: ignore[incompatible-method-override]
        """
        An independent duplicate of this value, at every depth.

        Entries are replaced in the field dictionary rather than assigned.
        Assignment would revalidate, and an immutable type refuses it outright.

        Returns:
            A duplicate that shares no writable object with this value.
        """
        duplicate = shallow_copy(self)
        stored = duplicate.__dict__
        for name in type(self).model_fields:
            value = stored[name]
            if isinstance(value, SSZModel):
                stored[name] = value.copy()
            elif type(value) is list:
                stored[name] = [
                    element.copy() if isinstance(element, SSZModel) else element
                    for element in value
                ]
            # Elements the native backend has yet to decode are shared bytes, and copy as such.
            elif type(value) is LazyElements:
                stored[name] = value.copy_for(weakref.ref(duplicate))
        # A backend keeping roots current hands its kept root and tree on to the duplicate.
        if backend.model_copied is not None:
            backend.model_copied(self, duplicate)
        return duplicate

    def __len__(self) -> int:
        """How many fields this shape declares."""
        return len(type(self).model_fields)

    def __repr__(self) -> str:
        """Show the fields by name."""
        cls_name = type(self).__name__
        field_strs = [f"{name}={getattr(self, name)!r}" for name in type(self).model_fields]
        return f"{cls_name}({' '.join(field_strs)})"


class SSZCollection[T, S: Sequence[Any]](SSZModel, Sequence[T], ABC):
    """
    Pydantic-backed SSZ base for collections that wrap their contents in one data field.

    Sequences, bitfields, and byte lists all share this base; containers do not.

        Uint8List4(data=[1, 2, 3])
        Uint8List4.of(1, 2, 3)
    """

    model_config = ConfigDict(validate_assignment=True)

    # A subclass narrows this field only where the declaration here carries a value.
    data: S = Field()
    """
    The contents, stored as the type each shape names and declared with its default there.

    A byte list stores bytes and every other shape a sequence of its elements.
    """

    @model_validator(mode="before")
    @classmethod
    def _accept_bare_contents(cls, raw_input: Any) -> Any:
        """Read the array or hex string the mapping writes, the field name appearing in neither."""
        return {"data": raw_input} if isinstance(raw_input, (list, tuple, str)) else raw_input

    @classmethod
    def of(cls, *elements: Any) -> Self:
        r"""
        Build an instance from the given elements, each argument being exactly one:

            Uint8List4.of(1, 2, 3)     ==  Uint8List4(data=[1, 2, 3])
            Uint8List4.of()            ==  Uint8List4(data=[])
            ByteList10.of(0xDE, 0xAD)  ==  ByteList10(data=b"\xde\xad")

        No argument means zero elements, where no argument at all asks for the default.
        """
        return cls.model_validate({"data": elements})

    # The narrower element type violates strict Liskov substitution, so it is suppressed.
    @override
    def __iter__(self) -> Iterator[T]:  # ty: ignore[incompatible-method-override]
        """
        Iterate over the contents.

        The parent Pydantic model would otherwise yield field name and value pairs.
        """
        return iter(self.data)

    @override
    def __len__(self) -> int:
        """How many elements this shape holds, which is what a sequence counts."""
        return len(self.data)

    @override
    def __repr__(self) -> str:
        """Show the contents, since the fields are one sequence under one name."""
        return f"{type(self).__name__}(data={list(self.data)!r})"

    @overload
    def __getitem__(self, index: int) -> T: ...
    @overload
    def __getitem__(self, index: slice) -> Sequence[T]: ...

    def __getitem__(self, index: int | slice) -> T | Sequence[T]:
        """
        Read the element or elements at a position.

        A position counted from the end resolves against the elements held, never the padding.
        """
        return self.data[index]

    @overload
    def __setitem__(self, index: int, value: T) -> None: ...
    @overload
    def __setitem__(self, index: slice, value: Sequence[T]) -> None: ...

    def __setitem__(self, index: int | slice, value: T | Sequence[T]) -> None:
        """Replace the element(s) at the index, validating each new element."""
        # A slice may move every later element, and a position past the end writes nothing.
        held = len(self.data)
        position = int(index) if isinstance(index, int) else None
        if position is not None and -held <= position < held:
            self._begin_mutation(position % held)
        else:
            self._begin_mutation()
        if isinstance(index, slice):
            elements = [self._validate_element(v) for v in cast("Sequence[T]", value)]
            # A step of anything but one resizes nothing, so the held count stands.
            # The store below refuses a mismatched count with the error a plain list raises.
            held = len(self.data)
            start, stop, step = index.indices(held)
            selected = len(range(start, stop, step))
            self._validate_length(held - selected + len(elements) if step == 1 else held)
            self._mutable_data[index] = elements
        else:
            self._mutable_data[index] = self._validate_element(value)

    @property
    def _mutable_data(self) -> list[T]:
        """
        The contents as the list they are stored in, for a mutator to write through.

        Validation always returns a list, and a shape holding anything else never asks here.
        """
        return cast("list[T]", self.data)

    @classmethod
    def _input_expectation(cls) -> str:
        """
        How this shape names the input it accepts, for the error a refusal raises.

        A shape declaring an element type names it, since "iterable of Uint8" says more.
        """
        return "iterable"

    @classmethod
    def _shape_input(cls, raw_input: Any) -> Sequence[Any]:
        """
        Normalize a validator input into a length-checkable sequence.

        A list or tuple passes through, and any other iterable materializes into one.
        A string or a byte string is refused, since iterating one yields characters or ints.

        Raises:
            SSZTypeError: When the input is a string, bytes, or non-iterable.
        """
        if isinstance(raw_input, (list, tuple)):
            return raw_input
        if isinstance(raw_input, (str, bytes, bytearray)):
            raise SSZTypeError(
                TypeFault.WRONG_TYPE,
                expected=cls._input_expectation(),
                got=type(raw_input).__name__,
            )
        if hasattr(raw_input, "__iter__"):
            return list(raw_input)
        raise SSZTypeError(TypeFault.WRONG_TYPE, expected="iterable", got=type(raw_input).__name__)

    @classmethod
    def _validate_element(cls, value: Any) -> Any:
        """
        Validate one incoming element by the family's construction rule.

        Each family implements it with the rule its data validator applies at construction.
        """
        raise NotImplementedError

    @classmethod
    def _validate_length(cls, length: int) -> None:
        """
        Check a prospective element count against whatever bound the shape declares.

        LENGTH pins an exact count and LIMIT bounds one, each read only where it was declared.

        Raises:
            SSZValueError: When a pinned count is not met exactly.
            SSZValueError: When a bounded count is exceeded.
        """
        if cls.LENGTH is not None and length != cls.LENGTH:
            raise SSZValueError(
                ValueFault.COUNT,
                type=cls.__name__,
                expected=cls.LENGTH,
                actual=length,
                unit=cls.UNIT,
            )
        if cls.LIMIT is not None and length > cls.LIMIT:
            raise SSZValueError(
                ValueFault.LIMIT,
                type=cls.__name__,
                limit=cls.LIMIT,
                actual=length,
                unit=cls.UNIT,
            )
