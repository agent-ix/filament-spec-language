// SPDX-License-Identifier: AGPL-3.0-or-later
//! Transport of admitted Exact observations through a checked semantic shape.

use filament_exact::{
    Bounds, FieldValue, LimitKind, Needed, Outcome, PhysicalStop, Stop, StorageBudget,
    StorageLease, Value, ValueType,
};
use ix_trace_rs::implements;

use crate::law::Law;
use crate::shape::{Field, Order, Presence, Shape, Size, SumDeclaration, Tag};
use crate::term::{FieldId, Program, ShapeId};
use crate::visit::Edge;

/// Why a candidate could not enter the checked transport.
#[derive(Debug)]
pub enum TransportError {
    /// The requested shape belongs to another program.
    ForeignShape(ShapeId),
    /// The nominal binding, carrier or slot shape does not match.
    Domain(ShapeId),
    /// A supplied count violates its original declaration.
    Cardinality(ShapeId),
    /// An undeclared tag or an illegal field presence was supplied.
    Discriminant(ShapeId),
    /// The original caller stopped the operation.
    Stopped(Stop),
}

impl From<Stop> for TransportError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// The position of an occurrence inside its immediate container.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Position {
    /// The original schema edge.
    pub edge: Edge,
    /// The occurrence index on repeated edges, or the declared field position.
    pub index: usize,
}

/// The presence of one declared field.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FieldState {
    /// A value follows, including an explicit Option None.
    Present,
    /// The field was not supplied.
    Absent,
    /// The field was supplied as null.
    Null,
}

/// One active event of a checked observation, in preorder.
#[derive(Clone, Copy, Debug)]
pub enum Occurrence<'a> {
    /// Enter an original shape, with the root having no incoming edge.
    Enter(ShapeId, Option<Position>),
    /// An exact native payload, carrying its original identity and representation.
    Exact(&'a Value),
    /// One Unicode scalar of a native string or text value.
    Unicode(char),
    /// One octet of a native byte sequence.
    Octet(u8),
    /// An active arm, including an arm without children.
    Arm(Tag),
    /// The presence at one original field.
    Field(FieldId, FieldState),
    /// The number of elements, characters, bytes or entries in a container.
    Count(usize),
    /// A sequence position is retained but cannot supply a value on a demanding read.
    Unavailable,
    /// Leave an original shape.
    Exit(ShapeId),
}

/// A checked Exact observation and its sealed source shape.
#[derive(Debug)]
pub struct AdmittedValue<'program, 'source, 'value> {
    program: &'program Program<'source>,
    shape: ShapeId,
    value: &'value Value,
}

/// Admit the complete active value before making it available for transport.
///
/// No caller callback runs during admission. The admitted token stays tied
/// to the original program and the immutable Exact payload.
#[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
pub fn admit<'program, 'source, 'value>(
    program: &'program Program<'source>,
    shape: ShapeId,
    value: &'value Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedValue<'program, 'source, 'value>, TransportError> {
    let value = AdmittedValue {
        program,
        shape,
        value,
    };
    value.drive(bounds, storage, true, |_| Ok(()))?;
    Ok(value)
}

impl<'program, 'source, 'value> AdmittedValue<'program, 'source, 'value> {
    /// The sealed source shape.
    pub const fn shape(&self) -> ShapeId {
        self.shape
    }

    /// Borrow the original observation with all Exact payloads intact.
    pub const fn exact(&self) -> &'value Value {
        self.value
    }

    /// Return a funded copy through Exact's native custody path.
    pub fn copy_exact(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Value, TransportError> {
        Ok(self.value.checked_copy(bounds, storage)?)
    }

    /// Visit the active value in the declaration's field, arm and occurrence order.
    ///
    /// Inactive physical slots have no semantic occurrence. A physical
    /// decoder checks its own inactive encoding before admitting the value.
    pub fn walk(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
        visit: impl FnMut(Occurrence<'value>) -> Result<(), Stop>,
    ) -> Result<(), TransportError> {
        self.drive(bounds, storage, false, visit)
    }

    /// Apply a same-shape expression equality law through Exact.
    pub fn expression_equal(
        &self,
        law: &Law<'_>,
        other: &Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, TransportError> {
        self.require_pair(other)?;
        if !matches!(law, Law::Equality(shape) if *shape == self.shape) {
            return Err(TransportError::Domain(self.shape));
        }
        exact_result(filament_exact::planned_equality(
            self.value,
            other.value,
            bounds,
            storage,
        ))
    }

    /// Compare ordinary Exact keys independently of expression equality.
    ///
    /// Some values have no ordinary key. Collection membership has a
    /// separate Exact relation, including the Float bit-pattern rule.
    pub fn compare_keys(
        &self,
        other: &Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<std::cmp::Ordering>, TransportError> {
        self.require_pair(other)?;
        Ok(filament_exact::compare_keys(
            self.value,
            other.value,
            bounds,
            storage,
        )?)
    }

    fn require_pair(&self, other: &Self) -> Result<(), TransportError> {
        if !std::ptr::eq(self.program, other.program) {
            return Err(TransportError::ForeignShape(other.shape));
        }
        if self.shape != other.shape {
            return Err(TransportError::Domain(other.shape));
        }
        Ok(())
    }

    fn drive(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
        checking: bool,
        mut visit: impl FnMut(Occurrence<'value>) -> Result<(), Stop>,
    ) -> Result<(), TransportError> {
        let mut walk = Walk {
            program: self.program,
            bounds,
            storage,
            occupied: storage.reserve(0)?,
            frames: Vec::new(),
            occurrences: 0,
            checking,
        };
        walk.enter(self.shape, None, self.value, &mut visit)?;
        while let Some(frame) = walk.frames.last_mut() {
            bounds.poll()?;
            let shape = frame.shape;
            match frame.children.next() {
                Some(Child::Value(position, member, value)) => {
                    if let Some(field) = member {
                        visit(Occurrence::Field(field.name(), FieldState::Present))?;
                    }
                    let child = match member {
                        Some(field) => field.shape(),
                        None => child_shape(self.program, shape, position.edge)?,
                    };
                    walk.enter(child, Some(position), value, &mut visit)?;
                }
                Some(Child::Field(field, state)) => {
                    if checking && !permits(field.presence(), state) {
                        return Err(TransportError::Discriminant(shape));
                    }
                    visit(Occurrence::Field(field.name(), state))?;
                }
                Some(Child::Unavailable(position)) => {
                    let child = child_shape(self.program, shape, position.edge)?;
                    walk.count()?;
                    visit(Occurrence::Enter(child, Some(position)))?;
                    visit(Occurrence::Unavailable)?;
                    visit(Occurrence::Exit(child))?;
                }
                Some(Child::Unicode(index, ch)) => {
                    let child = child_shape(self.program, shape, Edge::Element)?;
                    walk.native_element(child, index, Occurrence::Unicode(ch), &mut visit)?;
                }
                Some(Child::Octet(index, byte)) => {
                    let child = child_shape(self.program, shape, Edge::Element)?;
                    walk.native_element(child, index, Occurrence::Octet(byte), &mut visit)?;
                }
                None => {
                    walk.frames.pop();
                    visit(Occurrence::Exit(shape))?;
                }
            }
        }
        bounds.poll()?;
        Ok(())
    }
}

fn exact_result<T>(outcome: Outcome<T>) -> Result<T, TransportError> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop.into()),
    }
}

type Emit<'visit, 'value> = dyn FnMut(Occurrence<'value>) -> Result<(), Stop> + 'visit;

struct Walk<'program, 'source, 'value> {
    program: &'program Program<'source>,
    bounds: &'program Bounds,
    storage: &'program StorageBudget,
    occupied: StorageLease,
    frames: Vec<Frame<'program, 'value>>,
    occurrences: u64,
    checking: bool,
}

struct Frame<'program, 'value> {
    shape: ShapeId,
    children: Children<'program, 'value>,
}

impl<'program, 'value> Walk<'program, '_, 'value> {
    fn count(&mut self) -> Result<(), Stop> {
        self.occurrences = self.occurrences.checked_add(1).ok_or_else(capacity)?;
        self.bounds
            .check(LimitKind::ValueOccurrences, self.occurrences)
    }

    fn enter(
        &mut self,
        id: ShapeId,
        position: Option<Position>,
        value: &'value Value,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<(), TransportError> {
        self.count()?;
        let shape = self
            .program
            .shape(id)
            .ok_or(TransportError::ForeignShape(id))?;
        visit(Occurrence::Enter(id, position))?;
        let children = self.children(id, shape, value, visit)?;
        if matches!(children, Children::None) {
            visit(Occurrence::Exit(id))?;
            return Ok(());
        }
        self.push(Frame {
            shape: id,
            children,
        })?;
        Ok(())
    }

    fn children(
        &self,
        id: ShapeId,
        shape: &'program Shape<'_>,
        value: &'value Value,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<Children<'program, 'value>, TransportError> {
        let domain = self.program.shape_domain(id);
        let wrong = || TransportError::Domain(id);
        let invalid = || TransportError::Discriminant(id);
        Ok(match (shape, value) {
            (Shape::Product { fields, .. }, Value::Composite(composite)) => {
                if !matches!(domain, Some(ValueType::Composite(key)) if key == composite.declaration())
                {
                    return Err(wrong());
                }
                if fields.len() != composite.slots().len() {
                    return Err(TransportError::Cardinality(id));
                }
                Children::Product(fields, composite.slots().iter().enumerate())
            }
            (
                Shape::Sum {
                    declaration: SumDeclaration::Option,
                    arms,
                },
                Value::Option(option),
            ) => {
                let tag = usize::from(option.payload().is_some());
                let arm = arms.get(tag).ok_or_else(invalid)?;
                if self.checking
                    && !matches!(domain, Some(ValueType::Option(expected)) if expected.payload() == option.payload_type())
                {
                    return Err(wrong());
                }
                visit(Occurrence::Arm(arm.tag()))?;
                Children::Option(arm.tag(), arm.payload(), option.payload())
            }
            (
                Shape::Sum {
                    declaration: SumDeclaration::Union(_),
                    arms,
                },
                Value::Union(union),
            ) => {
                let mut selected = None;
                for arm in arms {
                    self.bounds.poll()?;
                    if arm.member() == Some(union.member()) {
                        selected = Some(arm);
                        break;
                    }
                }
                let arm = selected.ok_or_else(invalid)?;
                if arm.payload().len() != union.payload().len() {
                    return Err(TransportError::Cardinality(id));
                }
                visit(Occurrence::Arm(arm.tag()))?;
                Children::Union(arm.tag(), arm.payload(), union.payload().iter().enumerate())
            }
            (Shape::Seq { size, order, .. }, Value::Collection(collection)) => {
                let actual = collection.collection_type();
                if Order::from(actual.kind()) != *order
                    || (self.checking
                        && !matches!(domain, Some(ValueType::Collection(expected)) if actual == &**expected))
                {
                    return Err(wrong());
                }
                let elements = collection.elements();
                check_count(id, *size, elements.len())?;
                visit(Occurrence::Count(elements.len()))?;
                Children::Sequence(*order, elements.iter().enumerate())
            }
            (Shape::Map { size, .. }, Value::Map(map)) => {
                if self.checking
                    && !matches!(domain, Some(ValueType::Map(expected)) if map.map_type() == &**expected)
                {
                    return Err(wrong());
                }
                let entries = map.entries();
                check_count(id, *size, entries.len())?;
                visit(Occurrence::Count(entries.len()))?;
                Children::Map(entries, 0, false)
            }
            (Shape::Seq { size, .. }, Value::Text(text)) => {
                if !matches!(domain, Some(ValueType::Text(expected)) if expected == text.text_type())
                {
                    return Err(wrong());
                }
                visit(Occurrence::Exact(value))?;
                self.text(id, *size, text.retained(), true, visit)?
            }
            (Shape::Seq { size, .. }, Value::String(string))
                if matches!(domain, Some(ValueType::String)) =>
            {
                self.text(id, *size, string.as_str(), false, visit)?
            }
            (Shape::Seq { size, .. }, Value::Bytes(bytes))
                if matches!(domain, Some(ValueType::Bytes)) =>
            {
                check_count(id, *size, bytes.as_slice().len())?;
                visit(Occurrence::Count(bytes.as_slice().len()))?;
                Children::Bytes(bytes.as_slice().iter().enumerate())
            }
            (Shape::Population { key, .. }, Value::Population(population))
                if *key == population =>
            {
                visit(Occurrence::Exact(value))?;
                Children::None
            }
            // An unavailable marker is admitted only by the sequence edge below.
            (_, Value::UnavailableSequenceOccurrence) => return Err(wrong()),
            (Shape::Bool, Value::Boolean(_)) => {
                visit(Occurrence::Exact(value))?;
                Children::None
            }
            (
                Shape::Scalar(_)
                | Shape::Tag(_)
                | Shape::Ref(_)
                | Shape::Sum {
                    declaration: SumDeclaration::Json,
                    ..
                },
                _,
            ) => {
                if self.checking
                    && !domain
                        .ok_or_else(wrong)?
                        .admits(value, self.bounds, self.storage)?
                {
                    return Err(wrong());
                }
                visit(Occurrence::Exact(value))?;
                Children::None
            }
            _ => return Err(wrong()),
        })
    }

    fn text(
        &self,
        shape: ShapeId,
        size: Size,
        source: &'value str,
        normalized: bool,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<Children<'program, 'value>, TransportError> {
        let mut count = 0;
        for _ in source.chars() {
            self.bounds.poll()?;
            count += 1;
        }
        check_count(shape, size, count)?;
        self.bounds.check(
            if normalized {
                LimitKind::NormalizedScalars
            } else {
                LimitKind::TextScalars
            },
            count as u64,
        )?;
        visit(Occurrence::Count(count))?;
        Ok(Children::Text(source.chars().enumerate()))
    }

    fn native_element(
        &mut self,
        child: ShapeId,
        index: usize,
        content: Occurrence<'value>,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<(), TransportError> {
        self.count()?;
        visit(Occurrence::Enter(
            child,
            Some(Position {
                edge: Edge::Element,
                index,
            }),
        ))?;
        visit(content)?;
        visit(Occurrence::Exit(child))?;
        Ok(())
    }

    fn push(&mut self, frame: Frame<'program, 'value>) -> Result<(), Stop> {
        if self.frames.len() == self.frames.capacity() {
            let previous = self.frames.capacity();
            let count = previous.checked_mul(2).ok_or_else(capacity)?.max(4);
            let bytes = count
                .checked_mul(std::mem::size_of::<Frame<'_, '_>>())
                .ok_or_else(capacity)?;
            let next = self.storage.reserve(bytes as u64)?;
            self.frames
                .try_reserve_exact(count - previous)
                .map_err(|_| {
                    Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: bytes,
                    })
                })?;
            self.occupied = next;
        }
        self.frames.push(frame);
        Ok(())
    }
}

fn capacity() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

fn check_count(id: ShapeId, size: Size, count: usize) -> Result<(), TransportError> {
    if matches!(size, Size::Finite(bound) if bound.violation(count as u64).is_some()) {
        return Err(TransportError::Cardinality(id));
    }
    Ok(())
}

fn permits(presence: Presence, state: FieldState) -> bool {
    match state {
        FieldState::Present => true,
        FieldState::Absent => matches!(presence, Presence::Optional | Presence::OptionalNullable),
        FieldState::Null => matches!(presence, Presence::Nullable | Presence::OptionalNullable),
    }
}

fn child_shape(
    program: &Program<'_>,
    parent: ShapeId,
    edge: Edge,
) -> Result<ShapeId, TransportError> {
    let parent_shape = program
        .shape(parent)
        .ok_or(TransportError::ForeignShape(parent))?;
    match (parent_shape, edge) {
        (Shape::Seq { elem, .. }, Edge::Element) => Some(*elem),
        (Shape::Map { key, .. }, Edge::Key) => Some(*key),
        (Shape::Map { val, .. }, Edge::Value) => Some(*val),
        _ => None,
    }
    .ok_or(TransportError::Domain(parent))
}

type Indexed<'a, T> = std::iter::Enumerate<std::slice::Iter<'a, T>>;

enum Children<'program, 'value> {
    None,
    Product(&'program [Field], Indexed<'value, FieldValue>),
    Option(Tag, &'program [Field], Option<&'value Value>),
    Union(Tag, &'program [Field], Indexed<'value, Value>),
    Sequence(Order, Indexed<'value, Value>),
    Map(&'value [(Value, Value)], usize, bool),
    Text(std::iter::Enumerate<std::str::Chars<'value>>),
    Bytes(Indexed<'value, u8>),
}

enum Child<'program, 'value> {
    Value(Position, Option<&'program Field>, &'value Value),
    Field(&'program Field, FieldState),
    Unavailable(Position),
    Unicode(usize, char),
    Octet(usize, u8),
}

impl<'program, 'value> Children<'program, 'value> {
    fn next(&mut self) -> Option<Child<'program, 'value>> {
        let child = match self {
            Self::None => return None,
            Self::Product(fields, slots) => {
                let (i, slot) = slots.next()?;
                let field = &fields[i];
                match slot {
                    FieldValue::Present(value) => {
                        present(field, Edge::Field(field.name()), i, value)
                    }
                    FieldValue::Absent => Child::Field(field, FieldState::Absent),
                    FieldValue::Null => Child::Field(field, FieldState::Null),
                }
            }
            Self::Option(tag, fields, slot) => {
                let value = slot.take()?;
                let field = &fields[0];
                present(field, Edge::Payload(*tag, field.name()), 0, value)
            }
            Self::Union(tag, fields, slots) => {
                let (i, value) = slots.next()?;
                let field = &fields[i];
                present(field, Edge::Payload(*tag, field.name()), i, value)
            }
            Self::Sequence(order, values) => {
                let (index, value) = values.next()?;
                let position = Position {
                    edge: Edge::Element,
                    index,
                };
                if *order == Order::Sequence
                    && matches!(value, Value::UnavailableSequenceOccurrence)
                {
                    Child::Unavailable(position)
                } else {
                    Child::Value(position, None, value)
                }
            }
            Self::Map(entries, index, mapped) => {
                let (key, value) = entries.get(*index)?;
                let (edge, value) = if *mapped {
                    (Edge::Value, value)
                } else {
                    (Edge::Key, key)
                };
                let position = Position {
                    edge,
                    index: *index,
                };
                *index += usize::from(*mapped);
                *mapped = !*mapped;
                Child::Value(position, None, value)
            }
            Self::Text(text) => {
                let (index, ch) = text.next()?;
                Child::Unicode(index, ch)
            }
            Self::Bytes(bytes) => {
                let (index, byte) = bytes.next()?;
                Child::Octet(index, *byte)
            }
        };
        Some(child)
    }
}

fn present<'program, 'value>(
    field: &'program Field,
    edge: Edge,
    index: usize,
    value: &'value Value,
) -> Child<'program, 'value> {
    Child::Value(Position { edge, index }, Some(field), value)
}
