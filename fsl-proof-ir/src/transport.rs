// SPDX-License-Identifier: AGPL-3.0-or-later
//! Transport of admitted Exact observations through a checked semantic shape.

use filament_exact::{
    Bounds, CollectionValue, FieldValue, LimitKind, Needed, NumericMembershipFailure,
    ObjectReference, Outcome, PhysicalStop, Quantity, QuantityCarrier, Refusal, SemanticStop, Stop,
    StorageBudget, StorageLease, Value, ValueType,
};
use ix_trace_rs::implements;

use crate::law::Law;
use crate::shape::{
    Field, FieldInput, Order, PopulationRelationship, PopulationSnapshot, PopulationValues,
    Presence, QuantityDomain, RelationshipDeclaration, RelationshipLink, ScalarLaw, Shape, Size,
    SumDeclaration, Tag,
};
use crate::term::{FieldId, LawId, Program, ShapeId};
use crate::visit::Edge;

mod json;
mod observation;
mod reify;
pub use reify::{reify_node, ActiveElement, ActiveField, ActiveNode, ReifiedValue};

/// Why a candidate could not enter the checked transport.
#[derive(Debug)]
pub enum TransportError {
    /// The requested shape belongs to another program.
    ForeignShape(ShapeId),
    /// The law belongs to another program or is not a law for this operation.
    ForeignLaw(LawId),
    /// A production operation was supplied different bounds or storage owners.
    ForeignScope,
    /// The original model identity witnesses were not included in the shape.
    MissingObservation(ShapeId),
    /// The nominal binding, carrier or slot shape does not match.
    Domain(ShapeId),
    /// A supplied count violates its original declaration.
    Cardinality(ShapeId),
    /// An undeclared tag or an illegal field presence was supplied.
    Discriminant(ShapeId),
    /// A unique collection contains a repeated member or a map repeats a key.
    DuplicateMember(ShapeId),
    /// A collection's supplied members are outside its canonical order.
    TraversalOrder(ShapeId),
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
    /// A Boolean inside Exact's canonical JSON value.
    JsonBoolean(bool),
    /// The original canonical spelling of a number inside Exact JSON.
    JsonNumber(&'a str),
    /// Whether the original population snapshot is complete.
    PopulationComplete(bool),
    /// The concrete live identity at a population object slot.
    PopulationMember(&'a ObjectReference),
    /// An original population relationship and its listed completeness.
    PopulationRelationship(usize, RelationshipDeclaration<'a>, Option<bool>),
    /// A link at its original relationship and retained row positions.
    RelationshipLink(usize, usize, RelationshipLink<'a>),
    /// An active arm, including an arm without children.
    Arm(Tag),
    /// The presence at one original field.
    Field(FieldId, FieldState),
    /// The number of elements, characters, bytes or entries in a container.
    /// A native JSON container reports its count before the closing event.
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
#[implements("FSpec-FR-840-AC-2", "FSpec-FR-840-AC-5")]
pub fn admit<'program, 'source, 'value>(
    program: &'program Program<'source>,
    shape: ShapeId,
    value: &'value Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<AdmittedValue<'program, 'source, 'value>, TransportError> {
    require_scope(program, bounds, storage)?;
    program
        .shape(shape)
        .ok_or(TransportError::ForeignShape(shape))?;
    value.checked_retained_bytes(bounds, storage)?;
    let value = AdmittedValue {
        program,
        shape,
        value,
    };
    value.drive(bounds, storage, true, |_| Ok(()))?;
    Ok(value)
}

/// Admit an owned Exact value reconstructed by a checked physical decoder.
///
/// The caller supplies the original shape and the decoder's native result.
/// Typed admission precedes publication of the reconstructed value.
pub fn decode(
    program: &Program<'_>,
    shape: ShapeId,
    candidate: Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, TransportError> {
    admit(program, shape, &candidate, bounds, storage)?;
    Ok(candidate)
}

/// Check every original population projection against a candidate snapshot.
/// The original program supplies shape, bounds and declaration custody.
#[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
pub fn check_population_snapshot(
    program: &Program<'_>,
    snapshot: &dyn PopulationSnapshot,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), TransportError> {
    require_scope(program, bounds, storage)?;
    for (id, shape) in program.indexed_shapes() {
        bounds.poll()?;
        let Shape::Population { key, .. } = shape else {
            continue;
        };
        let handle = Value::Population((*key).clone());
        AdmittedValue {
            program,
            shape: id,
            value: &handle,
        }
        .drive_with_snapshot(Some(snapshot), bounds, storage, true, |_| Ok(()))?;
    }
    Ok(())
}

fn require_scope(
    program: &Program<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), TransportError> {
    if program
        .evaluation
        .is_some_and(|(original_bounds, original_storage)| {
            !std::ptr::eq(bounds, original_bounds) || !std::ptr::eq(storage, original_storage)
        })
    {
        return Err(TransportError::ForeignScope);
    }
    Ok(())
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
        require_scope(self.program, bounds, storage)?;
        Ok(self.value.checked_copy(bounds, storage)?)
    }

    /// Apply the original identity-preserving law and readmit the destination.
    ///
    /// Both endpoints are checked by the program. Copying the Exact value
    /// retains its original representation and does not perform a conversion.
    pub fn transfer(
        &self,
        law: LawId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Value, TransportError> {
        let Some(Law::Transport(from, to)) = self.program.law(law) else {
            return Err(TransportError::ForeignLaw(law));
        };
        if *from != self.shape {
            return Err(TransportError::Domain(self.shape));
        }
        admit(self.program, *to, self.value, bounds, storage)?;
        self.copy_exact(bounds, storage)
    }

    /// Visit the active value in the declaration's field, arm and occurrence order.
    ///
    /// Inactive physical slots have no semantic occurrence. A physical
    /// decoder checks its own inactive encoding before admitting the value.
    pub fn walk<'walk>(
        &'walk self,
        bounds: &Bounds,
        storage: &StorageBudget,
        visit: impl FnMut(Occurrence<'walk>) -> Result<(), Stop>,
    ) -> Result<(), TransportError> {
        self.drive(bounds, storage, false, visit)
    }

    /// Visit a separately admitted snapshot through the original shapes and
    /// declaration slots. The candidate is checked in full before emitting
    /// any occurrence to the caller.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn walk_snapshot<'walk>(
        &'walk self,
        snapshot: &'walk dyn PopulationSnapshot,
        bounds: &Bounds,
        storage: &StorageBudget,
        visit: impl FnMut(Occurrence<'walk>) -> Result<(), Stop>,
    ) -> Result<(), TransportError> {
        self.drive_with_snapshot(Some(snapshot), bounds, storage, true, |_| Ok(()))?;
        self.drive_with_snapshot(Some(snapshot), bounds, storage, false, visit)
    }

    /// Apply a checked expression equality law through Exact.
    pub fn expression_equal(
        &self,
        law: LawId,
        other: &Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, TransportError> {
        self.require_owner(other)?;
        require_scope(self.program, bounds, storage)?;
        let same_domain = match self.program.law(law) {
            Some(Law::Equality(shape)) => {
                self.same_domain(*shape, bounds)? && other.same_domain(*shape, bounds)?
            }
            Some(Law::EqualityPair(left, right)) => *left == self.shape && *right == other.shape,
            _ => return Err(TransportError::ForeignLaw(law)),
        };
        if !same_domain {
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
        self.require_owner(other)?;
        require_scope(self.program, bounds, storage)?;
        Ok(filament_exact::compare_keys(
            self.value,
            other.value,
            bounds,
            storage,
        )?)
    }

    /// Compare two observations of one checked shape in their visit order.
    ///
    /// This relation keeps native provenance, including Float bits, written
    /// Decimal scale, original Text and clock or reference identities.
    pub fn same_observation(
        &self,
        other: &Self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, TransportError> {
        self.require_owner(other)?;
        require_scope(self.program, bounds, storage)?;
        if self.shape != other.shape {
            return Err(TransportError::Domain(other.shape));
        }
        observation::equal(self, other, bounds, storage)
    }

    fn require_owner(&self, other: &Self) -> Result<(), TransportError> {
        if !std::ptr::eq(self.program, other.program) {
            return Err(TransportError::ForeignShape(other.shape));
        }
        Ok(())
    }

    fn same_domain(&self, other: ShapeId, bounds: &Bounds) -> Result<bool, Stop> {
        if self.shape == other {
            return Ok(true);
        }
        match (
            self.program.shape_domain(self.shape),
            self.program.shape_domain(other),
        ) {
            (Some(left), Some(right)) => same_descriptors(left, right, bounds),
            _ => Ok(false),
        }
    }

    fn drive<'walk>(
        &'walk self,
        bounds: &Bounds,
        storage: &StorageBudget,
        checking: bool,
        visit: impl FnMut(Occurrence<'walk>) -> Result<(), Stop>,
    ) -> Result<(), TransportError> {
        self.drive_with_snapshot(None, bounds, storage, checking, visit)
    }

    fn drive_with_snapshot<'walk>(
        &'walk self,
        snapshot: Option<&'walk dyn PopulationSnapshot>,
        bounds: &Bounds,
        storage: &StorageBudget,
        checking: bool,
        mut visit: impl FnMut(Occurrence<'walk>) -> Result<(), Stop>,
    ) -> Result<(), TransportError> {
        require_scope(self.program, bounds, storage)?;
        let mut walk = Walk {
            program: self.program,
            snapshot,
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
                Some(Child::PopulationMember(index, member, records)) => {
                    let child = child_shape(self.program, shape, Edge::PopulationObject)?;
                    walk.population_member(child, index, member, &mut visit)?;
                    walk.population_fields(shape, member, records)?;
                }
                Some(Child::PopulationField(index, field, slot)) => {
                    let (name, slot) = slot.ok_or(TransportError::MissingObservation(shape))?;
                    if !matches!(
                        self.program.field_identity(field.name()),
                        Some(FieldInput::ObjectAttribute {
                            name: original,
                            position,
                            ..
                        }) if original == name && position as usize == index
                    ) {
                        return Err(TransportError::Domain(shape));
                    }
                    let state = match slot {
                        FieldValue::Present(_) => FieldState::Present,
                        FieldValue::Absent => FieldState::Absent,
                        FieldValue::Null => FieldState::Null,
                    };
                    if checking && !permits(field.presence(), state) {
                        return Err(TransportError::Discriminant(shape));
                    }
                    visit(Occurrence::Field(field.name(), state))?;
                    if let FieldValue::Present(value) = slot {
                        if checking {
                            value.checked_retained_bytes(bounds, storage)?;
                        }
                        walk.enter(
                            field.shape(),
                            Some(Position {
                                edge: Edge::PopulationField(field.name()),
                                index,
                            }),
                            value,
                            &mut visit,
                        )?;
                    }
                }
                Some(Child::PopulationRelationship(index, relationship)) => {
                    let declaration = relationship.declaration();
                    let mut emit =
                        |complete, links: &mut dyn Iterator<Item = RelationshipLink<'walk>>| {
                            visit(Occurrence::PopulationRelationship(
                                index,
                                declaration,
                                complete,
                            ))?;
                            for (position, link) in links.enumerate() {
                                bounds.poll()?;
                                walk.count()?;
                                visit(Occurrence::RelationshipLink(index, position, link))?;
                            }
                            Ok(())
                        };
                    if let Some(snapshot) = snapshot {
                        snapshot.relationship(declaration, bounds, storage, &mut emit)?;
                    } else {
                        emit(
                            relationship.complete(),
                            &mut relationship.links().iter().copied(),
                        )?;
                    }
                }
                None => {
                    let entered = frame.entered;
                    walk.frames.pop();
                    if entered {
                        visit(Occurrence::Exit(shape))?;
                    }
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
    snapshot: Option<&'value dyn PopulationSnapshot>,
    bounds: &'program Bounds,
    storage: &'program StorageBudget,
    occupied: StorageLease,
    frames: Vec<Frame<'program, 'value>>,
    occurrences: u64,
    checking: bool,
}

struct Frame<'program, 'value> {
    shape: ShapeId,
    entered: bool,
    children: Children<'program, 'value>,
}

impl<'program, 'source: 'value, 'value> Walk<'program, 'source, 'value> {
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
            entered: true,
            children,
        })?;
        Ok(())
    }

    fn children(
        &self,
        id: ShapeId,
        shape: &'program Shape<'source>,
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
                Children::Product(None, fields, composite.slots().iter().enumerate())
            }
            (
                Shape::Sum {
                    declaration: SumDeclaration::RecordFamily(_),
                    arms,
                },
                Value::Composite(composite),
            ) => {
                let mut selected = None;
                for arm in arms {
                    self.bounds.poll()?;
                    if arm.record() == Some(composite.declaration()) {
                        selected = Some(arm);
                        break;
                    }
                }
                let arm = selected.ok_or_else(wrong)?;
                if arm.payload().len() != composite.slots().len() {
                    return Err(TransportError::Cardinality(id));
                }
                visit(Occurrence::Arm(arm.tag()))?;
                Children::Product(
                    Some(arm.tag()),
                    arm.payload(),
                    composite.slots().iter().enumerate(),
                )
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
                if self.checking {
                    let Some(ValueType::Option(expected)) = domain else {
                        return Err(wrong());
                    };
                    if !same_descriptors(expected.payload(), option.payload_type(), self.bounds)? {
                        return Err(wrong());
                    }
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
                if Order::from(actual.kind()) != *order {
                    return Err(wrong());
                }
                if self.checking {
                    let Some(ValueType::Collection(expected)) = domain else {
                        return Err(wrong());
                    };
                    if expected.bound() != actual.bound()
                        || !same_descriptors(expected.element(), actual.element(), self.bounds)?
                    {
                        return Err(wrong());
                    }
                }
                let elements = collection.elements();
                check_count(id, *size, elements.len())?;
                if self.checking && *order != Order::Sequence {
                    check_grouping(id, collection, self.bounds, self.storage)?;
                }
                visit(Occurrence::Count(elements.len()))?;
                Children::Sequence(*order, elements.iter().enumerate())
            }
            (Shape::Map { size, .. }, Value::Map(map)) => {
                if self.checking {
                    let Some(ValueType::Map(expected)) = domain else {
                        return Err(wrong());
                    };
                    let actual = map.map_type();
                    if expected.bound() != actual.bound()
                        || expected.key() != actual.key()
                        || !same_descriptors(expected.values(), actual.values(), self.bounds)?
                    {
                        return Err(wrong());
                    }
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
                let raw = text.payload().as_str();
                self.bounds
                    .check(LimitKind::TextInputBytes, raw.len() as u64)?;
                self.bounds
                    .check(LimitKind::TextScalars, self.scalar_count(raw)? as u64)?;
                let retained = text.retained();
                let length =
                    text.text_type()
                        .profile()
                        .length(retained, self.bounds, self.storage)?;
                check_length(id, *size, length)?;
                visit(Occurrence::Exact(value))?;
                visit(Occurrence::Count(self.scalar_count(retained)?))?;
                Children::Text(retained.chars().enumerate())
            }
            (Shape::Seq { size, .. }, Value::String(string))
                if matches!(domain, Some(ValueType::String)) =>
            {
                let raw = string.as_str();
                self.bounds
                    .check(LimitKind::TextInputBytes, raw.len() as u64)?;
                let count = self.scalar_count(raw)?;
                self.bounds.check(LimitKind::TextScalars, count as u64)?;
                check_count(id, *size, count)?;
                visit(Occurrence::Exact(value))?;
                visit(Occurrence::Count(count))?;
                Children::Text(raw.chars().enumerate())
            }
            (Shape::Seq { size, .. }, Value::Bytes(bytes))
                if matches!(domain, Some(ValueType::Bytes)) =>
            {
                self.bounds.check(
                    LimitKind::TextInputBytes,
                    filament_exact::length_amount(bytes.as_slice().len()),
                )?;
                check_count(id, *size, bytes.as_slice().len())?;
                visit(Occurrence::Exact(value))?;
                visit(Occurrence::Count(bytes.as_slice().len()))?;
                Children::Bytes(bytes.as_slice().iter().enumerate())
            }
            (
                Shape::Population {
                    key,
                    cap,
                    observation,
                    relationships,
                    ..
                },
                Value::Population(population),
            ) if *key == population => {
                let observation = observation.ok_or(TransportError::MissingObservation(id))?;
                let observation = match self.snapshot {
                    Some(snapshot) => snapshot
                        .population(key, observation)
                        .ok_or(TransportError::MissingObservation(id))?,
                    None => observation,
                };
                let members = observation.members();
                check_count(id, *cap, members.len())?;
                visit(Occurrence::Exact(value))?;
                visit(Occurrence::PopulationComplete(observation.complete()))?;
                visit(Occurrence::Count(members.len()))?;
                Children::Population {
                    members: members.iter().enumerate(),
                    relationships: relationships.iter().enumerate(),
                    records: observation.values(),
                }
            }
            (
                Shape::Sum {
                    declaration: SumDeclaration::Json,
                    ..
                },
                Value::JsonObject(json),
            ) => {
                visit(Occurrence::Exact(value))?;
                json::walk(self.program, id, json, self.bounds, self.storage, visit)?;
                Children::None
            }
            // An unavailable marker is admitted only by the sequence edge below.
            (_, Value::UnavailableSequenceOccurrence) => return Err(wrong()),
            (Shape::Bool, Value::Boolean(_)) => {
                visit(Occurrence::Exact(value))?;
                Children::None
            }
            (Shape::Ref(domain), Value::Reference(reference)) => {
                if self.checking {
                    match domain.admits(reference, self.bounds, self.storage)? {
                        Some(true) => {}
                        Some(false) => return Err(wrong()),
                        None => return Err(TransportError::MissingObservation(id)),
                    }
                }
                visit(Occurrence::Exact(value))?;
                Children::None
            }
            (
                Shape::Scalar(ScalarLaw::Quantity(QuantityDomain::Carrier(carried))),
                Value::Quantity(quantity),
            ) => {
                if self.checking
                    && (carried.unit() != quantity.unit()
                        || !self.carrier_admits(carried.carrier(), quantity)?)
                {
                    return Err(wrong());
                }
                visit(Occurrence::Exact(value))?;
                Children::None
            }
            (Shape::Scalar(_) | Shape::Tag(_), _) => {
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

    fn scalar_count(&self, source: &str) -> Result<usize, Stop> {
        let mut count = 0;
        for _ in source.chars() {
            self.bounds.poll()?;
            count += 1;
        }
        Ok(count)
    }

    fn carrier_admits(&self, carrier: &QuantityCarrier, value: &Quantity) -> Result<bool, Stop> {
        let value = value.magnitude();
        let ceiling = self.bounds.limits().integer_bits;
        match carrier {
            QuantityCarrier::Integer { domain, .. } => {
                if !value.is_integer() {
                    return Ok(false);
                }
                domain
                    .try_contains_bounded(value.numerator(), ceiling, self.bounds.cancel())
                    .map_err(membership_stop)
            }
            QuantityCarrier::Decimal(domain) => {
                match domain.place(value, self.bounds, self.storage) {
                    Ok(placed) => Ok(placed.loss().is_none()),
                    Err(Stop::Semantic(SemanticStop::Refused(
                        Refusal::DecimalOutOfDomain { .. } | Refusal::InexactDecimal { .. },
                    ))) => Ok(false),
                    Err(stop) => Err(stop),
                }
            }
            QuantityCarrier::Rational(domain) => domain
                .try_contains_bounded(value, ceiling, self.bounds.cancel())
                .map_err(membership_stop),
        }
    }

    fn native_element(
        &mut self,
        child: ShapeId,
        index: usize,
        content: Occurrence<'value>,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<(), TransportError> {
        self.bounds.poll()?;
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

    fn population_member(
        &mut self,
        child: ShapeId,
        index: usize,
        member: &'value ObjectReference,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<(), TransportError> {
        self.count()?;
        if self.checking {
            let Some(Shape::Ref(domain)) = self.program.shape(child) else {
                return Err(TransportError::Domain(child));
            };
            match domain.admits(member, self.bounds, self.storage)? {
                Some(true) => {}
                Some(false) => return Err(TransportError::Domain(child)),
                None => return Err(TransportError::MissingObservation(child)),
            }
        }
        visit(Occurrence::Enter(
            child,
            Some(Position {
                edge: Edge::PopulationObject,
                index,
            }),
        ))?;
        visit(Occurrence::PopulationMember(member))?;
        visit(Occurrence::Exit(child))?;
        Ok(())
    }

    fn population_fields(
        &mut self,
        id: ShapeId,
        member: &'value ObjectReference,
        records: Option<&'value dyn PopulationValues>,
    ) -> Result<(), TransportError> {
        let Some(Shape::Population { objects, .. }) = self.program.shape(id) else {
            return Err(TransportError::Domain(id));
        };
        if records.is_none() && objects.is_empty() {
            return Ok(());
        }
        let records = records.ok_or(TransportError::MissingObservation(id))?;
        for original in objects {
            self.bounds.poll()?;
            if original.concrete() == member.object_type() {
                self.push(Frame {
                    shape: id,
                    entered: false,
                    children: Children::PopulationFields {
                        fields: original.fields().iter().enumerate(),
                        records,
                        member,
                    },
                })?;
                return Ok(());
            }
        }
        Err(TransportError::Domain(id))
    }

    fn push(&mut self, frame: Frame<'program, 'value>) -> Result<(), Stop> {
        push(&mut self.frames, &mut self.occupied, self.storage, frame)
    }
}

fn push<T>(
    frames: &mut Vec<T>,
    occupied: &mut StorageLease,
    storage: &StorageBudget,
    frame: T,
) -> Result<(), Stop> {
    if frames.len() == frames.capacity() {
        let previous = frames.capacity();
        let count = previous.checked_mul(2).ok_or_else(capacity)?.max(4);
        let bytes = count
            .checked_mul(std::mem::size_of::<T>())
            .ok_or_else(capacity)?;
        let next = storage.reserve(bytes as u64)?;
        frames.try_reserve_exact(count - previous).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: bytes,
            })
        })?;
        *occupied = next;
    }
    frames.push(frame);
    Ok(())
}

fn capacity() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

fn membership_stop(failure: NumericMembershipFailure) -> Stop {
    match failure {
        NumericMembershipFailure::UnsupportedSize {
            measured_bits,
            limit_bits,
            ..
        } => Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: limit_bits,
            needed: Needed::Exact(measured_bits),
        },
        NumericMembershipFailure::Cancelled(cause) => Stop::Cancelled { cause },
    }
}

fn same_descriptors(
    mut left: &ValueType,
    mut right: &ValueType,
    bounds: &Bounds,
) -> Result<bool, Stop> {
    // Exact shares the child descriptors of copied types. Stop at the shared
    // tail so a deeply nested value need not compare its full type at each node.
    loop {
        bounds.poll()?;
        if std::ptr::eq(left, right) {
            return Ok(true);
        }
        (left, right) = match (left, right) {
            (ValueType::Option(a), ValueType::Option(b)) => (a.payload(), b.payload()),
            (ValueType::Collection(a), ValueType::Collection(b))
                if a.kind() == b.kind() && a.bound() == b.bound() =>
            {
                (a.element(), b.element())
            }
            (ValueType::Map(a), ValueType::Map(b))
                if a.bound() == b.bound() && a.key() == b.key() =>
            {
                (a.values(), b.values())
            }
            (ValueType::Collection(_) | ValueType::Map(_), _) => return Ok(false),
            _ => return Ok(left == right),
        };
    }
}

fn check_grouping(
    shape: ShapeId,
    supplied: &CollectionValue,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), TransportError> {
    let elements = supplied.elements();
    let (mut elements_copy, _held) = funded_vector(elements.len(), storage)?;
    for element in elements {
        elements_copy.push(element.checked_copy(bounds, storage)?);
    }
    let formed = match exact_result(filament_exact::form(
        supplied.collection_type(),
        elements_copy,
        bounds,
        storage,
    )) {
        Err(TransportError::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::CardinalityOutOfBound { .. },
        )))) => return Err(TransportError::DuplicateMember(shape)),
        outcome => outcome?,
    };
    let Value::Collection(formed) = formed else {
        return Err(TransportError::Domain(shape));
    };
    if formed.elements().len() != elements.len() {
        return Err(TransportError::DuplicateMember(shape));
    }
    for (left, right) in elements.iter().zip(formed.elements()) {
        bounds.poll()?;
        if !exact_result(filament_exact::member_equal(left, right, bounds, storage))? {
            return Err(TransportError::TraversalOrder(shape));
        }
    }
    Ok(())
}

fn funded_vector<T>(count: usize, storage: &StorageBudget) -> Result<(Vec<T>, StorageLease), Stop> {
    let bytes = count
        .checked_mul(std::mem::size_of::<T>())
        .ok_or_else(capacity)?;
    let held = storage.reserve(bytes as u64)?;
    let mut values = Vec::new();
    values.try_reserve_exact(count).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: bytes,
        })
    })?;
    Ok((values, held))
}

fn check_count(id: ShapeId, size: Size, count: usize) -> Result<(), TransportError> {
    check_length(id, size, count as u64)
}

fn check_length(id: ShapeId, size: Size, length: u64) -> Result<(), TransportError> {
    if matches!(size, Size::Finite(bound) if bound.violation(length).is_some()) {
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
        (Shape::Population { object, .. }, Edge::PopulationObject) => Some(*object),
        _ => None,
    }
    .ok_or(TransportError::Domain(parent))
}

type Indexed<'a, T> = std::iter::Enumerate<std::slice::Iter<'a, T>>;

enum Children<'program, 'value> {
    None,
    Product(Option<Tag>, &'program [Field], Indexed<'value, FieldValue>),
    Option(Tag, &'program [Field], Option<&'value Value>),
    Union(Tag, &'program [Field], Indexed<'value, Value>),
    Sequence(Order, Indexed<'value, Value>),
    Map(&'value [(Value, Value)], usize, bool),
    Text(std::iter::Enumerate<std::str::Chars<'value>>),
    Bytes(Indexed<'value, u8>),
    Population {
        members: Indexed<'value, ObjectReference>,
        relationships: Indexed<'program, PopulationRelationship<'value>>,
        records: Option<&'value dyn PopulationValues>,
    },
    PopulationFields {
        fields: Indexed<'program, Field>,
        records: &'value dyn PopulationValues,
        member: &'value ObjectReference,
    },
}

enum Child<'program, 'value> {
    Value(Position, Option<&'program Field>, &'value Value),
    Field(&'program Field, FieldState),
    Unavailable(Position),
    Unicode(usize, char),
    Octet(usize, u8),
    PopulationMember(
        usize,
        &'value ObjectReference,
        Option<&'value dyn PopulationValues>,
    ),
    PopulationField(
        usize,
        &'program Field,
        Option<(&'value str, &'value FieldValue)>,
    ),
    PopulationRelationship(usize, &'program PopulationRelationship<'value>),
}

impl<'program, 'value> Children<'program, 'value> {
    fn next(&mut self) -> Option<Child<'program, 'value>> {
        let child = match self {
            Self::None => return None,
            Self::Product(tag, fields, slots) => {
                let (i, slot) = slots.next()?;
                let field = &fields[i];
                match slot {
                    FieldValue::Present(value) => present(
                        field,
                        tag.map_or(Edge::Field(field.name()), |tag| {
                            Edge::Payload(tag, field.name())
                        }),
                        i,
                        value,
                    ),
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
            Self::Population {
                members,
                relationships,
                records,
            } => match members.next() {
                Some((index, member)) => Child::PopulationMember(index, member, *records),
                None => {
                    let (index, relationship) = relationships.next()?;
                    Child::PopulationRelationship(index, relationship)
                }
            },
            Self::PopulationFields {
                fields,
                records,
                member,
            } => {
                let (index, field) = fields.next()?;
                Child::PopulationField(index, field, records.field(member, index))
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
