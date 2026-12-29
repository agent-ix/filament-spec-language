// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed inverse of the model owner's canonical state identity.

use super::key_budget::KeyAdmission;
use super::{ModelKeyError, ModelSimState, ModelSystem};
use crate::context::EvalContext;
use filament_canonical::{Node, NodeRef};
use filament_checked::key::DeclarationKey;
use filament_exact::{
    ClockPlaceReference, CollectionType, FieldValue, Integer, MapType, NodeKey, Outcome, Presence,
    Rational, Stop, StorageBox, UnionMember, UnionValue, Value, ValueType,
};
use filament_semantic_value::declaration::CompositeShape;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::relationship_extent::{RelationshipInstance, RelationshipPositions};
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_semantics::model::state::{ModelState, StateObject};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

mod clock_size;

/// Adapts the route's context to the source-free probabilistic key writer
/// interface: integers render under its bounds and builder storage.
pub struct ProbabilisticKeyBudgetAdapter<'a> {
    ctx: &'a EvalContext<'a>,
    stopped: Option<Stop>,
}

impl<'a> ProbabilisticKeyBudgetAdapter<'a> {
    /// Wrap the context the surrounding key writer runs under.
    pub fn new(ctx: &'a EvalContext<'a>) -> Self {
        Self { ctx, stopped: None }
    }
}

/// Render `value` under the route's bounds. A stop is kept in `stopped` for
/// the caller to take; the canonical encoder sees only a denied reservation.
fn integer_text(
    ctx: &EvalContext<'_>,
    stopped: &mut Option<Stop>,
    value: &Integer,
    max_bytes: u64,
) -> Result<String, filament_canonical::Error> {
    fsl_foundation::scalar_wire::integer_text(value, max_bytes, ctx.bounds(), ctx.builder())
        .map_err(|stop| {
            stopped.get_or_insert(stop);
            filament_canonical::Error::ReservationDenied { requested: 0 }
        })
}

impl fsl_eval_kernel::probabilistic::ProbabilisticKeyBudget for ProbabilisticKeyBudgetAdapter<'_> {
    #[implements("FR-196-AC-6", "FR-196-AC-9")]
    fn integer_text(
        &mut self,
        value: &Integer,
        max_bytes: u64,
    ) -> Result<String, filament_canonical::Error> {
        integer_text(self.ctx, &mut self.stopped, value, max_bytes)
    }

    #[implements("FR-196-AC-6", "FR-196-AC-9")]
    fn encode_reference<S: filament_canonical::Sink + ?Sized>(
        &mut self,
        reference: &filament_exact::ObjectReference,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        super::encode::encode_reference(reference, writer)
    }

    fn take_stop(&mut self) -> Option<Stop> {
        self.stopped.take()
    }
}

/// Adapts the route's context to the source-free fraction decoder.
pub struct ProbabilisticRestoreBudgetAdapter<'a> {
    ctx: &'a EvalContext<'a>,
    held: Vec<filament_exact::StorageLease>,
    stopped: Option<Stop>,
}

impl<'a> ProbabilisticRestoreBudgetAdapter<'a> {
    /// Wrap the context the restoration runs under.
    pub fn new(ctx: &'a EvalContext<'a>) -> Self {
        Self {
            ctx,
            held: Vec::new(),
            stopped: None,
        }
    }
}

impl fsl_eval_kernel::probabilistic::ProbabilisticKeyBudget
    for ProbabilisticRestoreBudgetAdapter<'_>
{
    #[implements("FR-196-AC-6", "FR-196-AC-9")]
    fn integer_text(
        &mut self,
        value: &Integer,
        max_bytes: u64,
    ) -> Result<String, filament_canonical::Error> {
        integer_text(self.ctx, &mut self.stopped, value, max_bytes)
    }

    #[implements("FR-196-AC-6", "FR-196-AC-9")]
    fn encode_reference<S: filament_canonical::Sink + ?Sized>(
        &mut self,
        reference: &filament_exact::ObjectReference,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        super::encode::encode_reference(reference, writer)
    }

    fn take_stop(&mut self) -> Option<Stop> {
        self.stopped.take()
    }
}

impl fsl_eval_kernel::probabilistic::ProbabilisticRestoreBudget
    for ProbabilisticRestoreBudgetAdapter<'_>
{
    fn work(
        &mut self,
        _units: u64,
    ) -> Result<(), fsl_eval_kernel::probabilistic::ProbabilisticRestoreBudgetError> {
        self.ctx.bounds().poll().map_err(|stop| {
            fsl_eval_kernel::probabilistic::ProbabilisticRestoreBudgetError::Stopped(Box::new(stop))
        })
    }

    fn reserve(
        &mut self,
        bytes: usize,
    ) -> Result<(), fsl_eval_kernel::probabilistic::ProbabilisticRestoreBudgetError> {
        let bytes = u64::try_from(bytes).map_err(|_| {
            fsl_eval_kernel::probabilistic::ProbabilisticRestoreBudgetError::SizeOverflow
        })?;
        let lease = self.ctx.builder().reserve(bytes).map_err(|stop| {
            fsl_eval_kernel::probabilistic::ProbabilisticRestoreBudgetError::Stopped(Box::new(stop))
        })?;
        self.held.push(lease);
        Ok(())
    }

    fn bounds(&self) -> &filament_exact::Bounds {
        self.ctx.bounds()
    }

    fn storage(&self) -> &filament_exact::StorageBudget {
        self.ctx.builder()
    }
}

/// Restoration preserves malformed input, actual caller stops and key refusals.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ModelRestoreError {
    /// The key fails structural, declaration, type, closure or universe validation.
    #[error("malformed model state key: {0}")]
    Malformed(&'static str),
    /// A key operation stopped under caller admission.
    #[error(transparent)]
    Key(#[from] ModelKeyError),
}

impl From<fsl_eval_kernel::probabilistic::ProbabilisticRestoreError> for ModelRestoreError {
    fn from(error: fsl_eval_kernel::probabilistic::ProbabilisticRestoreError) -> Self {
        use fsl_eval_kernel::probabilistic::ProbabilisticRestoreError as KernelError;
        match error {
            KernelError::Malformed(reason) => Self::Malformed(reason),
            KernelError::Denied => ModelKeyError::Unsupported("probabilistic key admission").into(),
            KernelError::SizeOverflow => ModelKeyError::SizeOverflow.into(),
            KernelError::Stopped(stop) => stopped(*stop),
        }
    }
}
#[implements("FR-120-AC-42", "FR-259-AC-7")]
fn read_error(error: filament_canonical::ReadError, identity: IdentityLimits) -> ModelRestoreError {
    match error {
        filament_canonical::ReadError::Allocation { requested } => {
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested,
            })
            .into()
        }
        filament_canonical::ReadError::ReservationDenied { .. } => {
            ModelKeyError::Unsupported("canonical read reservation").into()
        }
        filament_canonical::ReadError::Limit(limit) => {
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    identity.input_bytes,
                    u128::from(limit.required),
                ),
            ))
            .into()
        }
        _ => bad(),
    }
}
fn bad() -> ModelRestoreError {
    ModelRestoreError::Malformed("state")
}
fn member<'a>(node: NodeRef<'a>, name: &str) -> Result<NodeRef<'a>, ModelRestoreError> {
    let Node::Object(members) = node.node() else {
        return Err(bad());
    };
    members
        .into_iter()
        .find_map(|(key, value)| (key == name).then_some(value))
        .ok_or_else(bad)
}
fn optional_member<'a>(
    node: NodeRef<'a>,
    name: &str,
) -> Result<Option<NodeRef<'a>>, ModelRestoreError> {
    let Node::Object(members) = node.node() else {
        return Err(bad());
    };
    Ok(members
        .into_iter()
        .find_map(|(key, value)| (key == name).then_some(value)))
}
fn text(node: NodeRef<'_>) -> Result<&str, ModelRestoreError> {
    match node.node() {
        Node::String(value) => Ok(value),
        _ => Err(bad()),
    }
}
fn tagged(node: NodeRef<'_>, expected: &str) -> Result<(), ModelRestoreError> {
    if text(member(node, "type")?)? == expected {
        Ok(())
    } else {
        Err(bad())
    }
}
fn completed<T>(outcome: Outcome<T>) -> Result<T, ModelRestoreError> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stopped(stop)),
    }
}
/// The refusal of a parser over the key's own text: a spelling the parser
/// rejects is malformed input, every other stop stays the stop.
fn unreadable(stop: Stop) -> ModelRestoreError {
    match stop {
        Stop::Semantic(_) => bad(),
        stop => stopped(stop),
    }
}
/// A model observation or reference admission: a refused or incomplete one is
/// a malformed key, a stop stays the stop.
fn refused_key(failure: AdmissionFailure) -> ModelRestoreError {
    match failure {
        AdmissionFailure::Stopped(stop) => stopped(stop),
        AdmissionFailure::Recorded(record) => ModelKeyError::Stopped(record).into(),
        AdmissionFailure::Fault(fault) => ModelKeyError::Fault(fault.into()).into(),
        AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_) => bad(),
    }
}
fn stopped(stop: Stop) -> ModelRestoreError {
    match stop {
        Stop::Physical(filament_exact::PhysicalStop::Allocation { requested_bytes }) => {
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: requested_bytes,
            })
            .into()
        }
        stop => ModelKeyError::from(stop).into(),
    }
}
struct Restore<'s, 'm, 'b> {
    system: &'s ModelSystem<'m>,
    identity: IdentityLimits,
    ctx: &'b EvalContext<'b>,
    admission: KeyAdmission<'b>,
    source_bytes: usize,
    value_nodes: usize,
}
impl Restore<'_, '_, '_> {
    #[implements("FR-230-AC-78")]
    fn state_field(
        &mut self,
        owner: &DeclarationKey,
        field: &super::StateField,
        raw: NodeRef<'_>,
        shapes: &mut BTreeMap<DeclarationKey, Value>,
    ) -> Result<Value, ModelRestoreError> {
        let system = self.system;
        for selected in &system.clock_size_places {
            self.tick()?;
            let [_, filament_checked::model::timed::ClockPlaceStep::Slot(shape)] =
                selected.field.path()
            else {
                continue;
            };
            if shape.is_map()
                && field.key == *selected.field.field()
                && self.owner_conforms(owner, selected.field.owner())?
            {
                return self.clock_map(raw, selected.field.field(), *shape);
            }
        }
        if let Some(value) = self.clock_sized_records(owner, field, raw, shapes)? {
            return Ok(value);
        }
        for (ty, count, min, max) in &system.clock_counts {
            self.tick()?;
            if ty != owner || field.key != count.key {
                continue;
            }
            tagged(raw, "sequence")?;
            let elements = self.array(member(raw, "elements")?)?;
            let n = u64::try_from(elements.len()).map_err(|_| ModelKeyError::SizeOverflow)?;
            if n < *min || max.is_some_and(|max| n > max) {
                return Err(bad());
            }
            let ValueType::Collection(sequence) = &*field.value_type else {
                return self.clock_length(&elements);
            };
            let mut inner = None;
            for rows in &system.nested_counts {
                self.tick()?;
                if &rows.owner == owner && rows.field == field.key {
                    inner = Some(rows.inner);
                    break;
                }
            }
            let mut values = Vec::new();
            for element in elements {
                let value = if let Some(shape) = inner {
                    tagged(element, "sequence")?;
                    let clocks = self.array(member(element, "elements")?)?;
                    let len =
                        u64::try_from(clocks.len()).map_err(|_| ModelKeyError::SizeOverflow)?;
                    if len < shape.min() || shape.max().is_some_and(|max| len > max) {
                        return Err(bad());
                    }
                    self.clock_length(&clocks)?
                } else {
                    self.clock_bit(element)?
                };
                self.push(&mut values, value)?;
            }
            return completed(filament_exact::form(
                sequence,
                values,
                self.ctx.bounds(),
                self.ctx.builder(),
            ));
        }
        for (ty, bit) in &system.clock_bits {
            self.tick()?;
            if ty == owner && bit.key == field.key {
                return self.clock_bit(raw);
            }
        }
        self.value(raw, &field.value_type)
    }

    #[implements("FR-230-AC-78")]
    fn clock_bit(&mut self, raw: NodeRef<'_>) -> Result<Value, ModelRestoreError> {
        tagged(raw, "option")?;
        let element = member(raw, "value")?;
        let present = !matches!(element.node(), Node::Null);
        if present {
            self.clock_length(&[element])?;
        }
        Ok(Value::Boolean(present))
    }

    /// The canonical state-key wire spells each clock as the empty tuple
    /// named "Clock". Validate that spelling before restoring a count.
    #[ix_trace_rs::string_edge]
    #[implements("FR-230-AC-78")]
    fn clock_length(&mut self, clocks: &[NodeRef<'_>]) -> Result<Value, ModelRestoreError> {
        for clock in clocks {
            self.tick()?;
            tagged(*clock, "tuple")?;
            if text(member(*clock, "name")?)? != "Clock"
                || !self.array(member(*clock, "components")?)?.is_empty()
            {
                return Err(bad());
            }
        }
        let length =
            Integer::from(u64::try_from(clocks.len()).map_err(|_| ModelKeyError::SizeOverflow)?);
        let length = length
            .checked_copy(self.ctx.bounds(), self.ctx.builder())
            .map_err(stopped)?;
        Ok(Value::Integer(length))
    }

    fn tick(&mut self) -> Result<(), ModelRestoreError> {
        Ok(self.admission.poll()?)
    }
    /// Whether the declared type `owner` conforms to `target`, decided under
    /// the caller's bounds.
    fn owner_conforms(
        &self,
        owner: &DeclarationKey,
        target: &filament_exact::EffectiveId,
    ) -> Result<bool, ModelRestoreError> {
        let Some(own) = self.system.model.type_identity(owner) else {
            return Ok(false);
        };
        self.system
            .types
            .conforms(&own, target, self.ctx.bounds(), self.ctx.builder())
            .map_err(stopped)
    }
    fn copy_type(&self, ty: &ValueType) -> Result<ValueType, ModelRestoreError> {
        ty.checked_copy(self.ctx.bounds(), self.ctx.builder())
            .map_err(stopped)
    }
    fn retain(&mut self, bytes: usize) -> Result<(), ModelRestoreError> {
        Ok(self.admission.reserve(bytes)?)
    }
    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), ModelRestoreError> {
        if values.len() == values.capacity() {
            let target = values.capacity().saturating_mul(2).max(1);
            let bytes = target
                .checked_mul(size_of::<T>())
                .ok_or(ModelKeyError::SizeOverflow)?;
            self.retain(bytes)?;
            values
                .try_reserve_exact(target - values.len())
                .map_err(|_| {
                    ModelKeyError::Encoding(
                        fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                            requested: bytes,
                        },
                    )
                })?;
        }
        values.push(value);
        Ok(())
    }
    fn array<'a>(&mut self, node: NodeRef<'a>) -> Result<Vec<NodeRef<'a>>, ModelRestoreError> {
        let Node::Array(items) = node.node() else {
            return Err(bad());
        };
        self.retain(
            items
                .len()
                .checked_mul(size_of::<NodeRef<'_>>())
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        self.tick()?;
        Ok(items.collect())
    }
    fn map<'a>(
        &mut self,
        node: NodeRef<'a>,
    ) -> Result<Vec<(NodeRef<'a>, NodeRef<'a>)>, ModelRestoreError> {
        tagged(node, "map")?;
        let rows = self.array(member(node, "entries")?)?;
        self.retain(
            rows.len()
                .checked_mul(size_of::<(NodeRef<'_>, NodeRef<'_>)>())
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        rows.into_iter()
            .map(|row| Ok((member(row, "key")?, member(row, "value")?)))
            .collect()
    }
    fn integer(&mut self, node: NodeRef<'_>) -> Result<Integer, ModelRestoreError> {
        let spelling = text(node)?;
        let n = spelling.len();
        self.retain(n.checked_mul(4).ok_or(ModelKeyError::SizeOverflow)?)?;
        self.tick()?;
        Integer::parse_canonical(spelling, self.ctx.bounds(), self.ctx.builder())
            .map_err(unreadable)
    }
    fn rational(&mut self, node: NodeRef<'_>) -> Result<Rational, ModelRestoreError> {
        let numerator = self.integer(member(node, "numerator")?)?;
        let denominator = self.integer(member(node, "denominator")?)?;
        Rational::from_parts(
            &numerator,
            &denominator,
            self.ctx.bounds(),
            self.ctx.builder(),
        )
        .map_err(unreadable)
    }
    fn canonical(&mut self, node: NodeRef<'_>) -> Result<Vec<u8>, ModelRestoreError> {
        super::encode::bounded::node_bytes(node, self.identity, self.ctx)
            .map_err(ModelRestoreError::Key)
    }
    fn reference(
        &mut self,
        node: NodeRef<'_>,
    ) -> Result<filament_exact::ObjectReference, ModelRestoreError> {
        let bytes = self.canonical(node)?;
        let spelling = std::str::from_utf8(&bytes).map_err(|_| bad())?;
        super::encode::parse_reference(spelling, self.ctx.bounds(), self.ctx.builder())
            .map_err(stopped)?
            .ok_or_else(bad)
    }
    fn clock_reference(
        &mut self,
        node: NodeRef<'_>,
    ) -> Result<ClockPlaceReference, ModelRestoreError> {
        tagged(node, "clock_reference")?;
        let place_id = text(member(node, "place_id")?)?;
        self.tick()?;
        self.retain(
            place_id
                .len()
                .checked_mul(4)
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        let candidates = self
            .system
            .clock_reference_candidates(None, self.ctx)
            .map_err(|failure| match failure {
                super::ClockDomainRefusal::Stopped(expansion) => match expansion {
                    super::ExpansionFailure::Stopped(stop) => {
                        ModelRestoreError::Key(ModelKeyError::Stopped(stop))
                    }
                    super::ExpansionFailure::Allocation { requested_bytes } => {
                        ModelRestoreError::Key(ModelKeyError::Encoding(
                            fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                                requested: requested_bytes,
                            },
                        ))
                    }
                    super::ExpansionFailure::Fault(_) => bad(),
                },
                _ => bad(),
            })?;
        candidates
            .iter()
            .find(|reference| reference.text() == place_id)
            .ok_or_else(bad)?
            .checked_copy(self.ctx.bounds(), self.ctx.builder())
            .map_err(stopped)
    }
    fn declaration(&mut self, node: NodeRef<'_>) -> Result<DeclarationKey, ModelRestoreError> {
        let spelling = text(node)?;
        self.tick()?;
        self.retain(
            spelling
                .len()
                .checked_mul(4)
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        let document =
            super::encode::bounded::with_reservation(self.identity, self.ctx, |reservation| {
                filament_canonical::read_with_reservation(
                    spelling.as_bytes(),
                    self.identity.input_bytes,
                    reservation,
                )
            })?
            .map_err(|error| read_error(error, self.identity))?;
        Ok(DeclarationKey {
            package: text(member(document.root(), "package")?)?.to_owned(),
            node: text(member(document.root(), "node")?)?.to_owned(),
        })
    }
    fn leaf(&mut self, value: Value, expected: &ValueType) -> Result<Value, ModelRestoreError> {
        self.tick()?;
        let admitted = match (&value, expected) {
            (Value::Reference(reference), ValueType::Reference(expected)) => self
                .system
                .types
                .conforms(
                    reference.object_type(),
                    expected,
                    self.ctx.bounds(),
                    self.ctx.builder(),
                )
                .map_err(stopped)?,
            _ => expected
                .admits(&value, self.ctx.bounds(), self.ctx.builder())
                .map_err(stopped)?,
        };
        if admitted {
            Ok(value)
        } else {
            Err(bad())
        }
    }
    #[ix_trace_rs::string_edge]
    fn value(
        &mut self,
        node: NodeRef<'_>,
        expected: &ValueType,
    ) -> Result<Value, ModelRestoreError> {
        let system = self.system;
        // Queued work borrows admitted type metadata; only completed values
        // retain the owned types their constructors require.
        enum Finish<'ty> {
            Option(&'ty ValueType, bool),
            Collection(&'ty CollectionType, usize),
            Map(&'ty MapType, usize),
            Composite(NodeKey, usize),
            Union(UnionMember, usize),
        }
        enum Task<'node, 'ty> {
            Visit(NodeRef<'node>, &'ty ValueType, bool),
            Finish(Finish<'ty>),
        }
        let mut tasks = Vec::new();
        self.push(&mut tasks, Task::Visit(node, expected, false))?;
        let mut values: Vec<FieldValue> = Vec::new();
        while let Some(task) = tasks.pop() {
            self.value_nodes = self
                .value_nodes
                .checked_add(1)
                .ok_or(ModelKeyError::SizeOverflow)?;
            self.tick()?;
            self.retain(size_of::<Task<'_, '_>>().saturating_add(size_of::<FieldValue>()))?;
            match task {
                Task::Finish(finish) => {
                    let count = match &finish {
                        Finish::Option(_, present) => usize::from(*present),
                        Finish::Collection(_, n)
                        | Finish::Map(_, n)
                        | Finish::Composite(_, n)
                        | Finish::Union(_, n) => *n,
                    };
                    let start = values.len().checked_sub(count).ok_or_else(bad)?;
                    self.retain(
                        count
                            .checked_mul(size_of::<FieldValue>())
                            .ok_or(ModelKeyError::SizeOverflow)?,
                    )?;
                    let slots = values.split_off(start);
                    let present = |slots: Vec<FieldValue>| {
                        slots
                            .into_iter()
                            .map(|value| match value {
                                FieldValue::Present(value) => Ok(value),
                                _ => Err(bad()),
                            })
                            .collect::<Result<Vec<_>, _>>()
                    };
                    let value = match finish {
                        Finish::Option(ty, _) => {
                            completed(filament_exact::OptionValue::construct(
                                self.copy_type(ty)?,
                                present(slots)?.into_iter().next(),
                                self.ctx.bounds(),
                                self.ctx.builder(),
                            ))?
                        }
                        Finish::Collection(ty, _) => completed(filament_exact::form(
                            ty,
                            present(slots)?,
                            self.ctx.bounds(),
                            self.ctx.builder(),
                        ))?,
                        Finish::Map(ty, _) => {
                            let mut items = present(slots)?.into_iter();
                            let mut entries = Vec::new();
                            while let Some(key) = items.next() {
                                self.push(&mut entries, (key, items.next().ok_or_else(bad)?))?;
                            }
                            filament_exact::from_admitted_map(
                                ty.checked_copy(self.ctx.bounds(), self.ctx.builder())
                                    .map_err(stopped)?,
                                entries,
                                self.ctx.bounds(),
                                self.ctx.builder(),
                            )
                            // A key spelled twice is the key text's own
                            // defect: malformed input, not a stop.
                            .map_err(unreadable)?
                        }
                        Finish::Composite(key, _) => {
                            completed(filament_exact::from_admitted_slots(
                                key,
                                slots.into_boxed_slice(),
                                self.ctx.bounds(),
                                self.ctx.builder(),
                            ))?
                        }
                        Finish::Union(member, _) => completed(UnionValue::construct_admitted(
                            member,
                            present(slots)?,
                            self.ctx.bounds(),
                            self.ctx.builder(),
                        ))?,
                    };
                    self.push(&mut values, FieldValue::Present(value))?;
                }
                Task::Visit(node, ty, optional) => {
                    if optional && matches!(node.node(), Node::Null) {
                        self.push(&mut values, FieldValue::Absent)?;
                        continue;
                    }
                    let tag = text(member(node, "type")?)?;
                    for name in [
                        "value",
                        "text",
                        "bits",
                        "coefficient",
                        "scale",
                        "nanoseconds",
                    ] {
                        if let Ok(Node::String(value)) = member(node, name).map(|node| node.node())
                        {
                            self.retain(
                                value
                                    .len()
                                    .checked_mul(4)
                                    .ok_or(ModelKeyError::SizeOverflow)?,
                            )?;
                            self.tick()?;
                        }
                    }

                    let value = match ty {
                        ValueType::Boolean if tag == "boolean" => {
                            match member(node, "value")?.node() {
                                Node::Bool(value) => Value::Boolean(value),
                                _ => return Err(bad()),
                            }
                        }
                        ValueType::Integer | ValueType::Int(_) if tag == "integer" => {
                            Value::Integer(self.integer(member(node, "value")?)?)
                        }
                        ValueType::Rational(_) if tag == "rational" => {
                            Value::Rational(self.rational(node)?)
                        }
                        ValueType::Quantity(unit) if tag == "rational" => Value::Quantity(
                            filament_exact::Quantity::new(self.rational(node)?, unit.clone()),
                        ),
                        ValueType::BoundedQuantity(declared) if tag == "rational" => {
                            Value::Quantity(filament_exact::Quantity::new(
                                self.rational(node)?,
                                declared.unit().clone(),
                            ))
                        }
                        ValueType::CarriedQuantity(declared) if tag == "rational" => {
                            Value::Quantity(filament_exact::Quantity::new(
                                self.rational(node)?,
                                declared.unit().clone(),
                            ))
                        }
                        ValueType::Decimal(_) if tag == "decimal" => {
                            let coefficient = self.integer(member(node, "coefficient")?)?;
                            let scale = text(member(node, "scale")?)?.parse().map_err(|_| bad())?;
                            Value::Decimal(
                                filament_exact::Decimal::from_coefficient(
                                    coefficient,
                                    scale,
                                    self.ctx.bounds(),
                                    self.ctx.builder(),
                                )
                                .map_err(stopped)?,
                            )
                        }
                        ValueType::Float(float) => {
                            let bits = u64::from_str_radix(text(member(node, "bits")?)?, 16)
                                .map_err(|_| bad())?;
                            Value::Float(match (float.width(), tag) {
                                (filament_exact::IeeeWidth::Binary32, "float32") => {
                                    filament_exact::IeeeValue::binary32(
                                        u32::try_from(bits).map_err(|_| bad())?,
                                    )
                                }
                                (filament_exact::IeeeWidth::Binary64, "float64") => {
                                    filament_exact::IeeeValue::binary64(bits)
                                }
                                _ => return Err(bad()),
                            })
                        }
                        ValueType::String if tag == "string" => Value::string(
                            text(member(node, "value")?)?,
                            self.ctx.bounds(),
                            self.ctx.builder(),
                        )
                        .map_err(unreadable)?,
                        ValueType::Text(declared) if tag == "text" => {
                            let payload = filament_exact::TextPayload::construct(
                                text(member(node, "value")?)?,
                                None,
                                self.ctx.bounds(),
                                self.ctx.builder(),
                            )
                            .map_err(unreadable)?;
                            Value::Text(completed(filament_exact::admit_text(
                                &payload,
                                declared,
                                self.ctx.bounds(),
                                self.ctx.builder(),
                            ))?)
                        }
                        ValueType::Bytes if tag == "bytes" => {
                            let encoded = text(member(node, "value")?)?;
                            let (pairs, remainder) = encoded.as_bytes().as_chunks::<2>();
                            if !remainder.is_empty() {
                                return Err(bad());
                            }
                            let bytes = pairs
                                .iter()
                                .map(|pair| {
                                    std::str::from_utf8(pair)
                                        .ok()
                                        .and_then(|s| u8::from_str_radix(s, 16).ok())
                                        .ok_or_else(bad)
                                })
                                .collect::<Result<Vec<_>, _>>()?;
                            Value::bytes(&bytes, self.ctx.bounds(), self.ctx.builder())
                                .map_err(unreadable)?
                        }
                        ValueType::JsonObject if tag == "json_object" => Value::JsonObject(
                            filament_exact::JsonObject::from_json_text(
                                text(member(node, "value")?)?,
                                self.ctx.bounds(),
                                self.ctx.builder(),
                            )
                            .map_err(unreadable)?,
                        ),
                        ValueType::Uuid if tag == "uuid" => Value::Uuid(
                            filament_exact::Uuid::from_canonical_text(text(member(
                                node, "value",
                            )?)?)
                            .map_err(|_| bad())?,
                        ),
                        ValueType::Timestamp if tag == "timestamp" => Value::Timestamp(
                            filament_exact::Timestamp::from_canonical_text(
                                text(member(node, "nanoseconds")?)?,
                                self.ctx.bounds(),
                                self.ctx.builder(),
                            )
                            .map_err(unreadable)?,
                        ),
                        ValueType::Reference(_) if tag == "reference" => {
                            Value::Reference(self.reference(node)?)
                        }
                        ValueType::ClockReference if tag == "clock_reference" => {
                            Value::ClockReference(self.clock_reference(node)?)
                        }
                        ValueType::Enum(shape) if tag == "enum" => {
                            let case = text(member(node, "member")?)?;
                            let name = text(member(node, "name")?)?;
                            let (rank, variant) = shape
                                .variants()
                                .enumerate()
                                .find(|(_, variant)| {
                                    variant.case() == case
                                        && super::encode::node_declaration_text(variant.owner())
                                            .as_deref()
                                            == Some(name)
                                })
                                .ok_or_else(bad)?;
                            let identity = filament_exact::VariantId::construct(
                                variant.owner().clone(),
                                variant.case().to_owned(),
                                self.ctx.bounds(),
                                self.ctx.builder(),
                            )
                            .map_err(stopped)?;
                            Value::Enum(
                                filament_exact::EnumMember::construct(
                                    identity,
                                    u32::try_from(rank).map_err(|_| bad())?,
                                    self.ctx.bounds(),
                                    self.ctx.builder(),
                                )
                                .map_err(stopped)?,
                            )
                        }
                        ValueType::Option(payload) if tag == "option" => {
                            let inner = member(node, "value")?;
                            let has_value = !matches!(inner.node(), Node::Null);
                            self.push(
                                &mut tasks,
                                Task::Finish(Finish::Option(payload.as_ref(), has_value)),
                            )?;
                            if has_value {
                                self.push(&mut tasks, Task::Visit(inner, payload.as_ref(), false))?;
                            }
                            continue;
                        }
                        ValueType::Collection(declared) => {
                            let expected_tag = match declared.kind() {
                                filament_exact::CollectionKind::Sequence => "sequence",
                                filament_exact::CollectionKind::Set => "set",
                                filament_exact::CollectionKind::Bag => "bag",
                                filament_exact::CollectionKind::OrderedSet => "ordered-set",
                            };
                            if tag != expected_tag {
                                return Err(bad());
                            }
                            let items = self.array(member(node, "elements")?)?;
                            self.push(
                                &mut tasks,
                                Task::Finish(Finish::Collection(declared.as_ref(), items.len())),
                            )?;
                            for item in items.into_iter().rev() {
                                self.push(
                                    &mut tasks,
                                    Task::Visit(item, declared.element(), false),
                                )?;
                            }
                            continue;
                        }
                        ValueType::Map(declared) if tag == "map" => {
                            let items = self.map(node)?;
                            if declared.bound().is_some_and(|bound| {
                                u64::try_from(items.len())
                                    .ok()
                                    .is_none_or(|count| bound.violation(count).is_some())
                            }) {
                                return Err(bad());
                            }
                            self.push(
                                &mut tasks,
                                Task::Finish(Finish::Map(
                                    declared.as_ref(),
                                    items
                                        .len()
                                        .checked_mul(2)
                                        .ok_or(ModelKeyError::SizeOverflow)?,
                                )),
                            )?;
                            for (key, value) in items.into_iter().rev() {
                                self.push(
                                    &mut tasks,
                                    Task::Visit(value, declared.values(), false),
                                )?;
                                self.push(&mut tasks, Task::Visit(key, declared.key(), false))?;
                            }
                            continue;
                        }
                        ValueType::Composite(expected) => {
                            let named = text(member(node, "name")?)?;
                            let own = system
                                .types
                                .composites()
                                .find(|candidate| {
                                    super::encode::node_declaration_text(&candidate.key())
                                        .as_deref()
                                        == Some(named)
                                })
                                .ok_or_else(bad)?;
                            if !system
                                .types
                                .composite_conforms(
                                    &own.key(),
                                    expected,
                                    self.ctx.bounds(),
                                    self.ctx.builder(),
                                )
                                .map_err(stopped)?
                            {
                                return Err(bad());
                            }
                            match (tag, own.shape()) {
                                ("record", CompositeShape::Record(fields)) => {
                                    let rows = self.array(member(node, "fields")?)?;
                                    if rows.len() != fields.len() {
                                        return Err(bad());
                                    }
                                    self.push(
                                        &mut tasks,
                                        Task::Finish(Finish::Composite(own.key(), fields.len())),
                                    )?;
                                    for field in fields.iter().rev() {
                                        self.tick()?;
                                        let row = rows
                                            .iter()
                                            .find(|row| {
                                                member(**row, "name").and_then(text).ok()
                                                    == Some(field.name())
                                            })
                                            .ok_or_else(bad)?;
                                        self.push(
                                            &mut tasks,
                                            Task::Visit(
                                                member(*row, "value")?,
                                                field.value_type(),
                                                field.presence() == Presence::Optional,
                                            ),
                                        )?;
                                    }
                                }
                                ("tuple", CompositeShape::Tuple(types)) => {
                                    let items = self.array(member(node, "components")?)?;
                                    if items.len() != types.len() {
                                        return Err(bad());
                                    }
                                    self.push(
                                        &mut tasks,
                                        Task::Finish(Finish::Composite(own.key(), items.len())),
                                    )?;
                                    for (item, ty) in items.into_iter().zip(types).rev() {
                                        self.push(&mut tasks, Task::Visit(item, ty, false))?;
                                    }
                                }
                                ("union", CompositeShape::Union(members)) => {
                                    let name = text(member(node, "member")?)?;
                                    let declared = members
                                        .iter()
                                        .find(|declared| declared.identifier() == name)
                                        .ok_or_else(bad)?;
                                    let items = self.array(member(node, "components")?)?;
                                    if items.len() != declared.positions().len() {
                                        return Err(bad());
                                    }
                                    self.push(
                                        &mut tasks,
                                        Task::Finish(Finish::Union(
                                            declared.member().ok_or_else(bad)?.clone(),
                                            items.len(),
                                        )),
                                    )?;
                                    for (item, ty) in
                                        items.into_iter().zip(declared.positions()).rev()
                                    {
                                        self.push(&mut tasks, Task::Visit(item, ty, false))?;
                                    }
                                }
                                _ => return Err(bad()),
                            }
                            continue;
                        }
                        _ => return Err(bad()),
                    };
                    let value = self.leaf(value, ty)?;
                    self.push(&mut values, FieldValue::Present(value))?;
                }
            }
        }
        match values.pop() {
            Some(FieldValue::Present(value)) if values.is_empty() => Ok(value),
            _ => Err(bad()),
        }
    }
    #[ix_trace_rs::string_edge]
    #[implements("FR-230-AC-78")]
    fn state(&mut self, root: NodeRef<'_>) -> Result<ModelState, ModelRestoreError> {
        let system = self.system;
        let mut field_index = BTreeMap::new();
        for (owner, fields) in &system.fields {
            self.tick()?;
            self.retain(
                fields
                    .len()
                    .checked_mul(4 * size_of::<(&DeclarationKey, &str, &super::StateField)>())
                    .ok_or(ModelKeyError::SizeOverflow)?,
            )?;
            for field in fields.iter() {
                self.tick()?;
                field_index.insert((owner, field.name.as_str()), field);
            }
        }
        let mut universe_index = BTreeSet::new();
        for (population, keys) in &system.universes {
            self.tick()?;
            self.retain(
                keys.len()
                    .checked_mul(4 * size_of::<(&DeclarationKey, &str)>())
                    .ok_or(ModelKeyError::SizeOverflow)?,
            )?;
            for key in keys {
                self.tick()?;
                universe_index.insert((population, key.as_str()));
            }
        }
        tagged(root, "simulation-state")?;
        for name in [
            "control",
            "queues",
            "roles",
            "observations",
            "bounds",
            "memory",
        ] {
            if !self.map(member(root, name)?)?.is_empty() {
                return Err(bad());
            }
        }
        let mut populations = BTreeMap::new();
        let mut extents = Vec::new();
        for (key, rows) in self.map(member(root, "semantic")?)? {
            tagged(key, "text")?;
            if text(member(key, "value")?)? == "relationships" {
                for (relationship, extent) in self.map(rows)? {
                    tagged(relationship, "text")?;
                    let relationship = self.declaration(member(relationship, "value")?)?;
                    let complete = match member(extent, "complete")?.node() {
                        Node::Bool(value) => value,
                        _ => return Err(bad()),
                    };
                    let mut instances = Vec::new();
                    for instance in self.array(member(extent, "instances")?)? {
                        let source = self.reference(member(instance, "source")?)?;
                        let target = self.reference(member(instance, "target")?)?;
                        let mut positions = RelationshipPositions::default();
                        if let Some(raw_positions) = optional_member(instance, "positions")? {
                            for (name, value) in self.map(raw_positions)? {
                                tagged(name, "text")?;
                                let name = text(member(name, "value")?)?;
                                tagged(value, "text")?;
                                let raw = text(member(value, "value")?)?;
                                let position = raw
                                    .parse::<u64>()
                                    .ok()
                                    .filter(|parsed| parsed.to_string() == raw)
                                    .ok_or_else(bad)?;
                                match name {
                                    "source" => positions.source = Some(position),
                                    "target" => positions.target = Some(position),
                                    _ => return Err(bad()),
                                }
                            }
                        }
                        self.push(
                            &mut instances,
                            RelationshipInstance {
                                source,
                                target,
                                positions,
                            },
                        )?;
                    }
                    self.push(
                        &mut extents,
                        filament_semantic_value::relationship_extent::RelationshipExtent {
                            relationship,
                            complete,
                            instances,
                        },
                    )?;
                }
                continue;
            }
            let population = self.declaration(member(key, "value")?)?;
            self.tick()?;
            let declared = system
                .populations
                .iter()
                .find(|declared| declared.key == population)
                .ok_or_else(bad)?;
            if populations.contains_key(&population) {
                return Err(bad());
            }
            let mut objects = BTreeMap::new();
            for (reference, record) in self.map(rows)? {
                let reference = self.reference(reference)?;
                let object_type = system
                    .model
                    .type_key(reference.object_type().clone())
                    .ok_or_else(bad)?
                    .clone();
                let expected_reference = system
                    .model
                    .object_reference(
                        &object_type,
                        reference.object().as_str(),
                        self.ctx.bounds(),
                        self.ctx.builder(),
                    )
                    .map_err(refused_key)?;
                if reference != expected_reference || system.model.is_abstract(&object_type) {
                    return Err(bad());
                }
                self.tick()?;
                let mut admitted = false;
                for member in &declared.member_types {
                    let Some(expected) = system.model.type_identity(member) else {
                        continue;
                    };
                    if system
                        .types
                        .conforms(
                            reference.object_type(),
                            &expected,
                            self.ctx.bounds(),
                            self.ctx.builder(),
                        )
                        .map_err(stopped)?
                    {
                        admitted = true;
                        break;
                    }
                }
                if !admitted {
                    return Err(bad());
                }
                self.tick()?;
                if system.universes.contains_key(&population)
                    && !universe_index.contains(&(&population, reference.object().as_str()))
                {
                    return Err(bad());
                }
                tagged(record, "record")?;
                let rows = self.array(member(record, "fields")?)?;
                let fields = system.fields.get(&object_type).ok_or_else(bad)?;
                if rows.len() != fields.len() {
                    return Err(bad());
                }
                self.retain(
                    rows.len()
                        .checked_mul(4 * size_of::<&str>())
                        .ok_or(ModelKeyError::SizeOverflow)?,
                )?;
                let mut values = BTreeMap::new();
                let mut names = BTreeSet::new();
                for row in rows {
                    let name = text(member(row, "name")?)?;
                    self.tick()?;
                    if !names.insert(name) {
                        return Err(bad());
                    }
                    let declared = field_index.get(&(&object_type, name)).ok_or_else(bad)?;
                    let raw = member(row, "value")?;
                    if matches!(raw.node(), Node::Null) && declared.optional {
                        continue;
                    }
                    self.retain(
                        size_of::<(DeclarationKey, Value)>()
                            .saturating_mul(4)
                            .saturating_add(
                                declared
                                    .key
                                    .package
                                    .len()
                                    .saturating_add(declared.key.node.len())
                                    .saturating_mul(2),
                            ),
                    )?;
                    let value = self.state_field(&object_type, declared, raw, &mut values)?;
                    values.insert(declared.key.clone(), value);
                }
                self.retain(
                    size_of::<StateObject>().saturating_add(reference.object().as_str().len()),
                )?;
                let mut fields = BTreeMap::new();
                for (key, value) in values {
                    let value = StorageBox::admitted(value, self.ctx.bounds(), self.ctx.builder())
                        .map_err(stopped)?;
                    fields.insert(key, value);
                }
                if objects
                    .insert(
                        std::sync::Arc::<str>::from(reference.object().as_str()),
                        std::sync::Arc::new(StateObject {
                            type_identity: object_type,
                            fields,
                        }),
                    )
                    .is_some()
                {
                    return Err(bad());
                }
            }
            populations.insert(population, std::sync::Arc::new(objects));
        }
        if system
            .universes
            .keys()
            .any(|population| !populations.contains_key(population))
        {
            return Err(bad());
        }
        let state = ModelState {
            populations,
            extents,
        };
        // Architecture-authorized atomic interval: all work/storage is admitted
        // before the existing owner clones slots and validates closure/extents.
        // Input bytes cover nested payload/name sizes; declaration units include
        // records not represented in the key. The cross-product also bounds the
        // owner's name/type/reference searches and map comparison traversals.
        // The existing owner remains authoritative. Pre-admit its atomic clone,
        // checked-slot, reference-closure and extent-validation interval; cancellation
        // is polled on both sides, never replaced by a fabricated observation.
        let (_, declaration_bytes) = system.model.observation_work_size(|_| self.tick())?;
        let units = self
            .source_bytes
            .checked_add(declaration_bytes)
            .ok_or(ModelKeyError::SizeOverflow)?;
        self.tick()?;
        self.retain(
            units
                .checked_mul(size_of::<Value>().max(size_of::<FieldValue>()))
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        let observation = system.model.observation(
            &state,
            super::state_document(),
            self.ctx.bounds(),
            self.ctx.builder(),
        );
        self.tick()?;
        observation.map_err(refused_key)?;
        Ok(state)
    }
}
impl ModelSystem<'_> {
    /// The value of the declared type `expected` that the FR-181 typed JSON
    /// `value` spells, read by the same typed walk a state key's field values
    /// are read by, on a heap stack (ADR-030).
    pub(super) fn restore_typed_value(
        &self,
        value: &serde_json::Value,
        expected: &ValueType,
        ctx: &EvalContext<'_>,
    ) -> Result<Value, ModelRestoreError> {
        let admission = KeyAdmission::new(ctx);
        admission.poll()?;
        let identity = super::identity_limits();
        let bytes = filament_canonical::to_vec(
            value,
            filament_canonical::Limits::new(identity.input_bytes),
        )
        .map_err(|_| bad())?;
        let document = super::encode::bounded::with_reservation(identity, ctx, |reservation| {
            filament_canonical::read_with_reservation(&bytes, identity.input_bytes, reservation)
        })?
        .map_err(|error| read_error(error, identity))?;
        let mut restore = Restore {
            system: self,
            identity,
            ctx,
            admission,
            source_bytes: bytes.len(),
            value_nodes: 0,
        };
        restore.value(document.root(), expected)
    }

    /// Restore state retained by an in-process graph without invoking its
    /// transition or evaluation callbacks a second time. The values it
    /// rebuilds are bounded by the caller's context.
    #[implements("FR-126-AC-32")]
    pub fn restore_state_key_for_reconstruction(
        &self,
        bytes: &[u8],
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelSimState, ModelRestoreError> {
        self.restore_state_key(bytes, identity, ctx)
    }

    /// Restore a typed state from this owner's canonical key, with explicit
    /// absent provenance. This does not establish reachability or initial evidence.
    ///
    /// # Errors
    /// Malformed/foreign state content or the caller's original bounded stop.
    #[implements("FR-120-AC-42")]
    pub fn restore_state_key(
        &self,
        bytes: &[u8],
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelSimState, ModelRestoreError> {
        self.restore_state_key_with_admission(bytes, identity, ctx, false)
    }

    /// Admit an untrusted state key against the original model without using it
    /// as a reached state. The parse lease stays live through typed decoding.
    ///
    /// # Errors
    /// Preserves the typed malformed key, resource stop or cancellation.
    #[implements("FR-621-AC-54")]
    pub fn admit_supplied_state_key(
        &self,
        bytes: &[u8],
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ModelRestoreError> {
        self.restore_state_key_with_admission(bytes, identity, ctx, true)
            .map(drop)
    }

    fn restore_state_key_with_admission(
        &self,
        bytes: &[u8],
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
        retain_parse: bool,
    ) -> Result<ModelSimState, ModelRestoreError> {
        let admission = KeyAdmission::new(ctx);
        admission.poll()?;
        let mut restore = Restore {
            system: self,
            identity,
            ctx,
            admission,
            source_bytes: bytes.len(),
            value_nodes: 0,
        };
        let read = |reservation: &mut dyn filament_canonical::Reservation| {
            filament_canonical::read_with_reservation(bytes, identity.input_bytes, reservation)
        };
        let mut decode = |document: Result<filament_canonical::Document, _>| {
            let document = document.map_err(|error| read_error(error, identity))?;
            restore.state(document.root())
        };
        let state = if retain_parse {
            super::encode::bounded::with_reservation_then(identity, ctx, read, decode)??
        } else {
            decode(super::encode::bounded::with_reservation(
                identity, ctx, read,
            )?)?
        };
        let state = ModelSimState::restored(state);
        let actual = self.state_key_bytes_with_budget(&state, identity, ctx)?;
        restore.tick()?;
        if actual != bytes {
            return Err(bad());
        }
        Ok(state)
    }
}

#[cfg(test)]
mod purpose_tests {
    use super::*;
    use ix_trace_rs::trace;

    /// Decorates the existing canonical permission only AFTER its complete
    /// owner/poll prefix. The native reader's next action is its fallible reserve.
    struct FailNative<'a>(&'a mut dyn filament_canonical::Reservation);
    impl filament_canonical::Reservation for FailNative<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
            self.0.reserve(bytes)?;
            fsv_failing_allocator::arm(0);
            Ok(())
        }
    }

    /// Component control of the actual restore reader/error bridge, not a full
    /// Source/Bare restore allocation or native Clone/Box fallibility claim.
    #[trace("FR-120-AC-42")]
    #[test]
    fn native_restore_reader_allocation_preserves_requested_before_late_cancel() {
        let cancel = filament_exact::Cancel::new();
        let bounds =
            filament_exact::Bounds::new(crate::test_support::value_limits(), cancel.clone());
        let ctx = EvalContext::route_root(
            &bounds,
            filament_eval::StorageLimits {
                pending_bytes: 1 << 20,
                builder_bytes: 1 << 20,
            },
            crate::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let mut failed_request = None;
        let result = super::super::encode::bounded::with_reservation(
            IdentityLimits::default(),
            &ctx,
            |reservation| {
                let native = filament_canonical::read_with_reservation(
                    b"[]",
                    100,
                    &mut FailNative(reservation),
                );
                // No owner call, assertion, formatting or teardown while armed.
                failed_request = fsv_failing_allocator::disarm();
                cancel.cancel(filament_exact::CancelCause::Requested);
                native
            },
        );
        let requested = failed_request.expect("the native allocator genuinely failed");
        let native = result
            .expect("native read failure precedes later cancellation")
            .expect_err("no partial document is returned after actual allocation failure");
        assert!(matches!(&native,
            filament_canonical::ReadError::Allocation { requested: actual } if *actual == requested));
        let error = read_error(native, IdentityLimits::default());
        assert_eq!(
            error,
            ModelRestoreError::Key(ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
            ))
        );
    }
}

#[cfg(test)]
mod identity_resource_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("TC-729")]
    #[test]
    fn model_restore_reader_keeps_allocation_distinct_from_malformed() {
        let error = read_error(
            filament_canonical::ReadError::Allocation { requested: 4096 },
            IdentityLimits { input_bytes: 1000 },
        );
        assert_eq!(
            error,
            ModelRestoreError::Key(ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: 4096 },
            ))
        );
    }
}

#[cfg(test)]
mod scalar_stop_tests {
    use super::*;
    use filament_exact::{Bounds, Cancel, CancelCause, Integer, StorageBudget, StorageClass};

    #[test]
    fn rational_scalar_restoration_preserves_cancel_and_bound_stops() {
        let numerator = Integer::from(1_i64);
        let denominator = Integer::from(2_i64);
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 20);

        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let bounds = Bounds::new(crate::test_support::value_limits(), cancel);
        let stop = Rational::from_parts(&numerator, &denominator, &bounds, &storage)
            .expect_err("a cancelled handle stops the division");
        assert!(matches!(
            stopped(stop),
            ModelRestoreError::Key(ModelKeyError::Stopped(stop)) if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ));

        let mut limits = crate::test_support::value_limits();
        limits.integer_bits = 0;
        let bounds = Bounds::new(limits, Cancel::new());
        let stop = Rational::from_parts(&numerator, &denominator, &bounds, &storage)
            .expect_err("the integer bound stops the division");
        assert!(matches!(
            stopped(stop),
            ModelRestoreError::Key(ModelKeyError::Stopped(stop)) if stop.cause == fsl_foundation::stop_record::StopCause::ValueLimit
        ));
    }
}

#[cfg(test)]
mod semantic_stop_tests {
    use super::*;
    use filament_exact::SemanticStop;

    /// A semantic stop of a construction stays that stop; only a parser over
    /// the key's own text reads it as a malformed key.
    #[test]
    fn a_semantic_stop_is_malformed_only_from_a_key_text_parser() {
        let stop = Stop::Semantic(SemanticStop::IntegerSpelling);
        assert!(matches!(
            stopped(stop.clone()),
            ModelRestoreError::Key(ModelKeyError::Unsupported(_))
        ));
        assert_eq!(unreadable(stop), bad());
    }
}
