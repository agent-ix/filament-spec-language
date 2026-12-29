// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-265 and FR-268 (ADR-031 SW-1, SW-2, SW-9, SW-13): what a state-clause
//! evaluation reports beside its outcome so a caller can derive the
//! clause's separating witness, and the separation check replay runs over
//! a claimed witness.
//!
//! The S6a evaluator keeps a [`Trail`] while it evaluates a state clause:
//! the value of the left operand of each `and`, `or` and `implies` and of
//! each `if` condition on the claim's own level, one [`StopReport`] for each
//! `forall` or `exists` there that stopped before its last element, and,
//! for each collection built or read there, where its elements are stored
//! ([`Provenance`]). The claim's own level is every node outside a
//! quantifier or fold body and outside a called function's body, which is
//! where every node of a decision path (ADR-031 SW-2) and a decisive
//! occurrence's domain (SW-4) sit, so each such node is recorded at most
//! once. No report is put inside a `Value`.

use filament_exact::{
    Bounds, CollectionValue, CompositeValue, ObjectReference, OptionValue, PhysicalStop, Stop,
    StorageBudget, StorageLease, Value, ValueArc,
};
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
pub use filament_semantic_value::value_path::{
    InvocationBinding, InvocationIdentity, ObservationIdentity, RuntimeValuePath, ValuePathStep,
    ValuePathSubject,
};
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// Whether two step sequences are equal, typed map keys compared by the
/// exact key relation under `bounds` and `storage`.
fn steps_match(
    left: &[ValuePathStep],
    right: &[ValuePathStep],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.iter().zip(right) {
        let equal = match (left, right) {
            (ValuePathStep::Field(left), ValuePathStep::Field(right))
            | (ValuePathStep::Member(left), ValuePathStep::Member(right)) => left == right,
            (ValuePathStep::OptionValue, ValuePathStep::OptionValue) => true,
            (ValuePathStep::Index(left), ValuePathStep::Index(right)) => left == right,
            (ValuePathStep::MapKey(left), ValuePathStep::MapKey(right)) => {
                filament_exact::compare_keys(left, right, bounds, storage)? == Some(Ordering::Equal)
            }
            (ValuePathStep::Reference(left), ValuePathStep::Reference(right)) => left == right,
            _ => false,
        };
        if !equal {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The stop for a refused reservation of `count` items of `T`.
pub(crate) fn allocation_stop<T>(count: usize) -> Stop {
    Stop::Physical(PhysicalStop::Allocation {
        requested_bytes: count.saturating_mul(std::mem::size_of::<T>()),
    })
}

/// A copy of `steps` with room for `extra` more, each typed map key copied
/// under `bounds` and `storage`.
fn copy_steps(
    steps: &[ValuePathStep],
    extra: usize,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<ValuePathStep>, Stop> {
    let wanted = steps.len().saturating_add(extra);
    let mut copied = Vec::new();
    copied
        .try_reserve_exact(wanted)
        .map_err(|_| allocation_stop::<ValuePathStep>(wanted))?;
    for step in steps {
        copied.push(match step {
            ValuePathStep::Field(name) => ValuePathStep::Field(name.clone()),
            ValuePathStep::OptionValue => ValuePathStep::OptionValue,
            ValuePathStep::Member(name) => ValuePathStep::Member(name.clone()),
            ValuePathStep::Index(index) => ValuePathStep::Index(*index),
            ValuePathStep::MapKey(key) => ValuePathStep::MapKey(key.checked_copy(bounds, storage)?),
            ValuePathStep::Reference(reference) => ValuePathStep::Reference(reference.clone()),
        });
    }
    Ok(copied)
}

/// A copy of `path`, each typed map key copied under `bounds` and `storage`.
pub(crate) fn copy_path(
    path: &RuntimeValuePath,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<RuntimeValuePath, Stop> {
    Ok(RuntimeValuePath {
        observation: path.observation.clone(),
        subject: path.subject.clone(),
        steps: copy_steps(&path.steps, 0, bounds, storage)?,
    })
}
use filament_checked::model::semantic_graph::Operator;
use filament_checked::CheckedGraph;
pub use fsl_foundation::witness::SeparationStep;
use fsl_semantics::model::observation::DocumentRef;

use filament_eval::Evaluation;
use ix_trace_rs::implements;

/// FSpec FR-207's selected observation identity of `document`.
pub(crate) fn observation_identity(document: &DocumentRef) -> ObservationIdentity {
    ObservationIdentity {
        authority: document.authority.clone(),
        identity: document.identity.clone(),
    }
}

/// FR-265 (ADR-031 SW-1, SW-9): one quantifier occurrence on the claim's
/// own level that stopped before its last element: a `forall` at the first
/// element whose body is `false`, an `exists` at the first element whose
/// body is `true`.
#[derive(Debug)]
pub struct StopReport {
    /// The quantifier's occurrence key (ADR-013 O-07).
    pub quantifier: OccurrenceKey,
    /// The element's position in the stored or built collection it is
    /// bound from (FSpec FR-041-AC-4, FR-207 "Computed collections").
    pub index: u64,
    /// The value bound to the quantifier's binder at the stop.
    pub element: Value,
    /// The path to the element's location (FSpec FR-207): to the stored
    /// collection for a stored domain, and to the element itself, ending in
    /// an index step, for a collection built inside the claim.
    pub value_path: RuntimeValuePath,
}

/// FR-265: an authored comparison evaluated on the claim's own level.
#[derive(Debug)]
pub struct ComparisonReport {
    /// The comparison's occurrence key.
    pub comparison: OccurrenceKey,
    /// Its left and right operand values.
    pub operands: [Value; 2],
    /// Its Boolean result.
    pub result: bool,
}

/// FR-107 "Read paths": one field or member selection a clause evaluated.
#[derive(Debug)]
pub struct ClauseRead {
    /// The location of the selection node.
    pub location: Location,
    /// The runtime value path (FSpec FR-207) of the value the selection
    /// read, or none when its operand has no location.
    pub path: Option<RuntimeValuePath>,
}

/// FR-107 and FR-265: a state clause's evaluation, and what it reports
/// beside the outcome.
#[derive(Debug)]
pub struct ClauseEvaluation {
    /// The S6a evaluation, unchanged.
    pub evaluation: Evaluation,
    trail: Trail,
    receiver_path: Option<RuntimeValuePath>,
}

/// Report details collected by a native clause executor during the same run
/// that produced its [`Evaluation`].
#[derive(Debug, Default)]
pub struct NativeClauseReport {
    /// Field and attribute selections, in execution order.
    pub reads: Vec<ClauseRead>,
    /// Short-circuit decisions at their checked locations.
    pub decisions: Vec<(Location, bool)>,
    /// Authored comparisons at their checked locations.
    pub comparisons: Vec<(Location, ComparisonReport)>,
    /// Early quantifier exits at their checked locations.
    pub stops: Vec<(Location, StopReport)>,
    /// Call site active when the evaluation stopped, if it stopped in a call.
    pub stopped_call: Option<Location>,
    /// Reservations for report event storage retained by the resulting trail.
    #[doc(hidden)]
    pub storage: Vec<StorageLease>,
}

impl ClauseEvaluation {
    /// Construct the complete clause report returned by a native executor.
    /// `evaluation` and `report` must come from the same execution.
    #[implements("FR-560-AC-7")]
    pub fn from_native(
        evaluation: Evaluation,
        observation: ObservationIdentity,
        pre: Option<ObservationIdentity>,
        receiver_path: Option<RuntimeValuePath>,
        report: NativeClauseReport,
    ) -> Self {
        let mut trail = Trail::new(observation, pre);
        trail.reads = report.reads;
        trail.decisions.extend(report.decisions);
        trail.comparisons.extend(report.comparisons);
        trail.stops.extend(report.stops);
        trail.stopped_call = report.stopped_call;
        trail.storage = report.storage;
        Self::new(evaluation, trail, receiver_path)
    }

    /// The actual completed native Boolean, before any public outcome mapping.
    /// Undefined, refused and incomplete evaluations have no Boolean here.
    #[implements("FR-107-AC-23", "FR-109-AC-17")]
    pub fn completed_boolean(&self) -> Option<bool> {
        match &self.evaluation.outcome {
            filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                Value::Boolean(value),
            )) => Some(*value),
            _ => None,
        }
    }
    /// The requested native consequent observation; absent for ordinary runs.
    #[implements("FR-107-AC-21", "FR-107-AC-22")]
    pub fn consequent_observation(&self) -> Option<&super::super::ConsequentObservation> {
        self.trail.consequents.as_ref()
    }

    /// Transfer the optional observation to its output adapter.
    #[implements("FR-107-AC-23")]
    pub fn take_consequent_observation(&mut self) -> Option<super::super::ConsequentObservation> {
        self.trail.consequents.take()
    }
    #[implements("FR-107-AC-23")]
    pub(crate) fn new(
        evaluation: Evaluation,
        trail: Trail,
        receiver_path: Option<RuntimeValuePath>,
    ) -> Self {
        let mut evaluated = Self {
            evaluation,
            trail,
            receiver_path,
        };
        if evaluated.completed_boolean().is_none() {
            if let Some(observation) = evaluated.trail.consequents.as_mut() {
                observation.fail(super::super::ConsequentObservationRefusal::Decision);
            }
        }
        evaluated
    }

    /// FR-107 "The receiver path": the path of `self` under the clause's
    /// own observation, with no steps: its declared object identity for an
    /// object, the selected invocation's receiver binding for a state
    /// machine's context, and none for a context with no invocation selected.
    pub fn receiver_path(&self) -> Option<&RuntimeValuePath> {
        self.receiver_path.as_ref()
    }

    /// FR-107 "Read paths": each field or member selection the clause
    /// evaluated, in the order the evaluator performed them.
    pub fn reads(&self) -> &[ClauseRead] {
        &self.trail.reads
    }

    /// The decision recorded at the `and`, `or`, `implies` or `if` node at
    /// `at`, on the claim's own level: the value of its left operand or of
    /// its condition. `None` when that node was not evaluated.
    pub fn decision(&self, at: &Location) -> Option<bool> {
        self.trail.decisions.get(at).copied()
    }

    /// The decision at an actual projected operand position. This coordinate
    /// is independent of admitted source locations and is never serialized
    /// as one.
    #[implements("FR-531-AC-71")]
    pub fn runtime_decision(&self, position: usize) -> Option<bool> {
        self.trail.runtime_decisions.get(&position).copied()
    }

    /// The stop report of the quantifier node at `at`, on the claim's own
    /// level, when it stopped before its last element.
    pub fn stop(&self, at: &Location) -> Option<&StopReport> {
        self.trail.stops.get(at)
    }

    /// Authored comparisons completed on the claim's own level.
    pub fn comparison(&self, at: &Location) -> Option<&ComparisonReport> {
        self.trail.comparisons.get(at)
    }

    /// FR-265: move the stop report of the quantifier node at `at` out of
    /// the evaluation, so a separating witness owns it without a copy.
    #[implements("FR-265-AC-3")]
    pub fn take_stop(&mut self, at: &Location) -> Option<StopReport> {
        self.trail.stops.remove(at)
    }

    /// FR-265: move the authored comparison at `at` out of the evaluation,
    /// so a separating witness owns it without a copy.
    #[implements("FR-265-AC-3")]
    pub fn take_comparison(&mut self, at: &Location) -> Option<ComparisonReport> {
        self.trail.comparisons.remove(at)
    }

    /// FR-265: move the receiver path out of the evaluation, so a
    /// separating witness rooted there owns it without a copy.
    #[implements("FR-265-AC-3")]
    pub fn take_receiver_path(&mut self) -> Option<RuntimeValuePath> {
        self.receiver_path.take()
    }

    /// FR-269 (TC-3121): when the evaluation stopped inside the body of a
    /// function the clause called, the location of that call in the
    /// clause, which is the clause expression whose evaluation ended there.
    /// `None` when the evaluation completed or stopped on the clause's own
    /// frame.
    pub fn stopped_call(&self) -> Option<&Location> {
        self.trail.stopped_call.as_ref()
    }
}

/// FR-268: the claimed witness the separation check reads.
#[derive(Clone, Copy, Debug)]
pub struct WitnessClaim<'w> {
    /// The deciding quantifier's occurrence key.
    pub quantifier: &'w OccurrenceKey,
    /// The deciding element.
    pub element: &'w Value,
    /// The element's position in its stored or built collection.
    pub index: u64,
    /// The element's value path.
    pub value_path: &'w RuntimeValuePath,
}

/// FR-268: the separation check's answer.
#[derive(Debug)]
pub enum Separation {
    /// Every step passed: the element alone separates the clause.
    Holds,
    /// The step's requirement does not hold.
    Unmet(SeparationStep),
    /// The step's evaluation completed no value: the evaluation, which is
    /// `undefined`, refused, stopped by a limit or cancellation, or a family
    /// result.
    Stopped(SeparationStep, Box<Evaluation>),
}

/// Where a collection's elements, or a record read from a stored object,
/// are stored.
#[derive(Debug)]
pub(crate) struct Provenance {
    observation: ObservationIdentity,
    subject: ValuePathSubject,
    steps: Vec<ValuePathStep>,
    /// Each element's position in the stored or built collection, in the
    /// collection's own order; `None` when element `j` is at position `j`.
    positions: Option<Box<[u64]>>,
}

impl Provenance {
    /// A collection built at `occurrence` inside the claim.
    pub(crate) fn built(observation: ObservationIdentity, occurrence: OccurrenceKey) -> Self {
        Self {
            observation,
            subject: ValuePathSubject::Built(occurrence),
            steps: Vec::new(),
            positions: None,
        }
    }

    /// A collection stored in `member` of `object`.
    pub(crate) fn member(
        observation: ObservationIdentity,
        object: ObjectReference,
        member: String,
    ) -> Self {
        Self {
            observation,
            subject: ValuePathSubject::Object(object),
            steps: vec![ValuePathStep::Member(member)],
            positions: None,
        }
    }

    pub(crate) fn receiver_field(
        observation: ObservationIdentity,
        invocation: ObservationIdentity,
        field: String,
    ) -> Self {
        Self {
            observation,
            subject: ValuePathSubject::Invocation {
                invocation: InvocationIdentity::Observation(invocation),
                binding: InvocationBinding::Receiver,
            },
            steps: vec![ValuePathStep::Field(field)],
            positions: None,
        }
    }

    /// The provenance of `field` of the record stored here; `None` for a
    /// selection of elements, which has no fields.
    pub(crate) fn field(
        &self,
        field: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        self.step(ValuePathStep::Field(field.to_owned()), bounds, storage)
    }

    /// The provenance of the payload of the present optional value stored
    /// here (FSpec FR-207's option-value selection); `None` for a selection
    /// of elements.
    pub(crate) fn option_value(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        self.step(ValuePathStep::OptionValue, bounds, storage)
    }

    fn step(
        &self,
        step: ValuePathStep,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        if self.positions.is_some() {
            return Ok(None);
        }
        let mut steps = copy_steps(&self.steps, 1, bounds, storage)?;
        steps.push(step);
        Ok(Some(Self {
            observation: self.observation.clone(),
            subject: self.subject.clone(),
            steps,
            positions: None,
        }))
    }

    /// The provenance of a collection whose element `j` is this
    /// collection's element `sources[j]`.
    pub(crate) fn select(
        &self,
        sources: &[usize],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        let mut positions = Vec::new();
        positions
            .try_reserve_exact(sources.len())
            .map_err(|_| allocation_stop::<u64>(sources.len()))?;
        for source in sources {
            let Some(position) = self.position(*source) else {
                return Ok(None);
            };
            positions.push(position);
        }
        Ok(Some(Self {
            observation: self.observation.clone(),
            subject: self.subject.clone(),
            steps: copy_steps(&self.steps, 0, bounds, storage)?,
            positions: Some(positions.into_boxed_slice()),
        }))
    }

    /// Element `j`'s position in the stored or built collection.
    pub(crate) fn position(&self, j: usize) -> Option<u64> {
        match &self.positions {
            Some(positions) => positions.get(j).copied(),
            None => u64::try_from(j).ok(),
        }
    }

    /// The value path of the element at `position` (FSpec FR-207): the
    /// stored collection's path, or, for a built collection, the path to
    /// the element itself.
    pub(crate) fn path(
        &self,
        position: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<RuntimeValuePath, Stop> {
        let built = matches!(self.subject, ValuePathSubject::Built(_));
        let mut steps = copy_steps(&self.steps, usize::from(built), bounds, storage)?;
        if built {
            steps.push(ValuePathStep::Index(position));
        }
        Ok(RuntimeValuePath {
            observation: self.observation.clone(),
            subject: self.subject.clone(),
            steps,
        })
    }

    /// Whether `path` is the value path of the element at `position`
    /// (FSpec FR-207), compared without copying either path.
    pub(crate) fn path_matches(
        &self,
        position: u64,
        path: &RuntimeValuePath,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        let steps = if matches!(self.subject, ValuePathSubject::Built(_)) {
            match path.steps.split_last() {
                Some((ValuePathStep::Index(at), steps)) if *at == position => steps,
                _ => return Ok(false),
            }
        } else {
            &path.steps[..]
        };
        Ok(self.observation == path.observation
            && self.subject == path.subject
            && steps_match(&self.steps, steps, bounds, storage)?)
    }
}

/// What the S6a evaluator records while it evaluates a state clause.
#[derive(Debug)]
pub(crate) struct Trail {
    pub(crate) consequents: Option<super::super::ConsequentObservation>,
    /// The clause's own observation: `current` for an invariant, `post`
    /// for a postcondition, `pre` for a precondition.
    pub(crate) observation: ObservationIdentity,
    /// The pre observation, when admission gave one.
    pub(crate) pre: Option<ObservationIdentity>,
    pub(crate) receiver: Option<ObjectReference>,
    pub(crate) receiver_pre: Option<ObjectReference>,
    pub(crate) receiver_invocation: Option<ObservationIdentity>,
    /// `self` is a state machine's context and no invocation is selected: it
    /// has no location, so nothing read from it is located (FR-107 "The
    /// receiver path").
    pub(crate) receiver_unlocated: bool,
    /// The root subject of each clause slot (`self`, `result`, the
    /// parameters, in slot order); none when the slot has no location.
    pub(crate) bindings: Vec<Option<ValuePathSubject>>,
    /// The path of each quantifier element bound to a slot now.
    pub(crate) element_paths: BTreeMap<usize, RuntimeValuePath>,
    /// The path of the latest evaluation of each selection node.
    selection_paths: BTreeMap<Location, Option<RuntimeValuePath>>,
    reads: Vec<ClauseRead>,
    decisions: BTreeMap<Location, bool>,
    runtime_decisions: BTreeMap<usize, bool>,
    stops: BTreeMap<Location, StopReport>,
    comparisons: BTreeMap<Location, ComparisonReport>,
    /// Each recorded collection or record beside its provenance; looked up
    /// by pointer identity, which a `let` binding or a stored copy keeps.
    located: Vec<(Located, Provenance)>,
    /// The latest call the clause's own frame made into a function body.
    open_call: Option<Location>,
    /// The call of `open_call` when the evaluation stopped inside its body.
    stopped_call: Option<Location>,
    storage: Vec<StorageLease>,
}

impl Trail {
    #[implements("FR-107-AC-23", "FR-531-AC-71")]
    pub(crate) fn new(observation: ObservationIdentity, pre: Option<ObservationIdentity>) -> Self {
        Self {
            consequents: None,
            observation,
            pre,
            receiver: None,
            receiver_pre: None,
            receiver_invocation: None,
            receiver_unlocated: false,
            bindings: Vec::new(),
            element_paths: BTreeMap::new(),
            selection_paths: BTreeMap::new(),
            reads: Vec::new(),
            decisions: BTreeMap::new(),
            runtime_decisions: BTreeMap::new(),
            stops: BTreeMap::new(),
            comparisons: BTreeMap::new(),
            located: Vec::new(),
            open_call: None,
            stopped_call: None,
            storage: Vec::new(),
        }
    }

    /// The clause's own frame entered a function body at the call `at`.
    pub(crate) fn enter_call(&mut self, at: Option<&Location>) {
        self.open_call = at.cloned();
    }

    /// The evaluation stopped inside the body the latest call entered.
    pub(crate) fn stop_in_call(&mut self) {
        self.stopped_call = self.open_call.clone();
    }

    /// Record a field or member selection at `at`, read at `path`.
    pub(crate) fn read(
        &mut self,
        at: &Location,
        path: Option<RuntimeValuePath>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), Stop> {
        let latest = path
            .as_ref()
            .map(|path| copy_path(path, bounds, storage))
            .transpose()?;
        self.selection_paths.insert(at.clone(), latest);
        self.reads.push(ClauseRead {
            location: at.clone(),
            path,
        });
        Ok(())
    }

    /// The path of the latest evaluation of the selection node at `at`.
    pub(crate) fn selection_path(&self, at: &Location) -> Option<&RuntimeValuePath> {
        self.selection_paths.get(at).and_then(Option::as_ref)
    }

    pub(crate) fn decide(&mut self, at: &Location, value: bool) {
        self.decisions.insert(at.clone(), value);
    }

    #[implements("FR-531-AC-71")]
    pub(crate) fn decide_runtime(&mut self, position: usize, value: bool) {
        self.runtime_decisions.insert(position, value);
    }

    /// The decision recorded at `at`, for the evaluator's own tests.
    #[cfg(test)]
    pub(crate) fn decision(&self, at: &Location) -> Option<bool> {
        self.decisions.get(at).copied()
    }

    pub(crate) fn stopped(&mut self, at: &Location, report: StopReport) {
        self.stops.insert(at.clone(), report);
    }

    pub(crate) fn compared(&mut self, at: &Location, report: ComparisonReport) {
        self.comparisons.insert(at.clone(), report);
    }

    /// Record where `value`, a collection, a record or an optional value,
    /// is stored; any other value has no elements, fields or payload to
    /// locate and is not recorded.
    pub(crate) fn record(&mut self, value: &Value, provenance: Provenance) {
        if let Some(located) = Located::of(value) {
            self.located.push((located, provenance));
        }
    }

    /// Where `value` is stored: its latest recorded location, since one
    /// shared value can be read through more than one path and the claim
    /// uses the one it read last.
    #[implements("FR-107-AC-23")]
    pub(crate) fn provenance(&self, value: &Value) -> Option<&Provenance> {
        self.located
            .iter()
            .rev()
            .find(|(recorded, _)| match (recorded, value) {
                (Located::Collection(left), Value::Collection(right)) => {
                    ValueArc::ptr_eq(left, right)
                }
                (Located::Composite(left), Value::Composite(right)) => {
                    ValueArc::ptr_eq(left, right)
                }
                (Located::Option(left), Value::Option(right)) => ValueArc::ptr_eq(left, right),
                _ => false,
            })
            .map(|(_, provenance)| provenance)
    }
}

/// The shared handle of a recorded collection, record or optional value,
/// kept for pointer identity only.
#[derive(Debug)]
enum Located {
    Collection(ValueArc<CollectionValue>),
    Composite(ValueArc<CompositeValue>),
    Option(ValueArc<OptionValue>),
}

impl Located {
    /// The handle of `value` when it is locatable.
    fn of(value: &Value) -> Option<Self> {
        match value {
            Value::Collection(value) => Some(Self::Collection(ValueArc::clone(value))),
            Value::Composite(value) => Some(Self::Composite(ValueArc::clone(value))),
            Value::Option(value) => Some(Self::Option(ValueArc::clone(value))),
            _ => None,
        }
    }
}

/// Whether a value can hold a stored collection: a collection, a record or
/// an optional value.
pub(crate) fn locatable(value: &Value) -> bool {
    matches!(
        value,
        Value::Collection(_) | Value::Composite(_) | Value::Option(_)
    )
}

/// The occurrence key of a node lowered at `location` (ADR-013 O-07): the
/// `expression`-recorded occurrence there whose node is an application of
/// `operator`, or, for `None`, the first one whose node is an application of
/// any operator, else the first occurrence recorded there.
pub(crate) fn occurrence_at(
    graph: &CheckedGraph,
    location: &Location,
    operator: Option<Operator>,
) -> Option<OccurrenceKey> {
    occurrence_at_ref(graph, location, operator)
        .map(|(key, origin)| OccurrenceKey::new(key.clone(), origin.clone()))
}

#[implements("FR-107-AC-23")]
pub(crate) fn occurrence_at_ref<'a>(
    graph: &'a CheckedGraph,
    location: &Location,
    operator: Option<Operator>,
) -> Option<(&'a filament_exact::NodeKey, &'a filament_exact::Origin)> {
    let semantic = graph.semantic_graph();
    let applies = |key: &filament_exact::NodeKey, wanted: Option<Operator>| {
        semantic
            .node(key)
            .and_then(|node| node.application())
            .is_some_and(|applied| wanted.is_none_or(|wanted| applied == wanted))
    };
    let at = graph.occurrences().at(location);
    at.iter()
        .find(|(key, _)| applies(key, operator))
        .or_else(|| operator.is_none().then(|| at.first()).flatten())
        .map(|(key, origin)| (key, origin))
}
