// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `simulation` item of a `native-analyze/1` request (FR-634): an
//! enumeration or a seeded sampling of the subject's nondeterministic
//! behaviour through FR-120's simulator, within explicit bounds (FSpec
//! FR-181). It settles no claim and is not negotiated: it runs in process,
//! and its item document carries the traces, the coverage and the
//! unexplored frontier in place of a record.

use std::num::NonZeroU64;

use filament_exact::{length_amount, Cancel, Charge, ChargePoint, Incomplete, Meter};
use filament_semantic_value::catalog::{CatalogCode, Category};
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::simulation::model::{
    enumerate_model, sample_model_runs, ClauseOutcome, ModelFinding, ModelSystem, SampledRuns,
};
use fsl_eval::simulation::{
    Coverage, EnumerationBounds, EnumerationEnd, ExpansionLimit, NotSimulated, StateKey,
    StopReason, BOUND_POSITIONS,
};
use fsl_foundation::{RequestIndex, Setting};
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::{json, Map, Value};

use super::{AnalyzeLimits, SubjectBinding};

/// FR-634 `simulation.mode`.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "lowercase")]
pub enum SimulationMode {
    /// Enumerate the bounded behaviours breadth-first.
    Enumerate,
    /// Draw seeded samples.
    Sample,
}

/// FR-634's `simulation` member: the mode and its bounds, each a positive
/// count. `seed` and `samples` belong to `sample` only.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct SimulationSelection {
    /// `enumerate` or `sample`.
    pub mode: SimulationMode,
    /// The sampling seed.
    #[serde(default)]
    pub seed: Option<u64>,
    /// How many traces a `sample` item draws.
    #[serde(default, deserialize_with = "read_samples")]
    pub samples: Option<NonZeroU64>,
    /// The step bound: one trace's length for `sample`, the search horizon
    /// for `enumerate`.
    #[serde(default, deserialize_with = "read_max_steps")]
    pub max_steps: Option<NonZeroU64>,
    /// The most distinct states the run visits.
    #[serde(default, deserialize_with = "read_max_states")]
    pub max_states: Option<NonZeroU64>,
    /// The longest canonical state key, in octets, the run expands.
    #[serde(default, deserialize_with = "read_max_state_key_bytes")]
    pub max_state_key_bytes: Option<NonZeroU64>,
}

/// Read a positive count member named `member`: a JSON integer from 1 to
/// 2^53 - 1. Zero, or a larger value, refuses the whole request naming the
/// member (FR-634: every bound is a positive count).
fn positive<'de, D: serde::Deserializer<'de>>(
    decoder: D,
    member: &str,
) -> Result<Option<NonZeroU64>, D::Error> {
    const MAX_COUNT: u64 = 9_007_199_254_740_991;
    let value = u64::deserialize(decoder)?;
    if value > MAX_COUNT {
        return Err(serde::de::Error::custom(format!(
            "{member} {value} is not a count from 1 to {MAX_COUNT}"
        )));
    }
    NonZeroU64::new(value).map(Some).ok_or_else(|| {
        serde::de::Error::custom(format!("{member} 0 is not a count from 1 to {MAX_COUNT}"))
    })
}

fn read_samples<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<NonZeroU64>, D::Error> {
    positive(decoder, "simulation.samples")
}

fn read_max_steps<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<NonZeroU64>, D::Error> {
    positive(decoder, "simulation.max_steps")
}

fn read_max_states<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<NonZeroU64>, D::Error> {
    positive(decoder, "simulation.max_states")
}

fn read_max_state_key_bytes<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<NonZeroU64>, D::Error> {
    positive(decoder, "simulation.max_state_key_bytes")
}

/// The published defaults the simulator applies to a bound the item leaves
/// unset: the exploration engine's `explore.states` (FR-255), the sampler's
/// step budget, one sample, and the identity limit on one canonical key.
const DEFAULT_MAX_STATES: u64 = 10_000_000;
const DEFAULT_MAX_STEPS: u64 = 16_777_216;
const DEFAULT_SAMPLES: u64 = 1;

impl SimulationSelection {
    /// The member a `sample`-only setting names on an `enumerate` item, if
    /// any (FR-634 "Refusals").
    pub fn misplaced_member(&self) -> Option<&'static str> {
        match self.mode {
            SimulationMode::Enumerate if self.seed.is_some() => Some("seed"),
            SimulationMode::Enumerate if self.samples.is_some() => Some("samples"),
            SimulationMode::Enumerate | SimulationMode::Sample => None,
        }
    }

    fn max_states(&self) -> usize {
        to_usize(self.max_states.map_or(DEFAULT_MAX_STATES, NonZeroU64::get))
    }

    fn max_steps(&self) -> usize {
        to_usize(self.max_steps.map_or(DEFAULT_MAX_STEPS, NonZeroU64::get))
    }

    fn max_state_key_bytes(&self) -> u64 {
        self.max_state_key_bytes.map_or(
            filament_semantic_value::identity_limits::IdentityLimits::default().input_bytes,
            NonZeroU64::get,
        )
    }

    /// The simulation member as the item echoes it.
    fn echo(&self) -> Value {
        let mut members = Map::new();
        members.insert(
            "mode".to_owned(),
            json!(match self.mode {
                SimulationMode::Enumerate => "enumerate",
                SimulationMode::Sample => "sample",
            }),
        );
        if self.mode == SimulationMode::Sample {
            // FSpec FR-181-AC-32: a `sample` run without a seed reports seed 0.
            let seed = self.seed.unwrap_or_default();
            members.insert("seed".to_owned(), json!(seed.to_string()));
            members.insert("samples".to_owned(), json!(self.samples()));
        }
        members.insert("max_steps".to_owned(), json!(self.max_steps()));
        members.insert("max_states".to_owned(), json!(self.max_states()));
        members.insert(
            "max_state_key_bytes".to_owned(),
            json!(self.max_state_key_bytes()),
        );
        Value::Object(members)
    }

    fn samples(&self) -> u64 {
        self.samples.map_or(DEFAULT_SAMPLES, NonZeroU64::get)
    }
}

fn to_usize(value: u64) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

/// One resolved simulation item: its request index and its settings.
#[derive(Clone, Debug)]
pub struct SimulationItem {
    /// The item's position in the request.
    pub index: RequestIndex,
    /// The item's `simulation` member.
    pub settings: SimulationSelection,
    /// The item's own subject; the request's when absent.
    pub subject: Option<super::document::SubjectSelection>,
}

/// Why a simulation item has no document.
pub(crate) enum SimulationFault {
    /// Original native physical failure data, not a semantic simulation finding.
    NativeConstruction(ClauseOutcome),
    /// Original native physical failure retained by an already-shared finding.
    NativeConstructionShared(std::sync::Arc<ClauseOutcome>),
    /// The subject does not admit: the whole request refuses (FR-624).
    Binding(AdmissionFailure),
    /// The original reference owner or output policy refused conversion.
    ReferenceOutput(Box<fsl_replay::ReferenceOutputError>),
    /// A family incomplete result reached output before its funded field projection.
    IncompleteProjection(fsl_foundation::semantic_incomplete::IncompleteProjectionState),
    /// The originating analyze output owner refused output materialization.
    OutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// Canonical typed path encoding refused after output-owner admission.
    CauseCodec(fsl_replay::CauseCodecError),
    /// The projection allocator failed after the owner funded its request.
    IncompleteProjectionAllocation { requested: usize },
    /// A projected native layout exceeded addressable capacity.
    IncompleteProjectionCapacity { requested: usize },
    /// An internal invariant broke.
    Fault,
}

impl From<fsl_replay::ReferenceCodecError> for SimulationFault {
    fn from(cause: fsl_replay::ReferenceCodecError) -> Self {
        Self::ReferenceOutput(Box::new(fsl_replay::ReferenceOutputError::Codec(cause)))
    }
}

/// The `{category, cause}` of a run that ended at `end`.
fn ending(
    end: &EnumerationEnd,
    settings: &SimulationSelection,
    system: &ModelSystem<'_>,
    limits: &AnalyzeLimits,
) -> (Category, Option<Value>) {
    // FSpec FR-181 "Simulation bounds and their published defaults": each
    // bound is reported with its FR-461 setting name.
    let limit = |limit: &str, setting: &str, value: u64| {
        Some(json!({"kind": "limit-reached", "limit": limit, "setting": setting, "value": value}))
    };
    match end {
        EnumerationEnd::Exhausted => (Category::Success, None),
        EnumerationEnd::MaxStates => (
            Category::Incomplete,
            limit(
                "max_states",
                "explore.states",
                settings
                    .max_states
                    .map_or(DEFAULT_MAX_STATES, NonZeroU64::get),
            ),
        ),
        EnumerationEnd::MaxSteps => (
            Category::Incomplete,
            limit(
                "max_steps",
                "simulation.max_steps",
                settings
                    .max_steps
                    .map_or(DEFAULT_MAX_STEPS, NonZeroU64::get),
            ),
        ),
        EnumerationEnd::StateKeyLimit => (
            Category::Incomplete,
            Some(
                json!({"kind": "state-key-limit-exceeded", "limit": "max_state_key_bytes",
                "setting": "identity.input_bytes", "value": settings.max_state_key_bytes()}),
            ),
        ),
        EnumerationEnd::Meter(incomplete) => (Category::Incomplete, Some(meter_cause(incomplete))),
        EnumerationEnd::Cancelled => (
            Category::Incomplete,
            Some(json!({"kind": "cancelled", "code": "cancelled"})),
        ),
        EnumerationEnd::Stopped(_, limit)
            if expansion_stop_cause(*limit, system, limits).is_some() =>
        {
            (
                Category::Incomplete,
                expansion_stop_cause(*limit, system, limits),
            )
        }
        EnumerationEnd::Stopped(cause, _) => (
            stopped_category(cause),
            Some(json!({"code": cause.code(), "kind": cause.cause()})),
        ),
    }
}

/// The O-16 category of a run stopped with `cause`: its exit category
/// (FR-285), so an unsupported code exits 21; a code the catalog does not
/// define is an internal failure.
fn stopped_category(cause: &CatalogCode) -> Category {
    fsl_foundation::diagnostic::exit_category_of(cause).unwrap_or(Category::InternalFailure)
}

/// The FR-634 cause of an expansion stopped at `limit`: the `limit-reached`
/// naming the budget it ran out of, its setting and its value. `None` for a
/// stop that names no budget.
fn expansion_stop_cause(
    limit: Option<ExpansionLimit>,
    system: &ModelSystem<'_>,
    limits: &AnalyzeLimits,
) -> Option<Value> {
    match limit? {
        ExpansionLimit::MaxCandidates => {
            Some(json!({"kind": "limit-reached", "limit": "max_candidates",
            "setting": "expansion.max_candidates", "value": limits.expansion.max_candidates}))
        }
        ExpansionLimit::EvaluationMeter(kind) => {
            Some(json!({"kind": "limit-reached", "limit": kind.as_str(),
            "setting": format!("accounting.{}", kind.as_str()),
            "value": crate::plan_search::accounting_limit(system, kind)}))
        }
    }
}

/// A state's FSpec FR-181 typed canonical form, read back from its key.
fn state_value(key: &StateKey) -> Result<Value, SimulationFault> {
    serde_json::from_slice(key.as_bytes()).map_err(|_| SimulationFault::Fault)
}

/// A trace step's written transition, spelled as FR-120 writes every one.
#[implements("FR-120-AC-40")]
fn transition_value(
    transition: &filament_semantic_value::model_transition::ModelTransition,
) -> Result<Value, SimulationFault> {
    fsl_replay::task_source_transition_wire(transition).map_err(|_| SimulationFault::Fault)
}

fn coverage_value(coverage: &Coverage) -> Value {
    json!({
        "states": coverage.states.to_string(),
        "transitions": coverage.transitions.to_string(),
        "choices": coverage.choices.to_string(),
    })
}

/// FR-634: run `item` over the binding and write its item document.
#[implements("FR-940-AC-61")]
pub(crate) fn simulate(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    binding: &SubjectBinding<'_>,
    limits: &AnalyzeLimits,
    item: &SimulationItem,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(Value, Category), SimulationFault> {
    let own = item
        .subject
        .as_ref()
        .map(|subject| subject.binding(binding.packages, binding.snapshots));
    let binding = own.as_ref().unwrap_or(binding);
    let system = ModelSystem::new(super::request::simulation(input, binding, limits))
        .map_err(SimulationFault::Binding)?;
    // FR-255: the caller's `simulation.max_steps` stands in for the item's
    // own member; a request that states both is refused before this runs
    // ([`EngineBounds::conflict`]).
    let mut effective = item.settings.clone();
    if let Some(bound) = limits.engines.get(Setting::SimulationMaxSteps) {
        effective.max_steps = NonZeroU64::new(bound);
    }
    let settings = &effective;
    match super::reference_output::with_system_context(&system, cancel, |scope| {
        write_simulation(
            &system,
            settings,
            limits,
            item.index,
            cancel,
            Some(scope),
            output_owner,
        )
    }) {
        Ok(Some(result)) => result,
        Ok(None) => write_simulation(
            &system,
            settings,
            limits,
            item.index,
            cancel,
            None,
            output_owner,
        ),
        Err(cause) => Err(SimulationFault::ReferenceOutput(Box::new(cause))),
    }
}

#[implements("FR-940-AC-61", "FR-277-AC-14")]
fn write_simulation(
    system: &ModelSystem<'_>,
    settings: &SimulationSelection,
    limits: &AnalyzeLimits,
    index: fsl_foundation::RequestIndex,
    cancel: &Cancel,
    mut scope: Option<&mut fsl_replay::ReferenceScope<'_, '_, '_, '_>>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(Value, Category), SimulationFault> {
    let mut document = Map::new();
    document.insert("request_index".to_owned(), json!(index.get()));
    document.insert("kind".to_owned(), json!("simulation"));
    document.insert("simulation".to_owned(), settings.echo());
    let category = match settings.mode {
        SimulationMode::Enumerate => enumerate(
            system,
            settings,
            limits,
            cancel,
            &mut document,
            scope.as_deref_mut(),
            output_owner,
        )?,
        SimulationMode::Sample => sample(
            system,
            settings,
            limits,
            cancel,
            &mut document,
            scope.as_deref_mut(),
            output_owner,
        )?,
    };
    document.insert("category".to_owned(), json!(category.as_str()));
    let mut document = Value::Object(document);
    if let Some(scope) = scope {
        document = scope.encode_output(&document, fsl_replay::ReferenceOutputKind::Simulation)?;
    }
    Ok((document, category))
}

/// A refusal of the requires-bound pre-check or an encoding: the run's
/// `{category, cause}`.
fn not_simulated(refused: &NotSimulated) -> (Category, Value) {
    match refused.catalog_code() {
        Some(code) => (
            fsl_foundation::diagnostic::exit_category_of(&code).unwrap_or(Category::Refusal),
            json!({"code": code.code(), "kind": code.cause()}),
        ),
        // FR-101: an unbounded root, or an unbound capacity, requires a bound.
        None => (
            Category::Refusal,
            json!({"code": "requires_bound", "kind": "requires-bound"}),
        ),
    }
}

/// The FR-109 `limit-reached` cause of a refused charge, naming the
/// counter, its limit and the charge point.
fn meter_cause(incomplete: &Incomplete) -> Value {
    json!({"kind": "limit-reached", "limit": incomplete.limit_kind.as_str(),
        "value": incomplete.limit, "charge_point": incomplete.charge_point.as_str()})
}

/// The bound on what one item writes: every emitted trace step is charged
/// to the item's FR-109 meter before the trace is built, and the written
/// traces' bytes are held under the request's `emit.output_bytes`.
struct Emission<'m> {
    meter: &'m mut Meter,
    written: u64,
    limit: u64,
}

enum EmissionAccountFailure {
    ItemLimit(Value),
    OutputOwner(fsl_foundation::budget::OutputAdmissionFailure),
    Encoding,
}

impl Emission<'_> {
    /// Admit a trace of `positions` states before it is built.
    fn admit(&mut self, positions: usize) -> Result<(), Value> {
        self.meter
            .charge(Charge::new(ChargePoint::GraphResultRetain).results(length_amount(positions)))
            .map_err(|incomplete| meter_cause(&incomplete))
    }

    /// Account for the built trace `trace`; refuse it when the item's
    /// written bytes would pass `emit.output_bytes`.
    fn account(
        &mut self,
        trace: &Value,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<(), EmissionAccountFailure> {
        struct Counter(usize);
        impl std::io::Write for Counter {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                self.0 = self
                    .0
                    .checked_add(bytes.len())
                    .ok_or_else(|| std::io::Error::other("simulation output size overflow"))?;
                Ok(bytes.len())
            }

            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut counter = Counter(0);
        serde_json::to_writer(&mut counter, trace).map_err(|_| EmissionAccountFailure::Encoding)?;
        let bytes = u64::try_from(counter.0).unwrap_or(u64::MAX);
        let written = self.written.saturating_add(bytes);
        if written > self.limit {
            return Err(EmissionAccountFailure::ItemLimit(
                json!({"kind": "limit-reached", "limit": "emit.output_bytes",
                "value": self.limit}),
            ));
        }
        output_owner
            .admit_output_bytes(counter.0)
            .map_err(EmissionAccountFailure::OutputOwner)?;
        self.written = written;
        Ok(())
    }
}

#[implements("FR-940-AC-61")]
fn enumerate(
    system: &ModelSystem<'_>,
    settings: &SimulationSelection,
    limits: &AnalyzeLimits,
    cancel: &Cancel,
    document: &mut Map<String, Value>,
    mut scope: Option<&mut fsl_replay::ReferenceScope<'_, '_, '_, '_>>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Category, SimulationFault> {
    let bounds = EnumerationBounds {
        max_states: settings.max_states(),
        max_steps: settings.max_steps(),
        max_state_key_bytes: settings.max_state_key_bytes(),
    };
    let mut meter = Meter::new(limits.accounting);
    let run = match enumerate_model(system, BOUND_POSITIONS, bounds, &mut meter, || {
        cancel.poll()
    }) {
        Ok(run) => run,
        Err(refused) => {
            if let Some(requested) = refused.allocation_requested() {
                return Err(SimulationFault::NativeConstruction(
                    ClauseOutcome::Allocation {
                        requested,
                        location: None,
                    },
                ));
            }
            let (category, cause) = not_simulated(&refused);
            document.insert("cause".to_owned(), cause);
            document.insert("traces".to_owned(), json!([]));
            document.insert("coverage".to_owned(), coverage_value(&Coverage::default()));
            document.insert("findings".to_owned(), json!([]));
            document.insert("frontier".to_owned(), json!([]));
            return Ok(category);
        }
    };
    let position = |at: usize| -> Result<Value, SimulationFault> {
        let state = run.states.get(at).ok_or(SimulationFault::Fault)?;
        if state.oversized {
            Ok(json!({"position": at}))
        } else {
            state_value(&state.key)
        }
    };
    let mut emission = Emission {
        meter: &mut meter,
        written: 0,
        limit: fsl_package_base::internal::emit_limit_values(&limits.emit).0,
    };
    let mut traces = Vec::new();
    let mut reported: Vec<(usize, usize, usize)> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut cut = None;
    for leaf in run.leaves() {
        let depth = run.states.get(leaf).map_or(0, |state| state.depth);
        if let Err(cause) = emission.admit(depth.saturating_add(1)) {
            cut = Some(cause);
            break;
        }
        let (positions, transitions) = run.path(leaf);
        let states = positions
            .iter()
            .map(|at| position(*at))
            .collect::<Result<Vec<_>, _>>()?;
        let choices = transitions
            .iter()
            .map(|transition| Ok(json!({"transition": transition_value(transition)?})))
            .collect::<Result<Vec<_>, SimulationFault>>()?;
        let mut trace = json!({"states": states, "steps": choices});
        if let Some(scope) = scope.as_deref_mut() {
            trace = scope.convert_output_at(
                &trace,
                fsl_replay::ReferenceOutputKind::SimulationTrace,
                &format!("/traces/{}", traces.len()),
            )?;
        }
        match emission.account(&trace, output_owner) {
            Ok(()) => {}
            Err(EmissionAccountFailure::ItemLimit(cause)) => {
                cut = Some(cause);
                break;
            }
            Err(EmissionAccountFailure::OutputOwner(failure)) => {
                return Err(SimulationFault::OutputAdmission(failure));
            }
            Err(EmissionAccountFailure::Encoding) => return Err(SimulationFault::Fault),
        }
        // FR-634: a state on several traces is reported at the first one.
        for (at, state) in positions.iter().enumerate() {
            if seen.insert(*state) {
                reported.push((*state, traces.len(), at));
            }
        }
        traces.push(trace);
    }
    let frontier = run
        .frontier
        .iter()
        .map(|at| {
            let state = run.states.get(*at).ok_or(SimulationFault::Fault)?;
            Ok(if state.oversized {
                json!({"position": at})
            } else {
                json!({"state_key": fsl_replay::shared_wire::state_key_text(&state.key)})
            })
        })
        .collect::<Result<Vec<_>, SimulationFault>>()?;
    let (category, cause) = match cut {
        // A cut list of traces leaves the run incomplete whatever else
        // stopped it.
        Some(cause) => (Category::Incomplete, Some(cause)),
        None => ending(&run.end, settings, system, limits),
    };
    if let Some(cause) = cause {
        document.insert("cause".to_owned(), cause);
    }
    reported.sort_unstable();
    let mut found = Vec::new();
    for (state, trace, at) in reported {
        if let Some(state) = run.states.get(state) {
            for finding in &state.findings {
                found.extend(finding_value(finding, trace, at, output_owner)?);
            }
        }
    }
    document.insert("findings".to_owned(), Value::Array(found));
    document.insert("traces".to_owned(), Value::Array(traces));
    document.insert("coverage".to_owned(), coverage_value(&run.coverage));
    document.insert("frontier".to_owned(), Value::Array(frontier));
    Ok(category)
}

/// FR-634 "Invariant findings": the entry for one `finding` seen at
/// `position` of trace `trace`, `None` for a finding that is not an
/// invariant's.
#[implements("FR-634-AC-6")]
fn finding_value(
    finding: &ModelFinding,
    trace: usize,
    position: usize,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Option<Value>, SimulationFault> {
    let (kind, clause, object, evaluation) = match finding {
        ModelFinding::InvariantViolated {
            clause,
            self_object,
            ..
        } => ("invariant-violated", clause, self_object, None),
        ModelFinding::InvariantUndetermined {
            clause,
            self_object,
            evaluation,
            ..
        } => (
            "invariant-undetermined",
            clause,
            self_object,
            Some(evaluation),
        ),
        _ => return Ok(None),
    };
    let text = fsl_eval::simulation::model::reference_canonical_text(object)
        .map_err(|_| SimulationFault::Fault)?;
    let mut entry = Map::new();
    entry.insert("kind".to_owned(), json!(kind));
    entry.insert("invariant".to_owned(), json!(clause));
    entry.insert(
        "self".to_owned(),
        fsl_replay::shared_wire::typed_value_wire(&text).map_err(|_| SimulationFault::Fault)?,
    );
    entry.insert("trace".to_owned(), json!(trace.to_string()));
    entry.insert("position".to_owned(), json!(position.to_string()));
    if let Some(evaluation) = evaluation {
        entry.insert("cause".to_owned(), clause_cause(evaluation, output_owner)?);
    }
    Ok(Some(Value::Object(entry)))
}

/// The typed cause of an invariant clause evaluation that decided no Boolean.
fn clause_cause(
    outcome: &std::sync::Arc<ClauseOutcome>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Value, SimulationFault> {
    if let Some(cause) = outcome.undefined_cause() {
        return Ok(
            json!({"kind": "undefined-evaluation", "code": fsl_replay::undefined_reason(&cause)}),
        );
    }
    Ok(match outcome.as_ref() {
        ClauseOutcome::Allocation { .. } => {
            return Err(SimulationFault::NativeConstructionShared(
                std::sync::Arc::clone(outcome),
            ))
        }
        ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {
            json!({"kind": "undefined-evaluation"})
        }
        ClauseOutcome::KernelRefused(refusal) => json!({"kind": "refused", "code": refusal.code()}),
        ClauseOutcome::FamilyRefused(code) | ClauseOutcome::Stopped(code) => {
            json!({"code": code.code(), "kind": code.cause()})
        }
        ClauseOutcome::Incomplete(incomplete) => meter_cause(incomplete),
        ClauseOutcome::FamilyIncomplete(cause) => {
            use fsl_foundation::semantic_incomplete::IncompleteFields;
            let projected;
            let fields = match &cause.fields {
                IncompleteFields::Projected(fields) => fields.as_ref(),
                IncompleteFields::Unavailable => {
                    return Err(SimulationFault::IncompleteProjection(
                        fsl_foundation::semantic_incomplete::IncompleteProjectionState::Unavailable,
                    ));
                }
                IncompleteFields::Unprojected => {
                    let source =
                        cause
                            .source
                            .as_deref()
                            .ok_or(SimulationFault::IncompleteProjection(
                            fsl_foundation::semantic_incomplete::IncompleteProjectionState::Pending,
                        ))?;
                    projected = filament_semantic_value::catalog::projection::incomplete_fields_with_funding(
                        source,
                        &mut |request| output_owner.admit_value_funding(request),
                    )
                    .map_err(|failure| match failure {
                        filament_exact::ValueFundingError::Policy(failure) => {
                            SimulationFault::OutputAdmission(failure)
                        }
                        filament_exact::ValueFundingError::Allocation { requested } => {
                            SimulationFault::IncompleteProjectionAllocation { requested }
                        }
                        filament_exact::ValueFundingError::Capacity { requested } => {
                            SimulationFault::IncompleteProjectionCapacity { requested }
                        }
                    })?
                    .map_err(|_| SimulationFault::IncompleteProjection(
                        fsl_foundation::semantic_incomplete::IncompleteProjectionState::Unavailable,
                    ))?;
                    projected.as_ref()
                }
            };
            let fields = fields
                .map(|fields| fsl_replay::projected_fields_json(fields, output_owner))
                .transpose()
                .map_err(|error| match error {
                    fsl_replay::CauseCodecError::OutputAdmission(failure) => {
                        SimulationFault::OutputAdmission(failure)
                    }
                    other => SimulationFault::CauseCodec(other),
                })?;
            let value_path = cause
                .source_value_path()
                .map(|path| fsl_replay::runtime_value_path_json(path, Some(output_owner)))
                .transpose()
                .map_err(SimulationFault::CauseCodec)?;
            json!({
                "kind": "family-semantic-incomplete",
                "code": cause.code,
                "cause": cause.cause,
                "fields": fields,
                "occurrence_index": cause.occurrence_index,
                "value_path": value_path,
            })
        }
        ClauseOutcome::NotBoolean => json!({"kind": "not-boolean"}),
    })
}

#[implements("FR-940-AC-61")]
fn sample(
    system: &ModelSystem<'_>,
    settings: &SimulationSelection,
    limits: &AnalyzeLimits,
    cancel: &Cancel,
    document: &mut Map<String, Value>,
    mut scope: Option<&mut fsl_replay::ReferenceScope<'_, '_, '_, '_>>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Category, SimulationFault> {
    let seed = settings.seed.unwrap_or_default();
    document.insert("seed".to_owned(), json!(seed.to_string()));
    let sampler = DefinitionRef::new("filament", "filament.simulation.sampler/v1")
        .map_err(|_| SimulationFault::Fault)?;
    let runs = SampledRuns {
        seed,
        samples: settings.samples(),
        max_steps: settings.max_steps(),
    };
    let mut meter = Meter::new(limits.accounting);
    let draw = match sample_model_runs(system, BOUND_POSITIONS, &sampler, runs, &mut meter, || {
        cancel.poll()
    }) {
        Ok(draw) => draw,
        Err(refused) => {
            if let Some(requested) = refused.allocation_requested() {
                return Err(SimulationFault::NativeConstruction(
                    ClauseOutcome::Allocation {
                        requested,
                        location: None,
                    },
                ));
            }
            let (category, cause) = not_simulated(&refused);
            document.insert("cause".to_owned(), cause);
            document.insert("traces".to_owned(), json!([]));
            document.insert("coverage".to_owned(), coverage_value(&Coverage::default()));
            document.insert("findings".to_owned(), json!([]));
            document.insert("frontier".to_owned(), json!([]));
            return Ok(category);
        }
    };
    let mut emission = Emission {
        meter: &mut meter,
        written: 0,
        limit: fsl_package_base::internal::emit_limit_values(&limits.emit).0,
    };
    let limit = settings.max_state_key_bytes();
    let mut oversized = false;
    let mut cut = draw.stopped.as_ref().map(meter_cause);
    let mut written = Vec::new();
    for (index, trace) in draw.traces.iter().enumerate() {
        if let Err(cause) = emission.admit(trace.steps.len().saturating_add(1)) {
            cut = Some(cause);
            break;
        }
        let mut states = Vec::new();
        let mut steps = Vec::new();
        let mut keep = |key: &StateKey| -> Result<bool, SimulationFault> {
            if !u64::try_from(key.as_bytes().len()).is_ok_and(|len| len <= limit) {
                states.push(json!({"position": states.len()}));
                oversized = true;
                return Ok(false);
            }
            states.push(state_value(key)?);
            Ok(true)
        };
        if keep(&trace.initial)? {
            for step in &trace.steps {
                steps.push(json!({"transition": transition_value(&step.transition)?}));
                if !keep(&step.key)? {
                    break;
                }
            }
        }
        let mut trace = json!({"seed": seed.to_string(), "trace_index": index.to_string(),
            "states": states, "steps": steps});
        if let Some(scope) = scope.as_deref_mut() {
            trace = scope.convert_output_at(
                &trace,
                fsl_replay::ReferenceOutputKind::SimulationTrace,
                &format!("/traces/{}", written.len()),
            )?;
        }
        match emission.account(&trace, output_owner) {
            Ok(()) => {}
            Err(EmissionAccountFailure::ItemLimit(cause)) => {
                cut = Some(cause);
                break;
            }
            Err(EmissionAccountFailure::OutputOwner(failure)) => {
                return Err(SimulationFault::OutputAdmission(failure));
            }
            Err(EmissionAccountFailure::Encoding) => return Err(SimulationFault::Fault),
        }
        written.push(trace);
    }
    let drawn = u64::try_from(written.len()).unwrap_or(u64::MAX);
    // FR-634 "Stopped expansion": a written trace that ended at a stopped
    // expansion before it held `max_steps` steps is a prefix, so the item is
    // incomplete; one that already holds `max_steps` steps is complete.
    let max_steps = settings.max_steps();
    let stopped_expansion = draw
        .traces
        .iter()
        .zip(&draw.stop_limits)
        .take(written.len())
        .find_map(|(trace, limit)| {
            let ended_stopped = trace
                .provenance
                .as_ref()
                .is_some_and(|provenance| matches!(provenance.stopped, StopReason::Stopped(_)));
            (trace.steps.len() < max_steps && ended_stopped)
                .then(|| expansion_stop_cause(*limit, system, limits))
                .flatten()
        });
    let (category, cause) = if let Some(cause) = cut {
        (Category::Incomplete, Some(cause))
    } else if let Some(cause) = stopped_expansion {
        (Category::Incomplete, Some(cause))
    } else if oversized {
        (
            Category::Incomplete,
            Some(
                json!({"kind": "state-key-limit-exceeded", "limit": "max_state_key_bytes",
                "setting": "identity.input_bytes", "value": limit}),
            ),
        )
    } else if drawn < settings.samples() {
        (
            Category::Incomplete,
            Some(json!({"kind": "cancelled", "code": "cancelled"})),
        )
    } else {
        (Category::Success, None)
    };
    if let Some(cause) = cause {
        document.insert("cause".to_owned(), cause);
    }
    let mut found = Vec::new();
    for (index, trace) in draw.traces.iter().take(written.len()).enumerate() {
        let states = written
            .get(index)
            .and_then(|written| written["states"].as_array().map(Vec::len))
            .unwrap_or(0);
        for entry in trace.findings.iter().filter(|entry| entry.depth < states) {
            for finding in &entry.findings {
                found.extend(finding_value(finding, index, entry.depth, output_owner)?);
            }
        }
    }
    document.insert("findings".to_owned(), Value::Array(found));
    document.insert("traces".to_owned(), Value::Array(written));
    document.insert("coverage".to_owned(), coverage_value(&draw.coverage));
    document.insert("frontier".to_owned(), json!([]));
    Ok(category)
}

#[cfg(test)]
mod tests {
    use filament_exact::{Meter, ScalarLimits};
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::{not_simulated, stopped_category, Emission, EmissionAccountFailure};
    use filament_semantic_value::catalog::{CatalogCode, Category};
    use fsl_eval::simulation::protocol::{ProtocolRefusal, Unsupported};
    use fsl_eval::simulation::NotSimulated;

    /// FR-285-AC-1: a run stopped with an unsupported code is category
    /// `unsupported`, exit 21; an undefined code is an internal failure.
    #[trace("TC-769", "FR-285-AC-1")]
    #[test]
    fn a_stopped_run_with_an_unsupported_code_is_exit_21() {
        let cause = CatalogCode::new("unsupported_construct", "not-yet-implemented");
        assert_eq!(stopped_category(&cause), Category::Unsupported);
        assert_eq!(stopped_category(&cause).exit_code(), 21);
        let undefined = CatalogCode::new("not_a_catalog_code", "x");
        assert_eq!(stopped_category(&undefined), Category::InternalFailure);
    }

    /// FR-285-AC-1: a run refused before it starts for an unsupported
    /// protocol construct (`unsupported_construct`) is category
    /// `unsupported`, exit 21, not the record map's `Refusal` (20).
    #[trace("TC-769", "FR-285-AC-1")]
    #[test]
    fn a_refused_simulation_with_an_unsupported_code_is_exit_21() {
        let refused = NotSimulated::ProtocolInitial(Box::new(ProtocolRefusal::Unsupported(
            Unsupported::WeakMemory,
        )));
        let (category, cause) = not_simulated(&refused);
        assert_eq!(category, Category::Unsupported, "{cause}");
        assert_eq!(category.exit_code(), 21);
        assert_eq!(cause["code"], "unsupported_construct");
    }

    fn limits(result_units: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
            work_units: u64::MAX,
            result_units,
            projection_bytes: u64::MAX,
        }
    }

    /// FR-109: a trace is charged by its length before it is built,
    /// so a run whose leaves times depth pass `result_units` stops naming
    /// the counter, and the written traces' bytes stop at
    /// `emit.output_bytes`.
    #[trace("TC-1594")]
    #[test]
    fn traces_stop_at_the_result_and_emit_limits() {
        let mut meter = Meter::new(limits(5));
        let mut emission = Emission {
            meter: &mut meter,
            written: 0,
            limit: 40,
        };
        assert!(emission.admit(3).is_ok());
        let cause = emission.admit(3).expect_err("3 + 3 positions pass 5");
        assert_eq!(cause["kind"], "limit-reached");
        assert_eq!(cause["limit"], "result_units");
        assert_eq!(cause["value"], 5);

        let trace = json!({"states": [1, 2, 3], "steps": [4, 5]});
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 1,
                output_bytes: 40,
            },
        );
        assert!(emission.account(&trace, &mut owner).is_ok());
        assert!(matches!(
            emission.account(&trace, &mut owner),
            Err(EmissionAccountFailure::ItemLimit(cause))
                if cause["limit"] == "emit.output_bytes" && cause["value"] == 40
        ));
    }
}

#[cfg(test)]
mod written_step_tests {
    use super::transition_value;
    use filament_semantic_value::model_transition::ModelTransition;
    use ix_trace_rs::trace;

    /// FR-120-AC-40: a simulation item's trace step writes its `operation` as
    /// every writer does.
    #[trace("TC-471", "FR-120-AC-40")]
    #[test]
    fn a_trace_step_writes_a_name_identity_as_the_name() {
        let object = r#"{"node":"ix://a/b/C/d","package":"a/b"}"#;
        for (identity, written) in [(r#""tick""#, "tick"), (object, "ix://a/b/C/d")] {
            let transition = ModelTransition::new(
                identity.to_owned(),
                None,
                Vec::new(),
                filament_canonical::Limits::new(u64::MAX),
            )
            .expect("a canonical transition");
            let Ok(wire) = transition_value(&transition) else {
                panic!("a step spells: {identity}");
            };
            assert_eq!(wire["operation"], written, "{identity}");
            assert_eq!(wire["type"], "transition");
        }
    }
}
