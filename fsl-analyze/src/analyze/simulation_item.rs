// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `simulation` item of a `native-analyze/1` request (FR-634): an
//! enumeration or a seeded sampling of the subject's nondeterministic
//! behaviour through FR-120's simulator, within explicit bounds (FSpec
//! FR-181). It settles no claim and is not negotiated: it runs in process,
//! and its item document carries the traces, the coverage and the
//! unexplored frontier in place of a record.

use std::num::NonZeroU64;

use filament_exact::Cancel;
use filament_semantic_value::catalog::{CatalogCode, Category};
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::context::EvalContext;
use fsl_eval::execution::walk::{
    sample_model_runs_with_walk_backend, SampledWalkBackend, SampledWalkError, WalkChunk,
};
use fsl_eval::simulation::model::{
    enumerate_model, sample_model_runs, ClauseOutcome, ModelFinding, ModelSystem, SampledRuns,
};
use fsl_eval::simulation::{
    Coverage, EnumerationBounds, EnumerationEnd, ExpansionLimit, NotSimulated, StateKey,
    StopReason, BOUND_POSITIONS,
};
use fsl_foundation::stop_record::{StopCause, StopRecord};
use fsl_foundation::{RequestIndex, Setting};
use fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

use super::{AnalyzeLimits, AnalyzePhase, AnalyzePhaseObserver, SubjectBinding};

/// FR-634 `simulation.mode`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SimulationMode {
    /// Enumerate the bounded behaviours breadth-first.
    Enumerate,
    /// Draw seeded samples.
    Sample,
}

/// FR-634's `simulation` member: the mode and its bounds, each a positive
/// count. `seed` and `samples` belong to `sample` only.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SimulationSelection {
    /// `enumerate` or `sample`.
    pub mode: SimulationMode,
    /// The sampling seed.
    pub seed: Option<u64>,
    /// How many traces a `sample` item draws.
    pub samples: Option<NonZeroU64>,
    /// The step bound: one trace's length for `sample`, the search horizon
    /// for `enumerate`.
    pub max_steps: Option<NonZeroU64>,
    /// The most distinct states the run visits.
    pub max_states: Option<NonZeroU64>,
    /// The longest canonical state key, in octets, the run expands.
    pub max_state_key_bytes: Option<NonZeroU64>,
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
    /// The request owner stopped the subject admission: the run's stop, not
    /// a refusal of the subject.
    AdmissionStopped(Box<super::document::AnalyzeDocumentError>),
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

#[derive(Debug, thiserror::Error)]
#[error("sampled-walk backend failed")]
pub(crate) struct WalkProviderError(#[source] Box<dyn std::error::Error>);

pub(crate) type WalkProvider<'a> = dyn SampledWalkBackend<Error = WalkProviderError> + 'a;

pub(super) struct ErasedWalkBackend<'a, B: ?Sized>(pub(super) &'a mut B);

impl<B: SampledWalkBackend + ?Sized> SampledWalkBackend for ErasedWalkBackend<'_, B>
where
    B::Error: 'static,
{
    type Error = WalkProviderError;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        cancel: &Cancel,
    ) -> Result<Option<Vec<u32>>, WalkProviderError> {
        self.0
            .execute(chunk, cancel)
            .map_err(|error| WalkProviderError(Box::new(error)))
    }
}

/// The `{category, cause}` of a run that ended at `end`.
fn ending(
    end: &EnumerationEnd,
    settings: &SimulationSelection,
    limits: &AnalyzeLimits,
    exec: &EvalContext<'_>,
) -> Result<(Category, Option<Value>), SimulationFault> {
    // FSpec FR-181 "Simulation bounds and their published defaults": each
    // bound is reported with its FR-461 setting name.
    let limit = |limit: &str, setting: &str, value: u64| {
        Some(json!({"kind": "limit-reached", "limit": limit, "setting": setting, "value": value}))
    };
    Ok(match end {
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
        EnumerationEnd::Refused(stop) => (Category::Incomplete, Some(stop_value(stop, exec)?)),
        EnumerationEnd::Cancelled => (
            Category::Incomplete,
            Some(json!({"kind": "cancelled", "code": "cancelled"})),
        ),
        EnumerationEnd::Stopped(_, limit) if expansion_stop_cause(*limit, limits).is_some() => {
            (Category::Incomplete, expansion_stop_cause(*limit, limits))
        }
        EnumerationEnd::Stopped(cause, _) => (
            stopped_category(cause),
            Some(json!({"code": cause.code(), "kind": cause.cause()})),
        ),
    })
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
fn expansion_stop_cause(limit: Option<ExpansionLimit>, limits: &AnalyzeLimits) -> Option<Value> {
    match limit? {
        ExpansionLimit::MaxCandidates => {
            Some(json!({"kind": "limit-reached", "limit": "max_candidates",
            "setting": "expansion.max_candidates", "value": limits.subject.expansion.max_candidates}))
        }
        ExpansionLimit::ValueLimit(_) | ExpansionLimit::Storage(_) => {
            Some(json!({"kind": "resource-exhausted"}))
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

fn step_value(
    transition: &filament_semantic_value::model_transition::ModelTransition,
) -> Result<Value, SimulationFault> {
    Ok(Value::Object(Map::from_iter([(
        "transition".to_owned(),
        transition_value(transition)?,
    )])))
}

fn trace_members(states: Vec<Value>, steps: Vec<Value>) -> Map<String, Value> {
    Map::from_iter([
        ("states".to_owned(), Value::Array(states)),
        ("steps".to_owned(), Value::Array(steps)),
    ])
}

fn coverage_value(coverage: &Coverage) -> Value {
    json!({
        "states": coverage.states.to_string(),
        "transitions": coverage.transitions.to_string(),
        "choices": coverage.choices.to_string(),
    })
}

/// The fault of a subject admission that did not finish. A cancel or deadline
/// arrives either as the kernel stop or, from the universe and domain
/// admissions, as its record; neither is a refusal of the subject.
fn admission_fault(exec: &EvalContext<'_>, failure: AdmissionFailure) -> SimulationFault {
    match failure {
        AdmissionFailure::Stopped(stop) => {
            SimulationFault::AdmissionStopped(Box::new(super::document::stopped(exec, stop)))
        }
        AdmissionFailure::Recorded(record)
            if fsl_foundation::stop_record::is_interruption(&record) =>
        {
            SimulationFault::AdmissionStopped(Box::new(super::document::stopped_record(Box::new(
                record,
            ))))
        }
        failure => SimulationFault::Binding(failure),
    }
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
    walk: &mut Option<&mut WalkProvider<'_>>,
    phases: Option<AnalyzePhaseObserver<'_>>,
) -> Result<(Value, Category), SimulationFault> {
    let own = item
        .subject
        .as_ref()
        .map(|subject| subject.binding(binding.packages, binding.snapshots));
    let binding = own.as_ref().unwrap_or(binding);
    let root = limits.route_root(cancel);
    let mut exec = root.exec();
    let system = match ModelSystem::new(
        super::request::simulation(input, binding, limits),
        &mut exec,
    ) {
        Ok(system) => system,
        Err(failure) => return Err(admission_fault(&exec, failure)),
    };
    // FR-255: the caller's `simulation.max_steps` stands in for the item's
    // own member; a request that states both is refused before this runs
    // ([`EngineBounds::conflict`]).
    let mut effective = item.settings.clone();
    if let Some(bound) = limits.engines.get(Setting::SimulationMaxSteps) {
        effective.max_steps = NonZeroU64::new(bound);
    }
    let settings = &effective;
    // The storage handle shares the route's budget; the scope's borrow of it
    // leaves the context free for the run.
    let storage = exec.builder().clone();
    match super::reference_output::with_system_context(&system, exec.bounds(), &storage, |scope| {
        write_simulation(
            &system,
            settings,
            limits,
            item.index,
            cancel,
            &mut exec,
            Some(scope),
            output_owner,
            walk,
            phases,
        )
    }) {
        Ok(Some(result)) => result,
        Ok(None) => write_simulation(
            &system,
            settings,
            limits,
            item.index,
            cancel,
            &mut exec,
            None,
            output_owner,
            walk,
            phases,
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
    exec: &mut EvalContext<'_>,
    mut scope: Option<&mut fsl_replay::ReferenceScope<'_, '_, '_, '_>>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    walk: &mut Option<&mut WalkProvider<'_>>,
    phases: Option<AnalyzePhaseObserver<'_>>,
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
            &mut *exec,
            &mut document,
            scope.as_deref_mut(),
            output_owner,
            phases,
        )?,
        SimulationMode::Sample => sample(
            system,
            settings,
            limits,
            cancel,
            exec,
            &mut document,
            scope.as_deref_mut(),
            output_owner,
            walk,
            phases,
        )?,
    };
    document.insert("category".to_owned(), json!(category.as_str()));
    let document = Value::Object(document);
    let document = if let Some(scope) = scope {
        let _reference_output = AnalyzePhase::SimulationReferenceOutput.begin(phases);
        scope.encode_owned_output(document, fsl_replay::ReferenceOutputKind::Simulation)?
    } else {
        document
    };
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

/// The FR-634 cause of a kernel `stop`, through its portable record. A stop
/// that is no bound stop (an allocation, capacity or semantic refusal) is the
/// run's native construction failure.
trait SimulationStopValue {
    fn value(self, exec: &EvalContext<'_>) -> Result<Value, SimulationFault>;
}

impl SimulationStopValue for &StopRecord {
    fn value(self, _: &EvalContext<'_>) -> Result<Value, SimulationFault> {
        Ok(stop_cause_value(self))
    }
}

impl SimulationStopValue for &filament_exact::Stop {
    fn value(self, exec: &EvalContext<'_>) -> Result<Value, SimulationFault> {
        match exec.portable_stop(self.clone(), None) {
            Ok(record) => Ok(stop_cause_value(&record)),
            Err(failure) => {
                let outcome = match fsl_eval::simulation::ExpansionFailure::from_stop(failure.0) {
                    fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                        ClauseOutcome::KernelStopped(record)
                    }
                    fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                        ClauseOutcome::Allocation {
                            requested: requested_bytes,
                            location: None,
                        }
                    }
                    failure @ (fsl_eval::simulation::ExpansionFailure::Fault(_)
                    | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                        ClauseOutcome::Stopped(failure.catalog_code())
                    }
                };
                Err(SimulationFault::NativeConstruction(outcome))
            }
        }
    }
}

fn stop_value(
    stop: impl SimulationStopValue,
    exec: &EvalContext<'_>,
) -> Result<Value, SimulationFault> {
    stop.value(exec)
}

/// The FR-634 cause of a run stopped by its execution context: a cancel or
/// deadline is `cancelled`, every bound is a `limit-reached` naming its
/// setting and value.
fn stop_cause_value(record: &StopRecord) -> Value {
    match record.cause {
        StopCause::Cancelled | StopCause::Deadline => {
            json!({"kind": "cancelled", "code": "cancelled"})
        }
        _ => json!({"kind": "limit-reached", "limit": record.setting,
            "setting": record.setting, "value": record.bound}),
    }
}

/// The bound on what one item writes: the written traces' bytes are held
/// under the request's `emit.output_bytes`.
struct Emission {
    written: u64,
    limit: u64,
}

enum EmissionAccountFailure {
    ItemLimit(Value),
    Stopped(filament_exact::Stop),
    Encoding,
}

impl Emission {
    /// Account for the built trace `trace`; refuse it when the item's
    /// written bytes would pass `emit.output_bytes`.
    fn account(
        &mut self,
        trace: &Value,
        bounds: &filament_exact::Bounds,
    ) -> Result<(), EmissionAccountFailure> {
        struct Counter<'a> {
            bytes: usize,
            bounds: &'a filament_exact::Bounds,
            stop: Option<filament_exact::Stop>,
        }
        impl std::io::Write for Counter<'_> {
            fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
                if let Err(stop) = self.bounds.poll() {
                    self.stop = Some(stop);
                    return Err(std::io::Error::other("simulation emission stopped"));
                }
                self.bytes = self
                    .bytes
                    .checked_add(bytes.len())
                    .ok_or_else(|| std::io::Error::other("simulation output size overflow"))?;
                Ok(bytes.len())
            }

            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut counter = Counter {
            bytes: 0,
            bounds,
            stop: None,
        };
        let encoded = serde_json::to_writer(&mut counter, trace);
        if let Some(stop) = counter.stop {
            return Err(EmissionAccountFailure::Stopped(stop));
        }
        encoded.map_err(|_| EmissionAccountFailure::Encoding)?;
        let bytes = u64::try_from(counter.bytes).unwrap_or(u64::MAX);
        let written = self.written.saturating_add(bytes);
        if written > self.limit {
            return Err(EmissionAccountFailure::ItemLimit(
                json!({"kind": "limit-reached", "limit": "emit.output_bytes",
                "value": self.limit}),
            ));
        }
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
    exec: &mut EvalContext<'_>,
    document: &mut Map<String, Value>,
    mut scope: Option<&mut fsl_replay::ReferenceScope<'_, '_, '_, '_>>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    phases: Option<AnalyzePhaseObserver<'_>>,
) -> Result<Category, SimulationFault> {
    let bounds = EnumerationBounds {
        max_states: settings.max_states(),
        max_steps: settings.max_steps(),
        max_state_key_bytes: settings.max_state_key_bytes(),
    };
    let draw = AnalyzePhase::SimulationDraw.begin(phases);
    let run = enumerate_model(system, BOUND_POSITIONS, bounds, || cancel.poll(), exec);
    drop(draw);
    let _projection = AnalyzePhase::SimulationTraceProjection.begin(phases);
    let run = match run {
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
        written: 0,
        limit: fsl_package_base::internal::emit_limit_values(&limits.subject.emit).0,
    };
    let mut traces = Vec::new();
    let mut reported: Vec<(usize, usize, usize)> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut cut = None;
    for leaf in run.leaves() {
        let depth = run.states.get(leaf).map_or(0, |state| state.depth);
        let (positions, transitions) = run.path(leaf);
        let states = positions
            .iter()
            .map(|at| position(*at))
            .collect::<Result<Vec<_>, _>>()?;
        let choices = transitions
            .into_iter()
            .map(step_value)
            .collect::<Result<Vec<_>, SimulationFault>>()?;
        let trace = Value::Object(trace_members(states, choices));
        let trace = if let Some(scope) = scope.as_deref_mut() {
            scope.convert_owned_output_at(
                trace,
                fsl_replay::ReferenceOutputKind::SimulationTrace,
                &format!("/traces/{}", traces.len()),
            )?
        } else {
            trace
        };
        match emission.account(&trace, exec.bounds()) {
            Ok(()) => {}
            Err(EmissionAccountFailure::ItemLimit(cause)) => {
                cut = Some(cause);
                break;
            }
            Err(EmissionAccountFailure::Stopped(stop)) => {
                return Err(SimulationFault::CauseCodec(
                    fsl_replay::CauseCodecError::Stopped(stop),
                ));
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
        None => ending(&run.end, settings, limits, exec)?,
    };
    if let Some(cause) = cause {
        document.insert("cause".to_owned(), cause);
    }
    reported.sort_unstable();
    let mut found = Vec::new();
    for (state, trace, at) in reported {
        if let Some(state) = run.states.get(state) {
            for finding in &state.findings {
                found.extend(finding_value(finding, trace, at, output_owner, exec)?);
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
    exec: &EvalContext<'_>,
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
        entry.insert(
            "cause".to_owned(),
            clause_cause(evaluation, output_owner, exec)?,
        );
    }
    Ok(Some(Value::Object(entry)))
}

/// The typed cause of an invariant clause evaluation that decided no Boolean.
fn clause_cause(
    outcome: &std::sync::Arc<ClauseOutcome>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    exec: &EvalContext<'_>,
) -> Result<Value, SimulationFault> {
    if let Some(cause) = outcome.undefined_cause() {
        let mut fields = Map::from_iter([
            ("kind".to_owned(), json!("undefined-evaluation")),
            (
                "code".to_owned(),
                json!(fsl_replay::undefined_reason(&cause)),
            ),
        ]);
        if let Some(detail) = MalformedNumberDetail::from_cause(&cause) {
            fields.insert("detail".to_owned(), json!(detail));
        }
        return Ok(Value::Object(fields));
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
        ClauseOutcome::KernelStopped(record) => stop_value(record, exec)?,
        ClauseOutcome::FamilyIncomplete(cause) => {
            let fields = fsl_replay::incomplete_fields_json(
                &cause,
                output_owner,
                exec.bounds(),
                exec.builder(),
            )
            .map_err(|error| match error {
                fsl_replay::CauseCodecError::OutputAdmission(failure) => {
                    SimulationFault::OutputAdmission(failure)
                }
                fsl_replay::CauseCodecError::IncompleteProjection(state) => {
                    SimulationFault::IncompleteProjection(state)
                }
                other => SimulationFault::CauseCodec(other),
            })?;
            let value_path = cause
                .source_value_path()
                .map(|path| {
                    fsl_replay::runtime_value_path_json(
                        path,
                        Some(output_owner),
                        &fsl_foundation::identity_text::WireLimits::new(
                            exec.bounds(),
                            exec.builder(),
                        ),
                    )
                })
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
    exec: &mut EvalContext<'_>,
    document: &mut Map<String, Value>,
    mut scope: Option<&mut fsl_replay::ReferenceScope<'_, '_, '_, '_>>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    walk: &mut Option<&mut WalkProvider<'_>>,
    phases: Option<AnalyzePhaseObserver<'_>>,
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
    let poll = || cancel.poll();
    let draw = AnalyzePhase::SimulationDraw.begin(phases);
    let native_draw = match walk {
        Some(backend) => match sample_model_runs_with_walk_backend(
            system, BOUND_POSITIONS, &sampler, runs, poll, exec, &mut **backend,
        ) {
            Ok(result) => Ok(result.draw),
            Err(SampledWalkError::Native(refused)) => Err(refused),
            Err(
                SampledWalkError::Backend(_)
                | SampledWalkError::MalformedPaths
                | SampledWalkError::Disagreement { .. },
            ) => return Err(SimulationFault::Fault),
        },
        None => sample_model_runs(system, BOUND_POSITIONS, &sampler, runs, poll, exec),
    };
    drop(draw);
    let _projection = AnalyzePhase::SimulationTraceProjection.begin(phases);
    let draw = match native_draw {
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
        written: 0,
        limit: fsl_package_base::internal::emit_limit_values(&limits.subject.emit).0,
    };
    let limit = settings.max_state_key_bytes();
    let mut oversized = false;
    let mut cut = draw
        .stopped
        .as_ref()
        .map(|stop| stop_value(stop, exec))
        .transpose()?;
    let mut written = Vec::new();
    for (index, trace) in draw.traces.iter().enumerate() {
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
                steps.push(step_value(&step.transition)?);
                if !keep(&step.key)? {
                    break;
                }
            }
        }
        let mut members = trace_members(states, steps);
        members.insert("seed".to_owned(), Value::String(seed.to_string()));
        members.insert("trace_index".to_owned(), Value::String(index.to_string()));
        let trace = Value::Object(members);
        let trace = if let Some(scope) = scope.as_deref_mut() {
            scope.convert_owned_output_at(
                trace,
                fsl_replay::ReferenceOutputKind::SimulationTrace,
                &format!("/traces/{}", written.len()),
            )?
        } else {
            trace
        };
        match emission.account(&trace, exec.bounds()) {
            Ok(()) => {}
            Err(EmissionAccountFailure::ItemLimit(cause)) => {
                cut = Some(cause);
                break;
            }
            Err(EmissionAccountFailure::Stopped(stop)) => {
                return Err(SimulationFault::CauseCodec(
                    fsl_replay::CauseCodecError::Stopped(stop),
                ));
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
                .then(|| expansion_stop_cause(*limit, limits))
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
                found.extend(finding_value(
                    finding,
                    index,
                    entry.depth,
                    output_owner,
                    exec,
                )?);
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

    use ix_trace_rs::trace;
    use serde_json::json;

    use super::{clause_cause, not_simulated, stopped_category, Emission, EmissionAccountFailure};
    use filament_exact::Undefined;
    use filament_semantic_value::catalog::{CatalogCode, Category};
    use fsl_eval::simulation::model::ClauseOutcome;
    use fsl_eval::simulation::protocol::{ProtocolRefusal, Unsupported};
    use fsl_eval::simulation::NotSimulated;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};

    #[test]
    #[trace("FSpec-FR-478-AC-13")]
    fn simulation_finding_retains_only_the_reached_malformed_number_detail() {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: 16,
        });
        for (reason, expected) in [
            (
                Undefined::MalformedNumber { scalar_index: 3 },
                json!({"kind": "undefined-evaluation", "code": "malformed-number",
                       "detail": {"scalar_index": "3"}}),
            ),
            (
                Undefined::DivisionByZero,
                json!({"kind": "undefined-evaluation", "code": "division-by-zero"}),
            ),
        ] {
            let outcome = std::sync::Arc::new(ClauseOutcome::KernelUndefined(reason));
            let Ok(actual) = clause_cause(&outcome, &mut output, &exec) else {
                panic!("the original kernel cause projects into the simulation finding");
            };
            assert_eq!(actual, expected);
        }
    }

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

    /// The written traces' bytes stop at `emit.output_bytes`.
    #[trace("TC-1594")]
    #[test]
    fn traces_stop_at_the_emit_limit() {
        let mut emission = Emission {
            written: 0,
            limit: 40,
        };
        let trace = json!({"states": [1, 2, 3], "steps": [4, 5]});
        let cancel = filament_exact::Cancel::new();
        let bounds =
            fsl_replay_spine::route::route_bounds(crate::test_context::value_limits(), &cancel);
        assert!(emission.account(&trace, &bounds).is_ok());
        assert!(matches!(
            emission.account(&trace, &bounds),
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

#[cfg(test)]
mod admission_fault_tests {
    use filament_exact::{Cancel, CancelCause, Stop};
    use ix_trace_rs::trace;

    use super::*;

    /// Each form a deadline takes out of admission is a stopped step, never
    /// a refusal of the subject.
    #[test]
    #[trace("FR-276-AC-7")]
    fn a_deadline_in_either_admission_form_is_a_stop() {
        let root = AnalyzeLimits::published(super::super::DeadlineSupply::Milliseconds(60_000))
            .route_root(&Cancel::new());
        let exec = root.exec();
        let stop = Stop::Cancelled {
            cause: CancelCause::Deadline,
        };
        let Ok(record) = exec.route().stop_record(stop.clone()) else {
            panic!("a deadline has a stop record");
        };
        for failure in [
            AdmissionFailure::Stopped(stop),
            AdmissionFailure::Recorded(*record),
        ] {
            assert!(matches!(
                admission_fault(&exec, failure),
                SimulationFault::AdmissionStopped(_)
            ));
        }
    }
}
