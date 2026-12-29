// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-142 (ADR-020 RE-1, ADR-018 EN-1): [`check_refinement`], the safety
//! phase of a refinement on the explicit-state product of the concrete
//! subject with the mapped abstract state.
//!
//! The phase runs [`check_initial`] on each initial state and [`check_step`]
//! on each product edge it explores, in FR-101's canonical breadth-first
//! order: initial states by ascending state-key bytes, successors by
//! transition-identity bytes then post-state key bytes. It stops at the first
//! edge or initial state whose check fails or is undefined, so the failing
//! prefix it returns is the canonical path to that edge followed by the edge.
//! Both checks are given the refinement's own concrete and abstract
//! `ModelSystem`s, the systems whose states are explored and mapped, and the
//! abstract system is built with the derived universes: each abstract
//! population's universe is the concrete universe of its source population
//! (ADR-020 RM-2).
//!
//! A product state is the concrete state, its history values (FR-138) and,
//! when the refinement has a hidden field, the AX-2 set of abstract states
//! consistent with the behaviour so far (FR-142). Its key is the concrete
//! state's key, the history values' key and the candidates' sorted state
//! keys, so two paths that reach one concrete state with different history or
//! candidates are two states. A run that holds hands over the simulation relation it found
//! (FR-149): every stored product state, the position of each initial state
//! and every edge with the `Taken` that `check_step` returned, for the
//! core's checker to recompute.
//!
//! The liveness half (FR-143) runs on that retained graph when `F_A` is
//! non-empty and the safety half holds. For each class of `F_A`, in source
//! order and then canonical identity order, it decomposes the subgraph of the
//! product states that enable the class and the edges that do not take it,
//! and the first component that passes the `F_C` filter violates the class:
//! the stem is the breadth-first tree path to it and the loop is FR-126's
//! greedy walk inside it, so the lasso is the one a liveness clause gets.
//! A class is enabled at a product state when the abstract subject has a
//! successor of the class from the state's mapped abstract state, and taken by
//! an edge when the edge's `check_step` result lists an identity of it.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

mod abstract_search;

use super::refinement_protocol::{
    read::{abstract_internal_names, abstract_operation_fairness, concrete_operation_fairness},
    step::{
        check_protocol_initial_with_transition_limit, check_protocol_state_relations,
        check_protocol_step_with_transition_limit, protocol_transition_class,
    },
    subject::{with_bound_systems, with_source_abstract_world},
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_engine_kernel::model_check::refinement_kernel::{
    read::object_mappings, subject::RefinementSystems,
};
use fsl_engine_kernel::model_check::refinement_liveness::{
    abstract_classes, candidate_lasso_has_fair_run,
};
use fsl_engine_kernel::model_check::refinement_protocol_system::AbstractProtocolSystem;
use fsl_eval::context::EvalContext;
use fsl_eval::fairness::{
    analyze, Analysis, Constraint, EdgeLabel, FairnessError, Graph, Identity, Vertex,
};
#[cfg(test)]
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    check_model_bounds, guard_stop, GuardSite, GuardStop, ModelFinding, ModelSimState, ModelSystem,
    PackedProductDirectory,
};
use fsl_eval::simulation::protocol::{ProtocolRefusal, ProtocolTarget};
use fsl_eval::simulation::{
    ExpansionFailure, InitialStateRefusal, InitialStream, StateKeyError, SubjectSystem,
    TransitionSystem,
};
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::certificate::simulation::vocabulary::ProtocolCandidate;
use fsl_replay_base::certificate::simulation::vocabulary::{
    CertifiedEdge, CertifiedPosition, ConcreteFairness, ConcreteTransition, SimulationCertificate,
};
use fsl_replay_base::certificate::simulation::vocabulary::{ProtocolPathRef, ProtocolTrace, Taken};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, Lasso, ModelStep, RefinementFailure, TemporalCounterexample,
    UndefinedEvaluation, UndefinedLocus,
};
use fsl_replay_base::model_check::outcome::{ModelCheckOutcome, RunStats, UndecidedCause};
use fsl_replay_base::proof_result::assumption_witness::{
    AssumptionIdentity, AssumptionOrigin, AssumptionSelectedMember, AssumptionSide,
    AssumptionTarget, PairedAssumptionPath, PairedAssumptionStep, ProtocolAssumptionReason,
    ProtocolAssumptionWitness, ProtocolClassKey,
};
use fsl_replay_base::proof_result::refinement_values::Undetermined;
use fsl_replay_base::refinement::failure::vocabulary::{StepResult, StepVerdict};
use fsl_replay_base::refinement::outcome::vocabulary::{
    LivenessHalf, RefinementOutcome, SafetyOutcome, SafetyUndecided,
};
use fsl_replay_base::refinement::read::vocabulary::{RefinementRead, RefinementWorld};
use fsl_replay_base::refinement::step::vocabulary::{
    ConcreteStep, ProtocolRelationError, ProtocolStateRelation, RefinementPosition,
};
use fsl_replay_base::refinement::vocabulary::{
    AbstractClass, AbstractInitial, CandidateFairState, CandidateFairStep, CandidateLivenessError,
    ProtocolSystemsRefusal, SubjectRefusal,
};
use fsl_replay_base::result::terminal_data::{IncompleteCause, ModelCheckLimit};
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

use super::check::{not_simulated, widen, BOUND_POSITIONS};
use super::fair_summary::{
    candidate_steps_relation, candidate_stutter_relation, compose_candidate_relations,
    compose_fair_labels, concrete_label_is_fair, idempotent_has_fair_candidate,
    idempotent_has_fair_candidate_in, insert_relation_label, insert_walk_summary, neutral_label,
    CandidateEnables, CandidateRelation, FairLabel, FairMark, FairScope, WalkSummary,
};
use super::fair_walk::{fairness_constraints, FairModel};
use super::graph::{admit_candidate, drive_fifo, CandidateAdmission};
use super::initial::{admit_initial, Refused};
use super::{exec, refusal::fault, FingerprintOptions, ModelCheckRefusal};
use fsl_engine_kernel::engine_kernel::subject::published_item_budget;
use fsl_foundation::budget::Budget;
use fsl_replay_base::model_check::fingerprint::fingerprint;
use fsl_replay_base::model_check::spill::{
    Frontier, Resident, Scratch, SeenSet, SpillStorageError,
};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};

/// One refinement safety run (FR-142 Inputs).
pub struct RefinementCheckRequest<'a> {
    /// The checked refinement (FR-135).
    pub refinement: &'a dyn RefinementRead,
    /// The concrete model, including the model underneath a protocol.
    pub concrete: ModelSubject<'a>,
    /// The package that holds the abstract model: the declaring package, or
    /// a dependency (ADR-020 RM-1).
    pub abstract_package: &'a dyn RefinementWorld,
    /// The abstract subject's initial states: its FR-106 snapshots, or the
    /// mapping's image of the concrete initial states.
    pub abstract_initial: AbstractInitial,
    /// Bindings for the concrete protocol, if selected.
    pub concrete_protocol_binding: Option<ProtocolBindingData>,
    /// Bindings for an abstract protocol subject. The checked clause and static
    /// role declarations remain owned by `abstract_package`. The request selects the
    /// model instance bound to `over`, role models, memory and any bindings
    /// of its symbolic capacities.
    pub abstract_protocol_binding: Option<ProtocolBindingData>,
    /// The search horizon `k`; `None` sets none.
    pub max_depth: Option<usize>,
    /// The run's caller-raisable budgets.
    pub limits: ModelCheckLimits,
    /// Opt-in inexact identity for concrete/product searches (FR-126-AC-33).
    pub fingerprint: Option<super::FingerprintOptions>,
    /// Positive resident frontier and seen-set ceiling.
    pub spill_memory_ceiling_bytes: Option<u64>,
    /// The item's `analysis.retained_bytes` allowance (FR-255 "Retained
    /// bytes"); `None` runs on the published default.
    pub retained: Option<&'a Budget>,
}

pub use fsl_replay_base::refinement::vocabulary::ProtocolBindingData;

/// The protocol operation whose checked contract could not be evaluated,
/// and the contract clause that was undefined.
#[derive(Clone, Copy)]
struct UndeterminedContract<'a> {
    transition: &'a ModelTransition,
    clause: &'a str,
}

/// One product state: the concrete state, the position `check_step` gave it,
/// the step that first reached it (`None` for an initial state) and its
/// breadth-first depth.
struct Node {
    state: ModelSimState,
    key: Vec<u8>,
    position: RefinementPosition,
    depth: usize,
    parent: Option<(usize, ModelStep<ConcreteTransition>)>,
    initial_index: usize,
    /// The edges out of the state, in canonical order, once it is expanded.
    edges: Vec<CertifiedEdge>,
}

/// One candidate-specific edge in the paired concrete/protocol graph. The
/// stored model product edge may admit several protocol candidates; this
/// edge keeps one coherent pre, transition and post triple for fairness.
#[derive(Clone, Eq, PartialEq)]
struct CandidateEdge {
    target: usize,
    concrete: Option<ConcreteTransition>,
    protocol: Option<fsl_eval::simulation::protocol::ProtocolTransition>,
}

/// Source identities carried by one paired transition in the protocol
/// assumption graph. The empty pair is the concrete terminal stutter.
type PairedIdentityKey = (Option<Vec<u8>>, Option<Vec<u8>>);

/// One vertex in the candidate-specific product, retaining the concrete
/// product node and exactly one abstract protocol candidate.
struct CandidateNode {
    product: usize,
    candidate: ProtocolCandidate,
    edges: Vec<CandidateEdge>,
}

/// Abstract operations enabled at one hidden-field candidate state.
struct CandidateEnabled {
    /// Ordinal in this product position's canonical hidden-candidate order.
    ordinal: usize,
    /// Candidate identity: a model state key, or a protocol configuration key.
    key: Vec<u8>,
    protocol: Option<ProtocolCandidate>,
    transitions: Vec<ModelTransition>,
}

type AbstractEnabledRows = (Vec<Vec<ModelTransition>>, Vec<Vec<CandidateEnabled>>);

struct CandidateFairnessContext<'a> {
    path: &'a [RetainedPathEdge],
    enabled: &'a [Vec<CandidateEnabled>],
    classes: &'a [AbstractClass],
    abstract_fairness: &'a [FairnessConstraint],
    numbered: &'a BTreeMap<&'a ModelTransition, Identity>,
    constraints: &'a [Constraint],
}

fn candidate_enables(candidates: &[CandidateEnabled]) -> Vec<CandidateEnables<'_>> {
    candidates
        .iter()
        .map(|candidate| {
            (
                candidate.ordinal,
                candidate.key.as_slice(),
                candidate.transitions.as_slice(),
            )
        })
        .collect()
}

/// One retained lasso edge, as its source product node and canonical edge
/// offset.
type RetainedPathEdge = (usize, usize);

/// The first failing initial state or edge: the node it leaves, the step it
/// takes, and what failed.
struct Failure {
    from: Option<usize>,
    edge: Option<ModelStep<ConcreteTransition>>,
    initial_index: usize,
    failure: RefinementFailure,
    kind: CounterexampleKind,
    failed_image: Option<ModelState>,
}

type ProjectFinding<'a> = dyn FnMut(
        &ModelSystem<'_>,
        &ModelSystem<'_>,
        &TemporalCounterexample<ConcreteTransition>,
        &[ModelState],
        &EvalContext<'_>,
    ) + 'a;

struct Evidence<'a> {
    mode: EvidenceMode,
    project: Option<&'a mut ProjectFinding<'a>>,
}

impl From<EvidenceMode> for Evidence<'_> {
    fn from(mode: EvidenceMode) -> Self {
        Self { mode, project: None }
    }
}

/// Why the run ended before its frontier emptied.
enum End {
    Violated(Box<Failure>),
    Undecided(SafetyUndecided),
    Stopped(Box<StopRecord>),
    Fault(InternalFault),
    Refusal(ModelCheckRefusal),
}

impl From<ModelCheckRefusal> for End {
    fn from(refusal: ModelCheckRefusal) -> Self {
        Self::Refusal(refusal)
    }
}

/// FR-142 and FR-143: decide the safety half of `request`'s refinement and,
/// when `F_A` is non-empty and the safety half holds, its liveness half,
/// polling `cancel` before every expansion and every edge.
///
/// # Errors
///
/// [`ModelCheckRefusal`] when a subject does not admit or a root of either is
/// unbounded, nothing being explored then, and when the liveness half meets
/// an internal fault. A fault of the liveness half is a refusal, not a
/// `Fault` outcome, as FR-126's liveness phase returns it; the safety half
/// and its certificate are discarded with it.
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
pub fn check_refinement(
    request: RefinementCheckRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    super::check::reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)?;
    let result = check_with(request, abstract_classes, None, None, ctx);
    settle_refinement_stop(result, ctx)
}

/// Preserve actual native search setup and key-input events through every refinement exit.
#[implements("FR-621-AC-37")]
#[doc(hidden)]
pub fn check_refinement_with_accounting(
    request: RefinementCheckRequest<'_>,
    evidence_mode: EvidenceMode,
    packing_workspace_bytes: Option<u64>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    check_refinement_accounted(request, evidence_mode.into(), packing_workspace_bytes, accounting, ctx)
}

/// Visit an ordinary exact model safety finding while its original systems
/// and ordered mapped positions are still available.
#[doc(hidden)]
pub fn check_refinement_projecting(
    request: RefinementCheckRequest<'_>,
    evidence_mode: EvidenceMode,
    mut project: impl FnMut(
        &ModelSystem<'_>, &ModelSystem<'_>, &TemporalCounterexample<ConcreteTransition>,
        &[ModelState], &EvalContext<'_>,
    ),
    packing_workspace_bytes: Option<u64>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    check_refinement_accounted(
        request, Evidence { mode: evidence_mode, project: Some(&mut project) },
        packing_workspace_bytes, accounting, ctx,
    )
}

fn check_refinement_accounted(
    request: RefinementCheckRequest<'_>,
    evidence: Evidence<'_>,
    packing_workspace_bytes: Option<u64>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    #[cfg(feature = "test-support")]
    let _observed = fsl_eval::simulation::model::begin_product_observation();
    super::check::reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)?;
    let result = check_with_evidence(
        request,
        abstract_classes,
        evidence,
        packing_workspace_bytes,
        Some(accounting),
        ctx,
    );
    settle_refinement_stop(result, ctx)
}

/// Decide a refinement while recording certificate-transfer handoff evidence.
#[cfg(feature = "engine-probe")]
pub fn check_refinement_with_probe_counters(
    request: RefinementCheckRequest<'_>,
    probe: &super::probe::ModelCheckProbe,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    super::check::reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)?;
    let result = check_with_probe(
        request, abstract_classes, EvidenceMode::Checked.into(), None, None, Some(probe), ctx,
    );
    settle_refinement_stop(result, ctx)
}

/// A stop is never a refusal: a refusal that carries a route stop settles as
/// the safety half's stopped outcome; every other refusal stays one.
fn settle_refinement_stop(
    result: Result<RefinementOutcome, ModelCheckRefusal>,
    ctx: &EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    let Err(refusal) = result else {
        return result;
    };
    match super::check::settle_stop::<ConcreteTransition>(Err(refusal), ctx)? {
        ModelCheckOutcome::Stopped { stop, stats } => Ok(RefinementOutcome {
            safety: SafetyOutcome::Stopped { stop, stats },
            liveness: None,
        }),
        _ => Err(fault("a-settled-refusal-is-a-stop")),
    }
}

/// How the second phase reads the classes of `F_A`: [`abstract_classes`] in
/// production, so a unit test can have the phase meet an internal fault.
type ClassesOf = fn(
    &ModelSystem<'_>,
    &[FairnessConstraint],
    &[ModelTransition],
) -> Result<Vec<AbstractClass>, InternalFault>;

#[implements("FR-126-AC-26", "FR-126-AC-34")]
#[implements("FR-621-AC-37")]
#[implements("FR-630-AC-12", "FR-630-AC-13")]
fn check_with(
    request: RefinementCheckRequest<'_>,
    classes_of: ClassesOf,
    packing_workspace_bytes: Option<u64>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    check_with_evidence(
        request, classes_of, EvidenceMode::Checked.into(), packing_workspace_bytes, accounting, ctx,
    )
}

fn check_with_evidence(
    request: RefinementCheckRequest<'_>,
    classes_of: ClassesOf,
    evidence: Evidence<'_>,
    packing_workspace_bytes: Option<u64>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    #[cfg(feature = "engine-probe")]
    {
        return check_with_probe(
            request,
            classes_of,
            evidence,
            packing_workspace_bytes,
            accounting,
            None,
            ctx,
        );
    }
    #[cfg(not(feature = "engine-probe"))]
    check_with_inner(
        request,
        classes_of,
        evidence,
        packing_workspace_bytes,
        accounting,
        ctx,
    )
}

#[cfg(feature = "engine-probe")]
fn check_with_probe(
    request: RefinementCheckRequest<'_>,
    classes_of: ClassesOf,
    evidence: Evidence<'_>,
    packing_workspace_bytes: Option<u64>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    probe: Option<&super::probe::ModelCheckProbe>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    check_with_inner(
        request,
        classes_of,
        evidence,
        packing_workspace_bytes,
        accounting,
        probe,
        ctx,
    )
}

fn check_with_inner(
    request: RefinementCheckRequest<'_>,
    classes_of: ClassesOf,
    evidence: Evidence<'_>,
    packing_workspace_bytes: Option<u64>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    #[cfg(feature = "engine-probe")] probe: Option<&super::probe::ModelCheckProbe>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    with_source_abstract_world(
        request.refinement,
        &request.concrete.simulation,
        request.abstract_package,
        |world| {
            check_with_world(
                &request,
                world,
                classes_of,
                evidence,
                packing_workspace_bytes,
                accounting,
                #[cfg(feature = "engine-probe")]
                probe,
                ctx,
            )
        },
    )
    .map_err(open_refusal)?
}

#[implements("FR-630-AC-12", "FR-630-AC-13")]
#[implements("FR-126-AC-34")]
#[allow(clippy::too_many_arguments, reason = "Bind evidence policy alongside the selected world")]
fn check_with_world(
    request: &RefinementCheckRequest<'_>,
    abstract_world: &dyn RefinementWorld,
    classes_of: ClassesOf,
    evidence: Evidence<'_>,
    packing_workspace_bytes: Option<u64>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    #[cfg(feature = "engine-probe")] probe: Option<&super::probe::ModelCheckProbe>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    let refinement = request.refinement;
    let max_states = request.limits.limits.max_states;
    let opened = with_bound_systems(
        refinement,
        &request.concrete.simulation,
        abstract_world,
        request.abstract_initial.clone(),
        (
            request.concrete_protocol_binding.as_ref(),
            request.abstract_protocol_binding.as_ref(),
        ),
        (max_states, request.spill_memory_ceiling_bytes),
        ctx,
        |systems, ctx| {
            check_opened(
                request,
                systems,
                classes_of,
                evidence,
                packing_workspace_bytes,
                accounting,
                #[cfg(feature = "engine-probe")]
                probe,
                ctx,
            )
        },
    );
    match opened {
        Ok(outcome) => outcome,
        Err(ProtocolSystemsRefusal::Subject(SubjectRefusal::InitialStateLimit(limit))) => {
            Ok(RefinementOutcome {
                safety: SafetyOutcome::Stopped {
                    stop: ModelCheckLimit::MaxStates.stop_record(widen(limit), None),
                    stats: RunStats::default(),
                },
                liveness: None,
            })
        }
        Err(ProtocolSystemsRefusal::Subject(SubjectRefusal::InitialEncoding)) => {
            Ok(RefinementOutcome {
                safety: SafetyOutcome::Fault {
                    fault: InternalFault::new("refinement-check", "state-encodes"),
                    stats: RunStats::default(),
                },
                liveness: None,
            })
        }
        // FSL FR-630: building the abstract initial states from the mapping
        // stopped on a budget, which settles the run V-7 naming it.
        Err(ProtocolSystemsRefusal::Subject(SubjectRefusal::Stopped(stop))) => {
            #[allow(
                clippy::needless_update,
                reason = "fsl-replay may be built with its test-support counts while this crate is not"
            )]
            let stats = RunStats {
                #[cfg(feature = "test-support")]
                generated_model_initial_states: 0,
                #[cfg(feature = "test-support")]
                constructed_protocol_initial_states: 0,
                product_states: 0,
                product_edges: 0,
                stutter_edges: 0,
                automaton_states: 0,
                depth: 0,
                bound_limited: 0,
                message_bound_limited: 0,
                instance_limited: 0,
                ..RunStats::default()
            };
            let simulation = &request.concrete.simulation;
            let safety = match expansion_end(stop, simulation.limits.expansion.max_candidates, ctx)
            {
                End::Fault(fault) => SafetyOutcome::Fault { fault, stats },
                End::Stopped(stop) => SafetyOutcome::Stopped { stop: *stop, stats },
                End::Undecided(_) | End::Violated(_) | End::Refusal(_) => {
                    return Err(fault("the-abstract-initial-states-build"));
                }
            };
            Ok(RefinementOutcome {
                safety,
                liveness: None,
            })
        }
        Err(refusal) => Err(open_refusal(refusal)),
    }
}

#[implements("FR-630-AC-12", "FR-630-AC-13")]
#[implements("FR-137-AC-3", "FR-136-AC-15")]
#[implements("FR-126-AC-26", "FR-126-AC-34", "FR-126-AC-35")]
#[allow(clippy::too_many_arguments, reason = "Bind evidence policy alongside the admitted systems")]
fn check_opened(
    request: &RefinementCheckRequest<'_>,
    systems: RefinementSystems<'_>,
    classes_of: ClassesOf,
    mut evidence: Evidence<'_>,
    packing_workspace_bytes: Option<u64>,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    #[cfg(feature = "engine-probe")] probe: Option<&super::probe::ModelCheckProbe>,
    ctx: &mut EvalContext<'_>,
) -> Result<RefinementOutcome, ModelCheckRefusal> {
    let refinement = request.refinement;
    let protocol_system = systems.abstract_protocol.as_ref();
    let RefinementSystems {
        concrete,
        abstract_system,
        ..
    } = systems;
    let simulation = &request.concrete.simulation;
    check_model_bounds(&concrete, BOUND_POSITIONS, ctx).map_err(not_simulated)?;
    check_model_bounds(&abstract_system, BOUND_POSITIONS, ctx).map_err(not_simulated)?;
    if let Some(accounting) = accounting.as_deref_mut() {
        fsl_engine_kernel::analyze::accounting::update(accounting, |core| {
            if let Some(options) = request.fingerprint {
                core.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 0)?;
            }
            if let Some(bytes) = request.spill_memory_ceiling_bytes {
                core.set_spill_memory_ceiling(bytes)?;
            }
            Ok(())
        });
    }
    let constraints: Vec<_> = concrete_operation_fairness(refinement).cloned().collect();
    let fairness = match &systems.concrete_protocol {
        Some(protocol) => protocol
            .fairness_set(&constraints)
            .map_err(|_| fault("concrete-protocol-fairness-resolves"))?
            .into_iter()
            .map(ConcreteFairness::Protocol)
            .collect(),
        None => constraints
            .into_iter()
            .map(ConcreteFairness::Model)
            .collect(),
    };
    let mut run = Run {
        fairness,
        accounting,
        refinement,
        concrete: &concrete,
        concrete_protocol: systems.concrete_protocol.as_ref(),
        abstract_system: &abstract_system,
        abstract_protocol: protocol_system,
        limits: request.limits,
        max_depth: request.max_depth,
        fingerprint: request.fingerprint,
        spill_memory_ceiling_bytes: request.spill_memory_ceiling_bytes,
        fingerprint_key_inputs: 0,
        max_candidates: simulation.limits.expansion.max_candidates,
        retained: request
            .retained
            .cloned()
            .unwrap_or_else(|| published_item_budget(ctx.bounds().cancel())),
        nodes: Vec::new(),
        packing: packing_workspace_bytes
            .filter(|_| {
                request.spill_memory_ceiling_bytes.is_none()
                    && request.fingerprint.is_none()
                    && systems.concrete_protocol.is_none()
                    && protocol_system.is_none()
            })
            .map(|bytes| usize::try_from(bytes).unwrap_or(usize::MAX))
            .and_then(|bytes| bytes.checked_sub(size_of::<Option<RefinementPacking>>()))
            .map(|bytes| RefinementPacking {
                bytes,
                retained: None,
            }),
        known: SeenSet::new(),
        resident: Resident::new(request.spill_memory_ceiling_bytes),
        queue: Frontier::new(request.spill_memory_ceiling_bytes),
        scratch: None,
        initial_positions: Vec::new(),
        transitions: 0,
        edges: 0,
        horizon_cut: false,
        classes_of,
    };
    let distinct = std::cell::Cell::new(0);
    let mut states = match run.concrete_protocol {
        Some(system) => Roots::Protocol(system.initial()),
        None => Roots::Model(concrete.initial_for_search(
            request.limits.limits.max_states,
            None,
            None,
            request.spill_memory_ceiling_bytes.map(|_| &distinct),
        )),
    };
    let first = states.next(ctx);
    let mut certificate_positions = None;
    let mut certificate_stats = None;
    let mut safety = if let Some(first) = first {
        let explored = match request.spill_memory_ceiling_bytes {
            Some(bytes) if !Resident::fits(&run.resident, 0) => {
                Err(Run::stopped(ModelCheckLimit::SpillMemoryBytes, bytes))
            }
            _ => run.explore((Some(first), states), &distinct, ctx),
        };
        let cleanup = run.close_spill();
        if !matches!(
            explored,
            Err(End::Refusal(ModelCheckRefusal::SpillStorage(_)))
        ) {
            cleanup.map_err(ModelCheckRefusal::SpillStorage)?;
        }
        match explored {
            Ok(()) if run.horizon_cut => SafetyOutcome::BoundReached {
                depth: widen(run.max_depth.unwrap_or(0)),
                stats: run.stats(),
            },
            Ok(()) if run.abstract_protocol.is_some() => match run.protocol_divergence(ctx) {
                Ok(Some(counterexample)) => SafetyOutcome::Violated {
                    counterexample: Box::new(counterexample),
                    stats: run.stats(),
                },
                Ok(None) => match run.protocol_assumption_strengthening(ctx) {
                    Ok(()) if run.fingerprint.is_some() => run.fingerprint_complete(),
                    Ok(()) => SafetyOutcome::HoldsUncertified { stats: run.stats() },
                    Err(End::Stopped(stop)) => SafetyOutcome::Stopped {
                        stop: *stop,
                        stats: run.stats(),
                    },
                    Err(End::Fault(fault)) => SafetyOutcome::Fault {
                        fault,
                        stats: run.stats(),
                    },
                    Err(End::Undecided(cause)) => SafetyOutcome::Undecided {
                        cause,
                        stats: run.stats(),
                    },
                    Err(End::Refusal(refusal)) => return Err(refusal),
                    Err(End::Violated(failure)) => SafetyOutcome::Violated {
                        counterexample: Box::new(run.counterexample(*failure)),
                        stats: run.stats(),
                    },
                },
                Err(End::Stopped(stop)) => SafetyOutcome::Stopped {
                    stop: *stop,
                    stats: run.stats(),
                },
                Err(End::Fault(fault)) => SafetyOutcome::Fault {
                    fault,
                    stats: run.stats(),
                },
                Err(End::Undecided(cause)) => SafetyOutcome::Undecided {
                    cause,
                    stats: run.stats(),
                },
                Err(End::Refusal(refusal)) => return Err(refusal),
                Err(End::Violated(failure)) => SafetyOutcome::Violated {
                    counterexample: Box::new(run.counterexample(*failure)),
                    stats: run.stats(),
                },
            },
            Ok(()) if run.fingerprint.is_some() => run.fingerprint_complete(),
            Ok(()) if !evidence.mode.is_checked() => {
                SafetyOutcome::HoldsUncertified { stats: run.stats() }
            }
            Ok(()) => match run.certificate_positions(ctx) {
                Ok(positions) => {
                    certificate_stats = Some(run.stats());
                    certificate_positions = Some(positions);
                    SafetyOutcome::HoldsUncertified { stats: run.stats() }
                }
                Err(end) => run.ended(end)?,
            },
            Err(End::Refusal(refusal)) => return Err(refusal),
            Err(End::Undecided(cause)) => SafetyOutcome::Undecided {
                cause,
                stats: run.stats(),
            },
            Err(End::Stopped(stop)) => SafetyOutcome::Stopped {
                stop: *stop,
                stats: run.stats(),
            },
            Err(End::Fault(fault)) => SafetyOutcome::Fault {
                fault,
                stats: run.stats(),
            },
            Err(End::Violated(failure)) => {
                let ordinary_exact = !evidence.mode.is_checked()
                    && run.fingerprint.is_none()
                    && run.concrete_protocol.is_none()
                    && run.abstract_protocol.is_none();
                let project = evidence.project.take().filter(|_| ordinary_exact);
                let (counterexample, mapped) = run.safety_finding(*failure, project.is_some());
                if let (Some(project), Some(mapped)) = (project, mapped) {
                    project(run.concrete, run.abstract_system, &counterexample, &mapped, ctx);
                }
                SafetyOutcome::Violated {
                    counterexample: Box::new(counterexample),
                    stats: run.stats(),
                }
            }
        }
    } else {
        SafetyOutcome::Undecided {
            cause: SafetyUndecided::NoInitialState,
            stats: run.stats(),
        }
    };
    let liveness = if abstract_operation_fairness(refinement).next().is_none() {
        None
    } else if matches!(
        safety,
        SafetyOutcome::Holds { .. } | SafetyOutcome::HoldsUncertified { .. }
    ) {
        Some(LivenessHalf::Checked(run.liveness(ctx)?))
    } else {
        None
    };
    if let Some(positions) = certificate_positions {
        let assemble = || run.certificate(positions);
        #[cfg(feature = "engine-probe")]
        let certificate = if let Some(probe) = probe {
            #[cfg(feature = "handoff-allocation")]
            let (certificate, peak_net_live_bytes, output_capacity_slots) = {
                let (certificate, peak) = super::probe::measure_handoff(assemble);
                let output_capacity_slots = simulation_certificate_vec_capacity_slots(&certificate);
                (certificate, Some(peak), output_capacity_slots)
            };
            #[cfg(not(feature = "handoff-allocation"))]
            let (certificate, peak_net_live_bytes, output_capacity_slots) = {
                let certificate = assemble();
                let output_capacity_slots = simulation_certificate_vec_capacity_slots(&certificate);
                (certificate, None, output_capacity_slots)
            };
            probe.refinement_certificate_transfer(
                peak_net_live_bytes,
                run.nodes.capacity(),
                output_capacity_slots,
            );
            certificate
        } else {
            assemble()
        };
        #[cfg(not(feature = "engine-probe"))]
        let certificate = assemble();
        safety = SafetyOutcome::Holds {
            certificate: Box::new(certificate),
            stats: certificate_stats.expect("certificate positions retain their run statistics"),
        };
    }
    Ok(RefinementOutcome { safety, liveness })
}

#[cfg(feature = "engine-probe")]
fn simulation_certificate_vec_capacity_slots(certificate: &SimulationCertificate) -> usize {
    certificate
        .positions
        .capacity()
        .saturating_add(certificate.initial.capacity())
        .saturating_add(certificate.successors.capacity())
        .saturating_add(
            certificate
                .successors
                .iter()
                .map(Vec::capacity)
                .fold(0, usize::saturating_add),
        )
}

/// The state key bytes of a protocol `candidate`: an encoding refusal is the
/// broken invariant `invariant`, and a carried stop is the run's stop.
fn candidate_key(
    protocol: &AbstractProtocolSystem<'_>,
    candidate: &ProtocolCandidate,
    ctx: &EvalContext<'_>,
    invariant: &'static str,
) -> Result<Vec<u8>, End> {
    protocol
        .state_key(candidate, ctx)
        .map(|(key, _)| key)
        .map_err(|error| key_end(error, ctx, invariant))
}

/// A state key `error` of a helper whose broken invariant is a refusal:
/// an encoding refusal is the fault `invariant`, and a carried stop is the
/// run's stop.
fn refused_key(error: StateKeyError, ctx: &EvalContext<'_>, invariant: &'static str) -> End {
    match error {
        StateKeyError::Encoding(_) => fault(invariant).into(),
        StateKeyError::Stopped(stop) => kernel_end(stop, ctx, invariant),
        StateKeyError::NotAStop(stop) => {
            expansion_end(super::liveness::non_stop_expansion(stop), 0, ctx)
        }
    }
}

/// A copy of a product step. Every step of the untimed refinement product is
/// built with no delay, so the copy is exact.
fn untimed_step(step: &ModelStep<ConcreteTransition>) -> ModelStep<ConcreteTransition> {
    ModelStep {
        transition: step.transition.clone(),
        post_state: step.post_state.clone(),
        delay: None,
    }
}

/// The concrete initial states, from the concrete protocol or the model.
enum Roots<'s> {
    Protocol(Box<dyn InitialStream<ProtocolCandidate, ProtocolRefusal> + 's>),
    Model(Box<dyn InitialStream<ModelSimState, InitialStateRefusal> + 's>),
}

impl Roots<'_> {
    fn next(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<ConcreteState, InitialStateRefusal>> {
        match self {
            Self::Protocol(stream) => stream.next_with(ctx).map(|candidate| {
                candidate
                    .map(|candidate| ConcreteState::Protocol(Box::new(candidate)))
                    .map_err(InitialStateRefusal::Construction)
            }),
            Self::Model(stream) => stream
                .next_with(ctx)
                .map(|state| state.map(|state| ConcreteState::Model(Box::new(state)))),
        }
    }
}

/// An expansion stop: a named budget settles V-7 naming it, a carried route
/// stop settles as its own record, a broken invariant is a fault.
fn expansion_end(stop: ExpansionFailure, max_candidates: u64, ctx: &EvalContext<'_>) -> End {
    match super::check::expansion_stopped(stop, ctx, max_candidates) {
        Err(refusal) => End::Refusal(refusal),
        Ok(Some(stop)) => End::Stopped(Box::new(stop)),
        Ok(None) => End::Fault(InternalFault::new("refinement-check", "model-expansion")),
    }
}

/// A kernel stop of the route, settled as the run's stopped end; a stop the
/// route cannot record is the broken invariant `invariant`.
fn kernel_end(stop: StopRecord, _ctx: &EvalContext<'_>, _invariant: &'static str) -> End {
    End::Stopped(Box::new(stop))
}

/// A state key `error`: an encoding refusal is the broken invariant
/// `invariant`, and a carried stop is the run's stop.
fn key_end(error: StateKeyError, ctx: &EvalContext<'_>, invariant: &'static str) -> End {
    match error {
        StateKeyError::Encoding(_) => End::Fault(InternalFault::new("refinement-check", invariant)),
        StateKeyError::Stopped(stop) => kernel_end(stop, ctx, invariant),
        StateKeyError::NotAStop(stop) => {
            expansion_end(super::liveness::non_stop_expansion(stop), 0, ctx)
        }
    }
}

/// The refusal an abstract system that does not open gives.
fn open_refusal(refusal: ProtocolSystemsRefusal) -> ModelCheckRefusal {
    match refusal {
        ProtocolSystemsRefusal::Subject(SubjectRefusal::Admission(failure)) => {
            ModelCheckRefusal::Admission(failure)
        }
        ProtocolSystemsRefusal::Subject(SubjectRefusal::ProtocolSubject) => {
            ModelCheckRefusal::ConcreteProtocolMismatch
        }
        ProtocolSystemsRefusal::Subject(SubjectRefusal::NoModels | SubjectRefusal::NoUniverse) => {
            fault("the-subjects-of-a-refinement-open")
        }
        ProtocolSystemsRefusal::Subject(SubjectRefusal::ProtocolAbstractSide) => {
            ModelCheckRefusal::ProtocolAbstractSide
        }
        ProtocolSystemsRefusal::Capacity(refusal) => {
            ModelCheckRefusal::Protocol(ProtocolRefusal::Capacity(refusal))
        }
        ProtocolSystemsRefusal::Protocol(refusal) => ModelCheckRefusal::Protocol(refusal),
        refusal @ (ProtocolSystemsRefusal::Package(_)
        | ProtocolSystemsRefusal::BudgetUnavailable) => {
            ModelCheckRefusal::RefinementSubject(Box::new(refusal))
        }
        ProtocolSystemsRefusal::UnboundCapacity(names) => ModelCheckRefusal::UnboundCapacity(names),
        ProtocolSystemsRefusal::Subject(SubjectRefusal::Stopped(_)) => {
            fault("the-abstract-initial-states-stop-before-they-refuse")
        }
        ProtocolSystemsRefusal::Subject(SubjectRefusal::InitialStateLimit(_)) => {
            fault("mapped-initial-state-limit-stops-before-it-refuses")
        }
        ProtocolSystemsRefusal::Subject(SubjectRefusal::InitialEncoding) => {
            ModelCheckRefusal::Fault(InternalFault::new("refinement-check", "state-encodes"))
        }
        ProtocolSystemsRefusal::Subject(SubjectRefusal::InitialConstruction(refusal)) => {
            ModelCheckRefusal::Protocol(refusal)
        }
    }
}

type ConcreteExpansion = (
    fsl_eval::simulation::Expansion<ConcreteTransition, ConcreteState, ModelFinding>,
    Option<fsl_eval::simulation::model::TerminalClass>,
);

enum ConcreteState {
    Model(Box<ModelSimState>),
    Protocol(Box<ProtocolCandidate>),
}

impl ConcreteState {
    fn split(self) -> (ModelSimState, Option<ProtocolCandidate>) {
        match self {
            Self::Model(state) => (*state, None),
            Self::Protocol(candidate) => {
                let model = match candidate.as_ref() {
                    ProtocolCandidate::Sc(state) => state.model(),
                    ProtocolCandidate::Tso(state) => state.model(),
                    ProtocolCandidate::Ra(state) => state.model(),
                };
                (model.clone(), Some(*candidate))
            }
        }
    }
}

struct Run<'r, 'a> {
    fairness: Vec<ConcreteFairness>,
    accounting: Option<&'r mut Result<ItemAccounting, AccountingError>>,
    refinement: &'r dyn RefinementRead,
    concrete: &'r ModelSystem<'a>,
    abstract_system: &'r ModelSystem<'a>,
    concrete_protocol: Option<&'r AbstractProtocolSystem<'a>>,
    abstract_protocol: Option<&'r AbstractProtocolSystem<'a>>,
    limits: ModelCheckLimits,
    max_depth: Option<usize>,
    max_candidates: u64,
    /// The item's `analysis.retained_bytes` allowance.
    retained: Budget,
    nodes: Vec<Node>,
    packing: Option<RefinementPacking>,
    /// Each product state's index by its key: the concrete state's key
    /// bytes, its history values' key and its candidates' sorted state
    /// keys.
    known: SeenSet,
    resident: Resident,
    fingerprint: Option<FingerprintOptions>,
    spill_memory_ceiling_bytes: Option<u64>,
    fingerprint_key_inputs: u64,
    queue: Frontier,
    scratch: Option<Scratch>,
    /// The position of each concrete initial state, in the subject's order.
    initial_positions: Vec<usize>,
    /// FR-101's `max_transitions` count: every concrete edge explored and
    /// every abstract transition `check_step` judged or expanded.
    transitions: usize,
    /// The concrete edges explored.
    edges: usize,
    horizon_cut: bool,
    classes_of: ClassesOf,
}

/// The first ordinary node is a donor for one retained directory. Both
/// nodes are live until the phase ends, including during terminal stutter.
struct RefinementPacking {
    bytes: usize,
    retained: Option<(usize, PackedProductDirectory)>,
}

impl Run<'_, '_> {
    #[implements("FR-101-AC-22")]
    fn with_concrete_state<R>(
        &mut self,
        at: usize,
        use_state: impl FnOnce(&ModelSimState) -> R,
    ) -> R {
        if let Some((packed_at, directory)) = self
            .packing
            .as_mut()
            .and_then(|packing| packing.retained.as_mut())
        {
            if *packed_at == at {
                let (first, rest) = self.nodes.split_at_mut(1);
                return self.concrete.with_restored_product_state(
                    &mut rest[at - 1].state,
                    &mut first[0].state,
                    directory,
                    use_state,
                );
            }
        }
        #[cfg(feature = "test-support")]
        fsl_eval::simulation::model::record_native_product_state(&self.nodes[at].state);
        use_state(&self.nodes[at].state)
    }

    #[implements("FR-141-AC-18")]
    fn concrete_key(&self, state: &ConcreteState, ctx: &EvalContext<'_>) -> Result<Vec<u8>, End> {
        let (key, _) = match state {
            ConcreteState::Model(state) => {
                self.concrete
                    .state_key(state, IdentityLimits::default(), ctx)
            }
            ConcreteState::Protocol(state) => self
                .concrete_protocol
                .ok_or_else(|| fault("protocol-position-has-a-system"))?
                .state_key(state, ctx),
        }
        .map_err(|error| key_end(error, ctx, "state-encodes"))?;
        Ok(key)
    }

    #[implements("FR-141-AC-18")]
    fn concrete_transition_key(
        &self,
        transition: &ConcreteTransition,
    ) -> Result<Vec<u8>, fsl_foundation::diagnostic::EncodingRefusal> {
        match transition {
            ConcreteTransition::Model(transition) => self.concrete.transition_key(transition),
            ConcreteTransition::Protocol(transition) => self
                .concrete_protocol
                .ok_or_else(|| {
                    fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(
                        "protocol transition requires a bound system".to_owned(),
                    )
                })?
                .transition_key(transition),
        }
    }

    #[implements("FR-141-AC-18")]
    fn concrete_expansion(
        &mut self,
        at: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConcreteExpansion, End> {
        use fsl_eval::simulation::Expansion;
        let node = &self.nodes[at];
        if let Some(system) = self.concrete_protocol {
            let candidate = node
                .position
                .concrete_protocol
                .as_ref()
                .ok_or_else(|| fault("protocol-node-retains-configuration"))?;
            let ((expansion, terminal), cut) = system
                .successors_cut_and_terminal(candidate, ctx)
                .map_err(|stop| self.expansion_stop(stop, ctx))?
                .ok_or_else(|| fault("protocol-configuration-matches-memory"))?;
            if cut.instances || cut.messages || cut.memory {
                return Err(End::Undecided(SafetyUndecided::Undetermined(
                    Undetermined::UndecidedSuccessor,
                )));
            }
            return Ok((
                Expansion {
                    findings: expansion.findings,
                    successors: expansion
                        .successors
                        .into_iter()
                        .map(|(step, post)| {
                            (
                                ConcreteTransition::Protocol(Box::new(step)),
                                ConcreteState::Protocol(Box::new(post)),
                            )
                        })
                        .collect(),
                },
                Some(terminal),
            ));
        }
        let concrete = self.concrete;
        let expansion = self
            .with_concrete_state(at, |state| {
                #[cfg(feature = "test-support")]
                fsl_eval::simulation::model::record_product_boundary(
                    fsl_eval::simulation::model::ProductRouteBoundary::BeforeExpansion(at),
                );
                concrete.successors(state, ctx)
            })
            .map_err(|stop| self.expansion_stop(stop, ctx))?;
        Ok((
            Expansion {
                findings: expansion.findings,
                successors: expansion
                    .successors
                    .into_iter()
                    .map(|(step, post)| {
                        (
                            ConcreteTransition::Model(step),
                            ConcreteState::Model(Box::new(post)),
                        )
                    })
                    .collect(),
            },
            None,
        ))
    }

    fn close_spill(&mut self) -> Result<(), SpillStorageError> {
        self.known
            .close()
            .and(self.queue.close())
            .and(self.scratch.as_mut().map_or(Ok(()), Scratch::remove))
    }

    /// Reconstruct the candidate-specific graph retained by the set-valued
    /// refinement product. `Taken::Protocol` is intentionally a union at the
    /// step API; pairing each transition with its admitted pre/post candidate
    /// here avoids combining incompatible abstract paths in fairness checks.
    fn candidate_graph(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(Vec<CandidateNode>, Vec<usize>), End> {
        let Some(protocol) = self.abstract_protocol else {
            return Err(End::Fault(InternalFault::new(
                "refinement-check",
                "candidate-graph-requires-protocol",
            )));
        };
        let mut candidates = Vec::<(usize, ProtocolCandidate, Vec<u8>, bool)>::new();
        let mut by_product_key = BTreeMap::<(usize, Vec<u8>), usize>::new();
        for (product, node) in self.nodes.iter().enumerate() {
            for candidate in &node.position.abstract_protocol_states {
                let key = candidate_key(protocol, candidate, ctx, "protocol-candidate-state-key")?;
                let pair = (product, key.clone());
                if by_product_key.contains_key(&pair) {
                    continue;
                }
                let index = candidates.len();
                by_product_key.insert(pair, index);
                candidates.push((product, candidate.clone(), key, true));
            }
        }
        // Retain the protocol-only internal closure candidates between a
        // paired concrete transition and its endpoint. These intermediate
        // states carry fairness classes such as the selected TSO flush.
        for (product, node) in self.nodes.iter().enumerate() {
            for edge in &node.edges {
                let target_product = usize::try_from(edge.post).map_err(|_| {
                    End::Fault(InternalFault::new(
                        "refinement-check",
                        "candidate-product-edge-target",
                    ))
                })?;
                let mut seen_path_nodes = BTreeSet::<usize>::new();
                let mut retain_trace = |trace: &ProtocolTrace| -> Result<(), End> {
                    let start_pair = (product, trace.start_key.clone());
                    if !by_product_key.contains_key(&start_pair) {
                        return Err(End::Fault(InternalFault::new(
                            "refinement-check",
                            "protocol-trace-start-is-a-candidate",
                        )));
                    }
                    for (candidate, key) in trace.candidates.iter().zip(&trace.candidate_keys) {
                        let pair = (target_product, key.clone());
                        if let Some(index) = by_product_key.get(&pair).copied() {
                            candidates[index].3 = true;
                            continue;
                        }
                        let index = candidates.len();
                        by_product_key.insert(pair, index);
                        candidates.push((target_product, candidate.clone(), key.clone(), false));
                    }
                    Ok(())
                };
                match &edge.taken {
                    Taken::ProtocolTraces(traces) => {
                        for trace in traces {
                            retain_trace(trace)?;
                        }
                    }
                    Taken::ProtocolPathRefs(paths) => {
                        for path in paths {
                            let start_pair = (product, path.seed.start_key.clone());
                            if !by_product_key.contains_key(&start_pair) {
                                return Err(End::Fault(InternalFault::new(
                                    "refinement-check",
                                    "protocol-trace-start-is-a-candidate",
                                )));
                            }
                            for (candidate, key) in
                                path.seed.candidates.iter().zip(&path.seed.candidate_keys)
                            {
                                let pair = (target_product, key.clone());
                                if let Some(index) = by_product_key.get(&pair).copied() {
                                    candidates[index].3 = true;
                                    continue;
                                }
                                let index = candidates.len();
                                by_product_key.insert(pair, index);
                                candidates.push((
                                    target_product,
                                    candidate.clone(),
                                    key.clone(),
                                    false,
                                ));
                            }
                            let mut node = path.tail.as_deref();
                            while let Some(current) = node {
                                let identity = current as *const _ as usize;
                                if !seen_path_nodes.insert(identity) {
                                    break;
                                }
                                let pair = (target_product, current.candidate_key.clone());
                                if let Some(index) = by_product_key.get(&pair).copied() {
                                    candidates[index].3 = true;
                                } else {
                                    let index = candidates.len();
                                    by_product_key.insert(pair, index);
                                    candidates.push((
                                        target_product,
                                        current.candidate.as_ref().clone(),
                                        current.candidate_key.clone(),
                                        false,
                                    ));
                                }
                                node = current.previous.as_deref();
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut graph = candidates
            .iter()
            .map(|(product, candidate, _, _)| CandidateNode {
                product: *product,
                candidate: candidate.clone(),
                edges: Vec::new(),
            })
            .collect::<Vec<_>>();
        for (source, (product, candidate, _, endpoint)) in candidates.iter().enumerate() {
            Self::poll(ctx)?;
            if !endpoint {
                continue;
            }
            let Some(node) = self.nodes.get(*product) else {
                return Err(End::Fault(InternalFault::new(
                    "refinement-check",
                    "candidate-product-node-exists",
                )));
            };
            for edge in &node.edges {
                let target_product = usize::try_from(edge.post).map_err(|_| {
                    End::Fault(InternalFault::new(
                        "refinement-check",
                        "candidate-product-edge-target",
                    ))
                })?;
                let target_keys = self
                    .nodes
                    .get(target_product)
                    .ok_or_else(|| {
                        End::Fault(InternalFault::new(
                            "refinement-check",
                            "candidate-product-edge-target-exists",
                        ))
                    })?
                    .position
                    .abstract_protocol_states
                    .iter()
                    .map(|candidate| {
                        candidate_key(protocol, candidate, ctx, "protocol-candidate-state-key")
                    })
                    .collect::<Result<BTreeSet<_>, _>>()?;
                match &edge.taken {
                    Taken::Failing => {
                        return Err(End::Fault(InternalFault::new(
                            "refinement-check",
                            "a-model-edge-is-never-failing",
                        )));
                    }
                    Taken::Stutter => {
                        let key = candidate_key(
                            protocol,
                            candidate,
                            ctx,
                            "protocol-candidate-state-key",
                        )?;
                        if target_keys.contains(&key) {
                            if let Some(target) = by_product_key.get(&(target_product, key)) {
                                graph[source].edges.push(CandidateEdge {
                                    target: *target,
                                    concrete: edge.transition.clone(),
                                    protocol: None,
                                });
                            }
                        }
                    }
                    Taken::Protocol(accepted) => {
                        let accepted = accepted
                            .iter()
                            .filter_map(|transition| protocol.transition_key(transition).ok())
                            .collect::<BTreeSet<_>>();
                        let expansion = protocol
                            .successors(candidate, ctx)
                            .map_err(|stop| expansion_end(stop, self.max_candidates, ctx))?;
                        self.transitions =
                            self.transitions.saturating_add(expansion.successors.len());
                        if self.transitions > self.limits.limits.max_transitions {
                            return Err(Self::stopped(
                                ModelCheckLimit::MaxTransitions,
                                widen(self.limits.limits.max_transitions),
                            ));
                        }
                        for (transition, post_candidate) in expansion.successors {
                            let transition_key =
                                protocol.transition_key(&transition).map_err(|_| {
                                    End::Fault(InternalFault::new(
                                        "refinement-check",
                                        "protocol-transition-key",
                                    ))
                                })?;
                            if !accepted.contains(&transition_key) {
                                continue;
                            }
                            let post_key = candidate_key(
                                protocol,
                                &post_candidate,
                                ctx,
                                "protocol-candidate-state-key",
                            )?;
                            if !target_keys.contains(&post_key) {
                                continue;
                            }
                            let Some(target) = by_product_key.get(&(target_product, post_key))
                            else {
                                continue;
                            };
                            graph[source].edges.push(CandidateEdge {
                                target: *target,
                                concrete: edge.transition.clone(),
                                protocol: Some(transition),
                            });
                        }
                    }
                    Taken::ProtocolTraces(traces) => {
                        for trace in traces {
                            let source_key = candidate_key(
                                protocol,
                                &trace.start,
                                ctx,
                                "protocol-trace-start-key",
                            )?;
                            if source_key
                                != candidate_key(
                                    protocol,
                                    candidate,
                                    ctx,
                                    "protocol-candidate-state-key",
                                )?
                            {
                                continue;
                            }
                            let mut from = source;
                            for (index, (transition, post_candidate)) in
                                trace.transitions.iter().zip(&trace.candidates).enumerate()
                            {
                                let post_key =
                                    trace.candidate_keys.get(index).ok_or_else(|| {
                                        End::Fault(InternalFault::new(
                                            "refinement-check",
                                            "protocol-trace-state-key-exists",
                                        ))
                                    })?;
                                let Some(to) = by_product_key
                                    .get(&(target_product, post_key.clone()))
                                    .copied()
                                else {
                                    return Err(End::Fault(InternalFault::new(
                                        "refinement-check",
                                        "protocol-trace-candidate-exists",
                                    )));
                                };
                                let candidate_edge = CandidateEdge {
                                    target: to,
                                    concrete: (index == 0)
                                        .then(|| edge.transition.clone())
                                        .flatten(),
                                    protocol: Some(transition.clone()),
                                };
                                if !graph[from].edges.contains(&candidate_edge) {
                                    graph[from].edges.push(candidate_edge);
                                }
                                from = to;
                                let _ = post_candidate;
                            }
                        }
                    }
                    Taken::ProtocolPathRefs(paths) => {
                        let start_key = candidate_key(
                            protocol,
                            candidate,
                            ctx,
                            "protocol-candidate-state-key",
                        )?;
                        let mut seen_path_nodes = BTreeSet::<usize>::new();
                        for path in paths.iter().filter(|path| path.seed.start_key == start_key) {
                            let mut from = source;
                            for (index, transition) in path.seed.transitions.iter().enumerate() {
                                let post_key =
                                    path.seed.candidate_keys.get(index).ok_or_else(|| {
                                        End::Fault(InternalFault::new(
                                            "refinement-check",
                                            "protocol-trace-state-key-exists",
                                        ))
                                    })?;
                                let to = by_product_key
                                    .get(&(target_product, post_key.clone()))
                                    .copied()
                                    .ok_or_else(|| {
                                        End::Fault(InternalFault::new(
                                            "refinement-check",
                                            "protocol-trace-candidate-exists",
                                        ))
                                    })?;
                                let candidate_edge = CandidateEdge {
                                    target: to,
                                    concrete: (index == 0)
                                        .then(|| edge.transition.clone())
                                        .flatten(),
                                    protocol: Some(transition.clone()),
                                };
                                if !graph[from].edges.contains(&candidate_edge) {
                                    graph[from].edges.push(candidate_edge);
                                }
                                from = to;
                            }
                            let seed_key = path
                                .seed
                                .candidate_keys
                                .last()
                                .unwrap_or(&path.seed.start_key);
                            let mut node = path.tail.as_deref();
                            while let Some(current) = node {
                                let identity = current as *const _ as usize;
                                if !seen_path_nodes.insert(identity) {
                                    break;
                                }
                                let from_key = current
                                    .previous
                                    .as_deref()
                                    .map_or(seed_key, |previous| &previous.candidate_key);
                                let from = by_product_key
                                    .get(&(target_product, from_key.clone()))
                                    .copied()
                                    .ok_or_else(|| {
                                        End::Fault(InternalFault::new(
                                            "refinement-check",
                                            "protocol-trace-predecessor-candidate-exists",
                                        ))
                                    })?;
                                let to = by_product_key
                                    .get(&(target_product, current.candidate_key.clone()))
                                    .copied()
                                    .ok_or_else(|| {
                                        End::Fault(InternalFault::new(
                                            "refinement-check",
                                            "protocol-trace-candidate-exists",
                                        ))
                                    })?;
                                let candidate_edge = CandidateEdge {
                                    target: to,
                                    concrete: None,
                                    protocol: Some(current.transition.as_ref().clone()),
                                };
                                if !graph[from].edges.contains(&candidate_edge) {
                                    graph[from].edges.push(candidate_edge);
                                }
                                node = current.previous.as_deref();
                            }
                            if path.seed.transitions.is_empty() && path.tail.is_none() {
                                continue;
                            }
                        }
                    }
                    Taken::Abstract(_) | Taken::CandidateSteps(_) => {
                        return Err(End::Fault(InternalFault::new(
                            "refinement-check",
                            "protocol-product-edge-has-protocol-taken",
                        )));
                    }
                }
            }
        }
        let mut initial = Vec::new();
        for product in &self.initial_positions {
            for candidate in &self.nodes[*product].position.abstract_protocol_states {
                let key = candidate_key(protocol, candidate, ctx, "protocol-candidate-state-key")?;
                initial.extend(by_product_key.get(&(*product, key)).copied());
            }
        }
        Ok((graph, initial))
    }

    /// FR-148's fairness-independent observable-divergence check over the
    /// retained safety product.
    fn protocol_divergence(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<TemporalCounterexample<ConcreteTransition>>, End> {
        let Some(protocol) = self.abstract_protocol else {
            return Ok(None);
        };
        self.validate_candidate_graph(ctx)?;
        let internal: BTreeSet<&str> = abstract_internal_names(self.refinement).collect();
        let mut common = Vec::with_capacity(self.nodes.len());
        for (node_index, node) in self.nodes.iter().enumerate() {
            Self::poll(ctx)?;
            let mut each = None::<BTreeSet<String>>;
            let candidates = node.position.abstract_protocol_states.clone();
            for candidate in &candidates {
                let expansion = protocol
                    .successors(candidate, ctx)
                    .map_err(|stop| self.expansion_stop(stop, ctx))?;
                if let Some((transition, clause)) = expansion.findings.iter().find_map(|finding| {
                    let ModelFinding::ContractUndetermined {
                        transition, clause, ..
                    } = finding
                    else {
                        return None;
                    };
                    Some((transition.clone(), clause.clone()))
                }) {
                    if let Some(witness) = self.protocol_contract_undetermined_witness(
                        node_index,
                        candidate,
                        protocol,
                        UndeterminedContract {
                            transition: &transition,
                            clause: &clause,
                        },
                        None,
                        None,
                        ctx,
                    )? {
                        return Err(End::Undecided(
                            SafetyUndecided::ProtocolAssumptionNotEstablished(Box::new(witness)),
                        ));
                    }
                    return Err(End::Undecided(SafetyUndecided::Undetermined(
                        Undetermined::UndecidedSuccessor,
                    )));
                }
                self.transitions = self.transitions.saturating_add(expansion.successors.len());
                for _ in &expansion.successors {
                    if self.transitions > self.limits.limits.max_transitions {
                        return Err(Self::stopped(
                            ModelCheckLimit::MaxTransitions,
                            widen(self.limits.limits.max_transitions),
                        ));
                    }
                }
                let classes: BTreeSet<String> = expansion
                    .successors
                    .iter()
                    .filter_map(|(transition, _)| protocol_transition_class(protocol, transition))
                    .filter(|class| !internal.contains(class.as_str()))
                    .collect();
                each = Some(match each {
                    Some(previous) => previous.intersection(&classes).cloned().collect(),
                    None => classes,
                });
            }
            common.push(each.unwrap_or_default().into_iter().next());
        }
        for start in 0..self.nodes.len() {
            let Some(class) = common[start].clone() else {
                continue;
            };
            let mut queue = VecDeque::<(usize, Vec<(usize, usize)>)>::new();
            let mut seen = BTreeSet::from([start]);
            for (edge_index, edge) in self.nodes[start].edges.iter().enumerate() {
                if edge.taken == Taken::Stutter
                    && usize::try_from(edge.post)
                        .is_ok_and(|target| common.get(target).is_some_and(Option::is_some))
                {
                    let target = usize::try_from(edge.post).map_err(|_| {
                        End::Fault(InternalFault::new(
                            "refinement-check",
                            "protocol-cycle-target",
                        ))
                    })?;
                    if target == start {
                        return self.protocol_divergence_counterexample(start, class);
                    }
                    if seen.insert(target) {
                        queue.push_back((target, vec![(start, edge_index)]));
                    }
                }
            }
            while let Some((at, path)) = queue.pop_front() {
                for (edge_index, edge) in self.nodes[at].edges.iter().enumerate() {
                    let Ok(target) = usize::try_from(edge.post) else {
                        continue;
                    };
                    if edge.taken != Taken::Stutter
                        || common.get(target).is_none_or(Option::is_none)
                    {
                        continue;
                    }
                    let mut next = path.clone();
                    next.push((at, edge_index));
                    if target == start {
                        return self
                            .protocol_divergence_counterexample_with_loop(start, class, next);
                    }
                    if seen.insert(target) {
                        queue.push_back((target, next));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Validate the candidate-specific projection before running protocol
    /// liveness and environment-relation checks. Every retained set-valued
    /// concrete edge must have at least one coherent candidate witness.
    fn validate_candidate_graph(&mut self, ctx: &mut EvalContext<'_>) -> Result<(), End> {
        let (graph, initial) = self.candidate_graph(ctx)?;
        let Some(protocol) = self.abstract_protocol else {
            return Err(End::Fault(InternalFault::new(
                "refinement-check",
                "candidate-graph-requires-protocol",
            )));
        };
        if graph.is_empty() || initial.is_empty() {
            return Err(End::Fault(InternalFault::new(
                "refinement-check",
                "protocol-candidate-graph-has-initials",
            )));
        }
        for candidate in &graph {
            candidate_key(
                protocol,
                &candidate.candidate,
                ctx,
                "candidate-vertex-retains-checked-state",
            )?;
        }
        for (product, node) in self.nodes.iter().enumerate() {
            for retained in &node.edges {
                let target = usize::try_from(retained.post).map_err(|_| {
                    End::Fault(InternalFault::new(
                        "refinement-check",
                        "candidate-edge-target-index",
                    ))
                })?;
                let witnessed = graph
                    .iter()
                    .filter(|candidate| candidate.product == product)
                    .flat_map(|candidate| &candidate.edges)
                    .any(|candidate_edge| {
                        graph
                            .get(candidate_edge.target)
                            .is_some_and(|post| post.product == target)
                            && candidate_edge.concrete == retained.transition
                            && matches!(
                                (&retained.taken, &candidate_edge.protocol),
                                (Taken::Stutter, None)
                                    | (Taken::Protocol(_), Some(_))
                                    | (Taken::ProtocolTraces(_), Some(_))
                                    | (Taken::ProtocolPathRefs(_), Some(_))
                                    | (Taken::CandidateSteps(_), None)
                            )
                    });
                if !witnessed {
                    return Err(End::Fault(InternalFault::new(
                        "refinement-check",
                        "retained-product-edge-has-coherent-candidate-witness",
                    )));
                }
            }
        }
        Ok(())
    }

    /// FR-148's first assumption-relation slice: find a paired lasso that
    /// satisfies the protocol's environment assumptions and violates a
    /// concrete `assume` class. The paired graph retains one candidate per
    /// vertex, so incompatible protocol paths are never unioned.
    fn protocol_assumption_strengthening(&mut self, ctx: &mut EvalContext<'_>) -> Result<(), End> {
        let Some(protocol) = self.abstract_protocol else {
            return Ok(());
        };
        let concrete_fairness: Vec<_> = concrete_operation_fairness(self.refinement)
            .cloned()
            .collect();
        if concrete_fairness.is_empty() {
            return Ok(());
        }
        let protocol_assumptions = protocol
            .assumption_fairness()
            .map_err(|_| fault("the-admitted-protocol-fairness-set-builds"))?;
        let protocol_fairness: Vec<_> = protocol_assumptions
            .iter()
            .map(|assumption| assumption.fairness.clone())
            .collect();

        let (candidates, initial) = self.candidate_graph(ctx)?;
        if candidates.is_empty() || initial.is_empty() {
            return Err(End::Fault(InternalFault::new(
                "refinement-check",
                "protocol-assumption-graph-has-initials",
            )));
        }

        let mut enabled_by_node = Vec::with_capacity(candidates.len());
        let mut pair_keys = BTreeSet::<PairedIdentityKey>::new();
        let mut concrete_by_key = BTreeMap::<Vec<u8>, ConcreteTransition>::new();
        let mut protocol_by_key =
            BTreeMap::<Vec<u8>, fsl_eval::simulation::protocol::ProtocolTransition>::new();
        for node in &candidates {
            let concrete = self.nodes[node.product]
                .edges
                .iter()
                .filter_map(|edge| edge.transition.as_ref())
                .map(|transition| {
                    self.concrete_transition_key(transition)
                        .map(|key| (key, transition.clone()))
                        .map_err(|_| fault("a-concrete-assumption-transition-has-a-key"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let expansion = protocol
                .successors(&node.candidate, ctx)
                .map_err(|stop| self.expansion_stop(stop, ctx))?;
            if let Some((transition, clause)) = expansion.findings.iter().find_map(|finding| {
                let ModelFinding::ContractUndetermined {
                    transition, clause, ..
                } = finding
                else {
                    return None;
                };
                Some((transition.clone(), clause.clone()))
            }) {
                if let Some(witness) = self.protocol_contract_undetermined_witness(
                    node.product,
                    &node.candidate,
                    protocol,
                    UndeterminedContract {
                        transition: &transition,
                        clause: &clause,
                    },
                    None,
                    None,
                    ctx,
                )? {
                    return Err(End::Undecided(
                        SafetyUndecided::ProtocolAssumptionNotEstablished(Box::new(witness)),
                    ));
                }
                return Err(End::Undecided(SafetyUndecided::Undetermined(
                    Undetermined::UndecidedSuccessor,
                )));
            }
            self.transitions = self.transitions.saturating_add(expansion.successors.len());
            if self.transitions > self.limits.limits.max_transitions {
                return Err(Self::stopped(
                    ModelCheckLimit::MaxTransitions,
                    widen(self.limits.limits.max_transitions),
                ));
            }
            let mut protocol_enabled = Vec::with_capacity(expansion.successors.len());
            for (transition, _) in expansion.successors {
                let key = protocol
                    .transition_key(&transition)
                    .map_err(|_| fault("a-protocol-assumption-transition-has-a-key"))?;
                protocol_by_key.insert(key.clone(), transition);
                protocol_enabled.push(key);
            }
            let mut concrete_enabled = Vec::with_capacity(concrete.len());
            for (key, transition) in concrete {
                concrete_by_key.insert(key.clone(), transition);
                concrete_enabled.push(key);
            }
            for key in &concrete_enabled {
                pair_keys.insert((Some(key.clone()), None));
            }
            for key in &protocol_enabled {
                pair_keys.insert((None, Some(key.clone())));
            }
            for edge in &node.edges {
                let concrete_key = edge
                    .concrete
                    .as_ref()
                    .map(|transition| {
                        self.concrete_transition_key(transition)
                            .map_err(|_| fault("a-concrete-assumption-edge-has-a-key"))
                    })
                    .transpose()?;
                let protocol_key = edge
                    .protocol
                    .as_ref()
                    .map(|transition| {
                        protocol
                            .transition_key(transition)
                            .map_err(|_| fault("a-protocol-assumption-edge-has-a-key"))
                    })
                    .transpose()?;
                if concrete_key.is_some() || protocol_key.is_some() {
                    pair_keys.insert((concrete_key, protocol_key));
                }
            }
            enabled_by_node.push((concrete_enabled, protocol_enabled));
        }
        let identities: BTreeMap<_, _> = pair_keys
            .into_iter()
            .enumerate()
            .map(|(index, key)| {
                u64::try_from(index)
                    .map(|number| (key, Identity::new(number)))
                    .map_err(|_| fault("paired-assumption-identities-fit-u64"))
            })
            .collect::<Result<_, _>>()?;
        let source_ids = |concrete: &Option<Vec<u8>>, abstract_: &Option<Vec<u8>>| {
            identities
                .get(&(concrete.clone(), abstract_.clone()))
                .copied()
                .ok_or_else(|| fault("paired-assumption-identity-is-numbered"))
        };
        let mut graph = Graph::new();
        let mut vertices = Vec::with_capacity(candidates.len());
        for (index, node) in candidates.iter().enumerate() {
            let (concrete, abstract_) = &enabled_by_node[index];
            let mut ids = concrete
                .iter()
                .map(|key| source_ids(&Some(key.clone()), &None))
                .chain(
                    abstract_
                        .iter()
                        .map(|key| source_ids(&None, &Some(key.clone()))),
                )
                .collect::<Result<Vec<_>, _>>()?;
            for edge in &node.edges {
                let concrete_key = edge
                    .concrete
                    .as_ref()
                    .map(|transition| {
                        self.concrete_transition_key(transition)
                            .map_err(|_| fault("a-concrete-assumption-edge-has-a-key"))
                    })
                    .transpose()?;
                let protocol_key = edge
                    .protocol
                    .as_ref()
                    .map(|transition| {
                        protocol
                            .transition_key(transition)
                            .map_err(|_| fault("a-protocol-assumption-edge-has-a-key"))
                    })
                    .transpose()?;
                if concrete_key.is_some() || protocol_key.is_some() {
                    ids.push(source_ids(&concrete_key, &protocol_key)?);
                }
            }
            ids.sort_unstable();
            ids.dedup();
            vertices.push(graph.add_vertex(ids));
        }
        for (source, node) in candidates.iter().enumerate() {
            for edge in &node.edges {
                let concrete_key = edge
                    .concrete
                    .as_ref()
                    .map(|transition| {
                        self.concrete_transition_key(transition)
                            .map_err(|_| fault("a-concrete-assumption-edge-has-a-key"))
                    })
                    .transpose()?;
                let protocol_key = edge
                    .protocol
                    .as_ref()
                    .map(|transition| {
                        protocol
                            .transition_key(transition)
                            .map_err(|_| fault("a-protocol-assumption-edge-has-a-key"))
                    })
                    .transpose()?;
                let label = if concrete_key.is_none() && protocol_key.is_none() {
                    EdgeLabel::Stutter
                } else {
                    EdgeLabel::Transition(source_ids(&concrete_key, &protocol_key)?)
                };
                graph
                    .add_edge(vertices[source], vertices[edge.target], label)
                    .map_err(|_| fault("paired-assumption-edge-joins-existing-vertices"))?;
            }
        }

        let protocol_keys: Vec<_> = protocol_by_key.keys().cloned().collect();
        let protocol_transitions: Vec<_> = protocol_keys
            .iter()
            .map(|key| protocol_by_key[key].clone())
            .collect();
        let protocol_source_ids: BTreeMap<_, _> = protocol_keys
            .iter()
            .enumerate()
            .map(|(index, key)| {
                u64::try_from(index)
                    .map(|number| (key.clone(), Identity::new(number)))
                    .map_err(|_| fault("protocol-assumption-identities-fit-u64"))
            })
            .collect::<Result<_, _>>()?;
        let protocol_source_constraints = fsl_eval::simulation::protocol::protocol_constraints(
            &protocol_fairness,
            &protocol_transitions,
            |transition| {
                let key = protocol.transition_key(transition).map_err(|_| {
                    InternalFault::new(
                        "refinement-check",
                        "protocol-assumption-transition-has-a-key",
                    )
                })?;
                protocol_source_ids.get(&key).copied().ok_or_else(|| {
                    InternalFault::new(
                        "refinement-check",
                        "protocol-assumption-transition-is-numbered",
                    )
                })
            },
        )
        .map_err(|_| fault("protocol-assumption-classes-resolve"))?;
        let mut specification_constraints = Vec::new();
        let mut specification_identities = Vec::new();
        for (member_index, source_constraint) in protocol_source_constraints {
            let Some(source) = protocol_assumptions.get(member_index) else {
                return Err(fault("protocol-assumption-class-names-its-member").into());
            };
            let member = &source.fairness;
            let mut taken_members = Vec::new();
            let mut loaded_members = Vec::new();
            let mut selected_class = None;
            for (key, transition) in protocol_keys.iter().zip(&protocol_transitions) {
                let source_identity = protocol_source_ids[key];
                let source_label = EdgeLabel::Transition(source_identity);
                let takes = source_constraint.is_taken_by(source_label);
                let loads = source_constraint.is_owed_by(source_label);
                if !takes && !loads {
                    continue;
                }
                if selected_class.is_none() {
                    selected_class = member.class_of(transition);
                }
                for ((_, paired_protocol), paired_identity) in &identities {
                    if paired_protocol.as_ref() == Some(key) {
                        if takes {
                            taken_members.push(*paired_identity);
                        }
                        if loads {
                            loaded_members.push(*paired_identity);
                        }
                    }
                }
            }
            let resolved = match source_constraint.obligation() {
                fsl_eval::fairness::Obligation::Enablement(_) => {
                    fsl_eval::fairness::Constraint::new(
                        source_constraint.strength(),
                        taken_members.iter().copied(),
                    )
                }
                fsl_eval::fairness::Obligation::Visibility { .. } => {
                    fsl_eval::fairness::Constraint::visibility(
                        loaded_members,
                        taken_members.iter().copied(),
                    )
                }
            };
            specification_constraints.push(resolved);
            let origin = match member.origin() {
                fsl_eval::simulation::protocol::FairnessOrigin::Authored => {
                    AssumptionOrigin::Authored
                }
                fsl_eval::simulation::protocol::FairnessOrigin::Scheduler => {
                    AssumptionOrigin::Scheduler
                }
                fsl_eval::simulation::protocol::FairnessOrigin::Memory => AssumptionOrigin::Memory,
            };
            let target = source.required_temporal.as_ref().map_or_else(
                || AssumptionTarget::Protocol(member.clone()),
                |required| AssumptionTarget::RequiredTemporal {
                    clause: required.clause.clone(),
                    constraint: required.constraint.clone(),
                    fairness: member.clone(),
                },
            );
            specification_identities.push(AssumptionIdentity {
                side: AssumptionSide::Specification,
                origin,
                kind: member.kind(),
                granularity: member.granularity(),
                target,
                selected: selected_class
                    .map(|class| AssumptionSelectedMember::Protocol(class_key(class))),
            });
        }

        let mut reachable = BTreeSet::new();
        let mut prefix_roots = BTreeMap::new();
        let mut prefix_parent = BTreeMap::<usize, (usize, usize)>::new();
        let mut queue = VecDeque::new();
        for root in &initial {
            prefix_roots.insert(*root, *root);
            reachable.insert(vertices[*root]);
            queue.push_back(*root);
        }
        while let Some(from) = queue.pop_front() {
            for (edge_index, edge) in candidates[from].edges.iter().enumerate() {
                let to = edge.target;
                if prefix_roots.contains_key(&to) {
                    continue;
                }
                prefix_roots.insert(to, prefix_roots[&from]);
                reachable.insert(vertices[to]);
                prefix_parent.insert(to, (from, edge_index));
                queue.push_back(to);
            }
        }
        for assumption in &concrete_fairness {
            let operation = assumption.operation();
            let text = self
                .concrete
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or_else(|| fault("a-checked-assume-names-a-concrete-operation"))?;
            let selected: Vec<_> = concrete_by_key
                .iter()
                .filter_map(|(key, transition)| {
                    transition
                        .applied_application()
                        .filter(|operation| operation.operation() == text)
                        .map(|operation| (key.clone(), operation.clone()))
                })
                .collect();
            let groups: Vec<Vec<(Vec<u8>, ModelTransition)>> = match assumption.granularity() {
                FairnessGranularity::Whole => {
                    vec![selected.clone()]
                }
                FairnessGranularity::Each => selected
                    .iter()
                    .cloned()
                    .map(|transition| vec![transition])
                    .collect(),
            };
            for group in groups {
                let group_keys: BTreeSet<_> = group.iter().map(|(key, _)| key.clone()).collect();
                let members: Vec<_> = identities
                    .iter()
                    .filter_map(|((concrete_key, _), identity)| {
                        concrete_key
                            .as_ref()
                            .filter(|key| group_keys.contains(*key))
                            .map(|_| *identity)
                    })
                    .collect();
                let constraint = fsl_eval::fairness::Constraint::new(
                    fsl_eval::fairness::Strength::from(assumption.kind()),
                    members,
                );
                let enabled: BTreeSet<_> = reachable
                    .iter()
                    .copied()
                    .filter(|vertex| {
                        constraint.is_enabled_in(graph.enabled(*vertex).unwrap_or(&BTreeSet::new()))
                            == Some(true)
                    })
                    .collect();
                let mut reduced = Graph::new();
                for vertex in graph.vertices() {
                    reduced.add_vertex(graph.enabled(vertex).into_iter().flatten().copied());
                }
                for from in graph.vertices() {
                    for edge in graph.edges_from(from) {
                        if constraint.is_taken_by(edge.label) {
                            continue;
                        }
                        if assumption.kind() == FairnessKind::Weak
                            && (!enabled.contains(&from) || !enabled.contains(&edge.target))
                        {
                            continue;
                        }
                        reduced
                            .add_edge(from, edge.target, edge.label)
                            .map_err(|_| {
                                fault("filtered-assumption-edge-joins-existing-vertices")
                            })?;
                    }
                }
                if assumption.kind() == FairnessKind::Strong {
                    reduced
                        .add_acceptance_set(enabled.iter().copied())
                        .map_err(|_| {
                            fault("strong-assumption-acceptance-uses-existing-vertices")
                        })?;
                }
                let analyses = match analyze(
                    &reduced,
                    &reachable,
                    &specification_constraints,
                    ctx.bounds().cancel(),
                ) {
                    Ok(analyses) => analyses,
                    Err(FairnessError::Cancelled) => {
                        Self::poll(ctx)?;
                        return Err(End::Fault(InternalFault::new(
                            "refinement-check",
                            "a-cancelled-run-has-a-cause",
                        )));
                    }
                    Err(FairnessError::UnknownVertex { .. } | FairnessError::EmptyLoop) => {
                        return Err(
                            fault("assumption-fairness-analysis-uses-the-paired-graph").into()
                        );
                    }
                };
                let Some(passing) = Analysis::first_fair_in(&analyses) else {
                    continue;
                };
                let component: BTreeSet<_> = passing.vertices().iter().copied().collect();
                let witness_at = *passing
                    .vertices()
                    .first()
                    .ok_or_else(|| fault("a-fair-assumption-component-has-a-vertex"))?;
                let fair_model = FairModel {
                    graph: reduced,
                    constraints: specification_constraints.clone(),
                };
                let loop_edges =
                    fair_model.greedy_loop(&component, passing.removed(), witness_at)?;
                let identity = AssumptionIdentity {
                    side: AssumptionSide::Implementation,
                    origin: AssumptionOrigin::Authored,
                    kind: assumption.kind(),
                    granularity: assumption.granularity(),
                    target: AssumptionTarget::Model(assumption.clone()),
                    selected: (assumption.granularity() == FairnessGranularity::Each)
                        .then(|| {
                            group.first().map(|(_, transition)| {
                                AssumptionSelectedMember::Model(transition.clone())
                            })
                        })
                        .flatten(),
                };
                let root = *prefix_roots
                    .get(&witness_at.index())
                    .ok_or_else(|| fault("fair-assumption-component-is-reachable"))?;
                let mut prefix_edges = Vec::new();
                let mut cursor = witness_at.index();
                while cursor != root {
                    let (parent, edge_index) = *prefix_parent
                        .get(&cursor)
                        .ok_or_else(|| fault("assumption-prefix-has-a-parent-edge"))?;
                    prefix_edges.push((parent, edge_index));
                    cursor = parent;
                }
                prefix_edges.reverse();
                let loop_entry = prefix_edges.len();
                let mut paired_edges: Vec<_> = prefix_edges
                    .into_iter()
                    .map(|(source, edge)| (source, candidates[source].edges[edge].clone()))
                    .collect();
                for (source, graph_edge) in &loop_edges {
                    let source = source.index();
                    let target = graph_edge.target.index();
                    let edge = candidates[source]
                        .edges
                        .iter()
                        .find(|edge| {
                            if edge.target != target {
                                return false;
                            }
                            let concrete_key = edge.concrete.as_ref().and_then(|transition| {
                                self.concrete_transition_key(transition).ok()
                            });
                            let protocol_key = edge
                                .protocol
                                .as_ref()
                                .and_then(|transition| protocol.transition_key(transition).ok());
                            if concrete_key.is_none() && protocol_key.is_none() {
                                graph_edge.label == EdgeLabel::Stutter
                            } else {
                                identities.get(&(concrete_key, protocol_key)).is_some_and(
                                    |identity| graph_edge.label == EdgeLabel::Transition(*identity),
                                )
                            }
                        })
                        .cloned()
                        .ok_or_else(|| fault("assumption-lasso-edge-is-a-paired-product-edge"))?;
                    paired_edges.push((source, edge));
                }
                let path = self.paired_assumption_path(
                    &candidates,
                    root,
                    paired_edges,
                    Some(loop_entry),
                    protocol,
                    ctx,
                )?;
                return Err(End::Undecided(
                    SafetyUndecided::ProtocolAssumptionNotEstablished(Box::new(
                        ProtocolAssumptionWitness {
                            reason: ProtocolAssumptionReason::Strengthened,
                            identities: std::iter::once(identity)
                                .chain(specification_identities.iter().cloned())
                                .collect(),
                            path,
                            undecided_locus: None,
                        },
                    )),
                ));
            }
        }
        Ok(())
    }

    fn paired_assumption_path(
        &self,
        candidates: &[CandidateNode],
        root: usize,
        edges: Vec<(usize, CandidateEdge)>,
        loop_entry: Option<usize>,
        protocol: &AbstractProtocolSystem<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<PairedAssumptionPath, End> {
        let Some(root_node) = candidates.get(root) else {
            return Err(fault("assumption-witness-root-is-a-candidate").into());
        };
        let concrete_initial = fsl_eval::simulation::StateKey::from_canonical_bytes(
            self.nodes[root_node.product].key.clone(),
        );
        let (protocol_initial, _) =
            protocol
                .state_key(&root_node.candidate, ctx)
                .map_err(|error| {
                    refused_key(error, ctx, "assumption-witness-protocol-initial-has-a-key")
                })?;
        let mut steps = Vec::with_capacity(edges.len());
        for (_, edge) in edges {
            let Some(post) = candidates.get(edge.target) else {
                return Err(fault("assumption-witness-edge-target-is-a-candidate").into());
            };
            let concrete_post = fsl_eval::simulation::StateKey::from_canonical_bytes(
                self.nodes[post.product].key.clone(),
            );
            let (protocol_post, _) = protocol.state_key(&post.candidate, ctx).map_err(|error| {
                refused_key(error, ctx, "assumption-witness-protocol-post-has-a-key")
            })?;
            let protocol_transition = edge
                .protocol
                .as_ref()
                .map(|transition| protocol.transition_key(transition))
                .transpose()
                .map_err(|_| fault("assumption-witness-protocol-transition-has-a-key"))?;
            steps.push(PairedAssumptionStep {
                concrete: edge.concrete,
                concrete_post,
                protocol: protocol_transition,
                protocol_post,
            });
        }
        Ok(PairedAssumptionPath {
            concrete_initial,
            protocol_initial,
            steps,
            loop_entry,
        })
    }

    fn paired_assumption_prefix_to(
        &mut self,
        target_product: usize,
        target_candidate: Option<&ProtocolCandidate>,
        protocol: &AbstractProtocolSystem<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<PairedAssumptionPath, End> {
        let (candidates, initial) = self.candidate_graph(ctx)?;
        let target_key = target_candidate
            .map(|candidate| {
                protocol
                    .state_key(candidate, ctx)
                    .map(|(key, _)| key)
                    .map_err(|error| {
                        refused_key(
                            error,
                            ctx,
                            "undetermined-assumption-protocol-candidate-has-a-key",
                        )
                    })
            })
            .transpose()?;
        let mut target = None;
        for (index, candidate) in candidates.iter().enumerate() {
            if candidate.product != target_product {
                continue;
            }
            let matches = match &target_key {
                None => true,
                Some(key) => match protocol.state_key(&candidate.candidate, ctx) {
                    Ok((candidate_key, _)) => candidate_key == *key,
                    Err(StateKeyError::Encoding(_)) => false,
                    Err(error) => {
                        return Err(refused_key(
                            error,
                            ctx,
                            "undetermined-assumption-state-has-a-protocol-candidate",
                        ));
                    }
                },
            };
            if matches {
                target = Some(index);
                break;
            }
        }
        let target = target
            .ok_or_else(|| fault("undetermined-assumption-state-has-a-protocol-candidate"))?;
        let mut parent = BTreeMap::<usize, (usize, usize)>::new();
        let mut roots = BTreeMap::new();
        let mut seen = BTreeSet::new();
        let mut queue = VecDeque::new();
        for root in initial {
            roots.insert(root, root);
            seen.insert(root);
            queue.push_back(root);
        }
        while let Some(from) = queue.pop_front() {
            if from == target {
                break;
            }
            for (edge_index, edge) in candidates[from].edges.iter().enumerate() {
                if seen.insert(edge.target) {
                    roots.insert(edge.target, roots[&from]);
                    parent.insert(edge.target, (from, edge_index));
                    queue.push_back(edge.target);
                }
            }
        }
        let root = *roots
            .get(&target)
            .ok_or_else(|| fault("undetermined-assumption-state-is-reachable"))?;
        let mut edges = Vec::new();
        let mut cursor = target;
        while cursor != root {
            let (from, edge_index) = *parent
                .get(&cursor)
                .ok_or_else(|| fault("undetermined-assumption-prefix-has-a-parent"))?;
            edges.push((from, candidates[from].edges[edge_index].clone()));
            cursor = from;
        }
        edges.reverse();
        self.paired_assumption_path(&candidates, root, edges, None, protocol, ctx)
    }

    /// Preserve the exact protocol-side fairness source and paired prefix
    /// when a checked protocol operation's enabledness cannot be evaluated.
    fn protocol_contract_undetermined_witness(
        &mut self,
        product: usize,
        candidate: &ProtocolCandidate,
        protocol: &AbstractProtocolSystem<'_>,
        contract: UndeterminedContract<'_>,
        trace: Option<&ProtocolTrace>,
        concrete_edge: Option<(Option<&ConcreteTransition>, Vec<u8>)>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<ProtocolAssumptionWitness>, End> {
        let UndeterminedContract { transition, clause } = contract;
        let sources = protocol
            .assumption_fairness()
            .map_err(|_| fault("the-admitted-protocol-fairness-set-builds"))?;
        let expansion = protocol
            .successors(candidate, ctx)
            .map_err(|stop| self.expansion_stop(stop, ctx))?;
        let mut identities = Vec::new();
        for source in sources {
            let fairness = &source.fairness;
            let selected = if fairness.granularity() == FairnessGranularity::Whole {
                vec![None]
            } else {
                let mut classes: BTreeSet<_> = expansion
                    .successors
                    .iter()
                    .filter_map(|(enabled, _)| fairness.class_of(enabled))
                    .collect();
                if matches!(fairness.target(), ProtocolTarget::Operation { name }
                    if name == transition.operation())
                {
                    classes.insert(fsl_eval::simulation::protocol::ProtocolClass::Application(
                        transition.clone(),
                    ));
                }
                classes
                    .into_iter()
                    .map(|class| Some(AssumptionSelectedMember::Protocol(class_key(class))))
                    .collect()
            };
            let origin = match fairness.origin() {
                fsl_eval::simulation::protocol::FairnessOrigin::Authored => {
                    AssumptionOrigin::Authored
                }
                fsl_eval::simulation::protocol::FairnessOrigin::Scheduler => {
                    AssumptionOrigin::Scheduler
                }
                fsl_eval::simulation::protocol::FairnessOrigin::Memory => AssumptionOrigin::Memory,
            };
            let target = source.required_temporal.as_ref().map_or_else(
                || AssumptionTarget::Protocol(fairness.clone()),
                |required| AssumptionTarget::RequiredTemporal {
                    clause: required.clause.clone(),
                    constraint: required.constraint.clone(),
                    fairness: fairness.clone(),
                },
            );
            identities.extend(selected.into_iter().map(|selected| AssumptionIdentity {
                side: AssumptionSide::Specification,
                origin,
                kind: fairness.kind(),
                granularity: fairness.granularity(),
                target: target.clone(),
                selected,
            }));
        }
        if identities.is_empty() {
            return Ok(None);
        }
        let path = if let Some(trace) = trace {
            let mut path =
                self.paired_assumption_prefix_to(product, Some(&trace.start), protocol, ctx)?;
            let mut concrete_key = path
                .steps
                .last()
                .map(|step| step.concrete_post.clone())
                .unwrap_or_else(|| path.concrete_initial.clone());
            let internal: BTreeSet<_> = abstract_internal_names(self.refinement).collect();
            let mut concrete_attached = false;
            for (protocol_transition, reached) in trace.transitions.iter().zip(&trace.candidates) {
                let class = protocol_transition_class(protocol, protocol_transition);
                let visible = class.is_some_and(|class| !internal.contains(class.as_str()));
                let concrete = if !concrete_attached && visible {
                    concrete_edge
                        .as_ref()
                        .and_then(|(transition, _)| transition.cloned())
                } else {
                    None
                };
                let concrete_post = if concrete.is_some() {
                    concrete_attached = true;
                    concrete_edge
                        .as_ref()
                        .map(|(_, key)| {
                            fsl_eval::simulation::StateKey::from_canonical_bytes(key.clone())
                        })
                        .unwrap_or_else(|| concrete_key.clone())
                } else {
                    concrete_key.clone()
                };
                let protocol_post = protocol
                    .state_key(reached, ctx)
                    .map_err(|error| {
                        refused_key(error, ctx, "protocol-undetermined-trace-candidate-encodes")
                    })?
                    .0;
                let protocol_key = protocol
                    .transition_key(protocol_transition)
                    .map_err(|_| fault("protocol-undetermined-trace-transition-encodes"))?;
                path.steps.push(PairedAssumptionStep {
                    concrete,
                    concrete_post: concrete_post.clone(),
                    protocol: Some(protocol_key),
                    protocol_post,
                });
                concrete_key = concrete_post;
            }
            if !concrete_attached {
                if let Some((Some(transition), key)) = concrete_edge.as_ref() {
                    let protocol_post = protocol
                        .state_key(&trace.start, ctx)
                        .map_err(|error| {
                            refused_key(error, ctx, "protocol-undetermined-trace-start-encodes")
                        })?
                        .0;
                    path.steps.push(PairedAssumptionStep {
                        concrete: Some((*transition).clone()),
                        concrete_post: fsl_eval::simulation::StateKey::from_canonical_bytes(
                            key.clone(),
                        ),
                        protocol: None,
                        protocol_post,
                    });
                }
            }
            path
        } else {
            self.paired_assumption_prefix_to(product, Some(candidate), protocol, ctx)?
        };
        Ok(Some(ProtocolAssumptionWitness {
            reason: ProtocolAssumptionReason::RelationUndetermined,
            identities,
            path,
            undecided_locus: Some(format!(
                "ProtocolContractUndetermined:{clause}:{}",
                transition.operation()
            )),
        }))
    }

    fn protocol_divergence_counterexample(
        &self,
        start: usize,
        class: String,
    ) -> Result<Option<TemporalCounterexample<ConcreteTransition>>, End> {
        let Some(edge) = self.nodes[start]
            .edges
            .iter()
            .position(|edge| edge.taken == Taken::Stutter && edge.post == widen(start))
        else {
            return Ok(None);
        };
        self.protocol_divergence_counterexample_with_loop(start, class, vec![(start, edge)])
    }

    fn protocol_divergence_counterexample_with_loop(
        &self,
        start: usize,
        class: String,
        cycle: Vec<(usize, usize)>,
    ) -> Result<Option<TemporalCounterexample<ConcreteTransition>>, End> {
        let mut prefix = Vec::new();
        let mut cursor = start;
        while let Some((parent, step)) = &self.nodes[cursor].parent {
            prefix.push(untimed_step(step));
            cursor = *parent;
        }
        prefix.reverse();
        let initial_state = self.nodes[cursor].initial_index;
        let entry = prefix.len();
        let mut terminal_stutter = false;
        for (from, edge_index) in cycle {
            let edge = self.nodes[from].edges.get(edge_index).ok_or_else(|| {
                End::Fault(InternalFault::new(
                    "refinement-check",
                    "protocol-cycle-edge",
                ))
            })?;
            let Some(transition) = edge.transition.clone() else {
                terminal_stutter = true;
                continue;
            };
            let target = usize::try_from(edge.post).map_err(|_| {
                End::Fault(InternalFault::new(
                    "refinement-check",
                    "protocol-cycle-target",
                ))
            })?;
            let post_state = self.nodes[target].key.clone();
            prefix.push(ModelStep {
                transition,
                post_state: fsl_eval::simulation::StateKey::from_canonical_bytes(post_state),
                delay: None,
            });
        }
        Ok(Some(TemporalCounterexample {
            initial_state,
            prefix,
            over_binding: None,
            fairness: self.fairness.clone(),
            kind: CounterexampleKind::Formula,
            lasso: Some(Lasso {
                entry,
                terminal_stutter,
                terminal_stutter_delay: None,
            }),
            refinement: Some(RefinementFailure::Divergence {
                constraint: None,
                protocol_class: Some(class),
            }),
            blocked: Vec::new(),
            final_delay: None,
            closure_stutters: Vec::new(),
        }))
    }

    #[implements("FR-126-AC-26")]
    #[allow(
        clippy::needless_update,
        reason = "fsl-replay may be built with its test-support counts while this crate is not"
    )]
    fn stats(&self) -> RunStats {
        RunStats {
            #[cfg(feature = "test-support")]
            generated_model_initial_states: 0,
            #[cfg(feature = "test-support")]
            constructed_protocol_initial_states: 0,
            product_states: widen(self.nodes.len()),
            product_edges: widen(self.edges),
            stutter_edges: 0,
            automaton_states: 0,
            depth: widen(self.nodes.iter().map(|node| node.depth).max().unwrap_or(0)),
            bound_limited: 0,
            message_bound_limited: 0,
            instance_limited: 0,
            ..RunStats::default()
        }
    }

    #[implements("FR-126-AC-33")]
    fn fingerprint_complete(&self) -> SafetyOutcome {
        let options = self
            .fingerprint
            .expect("fingerprint completion has selected options");
        SafetyOutcome::FingerprintComplete {
            fingerprint_bits: options.bits.get(),
            fingerprint_seed: options.seed.bytes(),
            fingerprint_key_inputs: self.fingerprint_key_inputs,
            stats: self.stats(),
        }
    }

    fn poll(ctx: &EvalContext<'_>) -> Result<(), End> {
        exec::poll(ctx).map_err(|stop| match exec::record(ctx, stop) {
            Ok(record) => kernel_end(*record, ctx, "a-cancelled-run-has-a-cause"),
            Err(_) => End::Fault(InternalFault::new(
                "refinement-check",
                "a-cancelled-run-has-a-cause",
            )),
        })
    }

    /// The safety outcome an end of the run settles; a refusal stays one.
    fn ended(&self, end: End) -> Result<SafetyOutcome, ModelCheckRefusal> {
        let stats = self.stats();
        Ok(match end {
            End::Refusal(refusal) => return Err(refusal),
            End::Undecided(cause) => SafetyOutcome::Undecided { cause, stats },
            End::Stopped(stop) => SafetyOutcome::Stopped { stop: *stop, stats },
            End::Fault(fault) => SafetyOutcome::Fault { fault, stats },
            End::Violated(failure) => SafetyOutcome::Violated {
                counterexample: Box::new(self.counterexample(*failure)),
                stats,
            },
        })
    }

    fn stopped(limit: ModelCheckLimit, value: u64) -> End {
        End::Stopped(Box::new(limit.stop_record(value, None)))
    }

    /// An expansion stop: a named budget settles V-7 naming it, a broken
    /// invariant is a fault, any other stop settles V-7 with no limit.
    fn expansion_stop(&self, stop: ExpansionFailure, ctx: &EvalContext<'_>) -> End {
        expansion_end(stop, self.max_candidates, ctx)
    }

    fn encoding<T>(
        result: Result<T, fsl_foundation::diagnostic::EncodingRefusal>,
    ) -> Result<T, End> {
        result.map_err(|_| End::Fault(InternalFault::new("refinement-check", "state-encodes")))
    }

    /// The breadth-first safety phase.
    #[implements("FR-148-AC-8", "FR-126-AC-26")]
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    #[implements("FR-141-AC-18", "FR-144-AC-11")]
    fn explore(
        &mut self,
        (mut first, mut states): (
            Option<Result<ConcreteState, InitialStateRefusal>>,
            Roots<'_>,
        ),
        distinct: &std::cell::Cell<usize>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), End> {
        Self::poll(ctx)?;
        let mut positions = Vec::new();
        // Equal keys coalesce into the first initial state that has the key;
        // the budget refuses before the remaining states are keyed.
        let this = &*self;
        let initial = admit_initial(
            |ctx: &mut EvalContext<'_>| first.take().or_else(|| states.next(ctx)),
            this.limits.limits.max_states,
            this.spill_memory_ceiling_bytes,
            |_, state, ctx: &mut EvalContext<'_>| {
                let key = this.concrete_key(&state, ctx)?;
                Ok::<_, End>((key, state))
            },
            |index, first| {
                // Chain equal declarations in the final certificate slots.
                positions.push(index);
                positions.swap(index, first);
                if first == index {
                    distinct.set(distinct.get() + 1);
                }
            },
            ctx,
        )
        .map_err(|refused| match refused {
            Refused::OverBudget | Refused::Construction(InitialStateRefusal::OverBudget(_)) => {
                Self::stopped(
                    ModelCheckLimit::MaxStates,
                    widen(self.limits.limits.max_states),
                )
            }
            Refused::Construction(InitialStateRefusal::Encoding(refusal)) => {
                End::Refusal(ModelCheckRefusal::Encoding(refusal))
            }
            Refused::Construction(InitialStateRefusal::Expansion(stop)) => {
                expansion_end(stop, self.max_candidates, ctx)
            }
            Refused::Construction(InitialStateRefusal::Construction(refusal)) => {
                End::Refusal(ModelCheckRefusal::Protocol(refusal))
            }
            Refused::Keying(end) => end,
            Refused::SpillLimit(bytes) => Self::stopped(ModelCheckLimit::SpillMemoryBytes, bytes),
            Refused::Storage(error) => End::Refusal(ModelCheckRefusal::SpillStorage(error)),
        })?;
        for (index, state) in initial {
            let key = self.concrete_key(&state, ctx)?;
            let (state, candidate) = state.split();
            let mut failed_image = None;
            let verdict = self.abstract_initial(index, &state, &mut failed_image, ctx)?;
            let (mut position, _) = self.judge(verdict, None, None, index, &key, failed_image, ctx)?;
            position.concrete_protocol = candidate;
            let at = self.create(key, state, position, 0, None, index, ctx)?;
            let mut cursor = index;
            loop {
                cursor = std::mem::replace(&mut positions[cursor], at);
                if cursor == index {
                    break;
                }
            }
        }
        self.initial_positions = positions;
        drive_fifo(|| -> Result<bool, End> {
            let Some(at) = self
                .queue
                .pop_front()
                .map_err(|error| End::Refusal(ModelCheckRefusal::SpillStorage(error)))?
            else {
                return Ok(false);
            };
            Self::poll(ctx)?;
            self.expand(at, ctx)?;
            Ok(true)
        })?;
        Ok(())
    }

    /// Check every edge out of node `at`, in canonical order.
    #[implements("FR-142-AC-9")]
    #[implements("FR-141-AC-18", "FR-144-AC-11")]
    fn expand(&mut self, at: usize, ctx: &mut EvalContext<'_>) -> Result<(), End> {
        let (expansion, terminal) = self.concrete_expansion(at, ctx)?;
        // A contract conjunction with no value at a reachable concrete state
        // refutes the refinement (ADR-018 UE-6, ADR-020 RE-5), whatever the
        // fairness set reads; only a refused one is undecided below.
        let undefined = match guard_stop(&expansion.findings) {
            Some(GuardStop::Undefined(GuardSite::Contract(contract))) => Some(contract),
            Some(GuardStop::Undefined(GuardSite::Protocol { .. })) => {
                return Err(End::Undecided(SafetyUndecided::Undetermined(
                    Undetermined::UndecidedSuccessor,
                )));
            }
            Some(GuardStop::Refused) | None => None,
        };
        if let Some(contract) = undefined {
            let bytes = self.nodes[at].key.clone();
            let position = u64::try_from(self.nodes[at].depth).unwrap_or(u64::MAX);
            let clause = contract.clause.clone();
            let evaluation = UndefinedEvaluation::of_contract(
                position,
                fsl_eval::simulation::StateKey::from_canonical_bytes(bytes),
                contract,
            );
            return Err(End::Violated(Box::new(Failure {
                from: Some(at),
                edge: None,
                initial_index: self.nodes[at].initial_index,
                failure: RefinementFailure::UndefinedContract { position, clause },
                kind: CounterexampleKind::UndefinedEvaluation(evaluation),
                failed_image: None,
            })));
        }
        if let Some((transition, clause)) = expansion.findings.iter().find_map(|finding| {
            let ModelFinding::ContractUndetermined {
                transition, clause, ..
            } = finding
            else {
                return None;
            };
            concrete_operation_fairness(self.refinement)
                .find(|assumption| {
                    let operation = assumption.operation();
                    self.concrete
                        .operation_text(operation.declaring_type(), operation.name())
                        == Some(transition.operation())
                })
                .map(|_| (transition.clone(), clause.clone()))
        }) {
            if let Some(protocol) = self.abstract_protocol {
                let Some(assumption) =
                    concrete_operation_fairness(self.refinement).find(|assumption| {
                        let operation = assumption.operation();
                        self.concrete
                            .operation_text(operation.declaring_type(), operation.name())
                            == Some(transition.operation())
                    })
                else {
                    return Err(End::Fault(InternalFault::new(
                        "refinement-check",
                        "undetermined-assumption-has-a-checked-class",
                    )));
                };
                let implementation = AssumptionIdentity {
                    side: AssumptionSide::Implementation,
                    origin: AssumptionOrigin::Authored,
                    kind: assumption.kind(),
                    granularity: assumption.granularity(),
                    target: AssumptionTarget::Model(assumption.clone()),
                    selected: (assumption.granularity() == FairnessGranularity::Each)
                        .then(|| AssumptionSelectedMember::Model(transition.clone())),
                };
                let mut specification = Vec::new();
                for source in protocol
                    .assumption_fairness()
                    .map_err(|_| fault("the-admitted-protocol-fairness-set-builds"))?
                {
                    let assumption = source.fairness;
                    let origin = match assumption.origin() {
                        fsl_eval::simulation::protocol::FairnessOrigin::Authored => {
                            AssumptionOrigin::Authored
                        }
                        fsl_eval::simulation::protocol::FairnessOrigin::Scheduler => {
                            AssumptionOrigin::Scheduler
                        }
                        fsl_eval::simulation::protocol::FairnessOrigin::Memory => {
                            AssumptionOrigin::Memory
                        }
                    };
                    let selected_classes =
                        if assumption.granularity() == FairnessGranularity::Whole {
                            vec![None]
                        } else {
                            let mut classes = BTreeSet::new();
                            for candidate in &self.nodes[at].position.abstract_protocol_states {
                                let successors = protocol
                                    .successors(candidate, ctx)
                                    .map_err(|stop| self.expansion_stop(stop, ctx))?;
                                classes.extend(successors.successors.into_iter().filter_map(
                                    |(transition, _)| assumption.class_of(&transition),
                                ));
                            }
                            classes
                                .into_iter()
                                .map(|class| {
                                    Some(AssumptionSelectedMember::Protocol(class_key(class)))
                                })
                                .collect()
                        };
                    for selected in selected_classes {
                        let target = source.required_temporal.as_ref().map_or_else(
                            || AssumptionTarget::Protocol(assumption.clone()),
                            |required| AssumptionTarget::RequiredTemporal {
                                clause: required.clause.clone(),
                                constraint: required.constraint.clone(),
                                fairness: assumption.clone(),
                            },
                        );
                        specification.push(AssumptionIdentity {
                            side: AssumptionSide::Specification,
                            origin,
                            kind: assumption.kind(),
                            granularity: assumption.granularity(),
                            target,
                            selected,
                        });
                    }
                }
                let path = self.paired_assumption_prefix_to(at, None, protocol, ctx)?;
                return Err(End::Undecided(
                    SafetyUndecided::ProtocolAssumptionNotEstablished(Box::new(
                        ProtocolAssumptionWitness {
                            reason: ProtocolAssumptionReason::RelationUndetermined,
                            identities: std::iter::once(implementation)
                                .chain(specification)
                                .collect(),
                            path,
                            undecided_locus: Some(format!("ContractUndetermined:{clause}")),
                        },
                    )),
                ));
            }
        }
        if expansion
            .findings
            .iter()
            .any(ModelFinding::leaves_successors_undecided)
        {
            return Err(End::Undecided(SafetyUndecided::Undetermined(
                Undetermined::UndecidedSuccessor,
            )));
        }
        let depth = self.nodes[at].depth;
        if self.max_depth.is_some_and(|horizon| depth >= horizon)
            && !expansion.successors.is_empty()
        {
            // A real successor beyond the horizon is left unexplored. A
            // terminal state's stutter coalesces with the state itself, so
            // it leaves nothing, and its edge is listed below like any other.
            self.horizon_cut = true;
            return Ok(());
        }
        let mut edges = Vec::with_capacity(expansion.successors.len());
        for (transition, state) in expansion.successors {
            let order = Self::encoding(self.concrete_transition_key(&transition))?;
            let key = self.concrete_key(&state, ctx)?;
            edges.push((order, key, Some(transition), state));
        }
        edges.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
        if edges.is_empty() {
            // ADR-018 SM-4: a terminal state repeats forever, one stutter
            // step that is no model step.
            let state = self.nodes[at]
                .position
                .concrete_protocol
                .clone()
                .map_or_else(
                    || {
                        ConcreteState::Model(Box::new(
                            self.with_concrete_state(at, ModelSimState::clone),
                        ))
                    },
                    |candidate| ConcreteState::Protocol(Box::new(candidate)),
                );
            edges.push((Vec::new(), self.nodes[at].key.clone(), None, state));
        }
        let mut listed = Vec::with_capacity(edges.len());
        for (_, key, transition, state) in edges {
            let (state, candidate) = state.split();
            #[cfg(feature = "test-support")]
            fsl_eval::simulation::model::record_product_charge(
                fsl_eval::simulation::model::ProductRouteCharge::Transition(self.transitions),
            );
            if self.transitions >= self.limits.limits.max_transitions {
                return Err(Self::stopped(
                    ModelCheckLimit::MaxTransitions,
                    widen(self.limits.limits.max_transitions),
                ));
            }
            self.transitions += 1;
            self.edges += 1;
            let mut failed_image = None;
            let StepResult {
                verdict,
                abstract_successors,
            } = self.abstract_step(
                at,
                &ConcreteStep {
                    position: widen(depth.saturating_add(1)),
                    transition: transition.as_ref(),
                    post: &state,
                },
                &mut failed_image,
                ctx,
            )?;
            if let StepVerdict::ProtocolContractUndetermined {
                candidate,
                transition: protocol_transition,
                clause,
                trace,
            } = &verdict
            {
                if let Some(protocol) = self.abstract_protocol {
                    if let Some(witness) = self.protocol_contract_undetermined_witness(
                        at,
                        candidate,
                        protocol,
                        UndeterminedContract {
                            transition: protocol_transition,
                            clause,
                        },
                        Some(trace),
                        Some((transition.as_ref(), key.clone())),
                        ctx,
                    )? {
                        return Err(End::Undecided(
                            SafetyUndecided::ProtocolAssumptionNotEstablished(Box::new(witness)),
                        ));
                    }
                }
            }
            self.transitions = self
                .transitions
                .saturating_add(usize::try_from(abstract_successors).unwrap_or(usize::MAX));
            let step = transition.clone().map(|transition| ModelStep {
                transition,
                post_state: fsl_eval::simulation::StateKey::from_canonical_bytes(key.clone()),
                delay: None,
            });
            let initial_index = self.nodes[at].initial_index;
            let (mut position, taken) = self.judge(
                verdict,
                Some(at),
                step.as_ref().map(untimed_step),
                initial_index,
                &key,
                failed_image,
                ctx,
            )?;
            position.concrete_protocol = candidate;
            let post = self.create(
                key,
                state,
                position,
                depth.saturating_add(1),
                step.map(|step| (at, step)),
                initial_index,
                ctx,
            )?;
            listed.push(CertifiedEdge {
                transition,
                post: widen(post),
                taken,
            });
        }
        self.nodes[at].edges = listed;
        if let Some(protocol) = self.abstract_protocol {
            let relation = check_protocol_state_relations(
                self.refinement,
                self.concrete,
                protocol,
                &self.nodes[at].position,
                (&self.nodes[at].state, terminal),
                &self.nodes[at].edges,
                widen(self.nodes[at].depth),
                ctx,
            );
            let relation = match relation {
                Ok(relation) => relation,
                Err(ProtocolRelationError::Expansion(stop)) => {
                    return Err(self.expansion_stop(stop, ctx));
                }
                Err(ProtocolRelationError::Fault(fault)) => return Err(End::Fault(fault)),
            };
            let expanded = match &relation {
                ProtocolStateRelation::Decided { expanded, .. }
                | ProtocolStateRelation::Undetermined { expanded } => *expanded,
            };
            self.transitions = self
                .transitions
                .saturating_add(usize::try_from(expanded).unwrap_or(usize::MAX));
            if self.transitions > self.limits.limits.max_transitions {
                return Err(Self::stopped(
                    ModelCheckLimit::MaxTransitions,
                    widen(self.limits.limits.max_transitions),
                ));
            }
            match relation {
                ProtocolStateRelation::Decided {
                    failure: Some(failure),
                    ..
                } => {
                    return Err(End::Violated(Box::new(Failure {
                        from: Some(at),
                        edge: None,
                        initial_index: self.nodes[at].initial_index,
                        failure,
                        kind: CounterexampleKind::Formula,
                        failed_image: None,
                    })));
                }
                ProtocolStateRelation::Undetermined { .. } => {
                    return Err(End::Undecided(SafetyUndecided::Undetermined(
                        Undetermined::UndecidedSuccessor,
                    )));
                }
                ProtocolStateRelation::Decided { failure: None, .. } => {}
            }
        }
        Ok(())
    }

    /// The position and `Taken` a passing verdict gives, or the end the
    /// verdict is.
    #[implements("FR-142-AC-9")]
    #[allow(clippy::too_many_arguments, reason = "Pair the failure with its original visible image")]
    fn judge(
        &self,
        verdict: StepVerdict,
        from: Option<usize>,
        edge: Option<ModelStep<ConcreteTransition>>,
        initial_index: usize,
        concrete_key: &[u8],
        failed_image: Option<ModelState>,
        ctx: &EvalContext<'_>,
    ) -> Result<(RefinementPosition, Taken), End> {
        let failed = |failure, kind| {
            End::Violated(Box::new(Failure {
                from,
                edge,
                initial_index,
                failure,
                kind,
                failed_image,
            }))
        };
        match verdict {
            StepVerdict::Passes { post, taken } => Ok((*post, *taken)),
            StepVerdict::Fails(failure) => Err(failed(*failure, CounterexampleKind::Formula)),
            StepVerdict::Undefined(mut evaluation) => {
                if self.concrete_protocol.is_some()
                    && matches!(evaluation.site.locus, UndefinedLocus::Mapping(_))
                {
                    evaluation.site.state_key =
                        fsl_eval::simulation::StateKey::from_canonical_bytes(
                            concrete_key.to_owned(),
                        );
                }
                let failure = match &evaluation.site.locus {
                    UndefinedLocus::Mapping(site) => RefinementFailure::Undefined {
                        position: evaluation.site.position,
                        row: site.row.clone(),
                    },
                    UndefinedLocus::Contract(clause) => RefinementFailure::UndefinedContract {
                        position: evaluation.site.position,
                        clause: clause.clone(),
                    },
                    _ => {
                        return Err(End::Fault(InternalFault::new(
                            "refinement-check",
                            "an-undefined-mapping-names-its-row",
                        )));
                    }
                };
                Err(failed(
                    failure,
                    CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                        site: evaluation.site,
                        cause: evaluation.cause,
                    }),
                ))
            }
            StepVerdict::Undetermined(undetermined) => {
                Err(End::Undecided(SafetyUndecided::Undetermined(undetermined)))
            }
            StepVerdict::ProtocolContractUndetermined { .. } => Err(End::Undecided(
                SafetyUndecided::Undetermined(Undetermined::UndecidedSuccessor),
            )),
            StepVerdict::NativeConstruction(stop) => Err(self.expansion_stop(stop, ctx)),
            StepVerdict::Stopped(stop) => Err(End::Stopped(Box::new(stop))),
            StepVerdict::Fault(fault) => Err(End::Fault(fault)),
        }
    }

    /// The index of the product state of `node`: the one with its key if it
    /// exists, else the new one.
    #[implements("FR-101-AC-2", "FR-126-AC-26", "FR-126-AC-33")]
    #[implements("FR-621-AC-37")]
    #[implements("FR-141-AC-18", "FR-144-AC-11")]
    fn create(
        &mut self,
        key: Vec<u8>,
        state: ModelSimState,
        position: RefinementPosition,
        depth: usize,
        parent: Option<(usize, ModelStep<ConcreteTransition>)>,
        initial_index: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<usize, End> {
        let history = Self::encoding(position.history.key(self.concrete))?;
        let mut candidates = if let Some(protocol) = self.abstract_protocol {
            let mut candidates = Vec::with_capacity(position.abstract_protocol_states.len());
            for candidate in &position.abstract_protocol_states {
                candidates.push(
                    protocol
                        .state_key(candidate, ctx)
                        .map_err(|error| key_end(error, ctx, "state-encodes"))?
                        .0,
                );
            }
            candidates
        } else {
            position
                .abstract_states
                .iter()
                .map(|candidate| {
                    self.abstract_system
                        .state_key_of(candidate, ctx)
                        .map(|key| key.0)
                        .map_err(|error| key_end(error, ctx, "state-encodes"))
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        candidates.sort();
        let product = (&key, history, candidates);
        let encoded = filament_canonical::to_vec(
            &product,
            filament_canonical::Limits::new(IdentityLimits::default().input_bytes),
        )
        .map_err(|_| {
            End::Fault(InternalFault::new(
                "refinement-check",
                "product-key-encodes",
            ))
        })?;
        let identity = if let Some(options) = self.fingerprint {
            self.fingerprint_key_inputs = self.fingerprint_key_inputs.saturating_add(1);
            if let Some(accounting) = self.accounting.as_deref_mut() {
                fsl_engine_kernel::analyze::accounting::update(accounting, |core| {
                    core.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 1)
                });
            }
            fingerprint(options, &encoded)
        } else {
            encoded
        };
        let admission = admit_candidate(
            &mut self.known,
            &identity,
            self.nodes.len(),
            self.limits.limits.max_states,
            false,
            || Node {
                key,
                state,
                position,
                depth,
                parent,
                initial_index,
                edges: Vec::new(),
            },
        )
        .map_err(|error| End::Refusal(ModelCheckRefusal::SpillStorage(error)))?;
        let mut node = match admission {
            CandidateAdmission::Existing(existing) => return Ok(existing),
            CandidateAdmission::ExistingAndNew(_, _) => {
                return Err(End::Fault(InternalFault::new(
                    "refinement-check",
                    "existing-product-is-not-retained-again",
                )));
            }
            CandidateAdmission::OverLimit => {
                return Err(Self::stopped(
                    ModelCheckLimit::MaxStates,
                    widen(self.limits.limits.max_states),
                ));
            }
            CandidateAdmission::New(node) => node,
        };
        let at = self.nodes.len();
        if let (Some(packing), Some(donor)) = (&mut self.packing, self.nodes.first()) {
            if packing.retained.is_none() {
                if let Some(prepared) = self.concrete.prepare_product_directory(
                    &node.state,
                    &donor.state,
                    packing.bytes,
                ) {
                    packing.retained = Some((at, prepared.retain(&mut node.state)));
                }
            }
        }
        self.nodes.push(node);
        self.known
            .insert(
                &identity,
                at,
                self.spill_memory_ceiling_bytes,
                &mut self.scratch,
            )
            .map_err(|error| End::Refusal(ModelCheckRefusal::SpillStorage(error)))?;
        self.queue
            .push_back(at, &mut self.scratch)
            .map_err(|error| End::Refusal(ModelCheckRefusal::SpillStorage(error)))?;
        Ok(at)
    }

    /// FR-149's fallible certificate work for each stored product state, in
    /// original node order. Concrete keys remain in the run for transfer
    /// after all abstract-key and history encodings have succeeded.
    #[implements("FR-149-AC-1")]
    #[implements("FR-141-AC-18")]
    fn certificate_positions(&self, ctx: &EvalContext<'_>) -> Result<Vec<CertifiedPosition>, End> {
        let mut positions = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            Self::poll(ctx)?;
            let abstract_states = node
                .position
                .abstract_states
                .iter()
                .map(|state| {
                    self.abstract_system
                        .state_key_of(state, ctx)
                        .map(|(_, key)| key)
                        .map_err(|error| key_end(error, ctx, "state-encodes"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let history = Self::encoding(node.position.history.key(self.concrete))?;
            positions.push(CertifiedPosition {
                // This empty key is filled by move after all fallible
                // certificate work has succeeded.
                concrete: fsl_eval::simulation::StateKey::from_canonical_bytes(Vec::new()),
                history,
                abstract_states,
                candidate_blocks: None,
                candidate_clock_blocks: None,
            });
        }
        Ok(positions)
    }

    /// Finish the certificate after all fallible position work and liveness
    /// checks. Ordered edge vectors transfer from the retained graph directly.
    #[implements("FR-149-AC-1")]
    fn certificate(&mut self, mut positions: Vec<CertifiedPosition>) -> SimulationCertificate {
        assert_eq!(
            positions.len(),
            self.nodes.len(),
            "prepared certificate positions match retained nodes",
        );
        for (position, node) in positions.iter_mut().zip(self.nodes.iter_mut()) {
            position.concrete =
                fsl_eval::simulation::StateKey::from_canonical_bytes(std::mem::take(&mut node.key));
        }
        let successors = self
            .nodes
            .iter_mut()
            .map(|node| std::mem::take(&mut node.edges))
            .collect();
        SimulationCertificate {
            refinement: self.refinement.name().to_owned(),
            positions,
            initial: self.initial_positions.iter().map(|at| widen(*at)).collect(),
            successors,
        }
    }

    /// The canonical counterexample: the breadth-first tree path to the
    /// node the failing edge leaves, then the edge.
    fn counterexample(&self, failure: Failure) -> TemporalCounterexample<ConcreteTransition> {
        self.safety_finding(failure, false).0
    }

    /// Recover the canonical prefix and the original mapped positions in the
    /// same traversal. Reproducing a formula failure requires a failed
    /// initial state or a concrete edge with a final visible image.
    fn safety_finding(
        &self,
        failure: Failure,
        project: bool,
    ) -> (TemporalCounterexample<ConcreteTransition>, Option<Vec<ModelState>>) {
        let mut prefix = Vec::new();
        let needs_final_image = matches!(&failure.kind, CounterexampleKind::Formula);
        let carries_final_image = failure.failed_image.is_some()
            && (failure.from.is_none() || failure.edge.is_some());
        let mut mapped = (project && (!needs_final_image || carries_final_image)).then(Vec::new);
        let mut cursor = failure.from;
        while let Some(index) = cursor {
            let node = &self.nodes[index];
            if let Some(positions) = &mut mapped {
                if let Some(image) = node.position.abstract_states.first() {
                    positions.push(image.clone());
                } else {
                    mapped = None;
                }
            }
            match &node.parent {
                Some((parent, step)) => {
                    prefix.push(untimed_step(step));
                    cursor = Some(*parent);
                }
                None => cursor = None,
            }
        }
        prefix.reverse();
        prefix.extend(failure.edge);
        if let Some(positions) = &mut mapped {
            positions.reverse();
            positions.extend(failure.failed_image);
        }
        let counterexample = TemporalCounterexample {
            initial_state: failure.initial_index,
            prefix,
            over_binding: None,
            fairness: self.fairness.clone(),
            kind: failure.kind,
            lasso: None,
            refinement: Some(failure.failure),
            blocked: Vec::new(),
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        (counterexample, mapped)
    }
}

/// FR-143: the liveness half.
impl Run<'_, '_> {
    /// Decide the liveness half over the retained graph of a safety half
    /// that holds.
    fn liveness(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelCheckOutcome<ConcreteTransition>, ModelCheckRefusal> {
        match self.second_phase(ctx) {
            Ok(outcome) => Ok(outcome),
            // The phase asks only the abstract model's successors, so the one
            // thing it cannot decide is a contract conjunction.
            Err(End::Undecided(_)) => Ok(ModelCheckOutcome::Undecided {
                cause: UndecidedCause::UndecidedSuccessor,
                stats: self.stats(),
            }),
            Err(End::Stopped(stop)) => Ok(ModelCheckOutcome::Stopped {
                stop: *stop,
                stats: self.stats(),
            }),
            Err(End::Fault(fault)) => Err(ModelCheckRefusal::Fault(fault)),
            Err(End::Refusal(refusal)) => Err(refusal),
            Err(End::Violated(_)) => Err(fault("the-second-phase-returns-its-lasso")),
        }
    }

    /// The abstract operations the protocol has a step of from `candidate`'s
    /// configuration (FR-899 "Abstract protocol subjects"): the applications
    /// of its attempt steps, not what the configuration's model state would
    /// enable on its own.
    fn protocol_enabled(
        &self,
        protocol: &AbstractProtocolSystem<'_>,
        candidate: &ProtocolCandidate,
        transitions: &mut usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelTransition>, End> {
        if *transitions >= self.limits.limits.max_transitions {
            return Err(Self::stopped(
                ModelCheckLimit::MaxTransitions,
                widen(self.limits.limits.max_transitions),
            ));
        }
        let expansion = protocol
            .successors(candidate, ctx)
            .map_err(|stop| self.expansion_stop(stop, ctx))?;
        *transitions = transitions.saturating_add(expansion.successors.len());
        if expansion
            .findings
            .iter()
            .any(ModelFinding::leaves_successors_undecided)
        {
            return Err(End::Undecided(SafetyUndecided::Undetermined(
                Undetermined::UndecidedSuccessor,
            )));
        }
        let mut applications: Vec<ModelTransition> = Vec::new();
        for (transition, _) in &expansion.successors {
            if let Some(application) = transition.application() {
                if !applications.contains(application) {
                    applications.push(application.clone());
                }
            }
        }
        Ok(applications)
    }

    /// The transition identities the abstract subject enables from each
    /// product state's mapped state (CO-2), in the order of `nodes`.
    #[implements("FR-143-AC-1")]
    fn abstract_enabled(&mut self, ctx: &mut EvalContext<'_>) -> Result<AbstractEnabledRows, End> {
        let mut enabled = Vec::with_capacity(self.nodes.len());
        let mut candidates_enabled = Vec::with_capacity(self.nodes.len());
        let mut transitions = self.transitions;
        for node in &self.nodes {
            Self::poll(ctx)?;
            let mut here = Vec::new();
            let mut candidate_enabled = Vec::new();
            let keys: &EvalContext<'_> = ctx;
            let candidates = if let Some(protocol) = self.abstract_protocol {
                node.position
                    .abstract_protocol_states
                    .iter()
                    .map(|candidate| {
                        let state = protocol.model_state(candidate).ok_or_else(|| {
                            fault("a-protocol-candidate-has-an-abstract-model-state")
                        })?;
                        let key = candidate_key(protocol, candidate, keys, "state-encodes")?;
                        Ok((key, state.state().clone(), Some(candidate.clone())))
                    })
                    .collect::<Result<Vec<_>, End>>()?
            } else {
                node.position
                    .abstract_states
                    .iter()
                    .map(|candidate| {
                        let (key, _) = self
                            .abstract_system
                            .state_key_of(candidate, keys)
                            .map_err(|error| key_end(error, keys, "state-encodes"))?;
                        Ok((key, candidate.clone(), None))
                    })
                    .collect::<Result<Vec<_>, End>>()?
            };
            for (ordinal, (key, candidate, protocol_candidate)) in
                candidates.into_iter().enumerate()
            {
                if let (Some(protocol), Some(configuration)) =
                    (self.abstract_protocol, &protocol_candidate)
                {
                    let candidate_transitions =
                        self.protocol_enabled(protocol, configuration, &mut transitions, ctx)?;
                    here.extend(candidate_transitions.iter().cloned());
                    candidate_enabled.push(CandidateEnabled {
                        ordinal,
                        key,
                        protocol: protocol_candidate,
                        transitions: candidate_transitions,
                    });
                    continue;
                }
                if transitions >= self.limits.limits.max_transitions {
                    return Err(Self::stopped(
                        ModelCheckLimit::MaxTransitions,
                        widen(self.limits.limits.max_transitions),
                    ));
                }
                let expansion = self
                    .abstract_system
                    .expand_state(&candidate, ctx)
                    .map_err(|stop| self.expansion_stop(stop, ctx))?;
                transitions = transitions.saturating_add(expansion.successors.len());
                if expansion
                    .findings
                    .iter()
                    .any(|finding| matches!(finding, ModelFinding::ContractUndetermined { .. }))
                {
                    return Err(End::Undecided(SafetyUndecided::Undetermined(
                        Undetermined::UndecidedSuccessor,
                    )));
                }
                let candidate_transitions = expansion
                    .successors
                    .into_iter()
                    .map(|(transition, _)| transition)
                    .collect::<Vec<_>>();
                here.extend(candidate_transitions.iter().cloned());
                candidate_enabled.push(CandidateEnabled {
                    ordinal,
                    key,
                    protocol: protocol_candidate,
                    transitions: candidate_transitions,
                });
            }
            enabled.push(here);
            candidates_enabled.push(candidate_enabled);
        }
        self.transitions = transitions;
        Ok((enabled, candidates_enabled))
    }

    /// The second phase: the first violated class of `F_A`, as its lasso, or
    /// `Holds` when none is violated.
    #[implements("FR-143-AC-5")]
    fn second_phase(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelCheckOutcome<ConcreteTransition>, End> {
        Self::poll(ctx)?;
        let (enabled, candidate_enabled) = self.abstract_enabled(ctx)?;
        let mut identities = BTreeMap::new();
        for transition in enabled.iter().flatten() {
            let order = Self::encoding(self.abstract_system.transition_key(transition))?;
            identities
                .entry(order)
                .or_insert_with(|| transition.clone());
        }
        let identities: Vec<ModelTransition> = identities.into_values().collect();
        let abstract_fairness: Vec<_> = abstract_operation_fairness(self.refinement)
            .cloned()
            .collect();
        let classes = (self.classes_of)(self.abstract_system, &abstract_fairness, &identities)
            .map_err(End::Fault)?;
        let transitions: Vec<ConcreteTransition> = self
            .nodes
            .iter()
            .flat_map(|node| &node.edges)
            .filter_map(|edge| edge.transition.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        #[expect(
            clippy::mutable_key_type,
            reason = "transition ordering excludes binder metadata; Integer ordering reads sign and limbs, not its cache"
        )]
        let numbered: BTreeMap<&ConcreteTransition, Identity> = transitions
            .iter()
            .enumerate()
            .map(|(index, transition)| (transition, Identity::new(widen(index))))
            .collect();
        let identity = |transition: &ConcreteTransition| {
            numbered
                .get(transition)
                .copied()
                .ok_or_else(|| fault("every-edge-transition-is-numbered"))
        };
        let concrete_fairness: Vec<_> = concrete_operation_fairness(self.refinement)
            .cloned()
            .collect();
        let constraints = if let Some(protocol) = self.concrete_protocol {
            let members = protocol
                .fairness_set(&concrete_fairness)
                .map_err(|_| fault("concrete-protocol-fairness-resolves"))?;
            let steps = transitions
                .iter()
                .filter_map(|step| match step {
                    ConcreteTransition::Protocol(transition) => Some(transition.as_ref().clone()),
                    ConcreteTransition::Model(_) => None,
                })
                .collect::<Vec<_>>();
            fsl_eval::simulation::protocol::protocol_constraints(&members, &steps, |transition| {
                transitions
                    .binary_search_by(|known| match known {
                        ConcreteTransition::Model(_) => std::cmp::Ordering::Less,
                        ConcreteTransition::Protocol(known) => known.as_ref().cmp(transition),
                    })
                    .map(|index| Identity::new(widen(index)))
                    .map_err(|_| {
                        InternalFault::new("refinement-check", "protocol-edge-is-numbered")
                    })
            })
            .map_err(|_| fault("concrete-protocol-classes-resolve"))?
            .into_iter()
            .map(|(_, constraint)| constraint)
            .collect()
        } else {
            let steps = transitions
                .iter()
                .filter_map(ConcreteTransition::application)
                .cloned()
                .collect::<Vec<_>>();
            fairness_constraints(self.concrete, &concrete_fairness, &steps, |step| {
                identity(&ConcreteTransition::Model(step.clone()))
            })?
        };
        if self.abstract_protocol.is_some()
            || object_mappings(self.refinement).any(|object| !object.hidden().is_empty())
        {
            return self.hidden_candidate_liveness(
                &candidate_enabled,
                &classes,
                &abstract_fairness,
                &numbered,
                &constraints,
                ctx,
            );
        }
        for class in &classes {
            let constraint = abstract_fairness
                .get(class.constraint())
                .ok_or_else(|| fault("an-abstract-class-names-its-constraint"))?;
            let strong = constraint.kind() == FairnessKind::Strong;
            let (graph, vertices) = self.fair_graph(class, &identity, &enabled, strong)?;
            let within: BTreeSet<Vertex> = if strong {
                vertices.iter().copied().collect()
            } else {
                vertices
                    .iter()
                    .zip(&enabled)
                    .filter(|(_, here)| class.is_enabled_in(here))
                    .map(|(vertex, _)| *vertex)
                    .collect()
            };
            let analyses = match analyze(&graph, &within, &constraints, ctx.bounds().cancel()) {
                Ok(analyses) => analyses,
                Err(FairnessError::Cancelled) => {
                    Self::poll(ctx)?;
                    return Err(End::Fault(InternalFault::new(
                        "refinement-check",
                        "a-cancelled-run-has-a-cause",
                    )));
                }
                Err(FairnessError::UnknownVertex { .. } | FairnessError::EmptyLoop) => {
                    return Err(fault("the-fairness-graph-is-built-from-the-product").into());
                }
            };
            if let Some(passing) = Analysis::first_fair_in(&analyses) {
                let model = FairModel { graph, constraints };
                return self.lasso(class, &model, passing, &transitions);
            }
        }
        Ok(ModelCheckOutcome::HoldsReduced {
            reductions: Vec::new(),
            stats: self.stats(),
        })
    }

    #[expect(
        clippy::mutable_key_type,
        reason = "transition ordering excludes binder metadata; Integer ordering reads sign and limbs, not its cache"
    )]
    fn hidden_candidate_liveness(
        &mut self,
        enabled: &[Vec<CandidateEnabled>],
        classes: &[AbstractClass],
        abstract_fairness: &[FairnessConstraint],
        concrete_numbers: &BTreeMap<&ConcreteTransition, Identity>,
        concrete_constraints: &[Constraint],
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelCheckOutcome<ConcreteTransition>, End> {
        if classes.is_empty() || self.nodes.is_empty() {
            return Ok(ModelCheckOutcome::HoldsReduced {
                reductions: Vec::new(),
                stats: self.stats(),
            });
        }
        let abstract_identities: Vec<ModelTransition> = enabled
            .iter()
            .flatten()
            .flat_map(|candidate| candidate.transitions.iter().cloned())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let abstract_numbers: BTreeMap<&ModelTransition, Identity> = abstract_identities
            .iter()
            .enumerate()
            .map(|(index, transition)| (transition, Identity::new(widen(index))))
            .collect();
        let abstract_identity = |transition: &ModelTransition| {
            abstract_numbers
                .get(transition)
                .copied()
                .ok_or_else(|| fault("every-candidate-transition-is-numbered"))
        };
        let abstract_constraints = fairness_constraints(
            self.abstract_system,
            abstract_fairness,
            &abstract_identities,
            abstract_identity,
        )
        .map_err(End::Refusal)?;
        for start in 0..self.nodes.len() {
            Self::poll(ctx)?;
            let neutral = WalkSummary {
                concrete: neutral_label(concrete_constraints.len()),
                candidates: candidate_identity_relation(enabled[start].iter(), classes.len()),
            };
            let mut seen = vec![Vec::<WalkSummary>::new(); self.nodes.len()];
            seen[start].push(neutral.clone());
            let mut queue = VecDeque::from([(start, neutral, Vec::<RetainedPathEdge>::new())]);
            while let Some((source, summary, path)) = queue.pop_front() {
                Self::poll(ctx)?;
                let edges = self
                    .nodes
                    .get(source)
                    .ok_or_else(|| fault("a-summary-names-a-product-state"))?
                    .edges
                    .clone();
                for (edge_index, edge) in edges.iter().enumerate() {
                    let target = usize::try_from(edge.post)
                        .map_err(|_| fault("a-summary-edge-names-a-product-state"))?;
                    let edge_concrete = self.concrete_edge_label(
                        source,
                        edge,
                        concrete_numbers,
                        concrete_constraints,
                    )?;
                    let edge_candidates = self.candidate_edge_relation(
                        source,
                        target,
                        &edge.taken,
                        enabled,
                        classes,
                        ctx,
                    )?;
                    let (candidate_relation, compositions) =
                        compose_candidate_relations(&summary.candidates, &edge_candidates);
                    self.charge_summary_work(compositions.saturating_add(1))?;
                    if candidate_relation.is_empty() {
                        continue;
                    }
                    let next = WalkSummary {
                        concrete: compose_fair_labels(&summary.concrete, &edge_concrete),
                        candidates: candidate_relation,
                    };
                    let mut next_path = path.clone();
                    next_path.push((source, edge_index));
                    if target == start
                        && concrete_label_is_fair(&next.concrete, concrete_constraints)
                    {
                        let idempotent = self.idempotent_power(&next.candidates, ctx)?;
                        if !idempotent_has_fair_candidate(&idempotent, classes, abstract_fairness) {
                            let fair_candidate = if self.abstract_protocol.is_some() {
                                false
                            } else {
                                self.candidate_lasso_has_fair_run(
                                    &CandidateFairnessContext {
                                        path: &next_path,
                                        enabled,
                                        classes,
                                        abstract_fairness,
                                        numbered: &abstract_numbers,
                                        constraints: &abstract_constraints,
                                    },
                                    FairScope::Through(abstract_fairness.len().saturating_sub(1)),
                                    ctx,
                                )?
                            };
                            if fair_candidate {
                                return Err(
                                    fault("candidate-summary-agrees-with-lasso-check").into()
                                );
                            }
                            let context = CandidateFairnessContext {
                                path: &next_path,
                                enabled,
                                classes,
                                abstract_fairness,
                                numbered: &abstract_numbers,
                                constraints: &abstract_constraints,
                            };
                            let failing =
                                self.first_unsatisfied_fairness_prefix(&context, &idempotent, ctx)?;
                            return self.hidden_counterexample(start, &next_path, failing);
                        }
                        let fair_candidate = if self.abstract_protocol.is_some() {
                            true
                        } else {
                            self.candidate_lasso_has_fair_run(
                                &CandidateFairnessContext {
                                    path: &next_path,
                                    enabled,
                                    classes,
                                    abstract_fairness,
                                    numbered: &abstract_numbers,
                                    constraints: &abstract_constraints,
                                },
                                FairScope::Through(abstract_fairness.len().saturating_sub(1)),
                                ctx,
                            )?
                        };
                        if !fair_candidate {
                            return Err(fault("candidate-summary-agrees-with-lasso-check").into());
                        }
                    }
                    if insert_walk_summary(&mut seen[target], next.clone()) {
                        queue.push_back((target, next, next_path));
                    }
                }
            }
        }
        Ok(ModelCheckOutcome::HoldsReduced {
            reductions: Vec::new(),
            stats: self.stats(),
        })
    }

    fn charge_summary_work(&mut self, amount: usize) -> Result<(), End> {
        self.transitions = self.transitions.saturating_add(amount);
        if self.transitions > self.limits.limits.max_transitions {
            return Err(Self::stopped(
                ModelCheckLimit::MaxTransitions,
                widen(self.limits.limits.max_transitions),
            ));
        }
        Ok(())
    }

    #[expect(
        clippy::mutable_key_type,
        reason = "transition ordering excludes binder metadata; Integer ordering reads sign and limbs, not its cache"
    )]
    fn concrete_edge_label(
        &self,
        source: usize,
        edge: &CertifiedEdge,
        identities: &BTreeMap<&ConcreteTransition, Identity>,
        constraints: &[Constraint],
    ) -> Result<FairLabel, End> {
        let enabled = self
            .nodes
            .get(source)
            .ok_or_else(|| fault("a-fair-label-names-a-product-state"))?
            .edges
            .iter()
            .filter_map(|edge| edge.transition.as_ref())
            .map(|transition| {
                identities
                    .get(transition)
                    .copied()
                    .ok_or_else(|| fault("every-concrete-transition-is-numbered"))
            })
            .collect::<Result<BTreeSet<_>, _>>()?;
        let label = match &edge.transition {
            Some(transition) => EdgeLabel::Transition(
                identities
                    .get(transition)
                    .copied()
                    .ok_or_else(|| fault("every-concrete-transition-is-numbered"))?,
            ),
            None => EdgeLabel::Stutter,
        };
        Ok(constraints
            .iter()
            .map(|constraint| {
                let enabled = constraint.is_enabled_in(&enabled).unwrap_or(false);
                FairMark {
                    taken: constraint.is_taken_by(label),
                    enabled_somewhere: enabled,
                    enabled_everywhere: enabled,
                }
            })
            .collect())
    }

    fn candidate_edge_relation(
        &mut self,
        source: usize,
        target: usize,
        taken: &Taken,
        enabled: &[Vec<CandidateEnabled>],
        classes: &[AbstractClass],
        ctx: &mut EvalContext<'_>,
    ) -> Result<CandidateRelation, End> {
        let source_candidates = enabled
            .get(source)
            .ok_or_else(|| fault("candidate-edge-source-is-retained"))?;
        let target_candidates = enabled
            .get(target)
            .ok_or_else(|| fault("candidate-edge-target-is-retained"))?;
        let mut relation = CandidateRelation::new();
        match taken {
            Taken::Failing => return Err(fault("a-model-edge-is-never-failing").into()),
            Taken::CandidateSteps(rows) => {
                relation = candidate_steps_relation(
                    rows.iter().map(|row| {
                        (
                            row.pre_candidate,
                            row.pre_state.as_slice(),
                            row.transition.as_ref(),
                            row.post_candidate,
                            row.post_state.as_slice(),
                        )
                    }),
                    &candidate_enables(source_candidates),
                    &candidate_enables(target_candidates),
                    classes,
                )
                .map_err(|broken| fault(broken.invariant()))?;
            }
            Taken::Stutter => {
                relation = candidate_stutter_relation(
                    &candidate_enables(source_candidates),
                    &candidate_enables(target_candidates),
                    classes,
                );
            }
            Taken::Protocol(transitions) => {
                let protocol = self
                    .abstract_protocol
                    .ok_or_else(|| fault("a-protocol-edge-has-a-protocol-system"))?;
                for candidate in source_candidates {
                    let Some(protocol_candidate) = &candidate.protocol else {
                        return Err(fault("a-protocol-edge-has-a-protocol-source-candidate").into());
                    };
                    let expansion = protocol
                        .successors(protocol_candidate, ctx)
                        .map_err(|stop| self.expansion_stop(stop, ctx))?;
                    self.charge_summary_work(expansion.successors.len())?;
                    for (transition, post) in expansion.successors {
                        if !transitions.contains(&transition) {
                            continue;
                        }
                        let post_key = candidate_key(protocol, &post, ctx, "state-encodes")?;
                        let Some(target) = target_candidates
                            .iter()
                            .find(|target| target.key == post_key)
                        else {
                            continue;
                        };
                        let label = self.protocol_path_label(
                            &candidate.transitions,
                            &[],
                            std::slice::from_ref(&transition),
                            classes,
                            ctx,
                        )?;
                        insert_relation_label(
                            &mut relation,
                            (
                                (candidate.ordinal, candidate.key.clone()),
                                (target.ordinal, target.key.clone()),
                            ),
                            label,
                        );
                    }
                }
            }
            Taken::ProtocolTraces(traces) => {
                for candidate in source_candidates {
                    if candidate.protocol.is_none() {
                        return Err(
                            fault("a-protocol-trace-has-a-protocol-source-candidate").into()
                        );
                    }
                    for trace in traces
                        .iter()
                        .filter(|trace| trace.start_key == candidate.key)
                    {
                        let post_key = trace.candidate_keys.last().unwrap_or(&trace.start_key);
                        let Some(target) = target_candidates
                            .iter()
                            .find(|target| target.key == *post_key)
                        else {
                            continue;
                        };
                        let label = self.protocol_path_label(
                            &candidate.transitions,
                            trace
                                .candidates
                                .split_last()
                                .map_or(&[][..], |(_, interior)| interior),
                            &trace.transitions,
                            classes,
                            ctx,
                        )?;
                        insert_relation_label(
                            &mut relation,
                            (
                                (candidate.ordinal, candidate.key.clone()),
                                (target.ordinal, target.key.clone()),
                            ),
                            label,
                        );
                    }
                }
            }
            Taken::ProtocolPathRefs(paths) => {
                for candidate in source_candidates {
                    if candidate.protocol.is_none() {
                        return Err(
                            fault("a-protocol-trace-has-a-protocol-source-candidate").into()
                        );
                    }
                    for path in paths
                        .iter()
                        .filter(|path| path.seed.start_key == candidate.key)
                    {
                        let post_key = path.endpoint_key();
                        let Some(target) = target_candidates
                            .iter()
                            .find(|target| target.key.as_slice() == post_key)
                        else {
                            continue;
                        };
                        let label = self.protocol_path_ref_label(
                            &candidate.transitions,
                            path,
                            classes,
                            ctx,
                        )?;
                        insert_relation_label(
                            &mut relation,
                            (
                                (candidate.ordinal, candidate.key.clone()),
                                (target.ordinal, target.key.clone()),
                            ),
                            label,
                        );
                    }
                }
            }
            Taken::Abstract(_) => {
                return Err(fault("hidden-product-edge-retains-candidate-steps").into());
            }
        }
        Ok(relation)
    }

    /// The fairness label of one protocol path (FR-899 "Abstract protocol
    /// subjects"): a class is enabled at a configuration when the protocol
    /// has a step of it from there, and taken when a step of the path applies
    /// it. The configurations the path passes through are the candidate's
    /// start (`start_enabled`, already read) and each `interior`
    /// configuration, which FR-148 places in the candidate set; the class is
    /// enabled somewhere when any of them enables it and everywhere when all
    /// do.
    fn protocol_path_label(
        &mut self,
        start_enabled: &[ModelTransition],
        interior: &[ProtocolCandidate],
        path: &[fsl_eval::simulation::protocol::ProtocolTransition],
        classes: &[AbstractClass],
        ctx: &mut EvalContext<'_>,
    ) -> Result<FairLabel, End> {
        let protocol = self
            .abstract_protocol
            .ok_or_else(|| fault("a-protocol-path-has-a-protocol-system"))?;
        let mut enabled_sets = vec![start_enabled.to_vec()];
        for configuration in interior {
            let mut count = self.transitions;
            enabled_sets.push(self.protocol_enabled(protocol, configuration, &mut count, ctx)?);
            self.transitions = count;
        }
        Ok(classes
            .iter()
            .map(|class| FairMark {
                taken: class.is_taken_along(path),
                enabled_somewhere: enabled_sets.iter().any(|set| class.is_enabled_in(set)),
                enabled_everywhere: enabled_sets.iter().all(|set| class.is_enabled_in(set)),
            })
            .collect())
    }

    fn protocol_path_ref_label(
        &mut self,
        start_enabled: &[ModelTransition],
        path: &ProtocolPathRef,
        classes: &[AbstractClass],
        ctx: &mut EvalContext<'_>,
    ) -> Result<FairLabel, End> {
        let protocol = self
            .abstract_protocol
            .ok_or_else(|| fault("a-protocol-path-has-a-protocol-system"))?;
        let mut enabled_somewhere = vec![false; classes.len()];
        let mut enabled_everywhere = vec![true; classes.len()];
        let mut observe = |enabled: &[ModelTransition]| {
            for (index, class) in classes.iter().enumerate() {
                let here = class.is_enabled_in(enabled);
                enabled_somewhere[index] |= here;
                enabled_everywhere[index] &= here;
            }
        };
        observe(start_enabled);
        let include_seed = if path.tail.is_some() {
            path.seed.candidates.as_slice()
        } else {
            path.seed
                .candidates
                .get(..path.seed.candidates.len().saturating_sub(1))
                .unwrap_or_default()
        };
        for candidate in include_seed {
            let mut count = self.transitions;
            let enabled = self.protocol_enabled(protocol, candidate, &mut count, ctx)?;
            self.transitions = count;
            observe(&enabled);
        }
        let mut taken = classes
            .iter()
            .map(|class| class.is_taken_along(&path.seed.transitions))
            .collect::<Vec<_>>();
        let mut node = path.tail.as_deref();
        if let Some(endpoint) = node {
            for (index, class) in classes.iter().enumerate() {
                taken[index] |= endpoint
                    .transition
                    .applied_application()
                    .is_some_and(|transition| class.covers(transition));
            }
            node = endpoint.previous.as_deref();
        }
        while let Some(current) = node {
            let mut count = self.transitions;
            let enabled =
                self.protocol_enabled(protocol, current.candidate.as_ref(), &mut count, ctx)?;
            self.transitions = count;
            observe(&enabled);
            for (index, class) in classes.iter().enumerate() {
                taken[index] |= current
                    .transition
                    .applied_application()
                    .is_some_and(|transition| class.covers(transition));
            }
            node = current.previous.as_deref();
        }
        Ok((0..classes.len())
            .map(|index| FairMark {
                taken: taken[index],
                enabled_somewhere: enabled_somewhere[index],
                enabled_everywhere: enabled_everywhere[index],
            })
            .collect())
    }

    fn idempotent_power(
        &mut self,
        relation: &CandidateRelation,
        ctx: &EvalContext<'_>,
    ) -> Result<CandidateRelation, End> {
        let mut power = relation.clone();
        loop {
            Self::poll(ctx)?;
            let (squared, work) = compose_candidate_relations(&power, &power);
            self.charge_summary_work(work.max(1))?;
            if squared == power {
                return Ok(power);
            }
            power = squared;
        }
    }

    fn candidate_lasso_has_fair_run(
        &self,
        context: &CandidateFairnessContext<'_>,
        scope: FairScope,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, End> {
        let mut positions = Vec::with_capacity(context.path.len());
        for (product, _) in context.path {
            let candidates = context
                .enabled
                .get(*product)
                .ok_or_else(|| fault("candidate-lasso-position-is-retained"))?;
            positions.push(
                candidates
                    .iter()
                    .map(|candidate| {
                        Ok(CandidateFairState {
                            ordinal: candidate.ordinal,
                            key: candidate.key.clone(),
                            enabled: candidate
                                .transitions
                                .iter()
                                .map(|transition| {
                                    context.numbered.get(transition).copied().ok_or_else(|| {
                                        fault("every-candidate-transition-is-numbered")
                                    })
                                })
                                .collect::<Result<Vec<_>, _>>()?,
                        })
                    })
                    .collect::<Result<Vec<_>, End>>()?,
            );
        }
        let mut steps = Vec::with_capacity(context.path.len());
        for (product, edge_index) in context.path {
            let edge = self
                .nodes
                .get(*product)
                .and_then(|node| node.edges.get(*edge_index))
                .ok_or_else(|| fault("candidate-lasso-edge-is-retained"))?;
            let Taken::CandidateSteps(rows) = &edge.taken else {
                return Err(fault("candidate-lasso-edge-retains-candidate-steps").into());
            };
            steps.push(
                rows.iter()
                    .map(|row| {
                        Ok(CandidateFairStep {
                            pre_candidate: row.pre_candidate,
                            pre_state: row.pre_state.clone(),
                            transition: row
                                .transition
                                .as_ref()
                                .map(|transition| {
                                    context.numbered.get(transition).copied().ok_or_else(|| {
                                        fault("every-candidate-transition-is-numbered")
                                    })
                                })
                                .transpose()?,
                            post_candidate: row.post_candidate,
                            post_state: row.post_state.clone(),
                            interior: Vec::new(),
                        })
                    })
                    .collect::<Result<Vec<_>, End>>()?,
            );
        }
        let selected = context
            .classes
            .iter()
            .enumerate()
            .filter(|(_, class)| scope.covers(class.constraint()))
            .filter_map(|(index, _)| context.constraints.get(index).cloned())
            .collect::<Vec<_>>();
        match candidate_lasso_has_fair_run(&positions, &steps, &selected, ctx.bounds().cancel()) {
            Ok(fair) => Ok(fair),
            Err(CandidateLivenessError::Fairness(FairnessError::Cancelled)) => {
                Self::poll(ctx)?;
                Err(fault("candidate-lasso-check-was-cancelled").into())
            }
            Err(CandidateLivenessError::InvalidGraph)
            | Err(CandidateLivenessError::Fairness(_)) => {
                Err(fault("candidate-lasso-is-a-closed-finite-graph").into())
            }
        }
    }

    fn first_unsatisfied_fairness_prefix(
        &self,
        context: &CandidateFairnessContext<'_>,
        summary: &CandidateRelation,
        ctx: &EvalContext<'_>,
    ) -> Result<FairnessConstraint, End> {
        // FR-899's naming rule: the first constraint every candidate cycle
        // violates on its own; when each is satisfiable alone, the least
        // prefix no candidate cycle satisfies jointly.
        let fair_in = |scope: FairScope| -> Result<bool, End> {
            if self.abstract_protocol.is_some() {
                Ok(idempotent_has_fair_candidate_in(
                    summary,
                    context.classes,
                    context.abstract_fairness,
                    scope,
                ))
            } else {
                self.candidate_lasso_has_fair_run(context, scope, ctx)
            }
        };
        for (index, constraint) in context.abstract_fairness.iter().enumerate() {
            if !fair_in(FairScope::Only(index))? {
                return Ok(constraint.clone());
            }
        }
        for (index, constraint) in context.abstract_fairness.iter().enumerate() {
            if !fair_in(FairScope::Through(index))? {
                return Ok(constraint.clone());
            }
        }
        Err(fault("an-unsatisfied-candidate-fairness-prefix-exists").into())
    }

    fn hidden_counterexample(
        &self,
        start: usize,
        loop_path: &[RetainedPathEdge],
        constraint: FairnessConstraint,
    ) -> Result<ModelCheckOutcome<ConcreteTransition>, End> {
        let mut prefix = Vec::new();
        let mut cursor = start;
        while let Some((parent, step)) = &self.nodes[cursor].parent {
            prefix.push(untimed_step(step));
            cursor = *parent;
        }
        prefix.reverse();
        let initial_state = self.nodes[cursor].initial_index;
        let entry = prefix.len();
        let mut stutters = 0_usize;
        for (source, edge_index) in loop_path {
            let edge = self
                .nodes
                .get(*source)
                .and_then(|node| node.edges.get(*edge_index))
                .ok_or_else(|| fault("hidden-counterexample-edge-is-retained"))?;
            match &edge.transition {
                Some(transition) => {
                    let target = usize::try_from(edge.post)
                        .map_err(|_| fault("hidden-counterexample-target-is-retained"))?;
                    let post = self.nodes[target].key.clone();
                    prefix.push(ModelStep {
                        transition: transition.clone(),
                        post_state: fsl_eval::simulation::StateKey::from_canonical_bytes(post),
                        delay: None,
                    });
                }
                None => stutters += 1,
            }
        }
        if stutters > 0 && stutters != loop_path.len() {
            return Err(fault("hidden-counterexample-loop-is-uniformly-stuttering").into());
        }
        Ok(ModelCheckOutcome::Violated {
            counterexample: Box::new(TemporalCounterexample {
                initial_state,
                prefix,
                over_binding: None,
                fairness: self.fairness.clone(),
                kind: CounterexampleKind::Formula,
                lasso: Some(Lasso {
                    entry,
                    terminal_stutter: stutters > 0,
                    terminal_stutter_delay: None,
                }),
                refinement: Some(RefinementFailure::HiddenUnfair { constraint }),
                blocked: Vec::new(),
                final_delay: None,
                closure_stutters: Vec::new(),
            }),
            stats: self.stats(),
        })
    }

    /// The retained graph as the fairness kernels read it for `class`: a
    /// vertex per product state holding the concrete identities enabled
    /// there, and an edge per retained edge that does not take `class`.
    /// Strong classes add their enabled vertices as a Büchi acceptance set;
    /// weak classes are restricted to vertices that enable the class.
    fn fair_graph(
        &self,
        class: &AbstractClass,
        identity: &impl Fn(&ConcreteTransition) -> Result<Identity, ModelCheckRefusal>,
        enabled: &[Vec<ModelTransition>],
        strong: bool,
    ) -> Result<(Graph, Vec<Vertex>), ModelCheckRefusal> {
        let mut graph = Graph::new();
        let mut vertices = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let enabled = node
                .edges
                .iter()
                .filter_map(|edge| edge.transition.as_ref())
                .map(identity)
                .collect::<Result<Vec<_>, _>>()?;
            vertices.push(graph.add_vertex(enabled));
        }
        let vertex = |at: usize| {
            vertices
                .get(at)
                .copied()
                .ok_or_else(|| fault("an-edge-names-a-product-state"))
        };
        for (source, node) in self.nodes.iter().enumerate() {
            for edge in node
                .edges
                .iter()
                .filter(|edge| !class.is_taken_by(&edge.taken))
            {
                let label = match &edge.transition {
                    Some(transition) => EdgeLabel::Transition(identity(transition)?),
                    None => EdgeLabel::Stutter,
                };
                let target = usize::try_from(edge.post)
                    .map_err(|_| fault("an-edge-names-a-product-state"))?;
                graph
                    .add_edge(vertex(source)?, vertex(target)?, label)
                    .map_err(|_| fault("an-edge-joins-two-vertices"))?;
            }
        }
        if strong {
            let enabled_for_class = vertices
                .iter()
                .zip(enabled)
                .filter(|(_, transitions)| class.is_enabled_in(transitions))
                .map(|(vertex, _)| *vertex);
            graph
                .add_acceptance_set(enabled_for_class)
                .map_err(|_| fault("strong-abstract-acceptance-uses-existing-vertices"))?;
        }
        Ok((graph, vertices))
    }

    /// The canonical lasso into the passing component `passing`, which
    /// violates `class`: the tree path to its first state, then CX-5's greedy
    /// walk inside it. `Divergence` when every loop edge is a `stutter`,
    /// the concrete terminal stutter included, `AbstractUnfair` otherwise.
    fn lasso(
        &self,
        class: &AbstractClass,
        model: &FairModel,
        passing: &Analysis,
        transitions: &[ConcreteTransition],
    ) -> Result<ModelCheckOutcome<ConcreteTransition>, End> {
        let component: BTreeSet<Vertex> = passing.vertices().iter().copied().collect();
        let entry = *passing
            .vertices()
            .first()
            .ok_or_else(|| fault("a-component-has-a-vertex"))?;
        let walk = model.greedy_loop(&component, passing.removed(), entry)?;
        let mut prefix = Vec::new();
        let mut cursor = entry.index();
        while let Some((parent, step)) = &self.nodes[cursor].parent {
            prefix.push(untimed_step(step));
            cursor = *parent;
        }
        prefix.reverse();
        let initial_state = self.nodes[cursor].initial_index;
        let entry_position = prefix.len();
        let mut stutters = 0;
        let mut taking = false;
        for (from, edge) in &walk {
            let transition = match edge.label {
                EdgeLabel::Transition(identity) => Some(
                    usize::try_from(identity.value())
                        .ok()
                        .and_then(|index| transitions.get(index))
                        .ok_or_else(|| fault("a-loop-edge-is-a-numbered-transition"))?
                        .clone(),
                ),
                EdgeLabel::Stutter => None,
            };
            let target = edge.target.index();
            let certified = self.nodes[from.index()]
                .edges
                .iter()
                .find(|certified| {
                    certified.post == widen(target) && certified.transition == transition
                })
                .ok_or_else(|| fault("a-loop-edge-is-a-retained-edge"))?;
            taking |= match &certified.taken {
                Taken::Stutter => false,
                Taken::CandidateSteps(steps) => steps.iter().any(|step| step.transition.is_some()),
                Taken::Abstract(_)
                | Taken::Protocol(_)
                | Taken::ProtocolTraces(_)
                | Taken::ProtocolPathRefs(_) => true,
                Taken::Failing => false,
            };
            match transition {
                Some(transition) => {
                    let post_state = self.nodes[target].key.clone();
                    prefix.push(ModelStep {
                        transition,
                        post_state: fsl_eval::simulation::StateKey::from_canonical_bytes(
                            post_state,
                        ),
                        delay: None,
                    });
                }
                None => stutters += 1,
            }
        }
        // A terminal state has only its stutter edge, so a loop holds
        // stutter edges alone or model edges alone.
        if stutters > 0 && stutters != walk.len() {
            return Err(fault("a-loop-is-all-stutter-or-all-model-steps").into());
        }
        let constraint = abstract_operation_fairness(self.refinement)
            .nth(class.constraint())
            .ok_or_else(|| fault("a-class-names-a-constraint-of-the-set"))?
            .clone();
        let has_hidden = object_mappings(self.refinement).any(|object| !object.hidden().is_empty());
        let failure = if has_hidden {
            RefinementFailure::HiddenUnfair { constraint }
        } else if self.abstract_protocol.is_some() || taking {
            RefinementFailure::AbstractUnfair { constraint }
        } else {
            RefinementFailure::Divergence {
                constraint: Some(constraint),
                protocol_class: None,
            }
        };
        Ok(ModelCheckOutcome::Violated {
            counterexample: Box::new(TemporalCounterexample {
                initial_state,
                prefix,
                over_binding: None,
                fairness: self.fairness.clone(),
                kind: CounterexampleKind::Formula,
                lasso: Some(Lasso {
                    entry: entry_position,
                    terminal_stutter: stutters > 0,
                    terminal_stutter_delay: None,
                }),
                refinement: Some(failure),
                blocked: Vec::new(),
                final_delay: None,
                closure_stutters: Vec::new(),
            }),
            stats: self.stats(),
        })
    }
}

fn candidate_identity_relation<'a>(
    candidates: impl Iterator<Item = &'a CandidateEnabled>,
    classes: usize,
) -> CandidateRelation {
    let mut relation = CandidateRelation::new();
    for candidate in candidates {
        insert_relation_label(
            &mut relation,
            (
                (candidate.ordinal, candidate.key.clone()),
                (candidate.ordinal, candidate.key.clone()),
            ),
            neutral_label(classes),
        );
    }
    relation
}

/// The checker's class key of the producer's class `class`.
fn class_key(class: fsl_eval::simulation::protocol::ProtocolClass) -> ProtocolClassKey {
    use fsl_eval::simulation::protocol::ProtocolClass;
    match class {
        ProtocolClass::Whole => ProtocolClassKey::Whole,
        ProtocolClass::Application(transition) => ProtocolClassKey::Application(transition),
        ProtocolClass::Thread(thread) => ProtocolClassKey::Thread(thread),
    }
}

#[cfg(test)]
#[path = "../../../tests/support/refinement_cas.rs"]
mod cas_fixture;

#[cfg(test)]
mod tests {
    use fsl_eval::simulation::protocol::StepKind;
    use ix_trace_rs::trace;

    use super::super::fair_summary::at_least_as_fair_for_test as at_least_as_fair;
    use super::cas_fixture::{cas_refines_counter, failing_compensation, key, World, SPEC};
    use super::*;
    use crate::model_check::refinement_protocol::step::ClosureSearch;

    fn request(world: &World) -> RefinementCheckRequest<'_> {
        RefinementCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            // A test request borrows the source refinement for the world's lifetime.
            refinement: Box::leak(Box::new(world.refinement())),
            concrete: ModelSubject {
                simulation: world.concrete_request(),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        }
    }

    fn failing(
        _: &ModelSystem<'_>,
        _: &[FairnessConstraint],
        _: &[ModelTransition],
    ) -> Result<Vec<AbstractClass>, InternalFault> {
        Err(InternalFault::new("refinement-liveness", "injected"))
    }

    #[trace("TC-2536")]
    #[test]
    fn a_weakly_enabled_everywhere_label_does_not_subsume_a_fair_label() {
        let enabled_everywhere = vec![FairMark {
            taken: false,
            enabled_somewhere: true,
            enabled_everywhere: true,
        }];
        let not_enabled_everywhere = vec![FairMark {
            taken: false,
            enabled_somewhere: true,
            enabled_everywhere: false,
        }];

        assert!(at_least_as_fair(
            &not_enabled_everywhere,
            &enabled_everywhere
        ));
        assert!(!at_least_as_fair(
            &enabled_everywhere,
            &not_enabled_everywhere
        ));

        let mut relation = CandidateRelation::new();
        let pair = ((0, vec![0]), (0, vec![0]));
        insert_relation_label(&mut relation, pair.clone(), enabled_everywhere);
        insert_relation_label(&mut relation, pair.clone(), not_enabled_everywhere.clone());

        assert_eq!(relation.get(&pair), Some(&vec![not_enabled_everywhere]));
    }

    include!("refine_tests/second_phase_fault.rs");

    include!("refine_tests/failing_compensation.rs");
}
