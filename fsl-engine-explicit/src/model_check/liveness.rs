// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126 (ADR-018 EN-1) for a liveness (TP-4) clause: the product of the
//! subject's state graph with the generalized Büchi automaton of the
//! clause's negation, retained edge by edge, and the second phase over it.
//!
//! One binding of the clause's `over` parameter is one product. Each is a
//! FR-101 [`TransitionSystem`] explored by EN-1's own [`retain`] in FR-101's
//! canonical order: its state is (model state, automaton state), its key is
//! (FR-101 state key, automaton state index), and under infinite-trace a
//! terminal model state continues along its stutter edge (ADR-018 SM-4).
//! A position's letter is read when the product state for it is created,
//! before the automaton steps on it (UE-4).
//!
//! The first phase is a scan of the retained states in discovery order for
//! the first whose letter is undefined, whose expansion evaluated a contract
//! conjunction undefined (UE-6), or whose expansion left one refused (V-6).
//! A model state reached where the negation automaton has no move starts no
//! violating run, but its letters and contracts are still examined (UE-1):
//! a model-only pass from those states, over the model states no product
//! state already covers, ranks its findings with the first phase's by depth.
//! Those states are not product states and count toward no limit or total.
//!
//! Bindings are decided in FR-125's canonical instance order. For each
//! binding, the first phase and model-only pass settle its canonical
//! breadth-first finding; if neither finds a violation, the second phase
//! settles that binding's canonical lasso. Each binding settles on its own
//! (`decide_binding`) and the one fold of `fsl-engine-kernel` (`InstanceFold`) picks
//! the item's outcome: the first refuted binding refutes the item and ends
//! the loop; a binding that ends undecided, at a horizon, at a bound, at a
//! state constraint or on a per-binding limit (`max_candidates`,
//! `max_automaton_states`) is not proved and the next binding is decided; a
//! run-level end (`max_states`, `max_transitions`, the value limits,
//! `analysis.retained_bytes`, cancellation: `instance_end`) ends the loop and
//! reports the first not-proved binding, or itself when none or when it is a
//! cancellation (FR-126 "TP-4 items", FSpec FR-361). A proof needs every
//! binding proved. Findings and lassos from different bindings are never
//! ranked against one another.
//!
//! Each binding's second phase decomposes its retained graph into strongly
//! connected components in
//! `fsl-eval`'s fairness kernels, passes a component that is non-trivial,
//! holds a state of every acceptance set and satisfies every weak
//! constraint (FA-4), and builds the canonical lasso (CX-5): the stem is the
//! breadth-first tree path to the first passing component's first state and
//! the loop is the greedy walk inside it. A component that satisfies the
//! weak constraints but starves a strong one is refined recursively (ADR-019
//! FS-2): the kernels remove the states where a starved strong constraint is
//! enabled and decide the remainder again, depth first, so the passing
//! component can be a sub-component of an SCC, and the greedy walk owes a
//! strong constraint an edge only when the component enables it somewhere
//! (FS-7). Enabledness is read from each
//! model state's own successor relation, never from product edges (FA-2).
//!
//! A product graph whose second phase finds no passing component proves the
//! item with FR-339's component certificate (`component`): the closure of the
//! explored product states and the partition of them into components, each
//! with the witness the fairness kernels found for it.
//!
//! Under symmetry (ADR-021 SYM-6, EI-3) each orbit of the `over` binding is
//! one product, bound to its first key in canonical instance order and
//! reduced by that key's stabiliser: every product state is canonicalised and every retained edge
//! keeps its permutation. The second phase then runs on the annotated
//! quotient (`quotient`, FR-153), which decides weak and strong fairness of
//! either granularity; a run with no fair accepting component settles
//! `HoldsReduced`, which no certificate covers (RV-1). Every counterexample
//! is concretised before it leaves (`concretise`, FR-161): its stem and, for
//! a lasso, its loop, repeated until the concrete state returns to the
//! concrete entry. A state constraint on a liveness clause (FR-158) cuts the
//! product at its boundary states, which are stored and read but never
//! expanded or stutter-extended; a run that finds no violation and stored one
//! settles `ConstraintReached`, for a protocol subject as for a model subject
//! (FR-158 "Protocol subjects").
//!
//! A protocol subject under `sc` or `tso` (FR-212, FR-228) is one more
//! [`LiveSubject`]: its products are explored and decided by the same
//! phases, the fairness filter reads the clause's fairness set over the
//! subject (its authored operation constraints, the protocol's scheduler
//! constraints and, under `tso`, flush fairness) over FR-212's classes of
//! protocol transition identities, and its run is never reduced. A `tso`
//! state that the store buffer bound left a store of unexpanded is
//! bound-limited (ADR-025 MB-3): a run that explored one settles
//! `MemoryBoundReached` in place of a proof or a counterexample, since the
//! cut store is enabled for the fairness filter (ADR-025 MF-4) and the
//! engine does not read it so.
//! For an `on each` protocol, an enabled activation at
//! `max_live_instances` is likewise left unexpanded (ADR-027 AE-4). A fair
//! lasso remains a counterexample; without one, any instance-limited state
//! settles `InstanceBoundReached` before the search horizon.
//!
//! Under partial-order reduction (ADR-021 POR-6 to POR-11) each product
//! state is expanded through the ample set `ample` chooses at its model
//! component: the fairness filter still reads each state's full enabled set
//! from its `Enabled` finding, and a run that completes to its horizon
//! settles `ReductionHorizon`.

mod fingerprint;
mod roots;

use filament_checked::model::temporal::CheckedTemporalClause;
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::{Hash, Hasher};
use std::num::NonZeroUsize;
use std::rc::Rc;
use std::sync::Arc;

use filament_checked::model::temporal::CaptureSite;
use filament_checked::model::temporal::FormulaNodeId as EvaluatorFormulaNodeId;
use filament_checked::model::temporal::FormulaNodeId as SourceFormulaNodeId;
use filament_exact::{CancelCause, Stop};
use fsl_eval::context::EvalContext;
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::stop_record::StopRecord;

use crate::model_check::exec;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::SubjectKind;
use fsl_eval::fairness::{
    analyze, Analysis, Constraint, EdgeLabel, FairnessError, Identity, Strength, Vertex,
};
use fsl_eval::model_subject::{
    C4MaterializedPosition, C4MaterializedRead, ModelInstance, ModelLetters, ProtocolSubject,
};
use fsl_eval::simulation::model::BorrowedPredicateError;
use fsl_eval::simulation::model::{
    check_model_bounds, guard_stop, EmptyClaim, GuardSite, GuardStop, ModelFinding, ModelSimState,
    ModelSystem, PredicateReading, PreparedClauseLetters,
};
use fsl_eval::simulation::protocol::{
    protocol_constraints, visible as protocol_visible, AnchorName, ClaimReads, FairnessOrigin,
    MemoryModel, ProtocolFairness, ProtocolFootprintError, ProtocolState, ProtocolSystem,
    ProtocolTransition,
};
use fsl_eval::simulation::ConstraintValue;
use fsl_eval::simulation::{
    any_affects, Bounded, Cut, Expansion, ExpansionFailure, ExplorationLimits, Footprint,
    InitialStateRefusal, InitialStream, Limit, OfferedReductions, Outcome, Permutation, Plain,
    SubjectSystem, SubjectTransition, SymmetryGroup, TransitionSystem,
};
use fsl_eval::simulation::{StateKey, StateKeyError};
use fsl_eval::temporal::{AtomReading, CaptureReading, UndefinedCause};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::{diagnostic::EncodingRefusal, Setting};
use fsl_replay_base::instance_records::vocabulary::{
    Combined, InstanceRecordStep, InstanceVerdict,
};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::{
    undefined_finding, ClosureStutter, CounterexampleKind, Lasso, ModelStep, StepSite,
    TemporalCounterexample, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::model_check::identity::{ClauseIdentity, ClauseRootRefusal};
use fsl_replay_base::model_check::item::{Instance, ItemRefusal, ModelCheckItem};
use fsl_replay_base::model_check::outcome::{
    AppliedReduction, MemoryCause, ModelCheckOutcome, Proviso, ReductionCause, RunStats,
    UndecidedCause,
};
use fsl_replay_base::proof_result::proof_certificate::ProofCertificate;
use fsl_replay_base::proof_result::{InstanceBound, MemoryBound, MemoryBoundMember};
use fsl_replay_base::result::terminal_data::{IncompleteCause, ModelCheckLimit};
use tl_mltl::discrete::{TemporalClosure, TemporalLiveState, TemporalLiveTransition};

use ix_trace_rs::implements;

use super::ample::{Atoms, Por};
use super::check::{
    atom_refusal, claim_bindings, empty_cause, expansion_stopped, key_refusal, not_simulated,
    precheck, refuse_capture_read, settle_stop, stopped_refusal, Admitted, ModelCheckRequest,
    BOUND_POSITIONS, EN1_STATE_OVERHEAD_BYTES,
};
use super::concretise::{Lift, LiftStop, PermuterOf};
use super::fair_walk::LoopEdge;
use super::fair_walk::{fairness_constraints, tree_path, FairModel, RetainedFairGraph};
use super::graph::{
    retain_materialized_product, Ample, Choice, GraphExploration, ProductStateId,
    ReconstructionError, Reduction, RetainConfig, RetainHooks, RetainedEdge, RetainedGraph,
    RetainedTransitionSystem, RetainedTypedIdentity, StateRebuildError,
};
use super::instance_end::{instance_end, End};
use super::product::{ProductKey, ProductTransition};
use super::quotient::{
    Analysis as QuotientAnalysis, Analyzer, Quotient, QuotientConstraint, QuotientEdge,
    QuotientStateId, QuotientStateIds, QuotientStop,
};
use super::reduce;
use super::temporal_product::{
    LiveTemporalProduct, TemporalPositionProgress, TemporalPositionRead, TemporalProduct,
    TemporalProductBinding, TemporalProductError, TemporalProductVisit, TemporalRowError,
};
use crate::model_check::refusal::LivenessRefusal;
use crate::model_check::refusal::ModelCheckRefusal;

mod component;

/// `resource_exhausted`/`insufficient-next-charge`, the code of an expansion
/// that stopped; [`Halt`] records which budget it was.
const STOPPED: CatalogCode = CatalogCode::new("resource_exhausted", "insufficient-next-charge");

/// Decide a TP-4 clause (FR-126 first and second phase).
///
/// # Errors
///
/// [`ModelCheckRefusal`] as [`check_model`](super::check_model) returns it,
/// and [`LivenessRefusal`] for a clause this engine does not decide yet.
#[implements("FR-126-AC-34", "FR-940-AC-61")]
#[implements("FR-621-AC-37")]
#[implements("FR-126-AC-35")]
#[implements("FR-127-AC-23")]
pub(super) fn check<'a>(
    request: &ModelCheckRequest<'a>,
    stutter_closure: bool,
    evidence: EvidenceMode,
    retained: &Budget,
    #[cfg(feature = "engine-probe")] probe: Option<&super::probe::ModelCheckProbe>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    execution_class: &mut Option<
        fsl_engine_kernel::model_check::runtime_contract::ExecutedRouteClass,
    >,
    ctx: &mut EvalContext<'_>,
) -> Result<super::check::ModelCheckRun<'a>, ModelCheckRefusal> {
    let without_system = |outcome| super::check::ModelCheckRun {
        outcome,
        system: None,
        binding: None,
        settlement_subject: None,
        execution_class: None,
    };
    let ModelCheckItem::Clause { clause, letters } = request.item else {
        return Err(fault("a-liveness-item-is-a-clause"));
    };
    let symmetric = !request.reductions.symmetry.is_empty();
    // The clause's identity is resolved from the package, as the safety path
    // does (FR-337-AC-5): the source route from its own emission, the package
    // route from its admitted bytes (FR-940); a package that gives it no root
    // refuses.
    let simulation = &request.subject.simulation;
    let identity = match (simulation.source_package(), simulation.admitted_package()) {
        (Some(package), _) => ClauseIdentity::resolve_for_run(
            fsl_package::provide_package,
            simulation,
            package,
            clause,
            request.temporal_clock_selections,
            ctx.bounds(),
            ctx.builder(),
        ),
        (None, Some(admitted)) => ClauseIdentity::of_admitted(
            &fsl_package::BarePackage::new(admitted),
            clause,
            ctx.bounds(),
            ctx.builder(),
        ),
        (None, None) => return Err(fault("liveness-reads-a-package")),
    };
    let root_cancelled = match identity {
        Ok(_) => None,
        Err(ClauseRootRefusal::Cancelled(cause)) => Some(cause),
        // A stopped resolution stays the run's stop.
        Err(refusal) => {
            return settle_stop(
                Err(ModelCheckRefusal::Item(ItemRefusal::ClauseRoot(refusal))),
                ctx,
            )
            .map(without_system);
        }
    };
    let max_candidates = request.subject.simulation.limits.expansion.max_candidates;
    let system = match ModelSystem::new(request.subject.simulation.clone(), ctx) {
        Ok(system) => system,
        Err(failure) => {
            return settle_stop(Err(ModelCheckRefusal::Admission(Box::new(failure))), ctx)
                .map(without_system);
        }
    };
    let outcome = (|| {
        check_model_bounds(&system, BOUND_POSITIONS, ctx).map_err(not_simulated)?;
        let group = if request.reductions.is_empty() {
            SymmetryGroup::default()
        } else {
            match precheck(
                &request.reductions,
                &request.item,
                &system,
                request.limits.limits.max_states,
                ctx,
            )? {
                Admitted::Group(group) => group,
                Admitted::Settled(outcome) => return Ok(outcome),
            }
        };
        // The instances are the keys of the universes of the populations that
        // admit the clause's `over` type (FR-125 Instancing); under symmetry one
        // per orbit, run under its stabiliser (FR-151 "Instances").
        let claim = claim_bindings(&system, &clause.over().1, ctx)?;
        let empty = claim.empty();
        let instances = claim.into_instances();
        refuse_capture_read(request.item, false)?;
        let bindings: Vec<Binding> = if symmetric {
            reduce::instance_groups(Some(&instances), &group)
                .into_iter()
                .filter_map(|instance| {
                    let representative = instance.representative?;
                    Some(Binding {
                        applied: Some(AppliedReduction::Symmetry {
                            groups: group.classes.clone(),
                            orbit: instance.orbit,
                            stabiliser: instance.group.classes.clone(),
                        }),
                        instance: representative,
                        group: instance.group,
                    })
                })
                .collect()
        } else {
            instances
                .into_iter()
                .map(|instance| Binding {
                    instance,
                    group: SymmetryGroup::default(),
                    applied: None,
                })
                .collect()
        };
        decide_bindings(
            &system,
            Bound {
                clause,
                letters,
                fairness: clause.fairness(),
                diagnostic_fairness: None,
                bindings: &bindings,
                memory_bound: None,
                message_bound: None,
                instance_bound: None,
                constraint: request.reductions.constraint.as_deref(),
                retained,
                root_cancelled,
                empty,
                certify: Certify {
                    instances: &|ctx: &EvalContext<'_>| {
                        request.item.instances_for_with_limits(
                            fsl_package::provide_package,
                            fsl_replay_base::model_check::item::ModelCheckInstanceContext {
                                subject: &request.subject,
                                system: &system,
                                temporal_clock_selections: request.temporal_clock_selections,
                                bounds: ctx.bounds(),
                                storage: ctx.builder(),
                            },
                            SubjectKind::Ordinary,
                            &request.limits,
                        )
                    },
                },
            },
            RunRequest {
                evidence,
                max_depth: request.max_depth,
                fingerprint: request.fingerprint,
                spill_memory_ceiling_bytes: request.spill_memory_ceiling_bytes,
                partial_order: request.reductions.partial_order,
                stutter_closure,
                limits: request.limits,
                max_candidates,
                #[cfg(feature = "engine-probe")]
                probe,
                #[cfg(not(feature = "engine-probe"))]
                _probe: std::marker::PhantomData,
            },
            accounting,
            Some(execution_class),
            ctx,
        )
    })();
    settle_stop(outcome, ctx).map(|outcome| super::check::ModelCheckRun {
        outcome,
        system: Some(system),
        binding: None,
        settlement_subject: None,
        execution_class: *execution_class,
    })
}

/// FR-126 and FR-212 for a liveness (TP-4) clause over a protocol subject
/// under `sc`: the same first and second phase over the product of the
/// protocol system with the clause's negation automaton, whose fairness
/// filter reads the clause's fairness set over the subject (its authored
/// operation constraints and, unless the protocol declares `scheduling
/// adversarial`, one `fair weak whole` scheduler constraint per thread
/// target) over FR-212's classes. A protocol subject offers no reduction.
///
/// # Errors
///
/// [`ModelCheckRefusal`] as [`check`] returns it.
#[derive(Clone, Copy)]
pub(super) struct ProtocolLivenessOptions<'c> {
    pub(super) evidence: EvidenceMode,
    pub(super) workers: usize,
    pub(super) limits: ModelCheckLimits,
    pub(super) fingerprint: Option<super::FingerprintOptions>,
    pub(super) spill_memory_ceiling_bytes: Option<u64>,
    pub(super) ignore_memory_constraints: bool,
    pub(super) instance_bound: Option<InstanceBound>,
    /// The request's state constraint (FR-158).
    pub(super) constraint: Option<&'c str>,
    /// Whether this liveness product is reduced by protocol ample sets.
    pub(super) partial_order: bool,
    /// The item's `analysis.retained_bytes` allowance.
    pub(super) retained: &'c Budget,
}

#[allow(
    clippy::too_many_arguments,
    reason = "protocol liveness inputs plus the explicit clock selection table"
)]
#[implements(
    "FR-159-AC-2",
    "FR-159-AC-3",
    "FR-337-AC-5",
    "FR-286-AC-31",
    "FR-621-AC-37"
)]
pub(super) fn check_protocol<M>(
    subject: &ProtocolSubject<'_>,
    system: &ProtocolSystem<'_, M>,
    memory_bound: Option<MemoryBound>,
    item: ModelCheckItem<'_>,
    temporal_clock_selections: &[fsl_package_base::TemporalClockSelection],
    max_depth: Option<usize>,
    options: ProtocolLivenessOptions<'_>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>
where
    M: MemoryModel + Sync,
    M::Component: Send + Sync,
{
    let outcome = decide_protocol(
        subject,
        system,
        memory_bound,
        item,
        temporal_clock_selections,
        max_depth,
        options,
        accounting,
        ctx,
    );
    settle_stop(outcome, ctx)
}

/// [`check_protocol`] before a carried stop is settled as the run's stop.
#[allow(
    clippy::too_many_arguments,
    reason = "protocol liveness inputs plus the explicit clock selection table"
)]
fn decide_protocol<M>(
    subject: &ProtocolSubject<'_>,
    system: &ProtocolSystem<'_, M>,
    memory_bound: Option<MemoryBound>,
    item: ModelCheckItem<'_>,
    temporal_clock_selections: &[fsl_package_base::TemporalClockSelection],
    max_depth: Option<usize>,
    options: ProtocolLivenessOptions<'_>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>
where
    M: MemoryModel + Sync,
    M::Component: Send + Sync,
{
    if let Some(name) = options.constraint {
        if !system.model().has_constraint(name) {
            return Err(ModelCheckRefusal::UnknownConstraint {
                name: name.to_owned(),
            });
        }
    }
    let ModelCheckItem::Clause { clause, letters } = item else {
        return Err(fault("a-liveness-item-is-a-clause"));
    };
    let model = system.model();
    let simulation = &subject.model.simulation;
    // Resolve the clause identity from its source emission or the admitted
    // package bytes, matching the model liveness route (FR-337-AC-5). The
    // package-only protocol route has no source unit to consult.
    let identity = match (simulation.source_package(), simulation.admitted_package()) {
        (Some(package), _) => ClauseIdentity::resolve_for_run(
            fsl_package::provide_package,
            simulation,
            package,
            clause,
            temporal_clock_selections,
            ctx.bounds(),
            ctx.builder(),
        ),
        (None, Some(admitted)) => ClauseIdentity::of_admitted(
            &fsl_package::BarePackage::new(admitted),
            clause,
            ctx.bounds(),
            ctx.builder(),
        ),
        (None, None) => return Err(fault("liveness-reads-a-package")),
    };
    let root_cancelled = match identity {
        Ok(_) => None,
        Err(ClauseRootRefusal::Cancelled(cause)) => Some(cause),
        Err(refusal) => return Err(ModelCheckRefusal::Item(ItemRefusal::ClauseRoot(refusal))),
    };
    let evaluator_clause = clause;
    let protocol_fairness = evaluator_clause.protocol_fairness();
    let full_fairness =
        system.fairness_set_with_targets(evaluator_clause.fairness(), protocol_fairness)?;
    let fairness: Vec<_> = if options.ignore_memory_constraints {
        full_fairness
            .iter()
            .filter(|member| member.origin() != FairnessOrigin::Memory)
            .cloned()
            .collect()
    } else {
        full_fairness.clone()
    };
    let diagnostic_fairness = (options.ignore_memory_constraints
        && full_fairness
            .iter()
            .any(|member| member.origin() == FairnessOrigin::Memory))
    .then_some(full_fairness.as_slice());
    let claim = claim_bindings(model, &clause.over().1, ctx)?;
    let empty = claim.empty();
    let bindings: Vec<Binding> = claim
        .into_instances()
        .into_iter()
        .map(|instance| Binding {
            instance,
            group: SymmetryGroup::default(),
            applied: None,
        })
        .collect();
    refuse_capture_read(item, false)?;
    decide_bindings(
        system,
        Bound {
            clause,
            letters,
            fairness: &fairness,
            diagnostic_fairness,
            bindings: &bindings,
            memory_bound,
            message_bound: system.channel_message_bound().map(|value| MemoryBound {
                member: MemoryBoundMember::MaxMessages,
                value,
            }),
            instance_bound: options.instance_bound,
            constraint: options.constraint,
            retained: options.retained,
            root_cancelled,
            empty,
            certify: Certify {
                instances: &|ctx: &EvalContext<'_>| {
                    item.instances_for_with_limits(
                        fsl_package::provide_package,
                        fsl_replay_base::model_check::item::ModelCheckInstanceContext {
                            subject: &subject.model,
                            system: model,
                            temporal_clock_selections,
                            bounds: ctx.bounds(),
                            storage: ctx.builder(),
                        },
                        SubjectKind::Protocol,
                        &options.limits,
                    )
                },
            },
        },
        RunRequest {
            evidence: options.evidence,
            max_depth,
            fingerprint: options.fingerprint,
            spill_memory_ceiling_bytes: options.spill_memory_ceiling_bytes,
            partial_order: options.partial_order,
            stutter_closure: false,
            limits: options.limits,
            max_candidates: simulation.limits.expansion.max_candidates,
            #[cfg(feature = "engine-probe")]
            probe: None,
            #[cfg(not(feature = "engine-probe"))]
            _probe: std::marker::PhantomData,
        },
        accounting,
        None,
        ctx,
    )
}

/// What a run decides over its subject: the clause, its letters and its
/// fairness set over the subject, the bindings it explores, and what the
/// request settles before any is explored.
struct Bound<'r, S: LiveSubject> {
    clause: &'r CheckedTemporalClause,
    letters: &'r dyn ModelLetters,
    fairness: &'r [Fair<S>],
    /// The original protocol fairness set when memory members are omitted
    /// for diagnostic liveness. Certificates and diagnostics use this set.
    diagnostic_fairness: Option<&'r [Fair<S>]>,
    bindings: &'r [Binding],
    /// The memory bound a protocol subject runs under, which a bound-limited
    /// state reaches (ADR-025 MB-4).
    memory_bound: Option<MemoryBound>,
    /// The per-channel occupancy bound for a protocol subject (FR-225).
    message_bound: Option<MemoryBound>,
    /// The live-instance bound a protocol liveness run explored under.
    instance_bound: Option<InstanceBound>,
    /// The cancellation that stopped the clause identity's resolution.
    /// The request's state constraint (FR-158).
    constraint: Option<&'r str>,
    /// The item's `analysis.retained_bytes` allowance, one for all bindings.
    retained: &'r Budget,
    root_cancelled: Option<CancelCause>,
    /// Why the clause has no instance (FR-125-AC-13), settled before any
    /// binding is explored.
    empty: Option<EmptyClaim>,
    certify: Certify<'r>,
}

/// What a proof's component certificate (FR-339) reads of the subject beside
/// the explored products.
struct Certify<'r> {
    /// The item's instances with the key contexts of their automaton states,
    /// in FR-125's canonical instance order, translated under the run's
    /// context.
    instances: &'r dyn Fn(&EvalContext<'_>) -> Result<Vec<Instance>, ItemRefusal>,
}

/// The bindings' run over `system`, after the settlements no exploration
/// reaches: a cancelled resolution or request, no initial state, no
/// instance.
#[implements("FR-126-AC-26", "FR-126-AC-3")]
#[implements("FR-621-AC-37")]
#[implements("FR-127-AC-23")]
fn decide_bindings<S: LiveSubject>(
    system: &S,
    bound: Bound<'_, S>,
    request: RunRequest<'_>,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    execution_class: Option<
        &mut Option<fsl_engine_kernel::model_check::runtime_contract::ExecutedRouteClass>,
    >,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome<Tr<S>>, ModelCheckRefusal> {
    let totals = Totals::default();
    if let Some(source) = bound.root_cancelled {
        return Ok(stopped(cancelled_stop(source), totals.stats(system)));
    }
    if let Err(stop) = exec::poll(ctx) {
        let record = exec::record(ctx, stop).map_err(stopped_refusal)?;
        return Ok(stopped(*record, totals.stats(system)));
    }
    if let Some(empty) = bound.empty {
        return Ok(ModelCheckOutcome::Undecided {
            cause: empty_cause(empty),
            stats: totals.stats(system),
        });
    }
    if bound.bindings.is_empty() {
        return Ok(ModelCheckOutcome::Undecided {
            cause: UndecidedCause::NoInstance,
            stats: totals.stats(system),
        });
    }
    let max_transitions = request.limits.limits.max_transitions;
    let spill = match super::graph::admit_spill(
        request.spill_memory_ceiling_bytes,
        request.fingerprint,
        accounting.as_deref_mut(),
    ) {
        Ok(spill) => spill,
        Err(bytes) => {
            return Ok(exhausted(
                ModelCheckLimit::SpillMemoryBytes,
                bytes,
                totals.stats(system),
            ))
        }
    };
    let run = Run {
        spill,
        system,
        clause: bound.clause,
        fairness: bound.fairness,
        diagnostic_fairness: bound.diagnostic_fairness,
        letters: bound.letters,
        temporal_template: OnceCell::new(),
        bindings: bound.bindings,
        memory_bound: bound.memory_bound,
        message_bound: bound.message_bound,
        instance_bound: bound.instance_bound,
        request,
        constraint: bound.constraint,
        retained: bound.retained,
        expansions: Rc::new(RefCell::new(BTreeMap::new())),
        dead_constrained: RefCell::new(StateKeySet::default()),
        transitions_left: Cell::new(max_transitions),
        lifted: Cell::new(0),
        dead_limited: RefCell::new(StateKeySet::default()),
        dead_message_limited: RefCell::new(StateKeySet::default()),
        certify: bound.certify,
    };
    if let Some(execution_class) = execution_class {
        *execution_class =
            Some(fsl_engine_kernel::model_check::runtime_contract::ExecutedRouteClass::General);
    }
    run.decide(totals, accounting, ctx)
}

/// The heap storage a model state retains; each field value is measured
/// under the route's bounds.
///
/// # Errors
///
/// The kernel stop of measuring a value.
#[implements("FR-255-AC-42")]
fn model_state_retained_bytes(
    state: &fsl_semantics::model::state::ModelState,
    ctx: &EvalContext<'_>,
) -> Result<usize, Stop> {
    // A retained expansion accounts for the complete semantic state, even
    // when another expansion shares the population or object allocation.
    let mut bytes = std::mem::size_of::<fsl_semantics::model::state::ModelState>();
    for (population, objects) in &state.populations {
        bytes = bytes
            .saturating_add(std::mem::size_of::<(
                filament_checked::key::DeclarationKey,
                fsl_semantics::model::state::StateObjects,
            )>())
            .saturating_add(population.package.capacity())
            .saturating_add(population.node.capacity())
            .saturating_add(objects.len().saturating_mul(std::mem::size_of::<(
                String,
                fsl_semantics::model::state::StateObject,
            )>()));
        for (object_key, object) in objects.iter() {
            bytes = bytes
                .saturating_add(object_key.len())
                .saturating_add(std::mem::size_of::<fsl_semantics::model::state::StateObject>())
                .saturating_add(object.type_identity.package.capacity())
                .saturating_add(object.type_identity.node.capacity())
                .saturating_add(object.fields.len().saturating_mul(std::mem::size_of::<(
                    filament_checked::key::DeclarationKey,
                    filament_exact::Value,
                )>()));
            for (field, value) in &object.fields {
                bytes = bytes
                    .saturating_add(field.package.capacity())
                    .saturating_add(field.node.capacity())
                    .saturating_add(value.checked_retained_bytes(ctx.bounds())?);
            }
        }
    }
    bytes = bytes.saturating_add(state.extents.capacity().saturating_mul(std::mem::size_of::<
        filament_semantic_value::relationship_extent::RelationshipExtent<
            filament_checked::key::DeclarationKey,
        >,
    >()));
    for extent in &state.extents {
        bytes = bytes
            .saturating_add(extent.relationship.package.capacity())
            .saturating_add(extent.relationship.node.capacity())
            .saturating_add(
                extent
                    .instances
                    .capacity()
                    .saturating_mul(std::mem::size_of::<
                        filament_semantic_value::relationship_extent::RelationshipInstance,
                    >()),
            );
    }
    Ok(bytes)
}

/// What the liveness engine reads of a subject beside [`SubjectSystem`]: a
/// model subject offers symmetry and partial-order reduction, a protocol
/// subject neither, so its run is never reduced.
trait LiveSubject: SubjectSystem<TransitionId: Ord> + Sized {
    type Reconstruction: Clone + std::fmt::Debug;

    fn bind_c4_reader<'a>(
        &'a self,
        prepared: &'a PreparedClauseLetters<'_, '_>,
    ) -> Result<C4MaterializedRead<'a>, BorrowedPredicateError>;

    /// Lend the observation of the actual transition target. The transition
    /// is absent at roots and synthetic stutters.
    fn with_c4_observation<R>(
        &self,
        state: &Self::State,
        transition: Option<&Tr<Self>>,
        visit: impl FnOnce(C4MaterializedPosition<'_>) -> R,
    ) -> Result<R, BorrowedPredicateError>;

    /// Heap storage owned by a successor state beyond its canonical key.
    #[implements("FR-259-AC-7")]
    fn successor_state_retained_bytes(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<usize, StateKeyError>;

    fn reconstruction(
        &self,
        state: &Self::State,
        model_key: &StateKey,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError>;

    #[implements("FR-259-AC-7")]
    fn restore_reconstruction(
        &self,
        reconstruction: &Self::Reconstruction,
        _model_key: &StateKey,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError>;

    /// The subject's expansion of `state`, its steps held to their
    /// footprints when `enforce` (FR-155 "Read enforcement").
    fn expand_live(
        &self,
        state: &Self::State,
        enforce: bool,
        stutter_closure: bool,
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Bounded<Tr<Self>, Self::State>, ModelKeyExpansionError>;

    /// The heap storage an expansion would retain in the product's exact
    /// model-state cache, including provider-owned payload measurements.
    #[implements("FR-255-AC-42")]
    #[implements("FR-259-AC-7")]
    fn expansion_retained_bytes(
        &self,
        expansion: &Bounded<Tr<Self>, Self::State>,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<usize, StateKeyError>;

    /// How the state constraint `name` reads at `state` (FR-158).
    fn constraint_value(
        &self,
        state: &Self::State,
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionFailure>;

    /// Whether the clause is translated with counted-step status: a protocol
    /// subject marks the steps that do not count, and a model subject counts
    /// every step, so its state keys carry no finite acceptance entry.
    const COUNTED_STEPS: bool = false;

    /// Whether an edge advances counted interval distance. Model steps all
    /// count; protocol subjects may exclude scheduler and memory transitions.
    #[implements("FR-126-AC-35")]
    fn counts_step(&self, _transition: &Tr<Self>) -> bool {
        true
    }

    /// The steps `cut` left unexpanded, which fairness reads as enabled
    /// (ADR-025 MF-4): a bound never makes an unfair lasso fair. A model
    /// subject cuts none.
    fn cut_steps(_cut: &Cut) -> Vec<Tr<Self>> {
        Vec::new()
    }

    /// The subject's symmetry, which lifts a reduced path (FR-161).
    fn permuter(&self) -> Option<PermuterOf<'_, Self>>;

    /// The kernels' constraints of `fairness` over `transitions`, the
    /// identities a retained graph holds, numbered by `identity`.
    fn constraints(
        &self,
        fairness: &[Fair<Self>],
        transitions: &[Tr<Self>],
        identity: &dyn Fn(&Tr<Self>) -> Result<Identity, ModelCheckRefusal>,
    ) -> Result<Vec<Constraint>, ModelCheckRefusal>;

    /// Retain `binding`'s product in FR-101's canonical order within
    /// `limits`, through ample sets when the request selects partial-order
    /// reduction.
    fn retain(
        run: &Run<'_, Self>,
        product: &LassoSystem<'_, Self>,
        binding: &Binding,
        limits: ExplorationLimits,
        accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Exploration<Self>, ModelCheckRefusal>;

    /// The second phase over a reduced graph (FR-153).
    fn reduced_second_phase(
        run: &Run<'_, Self>,
        explored: &Explored<'_, Self>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Second<Tr<Self>>, ModelCheckRefusal>;
}

/// The retained product of `product` under `group` and `ample`.
#[implements("FR-126-AC-34")]
#[implements("FR-621-AC-37")]
fn retained<'l, S: LiveSubject>(
    run: &Run<'_, S>,
    product: &LassoSystem<'l, S>,
    group: &SymmetryGroup,
    ample: Option<&dyn Ample<LassoSystem<'l, S>>>,
    limits: ExplorationLimits,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<Exploration<S>, ModelCheckRefusal> {
    let identity = run.request.limits.identity;
    let cancel = ctx.bounds().cancel().clone();
    let hooks = RetainHooks::<LassoSystem<'l, S>, _, _, _>::new(
        move || cancel.poll() && cancel.cause().is_some(),
        |state: &LState<S::State>| product.encoded_key(state, identity),
        |state: &LState<S::State>, key_len: usize| product.admit(run.retained, state, key_len),
    );
    retain_materialized_product(
        product,
        Reduction { group, ample },
        RetainConfig {
            limits,
            identity,
            max_depth: None,
            fingerprint: run.request.fingerprint,
            spill_memory_ceiling_bytes: run.spill,
        },
        hooks,
        product,
        accounting,
        ctx,
    )
    .map_err(|error| error.model_refusal(identity))
}

impl<'a> LiveSubject for ModelSystem<'a> {
    type Reconstruction = ModelLiveReconstruction;

    fn bind_c4_reader<'r>(
        &'r self,
        prepared: &'r PreparedClauseLetters<'_, '_>,
    ) -> Result<C4MaterializedRead<'r>, BorrowedPredicateError> {
        self.bind_materialized_c4(prepared)
    }

    fn with_c4_observation<R>(
        &self,
        state: &Self::State,
        _transition: Option<&ModelTransition>,
        visit: impl FnOnce(C4MaterializedPosition<'_>) -> R,
    ) -> Result<R, BorrowedPredicateError> {
        Ok(visit(self.c4_observation(state)?))
    }

    #[implements("FR-255-AC-42")]
    #[implements("FR-259-AC-7")]
    fn successor_state_retained_bytes(
        &self,
        state: &Self::State,
        _identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<usize, StateKeyError> {
        Ok(std::mem::size_of::<ModelSimState>().saturating_add(
            model_state_retained_bytes(state.state(), ctx).map_err(state_key_failure)?,
        ))
    }

    #[implements("FR-126-AC-32", "FR-101-AC-21")]
    fn reconstruction(
        &self,
        state: &ModelSimState,
        model_key: &StateKey,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError> {
        let packed = self
            .packed_state(state, ctx)
            .map_err(ReconstructionError::Stopped)?;
        Ok(match packed {
            Some(payload) => ModelLiveReconstruction::Packed(payload),
            None => ModelLiveReconstruction::CanonicalKey(copy_product_key(model_key.as_bytes())?),
        })
    }

    #[implements("FR-126-AC-32", "FR-101-AC-21")]
    #[implements("FR-259-AC-7")]
    fn restore_reconstruction(
        &self,
        reconstruction: &Self::Reconstruction,
        _model_key: &StateKey,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError> {
        match reconstruction {
            ModelLiveReconstruction::Packed(payload) => self
                .restore_packed_state(payload, ctx)
                .ok_or_else(|| {
                    StateRebuildError::Restore("packed model restore is unavailable".into())
                })?
                .map_err(StateRebuildError::Expansion),
            ModelLiveReconstruction::CanonicalKey(key) => self
                .restore_state_key_for_reconstruction(key, identity, ctx)
                .map_err(super::graph::model_restore_error),
        }
    }

    fn constraint_value(
        &self,
        state: &ModelSimState,
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionFailure> {
        ModelSystem::constraint_value(self, state, name, ctx)
    }

    fn expand_live(
        &self,
        state: &ModelSimState,
        enforce: bool,
        _stutter_closure: bool,
        _identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Bounded<ModelTransition, ModelSimState>, ModelKeyExpansionError> {
        let expanded = if enforce {
            self.successors_enforced(state, ctx)
        } else {
            self.successors(state, ctx)
        }
        .map(|expansion| (expansion, Cut::default()));
        #[cfg(test)]
        let expanded = super::scripted::apply_for_test(state, expanded);
        expanded.map_err(Into::into)
    }

    #[implements("FR-255-AC-42")]
    #[implements("FR-259-AC-7")]
    fn expansion_retained_bytes(
        &self,
        (expansion, cut): &Bounded<ModelTransition, ModelSimState>,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<usize, StateKeyError> {
        let mut bytes = std::mem::size_of::<Bounded<ModelTransition, ModelSimState>>()
            .saturating_add(
                expansion
                    .successors
                    .capacity()
                    .saturating_mul(std::mem::size_of::<(ModelTransition, ModelSimState)>()),
            )
            .saturating_add(
                expansion
                    .findings
                    .capacity()
                    .saturating_mul(std::mem::size_of::<ModelFinding>()),
            )
            .saturating_add(model_findings_retained_bytes(&expansion.findings))
            .saturating_add(
                cut.steps
                    .capacity()
                    .saturating_mul(std::mem::size_of::<ProtocolTransition>()),
            );
        for (transition, state) in &expansion.successors {
            bytes = bytes
                .saturating_add(transition.retained_bytes())
                .saturating_add(self.successor_state_retained_bytes(state, identity, ctx)?)
                .saturating_add(
                    self.encoded_state_key(state, identity, ctx)?
                        .as_bytes()
                        .len(),
                );
        }
        Ok(bytes)
    }

    fn permuter(&self) -> Option<PermuterOf<'_, Self>> {
        Some(self)
    }

    fn constraints(
        &self,
        fairness: &[FairnessConstraint],
        transitions: &[ModelTransition],
        identity: &dyn Fn(&ModelTransition) -> Result<Identity, ModelCheckRefusal>,
    ) -> Result<Vec<Constraint>, ModelCheckRefusal> {
        fairness_constraints(self, fairness, transitions, identity)
    }

    fn retain(
        run: &Run<'_, Self>,
        product: &LassoSystem<'_, Self>,
        binding: &Binding,
        limits: ExplorationLimits,
        accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Exploration<Self>, ModelCheckRefusal> {
        if !run.request.partial_order {
            return retained(run, product, &binding.group, None, limits, accounting, ctx);
        }
        let source_atoms: Vec<_> = product
            .atoms
            .iter()
            .map(|atom| SourceFormulaNodeId::from_arena_index(atom.index()))
            .collect();
        let atoms = Atoms {
            letters: run.letters,
            nodes: &source_atoms,
            guarded: product.guarded || product.captured != CaptureSite::Never,
        };
        let por = Por::new(
            run.system,
            Some(atoms),
            std::slice::from_ref(&binding.instance),
            run.fairness,
            run.constraint,
            ctx,
        )?;
        let ample = LassoAmple { product, por: &por };
        retained(
            run,
            product,
            &binding.group,
            Some(&ample),
            limits,
            accounting,
            ctx,
        )
    }

    fn reduced_second_phase(
        run: &Run<'_, Self>,
        explored: &Explored<'_, Self>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Second<ModelTransition>, ModelCheckRefusal> {
        run.quotient_phase(explored, ctx)
    }
}

#[derive(Clone, Debug)]
enum ModelLiveReconstruction {
    Packed(fsl_eval::simulation::PackedPayload),
    CanonicalKey(Vec<u8>),
}

#[cfg(test)]
mod checkpoint_tests {
    use super::*;
    use crate::counter::{self, CounterStarts as _};
    use filament_semantic_value::checking::CheckMode;
    use fsl_eval::simulation::test_route::with_ctx;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-1417", "FR-126-AC-32", "FR-101-AC-22")]
    fn anchored_legacy_checkpoints_keep_provenance_with_a_tight_identity_allowance() {
        let document = counter::document(false);
        let package = counter::package_with_mode(&document, counter::CONTRACT, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = documents.start("initial", &[("a", 1)]);
        let subject = counter::subject(&package, &documents, vec![initial], &["a"]);

        with_ctx(|ctx| {
            let system = ModelSystem::new(subject.simulation, ctx).expect("admitted model");
            let state = system.try_initial(ctx).expect("admitted anchor").remove(0);
            let identity = IdentityLimits::default();
            let (bytes, key) = system
                .state_key(&state, identity, ctx)
                .expect("canonical key");
            let tight = IdentityLimits {
                input_bytes: u64::try_from(bytes.len() - 1).expect("fixture key length"),
                ..identity
            };
            assert!(
                system
                    .restore_state_key_for_reconstruction(&bytes, tight, ctx)
                    .is_err(),
                "the ordinary canonical decoder is denied at this boundary",
            );

            let spill = RetainedTransitionSystem::reconstruction_with_identity(
                &system, &state, identity, ctx,
            )
            .expect("the exact spill hook captures its checkpoint");
            assert!(matches!(
                spill,
                super::super::graph::ModelReconstruction::Packed(_)
            ));
            let liveness = LiveSubject::reconstruction(&system, &state, &key, ctx)
                .expect("the liveness hook captures its checkpoint");
            assert!(matches!(liveness, ModelLiveReconstruction::Packed(_)));
            for restored in [
                RetainedTransitionSystem::restore_with_identity(&system, &spill, tight, ctx),
                LiveSubject::restore_reconstruction(&system, &liveness, &key, tight, ctx),
            ] {
                let restored = restored.expect("the original checkpoint restores");
                assert_eq!(restored.provenance(), state.provenance());
                assert_eq!(
                    restored.required_anchor().unwrap(),
                    state.required_anchor().unwrap()
                );
                assert_eq!(system.state_key(&restored, identity, ctx).unwrap().0, bytes);
            }
        });
    }
}

impl<M> LiveSubject for ProtocolSystem<'_, M>
where
    M: MemoryModel + Sync,
    M::Component: Send + Sync,
{
    type Reconstruction = Self::State;

    fn bind_c4_reader<'r>(
        &'r self,
        prepared: &'r PreparedClauseLetters<'_, '_>,
    ) -> Result<C4MaterializedRead<'r>, BorrowedPredicateError> {
        self.model().bind_materialized_c4(prepared)
    }

    fn with_c4_observation<R>(
        &self,
        state: &Self::State,
        transition: Option<&ProtocolTransition>,
        visit: impl FnOnce(C4MaterializedPosition<'_>) -> R,
    ) -> Result<R, BorrowedPredicateError> {
        Ok(visit(self.c4_observation(state, transition)?))
    }

    const COUNTED_STEPS: bool = true;

    #[implements("FR-126-AC-35")]
    fn counts_step(&self, transition: &ProtocolTransition) -> bool {
        SubjectSystem::counts_step(self, transition)
    }

    #[implements("FR-255-AC-42")]
    #[implements("FR-259-AC-7")]
    fn successor_state_retained_bytes(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<usize, StateKeyError> {
        let model_state =
            model_state_retained_bytes(state.model().state(), ctx).map_err(state_key_failure)?;
        let protocol_key = self
            .encoded_state_key(state, identity, ctx)?
            .as_bytes()
            .len();
        Ok(state
            .retained_bytes(self.memory(), ctx.bounds(), ctx.builder())
            .map_err(state_key_failure)?
            .saturating_add(
                state
                    .over()
                    .checked_retained_bytes(ctx.bounds())
                    .map_err(state_key_failure)?,
            )
            .saturating_add(model_state)
            // The canonical protocol key bounds the dynamic component,
            // instance records, and their owned nested values.
            .saturating_add(protocol_key))
    }

    #[implements("FR-126-AC-32")]
    fn reconstruction(
        &self,
        state: &Self::State,
        _model_key: &StateKey,
        _ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError> {
        Ok(state.clone())
    }

    #[implements("FR-259-AC-7")]
    fn restore_reconstruction(
        &self,
        reconstruction: &Self::Reconstruction,
        _model_key: &StateKey,
        _identity: IdentityLimits,
        _ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError> {
        Ok(reconstruction.clone())
    }

    fn cut_steps(cut: &Cut) -> Vec<ProtocolTransition> {
        cut.steps.clone()
    }

    fn constraint_value(
        &self,
        state: &Self::State,
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionFailure> {
        self.model().constraint_value(state.model(), name, ctx)
    }

    fn expand_live(
        &self,
        state: &Self::State,
        _enforce: bool,
        _stutter_closure: bool,
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Bounded<ProtocolTransition, Self::State>, ModelKeyExpansionError> {
        self.c4_successors(state, identity, ctx)
    }

    #[implements("FR-255-AC-42")]
    #[implements("FR-259-AC-7")]
    fn expansion_retained_bytes(
        &self,
        (expansion, cut): &Bounded<ProtocolTransition, Self::State>,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<usize, StateKeyError> {
        let mut bytes = std::mem::size_of::<Bounded<ProtocolTransition, Self::State>>()
            .saturating_add(
                expansion
                    .successors
                    .capacity()
                    .saturating_mul(std::mem::size_of::<(ProtocolTransition, Self::State)>()),
            )
            .saturating_add(
                expansion
                    .findings
                    .capacity()
                    .saturating_mul(std::mem::size_of::<ModelFinding>()),
            )
            .saturating_add(model_findings_retained_bytes(&expansion.findings))
            .saturating_add(
                cut.steps
                    .capacity()
                    .saturating_mul(std::mem::size_of::<ProtocolTransition>()),
            );
        for (transition, state) in &expansion.successors {
            bytes = bytes
                .saturating_add(
                    transition
                        .application()
                        .map_or(0, ModelTransition::retained_bytes),
                )
                .saturating_add(binder_record_bytes(transition, ctx).map_err(state_key_failure)?)
                .saturating_add(self.successor_state_retained_bytes(state, identity, ctx)?)
                .saturating_add(
                    self.encoded_state_key(state, identity, ctx)?
                        .as_bytes()
                        .len(),
                );
        }
        for transition in &cut.steps {
            bytes = bytes
                .saturating_add(
                    transition
                        .application()
                        .map_or(0, ModelTransition::retained_bytes),
                )
                .saturating_add(binder_record_bytes(transition, ctx).map_err(state_key_failure)?);
        }
        Ok(bytes)
    }

    fn permuter(&self) -> Option<PermuterOf<'_, Self>> {
        None
    }

    fn constraints(
        &self,
        fairness: &[ProtocolFairness],
        transitions: &[ProtocolTransition],
        identity: &dyn Fn(&ProtocolTransition) -> Result<Identity, ModelCheckRefusal>,
    ) -> Result<Vec<Constraint>, ModelCheckRefusal> {
        Ok(protocol_constraints(fairness, transitions, identity)?
            .into_iter()
            .map(|(_, constraint)| constraint)
            .collect())
    }

    fn retain(
        run: &Run<'_, Self>,
        product: &LassoSystem<'_, Self>,
        binding: &Binding,
        limits: ExplorationLimits,
        accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Exploration<Self>, ModelCheckRefusal> {
        if !run.request.partial_order {
            return retained(run, product, &binding.group, None, limits, accounting, ctx);
        }
        let mut atom_reads = BTreeSet::new();
        for atom in &product.atoms {
            atom_reads.extend(
                product
                    .letters
                    .reads(*atom, ctx)
                    .map_err(|refusal| ModelCheckRefusal::Footprint(refusal.into()))?,
            );
        }
        if product.captured != CaptureSite::Never || product.guarded {
            atom_reads.extend(
                product
                    .letters
                    .activation_reads(ctx)
                    .map_err(|refusal| ModelCheckRefusal::Footprint(refusal.into()))?,
            );
        }
        let constraint_reads = product
            .constraint
            .map(|name| product.system.model().constraint_reads(name, ctx))
            .transpose()
            .map_err(ModelCheckRefusal::Footprint)?
            .unwrap_or_default();
        let ample = ProtocolLassoAmple {
            product,
            atom_reads,
            constraint_reads,
            anchor_reads: product.anchor_reads.clone(),
            has_fairness: !run.fairness.is_empty(),
        };
        retained(
            run,
            product,
            &binding.group,
            Some(&ample),
            limits,
            accounting,
            ctx,
        )
    }

    fn reduced_second_phase(
        run: &Run<'_, Self>,
        explored: &Explored<'_, Self>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Second<ProtocolTransition>, ModelCheckRefusal> {
        run.protocol_quotient_phase(explored, ctx)
    }
}

/// The heap storage of a protocol step's binder record, measured under the
/// route's bounds.
///
/// # Errors
///
/// The kernel stop of measuring the record.
#[implements("FR-255-AC-42")]
fn binder_record_bytes(
    transition: &ProtocolTransition,
    ctx: &EvalContext<'_>,
) -> Result<usize, Stop> {
    match transition.binder_record() {
        Some(value) => value.checked_retained_bytes(ctx.bounds()),
        None => Ok(0),
    }
}

fn fault(invariant: &'static str) -> ModelCheckRefusal {
    ModelCheckRefusal::Fault(InternalFault::new("model-check", invariant))
}

/// One product the run explores: the bound instance, the group its product
/// is reduced by (trivial with no symmetry), and the reduction it applies.
struct Binding {
    instance: ModelInstance,
    group: SymmetryGroup,
    applied: Option<AppliedReduction>,
}

fn widen(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}

#[implements("FR-255-AC-42")]
fn model_findings_retained_bytes(findings: &[ModelFinding]) -> usize {
    findings.iter().fold(0_usize, |bytes, finding| {
        bytes.saturating_add(match finding {
            ModelFinding::ContractUndetermined {
                transition,
                candidate,
                clause,
                ..
            } => transition
                .retained_bytes()
                .saturating_add(candidate.as_ref().map_or(0, |key| key.as_bytes().len()))
                .saturating_add(clause.capacity()),
            ModelFinding::ProtocolExpressionUndetermined { node, .. } => node.capacity(),
            ModelFinding::InvariantViolated { clause, .. }
            | ModelFinding::InvariantUndetermined { clause, .. } => clause.capacity(),
            ModelFinding::WeakAccessShape(_)
            | ModelFinding::WeakAccessDeferred { .. }
            | ModelFinding::WeakAccessShared { .. } => 0,
        })
    })
}

fn stopped<T: SubjectTransition>(stop: StopRecord, stats: RunStats) -> ModelCheckOutcome<T> {
    ModelCheckOutcome::Stopped { stop, stats }
}

fn cancelled_stop(source: filament_exact::CancelCause) -> StopRecord {
    StopRecord::from_kernel(
        filament_exact::Stop::Cancelled { cause: source },
        "model.liveness",
    )
    .expect("cancellation is a stop")
}

fn exhausted<T: SubjectTransition>(
    limit: ModelCheckLimit,
    value: u64,
    stats: RunStats,
) -> ModelCheckOutcome<T> {
    stopped(limit.stop_record(value, None), stats)
}

/// One binding's verdict: its outcome is `None` only for a proof, which the
/// fold settles from the explored products.
type Verdict<T> = InstanceVerdict<Option<ModelCheckOutcome<T>>>;

/// The verdict of a stop: a run-level end ends the run, any other stop only
/// the binding (FR-126 "TP-4 items").
#[implements("FR-126-AC-30", "FR-126-AC-31")]
fn stop_verdict<T: SubjectTransition>(stop: StopRecord) -> Verdict<T> {
    let end = instance_end(&stop);
    let outcome = Some(stopped(stop, RunStats::default()));
    match end {
        End::Run { cancel } => InstanceVerdict::RunStop { outcome, cancel },
        End::Instance => InstanceVerdict::NotProved(outcome),
    }
}

/// The verdict of a first-phase or model-only finding.
fn hit_verdict<T: SubjectTransition>(hit: FirstHit<T>) -> Verdict<T> {
    match hit {
        FirstHit::Violated(counterexample) => {
            InstanceVerdict::Refuted(Some(ModelCheckOutcome::Violated {
                counterexample,
                stats: RunStats::default(),
            }))
        }
        FirstHit::Undecided => InstanceVerdict::NotProved(Some(ModelCheckOutcome::Undecided {
            cause: UndecidedCause::UndecidedSuccessor,
            stats: RunStats::default(),
        })),
        FirstHit::Stopped(stop) => stop_verdict(stop),
        FirstHit::Incomplete(cause) => {
            InstanceVerdict::NotProved(Some(ModelCheckOutcome::Incomplete {
                cause,
                stats: RunStats::default(),
            }))
        }
        FirstHit::ConcretisationStopped(stop) => stop_verdict(stop),
    }
}

/// The counts of the products explored so far.
#[derive(Clone, Debug, Default)]
struct Totals {
    states: u64,
    edges: u64,
    automaton_states: u64,
    depth: u64,
    /// The states and edges the model-only passes were charged: budget used,
    /// but in no product total.
    charged_states: u64,
    charged_edges: u64,
    /// Distinct protocol states where an enabled activation was left
    /// unexpanded by `max_live_instances` (ADR-027 AE-4).
    instance_limited: StateKeySet,
    /// Distinct model states where a send was cut by the channel bound, over
    /// every binding (`message_bound_limited`).
    message_limited: StateKeySet,
}

impl Totals {
    /// What is left of `max_states` and `max_transitions`: the products' and
    /// the model-only passes' use subtracted.
    fn remaining(&self, limits: ExplorationLimits) -> (usize, usize) {
        let used = |counted: u64, charged: u64| {
            usize::try_from(counted.saturating_add(charged)).unwrap_or(usize::MAX)
        };
        (
            limits
                .max_states
                .saturating_sub(used(self.states, self.charged_states)),
            limits
                .max_transitions
                .saturating_sub(used(self.edges, self.charged_edges)),
        )
    }

    #[implements("FR-126-AC-26")]
    #[allow(
        clippy::needless_update,
        reason = "fsl-replay may be built with its test-support counts while this crate is not"
    )]
    fn stats<S: SubjectSystem>(&self, system: &S) -> RunStats {
        let _ = system;
        RunStats {
            #[cfg(feature = "test-support")]
            generated_model_initial_states: system.generated_model_initial_states(),
            #[cfg(feature = "test-support")]
            constructed_protocol_initial_states: system.constructed_protocol_initial_states(),
            product_states: self.states,
            product_edges: self.edges,
            stutter_edges: 0,
            automaton_states: self.automaton_states,
            depth: self.depth,
            bound_limited: 0,
            message_bound_limited: widen(self.message_limited.len()),
            instance_limited: widen(self.instance_limited.len()),
            ..RunStats::default()
        }
    }

    fn add<S: LiveSubject>(&mut self, graph: &Retained<S>, edges: usize, automaton: u64) {
        self.states = self.states.saturating_add(widen(graph.states().len()));
        self.edges = self.edges.saturating_add(widen(edges));
        // Every binding translates the same clause into the same automaton.
        self.automaton_states = self.automaton_states.max(automaton);
        let depth = graph
            .states()
            .iter()
            .map(|state| state.depth)
            .max()
            .unwrap_or(0);
        self.depth = self.depth.max(widen(depth));
    }
}

/// What a run needs of the request beyond the subject and the item.
struct RunRequest<'p> {
    evidence: EvidenceMode,
    max_depth: Option<usize>,
    fingerprint: Option<super::FingerprintOptions>,
    spill_memory_ceiling_bytes: Option<u64>,
    /// Whether partial-order reduction is selected (FR-156).
    partial_order: bool,
    /// Add an unfair self-loop at every model state (FR-380).
    stutter_closure: bool,
    limits: ModelCheckLimits,
    max_candidates: u64,
    #[cfg(feature = "engine-probe")]
    probe: Option<&'p super::probe::ModelCheckProbe>,
    #[cfg(not(feature = "engine-probe"))]
    _probe: std::marker::PhantomData<&'p ()>,
}

/// One position's letter for one binding, or the first condition (a guarded
/// activation's `when`, then an atom) that is undefined there.
#[derive(Clone, Debug)]
enum Reading {
    Defined,
    Undefined {
        locus: UndefinedLocus,
        cause: UndefinedCause,
    },
}

/// The property component of a product state: where the automaton is after
/// reading this position's letter.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Property {
    /// The complete reached TL configuration.
    After(Arc<TemporalLiveState>),
    /// The letter at this position is undefined.
    Undefined {
        locus: UndefinedLocus,
        cause: UndefinedCause,
    },
}

/// A product state: a subject state and the property state it was reached
/// in, with the depth it was created at.
#[derive(Clone)]
struct LState<State> {
    model: State,
    /// FR-101's exact key, computed when the model state's letter was read.
    model_key: StateKey,
    property: Property,
    digest: Option<[u8; 16]>,
    depth: usize,
    occurrence: usize,
}

#[derive(Clone, Debug)]
struct LStateReconstruction<Record> {
    model: Record,
    model_key: StateKey,
    property: Property,
    digest: Option<[u8; 16]>,
    depth: usize,
}

/// A subject's transition identity.
type Tr<S> = <S as TransitionSystem>::TransitionId;

/// One member of a fairness set over a subject.
type Fair<S> = <Tr<S> as SubjectTransition>::Fairness;

/// A product edge's identity over a subject's identities `T`.
type PT<T> = ProductTransition<T>;

/// The model expansions shared by every binding in a liveness run.
type SharedExpansions<S> =
    Rc<RefCell<BTreeMap<StateKey, Arc<Bounded<Tr<S>, <S as TransitionSystem>::State>>>>>;

/// A retained expansion, or the reason it could not be retained.
type RetainedExpansion<S> =
    Result<Arc<Bounded<Tr<S>, <S as TransitionSystem>::State>>, ExpansionFailure>;

/// The retained fair graph over the subject `S`.
type LiveFairGraph<'g, S> = RetainedFairGraph<
    'g,
    LState<<S as TransitionSystem>::State>,
    PT<Tr<S>>,
    Finding<Tr<S>>,
    LStateReconstruction<<S as LiveSubject>::Reconstruction>,
>;

/// One binding's explored product over the subject `S`.
type Exploration<S> = GraphExploration<
    LState<<S as TransitionSystem>::State>,
    PT<Tr<S>>,
    Finding<Tr<S>>,
    LStateReconstruction<<S as LiveSubject>::Reconstruction>,
>;

/// One binding's retained product over the subject `S`.
type Retained<S> = RetainedGraph<
    LState<<S as TransitionSystem>::State>,
    PT<Tr<S>>,
    Finding<Tr<S>>,
    LStateReconstruction<<S as LiveSubject>::Reconstruction>,
>;

/// What an expansion found, beside its successors.
#[derive(Clone, Debug)]
enum Finding<T> {
    /// A contract conjunction, or a protocol step's constraint, the
    /// subject's expansion evaluated undefined or refused.
    Contract(ModelFinding),
    /// The transition identities the subject state enables (FA-2).
    Enabled(Vec<T>),
    /// The state is at the search horizon and has an edge that was not taken.
    HorizonCut,
    /// The memory bound left a store of the state unexpanded (ADR-025 MB-3).
    BoundLimited,
    /// A channel occupancy bound left a send of the state unexpanded.
    MessagesBoundLimited,
    /// The live-instance bound left an enabled activation unexpanded.
    InstanceBoundLimited,
    /// The state constraint is false at the state: a boundary state, stored
    /// and read but never expanded or stutter-extended (FR-158).
    ConstraintBoundary,
    /// The state constraint has no value at the state (ADR-021 SC-2).
    ConstraintUndefined(UndefinedCause),
}

/// Why a product's exploration ended before its frontier emptied.
enum Halt {
    /// A model expansion stopped, or a kernel operation did: its stop is
    /// carried in the expansion stop and recorded at the route when the
    /// run settles.
    Expansion(ExpansionFailure),
    /// A semantic family stopped independently of the value limits.
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
    /// A bounded temporal evaluation could not complete.
    ResourceExhausted,
    /// An atom's evaluation reached a bound, or the run was interrupted.
    Stopped(Box<StopRecord>),
    /// The caller cancelled the run.
    Cancelled(CancelCause),
    /// The automaton reached `max_automaton_states`.
    Automaton(u64),
    /// Another distinct initial product state would exceed the remaining budget.
    InitialStates,
    /// Storing another product state would exceed `analysis.retained_bytes`
    /// (FR-255), at this configured bound.
    RetainedBytes(u64),
    /// An identity has no canonical encoding, or an invariant broke.
    Refusal(ModelCheckRefusal),
}

impl Halt {
    /// A kernel stop, carried unchanged until the run records it.
    fn kernel(stop: Stop) -> Self {
        Self::Expansion(ExpansionFailure::from_stop(stop))
    }

    /// A state key failure: an encoding refusal stays one, and a kernel
    /// stop stays a stop.
    fn key(error: StateKeyError) -> Self {
        match error {
            StateKeyError::Encoding(refusal) => Self::Refusal(ModelCheckRefusal::Encoding(refusal)),
            StateKeyError::Stopped(stop) => Self::Expansion(ExpansionFailure::Stopped(stop)),
            StateKeyError::NotAStop(stop) => Self::Expansion(non_stop_expansion(stop)),
        }
    }
}

fn state_key_failure(stop: Stop) -> StateKeyError {
    match StopRecord::from_kernel(
        stop,
        fsl_foundation::Setting::ModelCheckSpillMemoryCeilingBytes.name(),
    ) {
        Ok(record) => StateKeyError::Stopped(record),
        Err(not_stop) => StateKeyError::NotAStop(not_stop),
    }
}

pub(super) fn non_stop_expansion(not_stop: filament_exact::NotAStop) -> ExpansionFailure {
    use filament_exact::{PhysicalStop, Stop};
    match not_stop.0 {
        Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => {
            ExpansionFailure::allocation(requested_bytes)
        }
        Stop::Physical(PhysicalStop::Capacity { .. }) => ExpansionFailure::fault(CatalogCode::new(
            "resource_exhausted",
            "reservation-size-overflow",
        )),
        Stop::Semantic(_) => ExpansionFailure::fault(CatalogCode::new(
            "runtime_invariant",
            "established-invariant-broken",
        )),
        Stop::Cancelled { .. }
        | Stop::ValueLimit { .. }
        | Stop::Physical(PhysicalStop::WorkspaceLimit { .. }) => ExpansionFailure::fault(
            CatalogCode::new("runtime_invariant", "non-stop-kernel-error-is-a-stop"),
        ),
    }
}

/// A state key failure as the error of a product's own key: a kernel stop
/// stays a stop.
fn key_expansion_error(error: StateKeyError) -> ModelKeyExpansionError {
    match error {
        StateKeyError::Encoding(refusal) => refusal.into(),
        StateKeyError::Stopped(stop) => {
            ModelKeyExpansionError::Expansion(ExpansionFailure::Stopped(stop))
        }
        StateKeyError::NotAStop(stop) => {
            ModelKeyExpansionError::Expansion(non_stop_expansion(stop))
        }
    }
}

/// A model state reached where the negation automaton has no move.
struct DeadRoot<State, T> {
    /// The product state it was reached from, by its model state's state key and
    /// automaton state, and the transition taken; `None` for an initial state.
    via: Option<(StateKey, Arc<TemporalLiveState>, PT<T>)>,
    model: State,
    depth: usize,
}

const LASSO_CACHE_BYTES_PER_MAP: usize = 24 * 1024 * 1024;
const CACHE_ENTRY_OVERHEAD_BYTES: usize = 128;

struct Cached<V> {
    value: V,
    bytes: usize,
    sequence: u64,
}

/// FIFO cache whose retained allocation estimate never exceeds its byte cap.
struct ByteCache<K, V> {
    entries: BTreeMap<K, Cached<V>>,
    order: BTreeMap<u64, K>,
    bytes: usize,
    limit: usize,
    next_sequence: u64,
}

impl<K: Clone + Ord, V> ByteCache<K, V> {
    fn new(limit: usize) -> Self {
        Self {
            entries: BTreeMap::new(),
            order: BTreeMap::new(),
            bytes: 0,
            limit,
            next_sequence: 0,
        }
    }

    fn get(&self, key: &K) -> Option<&V> {
        self.entries.get(key).map(|entry| &entry.value)
    }

    #[cfg(test)]
    fn used_bytes(&self) -> usize {
        self.bytes
    }

    fn remove(&mut self, key: &K) -> Option<V> {
        let removed = self.entries.remove(key)?;
        self.bytes = self.bytes.saturating_sub(removed.bytes);
        self.order.remove(&removed.sequence);
        Some(removed.value)
    }

    fn insert(&mut self, key: K, value: V, bytes: usize) -> bool {
        if bytes > self.limit {
            return false;
        }
        self.remove(&key);
        while self.bytes.saturating_add(bytes) > self.limit {
            let Some((sequence, oldest)) = self.order.pop_first() else {
                return false;
            };
            let Some(removed) = self.entries.remove(&oldest) else {
                continue;
            };
            debug_assert_eq!(removed.sequence, sequence);
            self.bytes = self.bytes.saturating_sub(removed.bytes);
        }
        let mut sequence = self.next_sequence;
        while self.order.contains_key(&sequence) {
            sequence = sequence.wrapping_add(1);
        }
        self.next_sequence = sequence.wrapping_add(1);
        self.bytes = self.bytes.saturating_add(bytes);
        self.order.insert(sequence, key.clone());
        self.entries.insert(
            key,
            Cached {
                value,
                bytes,
                sequence,
            },
        );
        true
    }
}

fn successor_keys_cache_bytes(
    key: &StateKey,
    successors: &[StateKey],
    successor_capacity: usize,
) -> usize {
    successors.iter().fold(
        CACHE_ENTRY_OVERHEAD_BYTES
            .saturating_add(std::mem::size_of::<(StateKey, Vec<StateKey>)>())
            .saturating_add(std::mem::size_of::<StateKey>())
            .saturating_add(key.as_bytes().len().saturating_mul(4))
            .saturating_add(successor_capacity.saturating_mul(std::mem::size_of::<StateKey>())),
        |bytes, successor| bytes.saturating_add(successor.as_bytes().len().saturating_mul(2)),
    )
}

fn cache_successor_keys(
    cache: &mut ByteCache<StateKey, Vec<StateKey>>,
    key: StateKey,
    successors: Vec<StateKey>,
) {
    let charge = successor_keys_cache_bytes(&key, &successors, successors.capacity());
    cache.insert(key, successors, charge);
}

#[cfg(test)]
mod cache_budget_tests {
    use super::{cache_successor_keys, ByteCache, StateKey};

    #[test]
    fn byte_cache_evicts_and_releases_charged_bytes() {
        let mut cache = ByteCache::new(10);
        assert!(cache.insert("first", 1, 6));
        assert!(cache.insert("second", 2, 6));
        assert_eq!(cache.used_bytes(), 6);
        assert_eq!(cache.get(&"first"), None);
        assert_eq!(cache.get(&"second"), Some(&2));

        assert_eq!(cache.remove(&"second"), Some(2));
        assert_eq!(cache.used_bytes(), 0);
        assert!(!cache.insert("oversized", 3, 11));
        assert_eq!(cache.used_bytes(), 0);
    }

    #[test]
    fn successor_keys_evict_at_their_production_byte_estimate() {
        let root = StateKey::from_canonical_bytes(b"root".to_vec());
        let successors = vec![
            StateKey::from_canonical_bytes(b"successor-1".to_vec()),
            StateKey::from_canonical_bytes(b"successor-2".to_vec()),
        ];
        let mut successor_cache = ByteCache::new(10_000);
        cache_successor_keys(&mut successor_cache, root.clone(), successors.clone());
        let charged = successor_cache.used_bytes();
        assert!(charged > successors.iter().map(|key| key.as_bytes().len()).sum());

        let mut capped_successor_cache = ByteCache::new(charged - 1);
        cache_successor_keys(
            &mut capped_successor_cache,
            root.clone(),
            successors.clone(),
        );
        assert_eq!(capped_successor_cache.used_bytes(), 0);

        let replacement = StateKey::from_canonical_bytes(b"rrot".to_vec());
        let mut successor_cache = ByteCache::new(charged);
        cache_successor_keys(&mut successor_cache, root.clone(), successors.clone());
        cache_successor_keys(
            &mut successor_cache,
            replacement.clone(),
            successors.clone(),
        );
        assert!(successor_cache.get(&root).is_none());
        assert_eq!(successor_cache.get(&replacement), Some(&successors));
        assert!(successor_cache.used_bytes() <= charged);
    }
}

#[cfg(test)]
mod successor_retained_bytes_tests {
    use super::model_state_retained_bytes;
    use filament_checked::key::DeclarationKey;
    use filament_exact::Value;
    use fsl_semantics::model::state::{ModelState, StateObject};
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    fn declaration(suffix: &str) -> DeclarationKey {
        DeclarationKey {
            package: "test/retained-state".to_owned(),
            node: format!("ix://test/retained-state/{suffix}"),
        }
    }

    fn state(text: &str, ctx: &fsl_eval::context::EvalContext<'_>) -> (ModelState, Value) {
        let stored = filament_exact::StorageBox::admitted(
            Value::string(text, ctx.bounds(), ctx.builder()).expect("state value admits"),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("state field admits");
        let value =
            Value::string(text, ctx.bounds(), ctx.builder()).expect("comparison value admits");
        let state = ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                std::sync::Arc::new(BTreeMap::from([(
                    std::sync::Arc::<str>::from("object"),
                    std::sync::Arc::new(StateObject {
                        type_identity: declaration("Object"),
                        fields: BTreeMap::from([(declaration("Object/value"), stored)]),
                    }),
                )])),
            )]),
            extents: Vec::new(),
        };
        (state, value)
    }

    #[test]
    #[trace("FR-255-AC-42")]
    fn deep_model_successor_fields_contribute_to_retained_bytes() {
        fsl_eval::simulation::test_route::with_ctx(|ctx| {
            let (small_state, _) = state("", ctx);
            let (deep_state, _) = state(&"owned-state-payload".repeat(512), ctx);
            let small_bytes =
                model_state_retained_bytes(&small_state, ctx).expect("small state measures");
            let deep_bytes =
                model_state_retained_bytes(&deep_state, ctx).expect("deep state measures");
            let value_growth = "owned-state-payload".repeat(512).len();

            assert!(deep_bytes > small_bytes);
            assert!(deep_bytes - small_bytes >= value_growth);
        });
    }
}

/// An expansion returned to a caller, with successor keys reused separately.
struct ExpansionReuse<T, State> {
    expansion: Arc<Bounded<T, State>>,
    successor_keys: Option<Vec<StateKey>>,
}

/// One binding's product as a `TransitionSystem`.
struct LassoSystem<'r, S: LiveSubject> {
    identity: IdentityLimits,
    system: &'r S,
    #[cfg(feature = "engine-probe")]
    probe: Option<&'r super::probe::ModelCheckProbe>,
    letters: &'r dyn ModelLetters,
    binding: &'r ModelInstance,
    c4_read: C4MaterializedRead<'r>,
    atoms: Vec<EvaluatorFormulaNodeId>,
    /// Protocol-anchor reads derived from the checked source atoms, or
    /// unknown when an atom form has no supported anchor derivation.
    anchor_reads: Option<BTreeSet<AnchorName>>,
    temporal: LiveTemporalProduct<'r, 'r, 'r>,
    max_automaton_states: u64,
    /// Shared references to the distinct TL remainders admitted by this binding.
    remainders: RefCell<HashSet<Arc<TemporalLiveState>>>,
    guarded: bool,
    each: bool,
    /// Exact raw expansions by model key, shared by all bindings and monitor
    /// states, and charged to the run's one retained-byte budget.
    expansions: SharedExpansions<S>,
    retained: &'r Budget,
    /// Exact successor keys reused within this product pass.
    successor_keys: RefCell<ByteCache<StateKey, Vec<StateKey>>>,
    /// Where the clause fixes its captures (FR-337).
    captured: CaptureSite,
    initial: Vec<LState<S::State>>,
    dead: RefCell<Vec<DeadRoot<S::State, Tr<S>>>>,
    max_depth: Option<usize>,
    /// Whether each expansion holds its steps to their footprints
    /// (FR-155 "Read enforcement"), as a partial-order run does.
    enforce: bool,
    /// The request's state constraint (FR-158).
    constraint: Option<&'r str>,
    /// Add an unfair self-loop at each model state (FR-380).
    stutter_closure: bool,
    /// The depth of the first-phase finding the exploration has met: a
    /// state that would sit there or deeper ranks after it, so none is
    /// created (FR-126 ends the first phase at its finding).
    found: Cell<Option<usize>>,
    /// Model states with an undefined successor letter. No ample set reduces
    /// one, or it could drop that successor after `found` cut the graph.
    undefined_sources: RefCell<BTreeSet<StateKey>>,
    halt: RefCell<Option<Halt>>,
}

type RawExpansionKey = StateKey;

impl<S: LiveSubject> LassoSystem<'_, S> {
    fn read_live_position(
        &self,
        state: &S::State,
        transition: Option<&Tr<S>>,
        previous: Option<&tl_mltl::discrete::TemporalLiveState>,
        visit: &TemporalProductVisit<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        TemporalPositionProgress<tl_mltl::discrete::TemporalLiveTransition>,
        TemporalProductError,
    > {
        let read = TemporalPositionRead::Liveness {
            guard: self.guarded,
            initialize_captures: match self.captured {
                CaptureSite::Never => false,
                CaptureSite::Origin => previous.is_none(),
                CaptureSite::Activations => true,
            },
            captures: None,
        };
        self.system
            .with_c4_observation(state, transition, |observation| {
                self.temporal.visit_materialized(
                    self.letters,
                    &self.c4_read,
                    observation,
                    previous,
                    visit,
                    read,
                    ctx,
                )
            })
            .map_err(TemporalRowError::Observation)?
    }

    fn live_properties(
        &self,
        state: &S::State,
        transition: Option<&Tr<S>>,
        previous: Option<&TemporalLiveState>,
        position: usize,
        counted: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Property>, ExpansionFailure> {
        let position = u64::try_from(position)
            .map_err(|_| self.record(Halt::Refusal(fault("temporal-visit-position"))))?;
        let visit = TemporalProductVisit {
            position,
            counted_edge: counted,
            active: previous.is_none() || self.each,
            closure: TemporalClosure::Open,
        };
        let progress = match self.read_live_position(state, transition, previous, &visit, ctx) {
            Ok(progress) => progress,
            Err(TemporalProductError::Read(TemporalRowError::NonBoolean {
                atom,
                reading: PredicateReading::Undefined { cause, .. },
            })) => {
                return Ok(vec![Property::Undefined {
                    locus: UndefinedLocus::Atom(SourceFormulaNodeId::from_arena_index(
                        atom.index(),
                    )),
                    cause,
                }]);
            }
            Err(error) => return Err(self.temporal_failure(error, ctx)),
        };
        if let Some(AtomReading::Undefined(cause)) = progress.activation {
            return Ok(vec![Property::Undefined {
                locus: UndefinedLocus::Activation,
                cause,
            }]);
        }
        if let Some((CaptureReading::Undefined { capture, cause }, _)) = progress.captures {
            return Ok(vec![Property::Undefined {
                locus: UndefinedLocus::Capture(capture),
                cause,
            }]);
        }
        Ok(progress
            .transitions
            .into_iter()
            .map(|transition| Property::After(Arc::new(transition.state)))
            .collect())
    }

    fn temporal_failure(
        &self,
        error: TemporalProductError,
        ctx: &EvalContext<'_>,
    ) -> ExpansionFailure {
        use fsl_eval::model_subject::AtomStop;
        use tl_mltl::discrete::TemporalError;

        match error {
            TemporalProductError::Read(
                TemporalRowError::Observation(error)
                | TemporalRowError::Activation(error)
                | TemporalRowError::Captures(error)
                | TemporalRowError::Read { source: error, .. },
            ) => self.atom_stop(self.letters.c4_stop(error), ctx),
            TemporalProductError::Read(
                TemporalRowError::NonBoolean {
                    reading: PredicateReading::Refused(outcome),
                    ..
                }
                | TemporalRowError::Incomplete { outcome, .. },
            ) => match Arc::try_unwrap(outcome) {
                Ok(fsl_eval::simulation::model::ClauseOutcome::FamilyIncomplete(cause)) => {
                    self.atom_stop(AtomStop::FamilyIncomplete(cause), ctx)
                }
                Ok(outcome) => self.atom_stop(AtomStop::Refused(Box::new(outcome)), ctx),
                Err(_) => self.record(Halt::Refusal(fault("owned-temporal-outcome"))),
            },
            TemporalProductError::Read(TemporalRowError::Stopped(stop)) => {
                self.atom_stop(stop.into(), ctx)
            }
            TemporalProductError::Temporal(TemporalError::Cancelled) => ctx
                .bounds()
                .cancel()
                .cause()
                .map(|cause| self.record(Halt::Cancelled(cause)))
                .unwrap_or_else(|| {
                    self.record(Halt::Refusal(fault("temporal-cancellation-cause")))
                }),
            TemporalProductError::Temporal(TemporalError::StateLimit) => {
                self.record(Halt::Automaton(self.max_automaton_states))
            }
            TemporalProductError::Temporal(
                TemporalError::Allocation | TemporalError::PastMemoryLimit,
            )
            | TemporalProductError::Read(TemporalRowError::Allocation(_)) => {
                self.record(Halt::ResourceExhausted)
            }
            _ => self.record(Halt::Refusal(fault("temporal-product-progression"))),
        }
    }

    #[implements("FR-101-AC-2")]
    fn encoded_key(
        &self,
        state: &LState<S::State>,
        _identity: IdentityLimits,
    ) -> Result<Vec<u8>, filament_canonical::Error> {
        copy_product_key(state.model_key.as_bytes())
    }

    /// Reserve the reached TL state and model key under the retained-byte bound.
    #[implements("FR-255-AC-42")]
    fn admit(
        &self,
        retained: &Budget,
        state: &LState<S::State>,
        _key_len: usize,
    ) -> Result<(), CatalogCode> {
        use std::mem::{size_of, size_of_val};
        use tl_mltl::discrete::{HistoryBand, LivePastMemory};

        let mut remainders = self.remainders.borrow_mut();
        let new_remainder = match &state.property {
            Property::After(temporal) if !remainders.contains(temporal) => {
                if widen(remainders.len()) >= self.max_automaton_states {
                    return Err(self
                        .record(Halt::Automaton(self.max_automaton_states))
                        .catalog_code());
                }
                remainders
                    .try_reserve(1)
                    .map_err(|_| self.record(Halt::ResourceExhausted).catalog_code())?;
                Some(temporal)
            }
            _ => None,
        };
        let property_bytes = match &state.property {
            Property::After(temporal) => {
                let view = temporal.proof_view();
                let mut bytes = size_of::<TemporalLiveState>()
                    .saturating_add(size_of_val(view.assertions))
                    .saturating_add(size_of_val(view.history))
                    .saturating_add(size_of_val(view.accepting))
                    .saturating_add(size_of_val(view.correlations));
                for (_, memory) in view.history {
                    if let LivePastMemory::Window { bands, .. } = memory {
                        bytes = bytes.saturating_add(
                            bands.capacity().saturating_mul(size_of::<HistoryBand>()),
                        );
                    }
                }
                bytes
            }
            Property::Undefined { .. } => 0,
        };
        let bytes = widen(property_bytes)
            .saturating_add(widen(state.model_key.as_bytes().len()))
            .saturating_add(EN1_STATE_OVERHEAD_BYTES);
        let halt = match retained.charge(Setting::AnalysisRetainedBytes, bytes) {
            Ok(()) => {
                if let Some(temporal) = new_remainder {
                    remainders.insert(Arc::clone(temporal));
                }
                #[cfg(feature = "engine-probe")]
                if let Some(probe) = self.probe {
                    probe.product_state();
                    probe.model_key(state.model_key.as_bytes());
                }
                return Ok(());
            }
            Err(BudgetStop::Limit(limit)) => Halt::RetainedBytes(limit.configured_bound()),
            Err(BudgetStop::Cancelled(source)) => Halt::Cancelled(source),
            Err(BudgetStop::Kernel(stop)) => Halt::kernel(stop),
            Err(BudgetStop::NotHeld(_)) => {
                Halt::Refusal(fault("a-byte-charge-is-no-kernel-charge"))
            }
        };
        Err(self.record(halt).catalog_code())
    }

    fn key_expansion_stop(&self, error: ModelKeyExpansionError) -> ExpansionFailure {
        match error {
            ModelKeyExpansionError::Expansion(stop) => self.record(Halt::Expansion(stop)),
            ModelKeyExpansionError::Key(ModelKeyError::Encoding(error)) => {
                self.record(Halt::Refusal(ModelCheckRefusal::Encoding(error)))
            }
            ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => {
                self.record(Halt::Expansion(ExpansionFailure::Stopped(stop)))
            }
            ModelKeyExpansionError::Key(other) => {
                self.record(Halt::Refusal(ModelCheckRefusal::KeyConstruction(other)))
            }
        }
    }

    fn record(&self, halt: Halt) -> ExpansionFailure {
        let mut slot = self.halt.borrow_mut();
        if slot.is_none() {
            *slot = Some(halt);
        }
        ExpansionFailure::fault(STOPPED)
    }

    /// Note a first-phase finding at `depth`.
    fn found_at(&self, depth: usize) {
        self.found.set(Some(
            self.found.get().map_or(depth, |known| known.min(depth)),
        ));
    }

    fn poll(&self, ctx: &EvalContext<'_>) -> Result<(), ExpansionFailure> {
        exec::poll(ctx).map_err(|stop| self.record(Halt::kernel(stop)))
    }

    /// The subject's expansion of `state`, and what the memory bound left of
    /// it unexpanded, recording why when it stops.
    #[implements("FR-126-AC-3")]
    fn expand(
        &self,
        state: &LState<S::State>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ExpansionReuse<Tr<S>, S::State>, ExpansionFailure> {
        self.poll(ctx)?;
        let model_key = Self::raw_expansion_key(state);
        let cached = self.expansions.borrow().get(&model_key).cloned();
        let expansion = match cached {
            Some(expansion) => expansion,
            None => {
                let expansion = self
                    .expand_raw(&state.model, ctx)
                    .map_err(|error| self.key_expansion_stop(error))?;
                self.retain_expansion(model_key, expansion, ctx)?
            }
        };
        let successor_keys = self.successor_keys.borrow().get(&state.model_key).cloned();
        Ok(ExpansionReuse {
            expansion,
            successor_keys,
        })
    }

    /// Expand in the model-only finding pass without retaining opaque states.
    #[implements("FR-126-AC-3")]
    #[implements("FR-259-AC-7")]
    fn expand_model_only(
        &self,
        state: &S::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Bounded<Tr<S>, S::State>, ExpansionFailure> {
        self.poll(ctx)?;
        let model_key = self.state_key_of(state, ctx)?;
        if let Some(expansion) = self.expansions.borrow().get(&model_key).cloned() {
            return Ok(expansion.as_ref().clone());
        }
        let expansion = self
            .expand_raw(state, ctx)
            .map_err(|error| self.key_expansion_stop(error))?;
        Ok(self
            .retain_expansion(model_key, expansion, ctx)?
            .as_ref()
            .clone())
    }

    #[implements("FR-126-AC-3", "FR-255-AC-42")]
    fn retain_expansion(
        &self,
        key: StateKey,
        expansion: Bounded<Tr<S>, S::State>,
        ctx: &EvalContext<'_>,
    ) -> RetainedExpansion<S> {
        if let Some(expansion) = self.expansions.borrow().get(&key).cloned() {
            return Ok(expansion);
        }
        let bytes = widen(
            CACHE_ENTRY_OVERHEAD_BYTES
                .saturating_add(std::mem::size_of::<(StateKey, Arc<Bounded<Tr<S>, S::State>>)>())
                .saturating_add(key.as_bytes().len())
                .saturating_add(
                    self.system
                        .expansion_retained_bytes(&expansion, self.identity, ctx)
                        .map_err(|error| self.record(Halt::key(error)))?,
                ),
        );
        match self.retained.charge(Setting::AnalysisRetainedBytes, bytes) {
            Ok(()) => {
                let expansion = Arc::new(expansion);
                self.expansions
                    .borrow_mut()
                    .insert(key, Arc::clone(&expansion));
                Ok(expansion)
            }
            Err(BudgetStop::Limit(limit)) => {
                Err(self.record(Halt::RetainedBytes(limit.configured_bound())))
            }
            Err(BudgetStop::Cancelled(source)) => Err(self.record(Halt::Cancelled(source))),
            Err(BudgetStop::Kernel(stop)) => Err(self.record(Halt::kernel(stop))),
            Err(BudgetStop::NotHeld(_)) => {
                Err(self.record(Halt::Refusal(fault("a-byte-charge-is-no-kernel-charge"))))
            }
        }
    }

    /// Retain exact successor keys.
    fn retain_successor_keys(&self, key: &StateKey, successor_keys: Vec<StateKey>) {
        cache_successor_keys(
            &mut self.successor_keys.borrow_mut(),
            key.clone(),
            successor_keys,
        );
    }

    /// Expand a raw model state outside the product cache. The dead-root
    /// second pass has no automaton state to key, but still commits its result
    /// on the coordinator.
    fn expand_raw(
        &self,
        state: &S::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Bounded<Tr<S>, S::State>, ModelKeyExpansionError> {
        #[cfg(feature = "engine-probe")]
        if let Some(probe) = self.probe {
            probe.raw_liveness_expansion(1);
        }
        self.system.expand_live(
            state,
            self.enforce,
            self.stutter_closure,
            self.identity,
            ctx,
        )
    }

    #[implements("FR-126-AC-3")]
    fn raw_expansion_key(state: &LState<S::State>) -> RawExpansionKey {
        state.model_key.clone()
    }

    #[implements("FR-259-AC-7")]
    fn state_key_of(
        &self,
        state: &S::State,
        ctx: &EvalContext<'_>,
    ) -> Result<StateKey, ExpansionFailure> {
        self.system
            .encoded_state_key(state, self.identity, ctx)
            .map_err(|error| self.record(Halt::key(error)))
    }

    /// The halt of a letter's atom evaluation that gave no reading.
    fn atom_stop(
        &self,
        stop: fsl_eval::model_subject::AtomStop,
        ctx: &EvalContext<'_>,
    ) -> ExpansionFailure {
        match atom_refusal(stop, ctx) {
            Ok(refusal) => self.record(Halt::Refusal(refusal)),
            Err(record) => self.record(Halt::Stopped(record)),
        }
    }

    /// Check the conditions required after the last live property branch.
    #[implements("FR-126-AC-35")]
    fn reading_at(
        &self,
        state: &S::State,
        transition: Option<&Tr<S>>,
        initial: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Reading, ExpansionFailure> {
        use fsl_eval::simulation::model::BoundPredicateReader;

        self.poll(ctx)?;
        let mut reading = None;
        let mut read = |bound: &mut BoundPredicateReader<'_, '_, '_, '_>| {
            let mut check = || {
                let active = if self.guarded {
                    match bound
                        .read_activation()
                        .map_err(TemporalRowError::Activation)?
                    {
                        AtomReading::True => true,
                        AtomReading::False => false,
                        AtomReading::Undefined(cause) => {
                            return Ok(Reading::Undefined {
                                locus: UndefinedLocus::Activation,
                                cause,
                            });
                        }
                    }
                } else {
                    true
                };
                let capturing = match self.captured {
                    CaptureSite::Never => false,
                    CaptureSite::Origin => initial,
                    CaptureSite::Activations => active,
                };
                if capturing {
                    let (captures, _) =
                        bound.read_captures().map_err(TemporalRowError::Captures)?;
                    if let CaptureReading::Undefined { capture, cause } = captures {
                        return Ok(Reading::Undefined {
                            locus: UndefinedLocus::Capture(capture),
                            cause,
                        });
                    }
                }
                bound.with_uncaptured_atoms(|atom_reader| {
                    for &atom in &self.atoms {
                        #[cfg(feature = "engine-probe")]
                        if let Some(probe) = self.probe {
                            probe.liveness_atom();
                        }
                        let predicate = atom_reader(atom)
                            .map_err(|source| TemporalRowError::Read { atom, source })?;
                        match predicate {
                            PredicateReading::True | PredicateReading::False => {}
                            PredicateReading::Undefined { cause, .. } => {
                                return Ok(Reading::Undefined {
                                    locus: UndefinedLocus::Atom(
                                        SourceFormulaNodeId::from_arena_index(atom.index()),
                                    ),
                                    cause,
                                });
                            }
                            reading @ PredicateReading::Refused(_) => {
                                return Err(TemporalRowError::NonBoolean { atom, reading });
                            }
                        }
                    }
                    Ok(Reading::Defined)
                })
            };
            reading = Some(check());
        };
        let observed = self
            .system
            .with_c4_observation(state, transition, |observation| {
                self.letters.with_c4_position(
                    &self.c4_read,
                    self.binding,
                    observation,
                    ctx,
                    &mut read,
                )
            })
            .map_err(|error| self.atom_stop(self.letters.c4_stop(error), ctx))?;
        observed.map_err(|error| self.atom_stop(self.letters.c4_stop(error), ctx))?;
        reading
            .ok_or_else(|| self.record(Halt::Refusal(fault("missing-materialized-reading"))))?
            .map_err(|error| self.temporal_failure(TemporalProductError::Read(error), ctx))
    }

    /// The initial product states: each initial model state paired with each
    /// property state its letter reads into.
    #[implements("FR-101-AC-9", "FR-126-AC-26", "FR-126-AC-34", "FR-126-AC-35")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn start_states(
        &mut self,
        group: &SymmetryGroup,
        max_states: usize,
        ceiling: Option<u64>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let mut initial = roots::Roots::new();
        let limited = self.collect_roots(group, max_states, ceiling, &mut initial, ctx)?;
        self.initial = initial.finish(self.dead.get_mut());
        if limited {
            self.record(Halt::InitialStates);
        }
        Ok(())
    }

    #[implements("FR-126-AC-26", "FR-126-AC-33", "FR-126-AC-34")]
    fn collect_roots(
        &self,
        group: &SymmetryGroup,
        max_states: usize,
        ceiling: Option<u64>,
        initial: &mut roots::Roots<S::State>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        let identity = self.identity;
        let distinct = Cell::new(0);
        let mut memory = ceiling.is_none().then(|| {
            self.system
                .initial_for_check_with_identity(max_states, group, identity)
        });
        let mut bounded = ceiling.map(|_| {
            self.system
                .bounded_initials(max_states, group, identity, &distinct, roots::Root::model)
        });
        let mut source = 0;
        while let Some(model) = match &mut bounded {
            Some(next) => next(&initial.payloads, ctx),
            None => memory.as_mut().and_then(|stream| stream.next_with(ctx)),
        } {
            let model = match model {
                Ok(model) => model,
                Err(InitialStateRefusal::OverBudget(_)) => {
                    // Keep the roots already admitted. The product explorer
                    // must account for those states before this initial-set
                    // limit becomes the result.
                    return Ok(true);
                }
                Err(InitialStateRefusal::Encoding(refusal)) => {
                    return Err(self.record(Halt::Refusal(ModelCheckRefusal::Encoding(refusal))));
                }
                Err(InitialStateRefusal::Expansion(stop)) => {
                    return Err(self.record(Halt::Expansion(stop)));
                }
                Err(InitialStateRefusal::Construction(refusal)) => {
                    return Err(self.record(Halt::Refusal(ModelCheckRefusal::Protocol(refusal))));
                }
            };
            let model_key = self.state_key_of(&model, ctx)?;
            if ceiling.is_some()
                && self.new_orbit(&model, &model_key, group, &initial.payloads, ctx)?
            {
                distinct.set(distinct.get() + 1);
            }
            let properties = self.live_properties(&model, None, None, 0, true, ctx)?;
            if properties.is_empty() {
                initial
                    .payloads
                    .push((source, roots::Root::Dead(model.clone())));
            }
            for property in properties {
                let state = LState {
                    model: model.clone(),
                    model_key: model_key.clone(),
                    property,
                    digest: None,
                    depth: 0,
                    occurrence: source,
                };
                initial.payloads.push((source, roots::Root::Product(state)));
            }
            source = source
                .checked_add(1)
                .ok_or_else(|| self.record(Halt::Refusal(fault("temporal-root-ordinal"))))?;
        }
        Ok(false)
    }
}

impl<S: LiveSubject> TransitionSystem for LassoSystem<'_, S> {
    type State = LState<S::State>;
    type TransitionId = PT<Tr<S>>;
    type Key = S::Key;
    type Finding = Finding<Tr<S>>;

    type InitialError = std::convert::Infallible;

    fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
        Plain(self.initial.iter().cloned().map(Ok))
    }

    fn key(&self, state: &Self::State) -> Self::Key {
        self.system.key(&state.model)
    }

    #[implements("FR-126-AC-27")]
    fn successors(
        &self,
        state: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure> {
        self.poll(ctx)?;
        let before = match &state.property {
            // The first phase ends at this state; nothing follows it.
            Property::Undefined { .. } => {
                return Ok(Expansion {
                    successors: Vec::new(),
                    findings: Vec::new(),
                });
            }
            Property::After(at) => at,
        };
        if let Some(name) = self.constraint {
            match self.system.constraint_value(&state.model, name, ctx) {
                Ok(ConstraintValue::Holds) => {}
                // FR-158: stored and read, never expanded, stutter-extended
                // or a deadlock.
                Ok(ConstraintValue::Boundary) => {
                    return Ok(Expansion {
                        successors: Vec::new(),
                        findings: vec![Finding::ConstraintBoundary],
                    });
                }
                // ADR-021 SC-2: the item refutes at this state.
                Ok(ConstraintValue::Undefined { cause, .. }) => {
                    self.found_at(state.depth);
                    return Ok(Expansion {
                        successors: Vec::new(),
                        findings: vec![Finding::ConstraintUndefined(cause)],
                    });
                }
                Ok(ConstraintValue::FamilyIncomplete(cause)) => {
                    return Err(self.record(Halt::FamilyIncomplete(*cause)));
                }
                Err(stop) => return Err(self.record(Halt::Expansion(stop))),
            }
        }
        let reuse = self.expand(state, ctx)?;
        let (expansion, cut) = reuse.expansion.as_ref();
        let mut findings: Vec<Self::Finding> = expansion
            .findings
            .iter()
            .filter(|finding| {
                undefined_finding(std::slice::from_ref(*finding)).is_some()
                    || finding.is_refused_contract()
            })
            .cloned()
            .map(Finding::Contract)
            .collect();
        let mut enabled: Vec<Tr<S>> = expansion
            .successors
            .iter()
            .map(|(transition, _)| transition.clone())
            .collect();
        enabled.extend(S::cut_steps(cut));
        enabled.sort();
        enabled.dedup();
        findings.push(Finding::Enabled(enabled));
        if cut.memory {
            findings.push(Finding::BoundLimited);
        }
        if cut.messages {
            findings.push(Finding::MessagesBoundLimited);
        }
        if cut.instances {
            findings.push(Finding::InstanceBoundLimited);
        }
        if findings
            .iter()
            .any(|finding| matches!(finding, Finding::Contract(_)))
        {
            self.found_at(state.depth);
        }
        let met_finding = self
            .found
            .get()
            .is_some_and(|found| state.depth.saturating_add(1) >= found);
        if met_finding || self.max_depth.is_some_and(|horizon| state.depth >= horizon) {
            // Every product state has an edge under infinite-trace: a
            // terminal model state steps by its stutter edge.
            findings.push(Finding::HorizonCut);
            return Ok(Expansion {
                successors: Vec::new(),
                findings,
            });
        }
        // ADR-025 MB-3 and ADR-027 AE-4: a boundary state with only cut
        // successors is never stutter-extended.
        if (cut.memory || cut.messages || cut.instances) && expansion.successors.is_empty() {
            return Ok(Expansion {
                successors: Vec::new(),
                findings,
            });
        }
        let has_model_successors = !expansion.successors.is_empty();
        let model_successor_count = expansion.successors.len();
        let mut steps: Vec<(Self::TransitionId, S::State, Option<StateKey>)> =
            if !has_model_successors {
                vec![(
                    ProductTransition::TerminalStutter,
                    state.model.clone(),
                    Some(state.model_key.clone()),
                )]
            } else {
                expansion
                    .successors
                    .iter()
                    .cloned()
                    .enumerate()
                    .map(|(index, (transition, model))| {
                        (
                            ProductTransition::Model(transition),
                            model,
                            reuse
                                .successor_keys
                                .as_ref()
                                .and_then(|keys| keys.get(index))
                                .cloned(),
                        )
                    })
                    .collect()
            };
        if has_model_successors && self.stutter_closure {
            steps.push((
                ProductTransition::StutterClosure,
                state.model.clone(),
                Some(state.model_key.clone()),
            ));
        }
        let mut successors = Vec::new();
        let mut observed_keys = Vec::with_capacity(model_successor_count);
        for (occurrence, (transition, model, known_key)) in steps.into_iter().enumerate() {
            let counted = match &transition {
                ProductTransition::Model(step) => LiveSubject::counts_step(self.system, step),
                ProductTransition::TerminalStutter | ProductTransition::StutterClosure => true,
            };
            let model_key = match known_key {
                Some(key) => key,
                None => self.state_key_of(&model, ctx)?,
            };
            if matches!(transition, ProductTransition::Model(_)) {
                observed_keys.push(model_key.clone());
            }
            let model_transition = match &transition {
                ProductTransition::Model(step) => Some(step),
                ProductTransition::TerminalStutter | ProductTransition::StutterClosure => None,
            };
            let properties = self.live_properties(
                &model,
                model_transition,
                Some(before),
                state.depth.saturating_add(1),
                counted,
                ctx,
            )?;
            if properties.is_empty() {
                self.dead.borrow_mut().push(DeadRoot {
                    via: Some((
                        state.model_key.clone(),
                        Arc::clone(before),
                        transition.clone(),
                    )),
                    model: model.clone(),
                    depth: state.depth.saturating_add(1),
                });
            }
            if properties
                .iter()
                .any(|property| matches!(property, Property::Undefined { .. }))
            {
                self.found_at(state.depth.saturating_add(1));
                self.undefined_sources
                    .borrow_mut()
                    .insert(state.model_key.clone());
            }
            for property in properties {
                successors.push((
                    transition.clone(),
                    LState {
                        model: model.clone(),
                        model_key: model_key.clone(),
                        property,
                        digest: None,
                        depth: state.depth.saturating_add(1),
                        occurrence,
                    },
                ));
            }
        }
        self.retain_successor_keys(&state.model_key, observed_keys);
        Ok(Expansion {
            successors,
            findings,
        })
    }

    /// ADR-021 EI-4: the product offers what its model component offers.
    fn offered_reductions(&self) -> OfferedReductions {
        self.system.offered_reductions()
    }

    /// ADR-021 EI-4: a model transition has its model component's footprint,
    /// and the terminal stutter edge has none, so no ample-set candidate
    /// holds it (FR-162).
    fn footprint(
        &self,
        transition: &Self::TransitionId,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<Footprint, ExpansionFailure>> {
        match transition {
            ProductTransition::Model(transition) => {
                TransitionSystem::footprint(self.system, transition, ctx)
            }
            ProductTransition::TerminalStutter | ProductTransition::StutterClosure => {
                Some(Ok(Footprint::default()))
            }
        }
    }

    /// ADR-021 EI-4: the model component is canonicalised and the property
    /// component kept, so the automaton is never reduced.
    fn canonical(
        &self,
        state: &Self::State,
        group: &SymmetryGroup,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<(Self::State, Permutation), ExpansionFailure>> {
        let canonical = self.system.canonical(&state.model, group, ctx)?;
        Some(
            canonical
                .and_then(|(model, permutation)| {
                    let model_key = self.state_key_of(&model, ctx)?;
                    Ok((
                        LState {
                            model,
                            model_key,
                            property: state.property.clone(),
                            digest: None,
                            depth: state.depth,
                            occurrence: state.occurrence,
                        },
                        permutation,
                    ))
                })
                .inspect_err(|stop| {
                    self.record(Halt::Expansion(stop.clone()));
                }),
        )
    }
    fn canonical_with_identity(
        &self,
        state: &Self::State,
        group: &SymmetryGroup,
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<(Self::State, Permutation), ModelKeyExpansionError>> {
        let canonical = self
            .system
            .canonical_with_identity(&state.model, group, identity, ctx)?;
        Some(canonical.and_then(|(model, permutation)| {
            let model_key = self
                .system
                .encoded_state_key(&model, identity, ctx)
                .map_err(key_expansion_error)?;
            Ok((
                LState {
                    model,
                    model_key,
                    property: state.property.clone(),
                    digest: None,
                    depth: state.depth,
                    occurrence: state.occurrence,
                },
                permutation,
            ))
        }))
    }
}

impl<S: LiveSubject> RetainedTransitionSystem for LassoSystem<'_, S> {
    type Reconstruction = LStateReconstruction<S::Reconstruction>;

    #[implements("FR-126-AC-32")]
    fn reconstruction(
        &self,
        state: &Self::State,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError> {
        Ok(LStateReconstruction {
            model: self
                .system
                .reconstruction(&state.model, &state.model_key, ctx)?,
            model_key: state.model_key.clone(),
            property: state.property.clone(),
            digest: state.digest,
            depth: state.depth,
        })
    }

    #[implements("FR-126-AC-32")]
    fn restore(
        &self,
        reconstruction: &Self::Reconstruction,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError> {
        Ok(LState {
            model: self.system.restore_reconstruction(
                &reconstruction.model,
                &reconstruction.model_key,
                self.identity,
                ctx,
            )?,
            model_key: reconstruction.model_key.clone(),
            property: reconstruction.property.clone(),
            digest: reconstruction.digest,
            depth: reconstruction.depth,
            occurrence: 0,
        })
    }
}

impl<S: LiveSubject> RetainedTypedIdentity<Self> for LassoSystem<'_, S> {
    fn prepare_inexact(
        &self,
        state: &mut LState<S::State>,
        options: super::FingerprintOptions,
    ) -> Result<(), filament_canonical::Error> {
        state.digest = Some(fingerprint::digest(
            options,
            &state.model_key,
            &state.property,
            self.identity.input_bytes,
        )?);
        Ok(())
    }

    fn fingerprint(&self, state: &LState<S::State>) -> u64 {
        if let Some(digest) = state.digest {
            let prefix = digest
                .first_chunk::<8>()
                .expect("a digest holds its index prefix");
            return u64::from_be_bytes(*prefix);
        }
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        state.model_key.hash(&mut hasher);
        if let Property::After(property) = &state.property {
            property.hash(&mut hasher);
        }
        hasher.finish()
    }

    fn matches(
        &self,
        state: &LState<S::State>,
        retained: &LStateReconstruction<S::Reconstruction>,
    ) -> bool {
        if state.digest.is_some() || retained.digest.is_some() {
            return state.digest == retained.digest;
        }
        state.model_key == retained.model_key
            && match (&state.property, &retained.property) {
                (Property::After(left), Property::After(right)) => left == right,
                (Property::Undefined { .. }, Property::Undefined { .. }) => true,
                _ => false,
            }
    }

    fn frontier_model(&self, retained: &LStateReconstruction<S::Reconstruction>) -> StateKey {
        retained.model_key.clone()
    }

    fn root_source(&self, state: &LState<S::State>) -> usize {
        state.occurrence
    }

    fn step_occurrence(&self, state: &LState<S::State>) -> usize {
        state.occurrence
    }
}

/// Copy a cached product key. The cache key includes the caller's canonical
/// byte limit, so the canonical encoder already admitted these exact bytes.
#[implements("FR-101-AC-2")]
fn copy_product_key(bytes: &[u8]) -> Result<Vec<u8>, filament_canonical::Error> {
    let mut copied = Vec::new();
    copied
        .try_reserve_exact(bytes.len())
        .map_err(|_| filament_canonical::Error::Allocation {
            requested: bytes.len(),
        })?;
    copied.extend_from_slice(bytes);
    Ok(copied)
}

/// FR-156: the ample sets of one binding's product, chosen at the model
/// component of each product state.
struct LassoAmple<'p, 'r, 'a> {
    product: &'p LassoSystem<'r, ModelSystem<'a>>,
    por: &'p Por<'r, 'a>,
}

impl<'r, 'a> Ample<LassoSystem<'r, ModelSystem<'a>>> for LassoAmple<'_, 'r, 'a> {
    fn choose(
        &self,
        state: &LState<ModelSimState>,
        findings: &[Finding<ModelTransition>],
        successors: &[(&PT<ModelTransition>, bool)],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Choice<PT<ModelTransition>>, ExpansionFailure> {
        let enabled: &[ModelTransition] = findings
            .iter()
            .find_map(|finding| match finding {
                Finding::Enabled(enabled) => Some(enabled.as_slice()),
                _ => None,
            })
            .unwrap_or_default();
        if enabled.len() <= 1
            || successors.is_empty()
            || self
                .product
                .undefined_sources
                .borrow()
                .contains(&state.model_key)
        {
            return Ok(Choice::All);
        }
        // C3 on product states: every product successor through the
        // transition is undiscovered.
        let fresh = |transition: &ModelTransition| {
            successors
                .iter()
                .filter(|(reached, _)| {
                    matches!(reached, ProductTransition::Model(model) if model == transition)
                })
                .all(|(_, fresh)| *fresh)
        };
        let chosen = self
            .por
            .ample(&state.model, enabled, &fresh, ctx)
            .map_err(|stop| self.product.record(Halt::Expansion(stop)))?;
        Ok(if chosen.len() == enabled.len() {
            Choice::All
        } else {
            Choice::Only(chosen.into_iter().map(ProductTransition::Model).collect())
        })
    }
}

/// Protocol ample sets use the identity-only footprint hook. Uncertain
/// protocol and weak-memory effects carry the hook's conservative global
/// location; ordinary SC attempts retain their checked model footprints.
struct ProtocolLassoAmple<'p, 'r, 's, M: MemoryModel + Sync>
where
    M::Component: Send + Sync,
{
    product: &'p LassoSystem<'r, ProtocolSystem<'s, M>>,
    atom_reads: BTreeSet<fsl_semantics::model::footprint::SymbolicLocation>,
    constraint_reads: BTreeSet<fsl_eval::simulation::Location>,
    /// Unknown anchor reads conservatively make every transition visible.
    anchor_reads: Option<BTreeSet<AnchorName>>,
    has_fairness: bool,
}

impl<'r, 's, M> Ample<LassoSystem<'r, ProtocolSystem<'s, M>>> for ProtocolLassoAmple<'_, 'r, 's, M>
where
    M: MemoryModel + Sync,
    M::Component: Send + Sync,
{
    #[implements("FR-162-AC-8")]
    fn choose(
        &self,
        state: &LState<ProtocolState<M>>,
        findings: &[Finding<ProtocolTransition>],
        successors: &[(&PT<ProtocolTransition>, bool)],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Choice<PT<ProtocolTransition>>, ExpansionFailure> {
        let enabled: &[ProtocolTransition] = findings
            .iter()
            .find_map(|finding| match finding {
                Finding::Enabled(enabled) => Some(enabled.as_slice()),
                _ => None,
            })
            .unwrap_or_default();
        if enabled.len() <= 1
            || successors.is_empty()
            || self.has_fairness
            || self
                .product
                .undefined_sources
                .borrow()
                .contains(&state.model_key)
        {
            return Ok(Choice::All);
        }
        let all = self
            .product
            .system
            .transition_identities(&state.model, ctx)?;
        let shared: &EvalContext<'_> = ctx;
        let footprints = all
            .iter()
            .map(|transition| {
                self.product
                    .system
                    .por_footprint(transition, shared)
                    .map_err(|original| match original {
                        ProtocolFootprintError::Expansion(stop) => stop,
                        ProtocolFootprintError::Model(
                            fsl_eval::simulation::model::FootprintError::Stopped(stop),
                        ) => ExpansionFailure::Stopped(stop),
                        ProtocolFootprintError::Model(_)
                        | ProtocolFootprintError::PackageExpression(_)
                        | ProtocolFootprintError::Refused(_)
                        | ProtocolFootprintError::UnknownStep => ExpansionFailure::fault(
                            CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                        ),
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut read = self.constraint_reads.clone();
        read.extend(
            self.product
                .system
                .model()
                .atom_locations(
                    &self.atom_reads,
                    self.product.binding,
                    state.model.model(),
                    shared,
                )
                .map_err(ExpansionFailure::Stopped)?,
        );
        let visible: Vec<bool> = match self.anchor_reads.as_ref() {
            Some(anchors) => {
                let claim = ClaimReads {
                    locations: read,
                    anchors: anchors.clone(),
                };
                all.iter()
                    .zip(&footprints)
                    .map(|(transition, footprint)| protocol_visible(transition, footprint, &claim))
                    .collect()
            }
            None => vec![true; all.len()],
        };
        let is_enabled: Vec<bool> = all
            .iter()
            .map(|transition| enabled.binary_search(transition).is_ok())
            .collect();
        let mut best: Option<Vec<usize>> = None;
        for seed in 0..all.len() {
            if !is_enabled[seed] {
                continue;
            }
            let candidate = protocol_candidate(seed, &is_enabled, &footprints);
            let part: Vec<_> = candidate
                .iter()
                .enumerate()
                .filter_map(|(index, member)| (*member && is_enabled[index]).then_some(index))
                .collect();
            if part.len() >= enabled.len()
                || best.as_ref().is_some_and(|held| held.len() <= part.len())
            {
                continue;
            }
            let fresh = |transition: &ProtocolTransition| {
                successors
                    .iter()
                    .filter(|(reached, _)| {
                        matches!(reached, ProductTransition::Model(model) if model == transition)
                    })
                    .all(|(_, fresh)| *fresh)
            };
            if part
                .iter()
                .all(|index| !visible[*index] && fresh(&all[*index]))
            {
                best = Some(part);
            }
        }
        let chosen = best.map_or(Choice::All, |part| {
            Choice::Only(
                part.into_iter()
                    .map(|index| ProductTransition::Model(all[index].clone()))
                    .collect(),
            )
        });
        Ok(chosen)
    }
}

#[implements("FR-162-AC-8")]
fn protocol_candidate(seed: usize, enabled: &[bool], footprints: &[Footprint]) -> Vec<bool> {
    let mut members = vec![false; footprints.len()];
    members[seed] = true;
    let mut pending = vec![seed];
    while let Some(member) = pending.pop() {
        for other in 0..footprints.len() {
            if members[other] {
                continue;
            }
            let brought = if enabled[member] {
                !fsl_eval::simulation::independent(&footprints[member], &footprints[other])
            } else {
                any_affects(&footprints[other].writes, &footprints[member].enabling)
            };
            if brought {
                members[other] = true;
                pending.push(other);
            }
        }
    }
    members
}

/// What one product's exploration ended with, beyond its graph.
enum Ending {
    /// The frontier emptied.
    Complete,
    /// A limit or a cancellation stopped the run.
    Stopped(StopRecord),
    Incomplete(IncompleteCause),
}

/// One explored binding.
struct Explored<'r, S: LiveSubject> {
    product: LassoSystem<'r, S>,
    graph: Retained<S>,
    binding: &'r Binding,
    ending: Ending,
    /// Whether a model state reached where the automaton has no move was
    /// left unexpanded at the search horizon.
    dead_cut: bool,
}

impl<S: LiveSubject> Explored<'_, S> {
    #[implements("FR-126-AC-32")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn state_at(
        &self,
        id: ProductStateId,
        ctx: &EvalContext<'_>,
    ) -> Result<LState<S::State>, ModelCheckRefusal> {
        self.graph
            .state_at(&self.product, id, ctx)
            .map_err(|error| error.model_refusal(self.product.identity))
    }
}

/// A built counterexample, or the stop that ended its concretisation
/// (FR-161 "Length and limits").
enum Built<T: SubjectTransition> {
    Counterexample(Box<TemporalCounterexample<T>>),
    Stopped(StopRecord),
    Incomplete(IncompleteCause),
    ConcretisationStopped(StopRecord),
}

/// The first phase's finding: a counterexample, or a refused contract.
enum FirstHit<T: SubjectTransition> {
    Violated(Box<TemporalCounterexample<T>>),
    Undecided,
    /// Concretising the counterexample stopped the run.
    Stopped(StopRecord),
    Incomplete(IncompleteCause),
    /// Constructing the concrete path exhausted the shared transition budget.
    ConcretisationStopped(StopRecord),
}

/// A first-phase finding with the depth it was found at.
type Ranked<T> = (usize, FirstHit<T>);

impl<T: SubjectTransition> From<Built<T>> for FirstHit<T> {
    fn from(built: Built<T>) -> Self {
        match built {
            Built::Counterexample(counterexample) => Self::Violated(counterexample),
            Built::Stopped(stop) => Self::Stopped(stop),
            Built::Incomplete(cause) => Self::Incomplete(cause),
            Built::ConcretisationStopped(stop) => Self::ConcretisationStopped(stop),
        }
    }
}

/// An exact state-key set indexed by a stable hash. State keys may be backed
/// by a lazy file range, so keep them as values and compare full keys within
/// each hash bucket instead of using them as ordered-map keys.
#[derive(Clone, Debug, Default)]
struct StateKeySet {
    buckets: BTreeMap<u64, Vec<StateKey>>,
    len: usize,
}

impl StateKeySet {
    fn insert(&mut self, key: StateKey) {
        let bucket = self.buckets.entry(state_key_hash(&key)).or_default();
        if bucket.iter().any(|existing| existing == &key) {
            return;
        }
        bucket.push(key);
        self.len += 1;
    }

    fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn len(&self) -> usize {
        self.len
    }

    fn iter(&self) -> impl Iterator<Item = &StateKey> {
        self.buckets.values().flatten()
    }

    fn extend(&mut self, keys: impl IntoIterator<Item = StateKey>) {
        for key in keys {
            self.insert(key);
        }
    }
}

fn state_key_hash(key: &StateKey) -> u64 {
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    key.hash(&mut hasher);
    hasher.finish()
}

type LiveProductIndex = HashMap<(u64, Arc<TemporalLiveState>), Vec<(StateKey, ProductStateId)>>;

fn insert_live_product(
    index: &mut LiveProductIndex,
    key: StateKey,
    automaton: Arc<TemporalLiveState>,
    product: ProductStateId,
) {
    let entries = index.entry((state_key_hash(&key), automaton)).or_default();
    if let Some((_, existing)) = entries.iter_mut().find(|(candidate, _)| candidate == &key) {
        *existing = product;
    } else {
        entries.push((key, product));
    }
}

fn live_product(
    index: &LiveProductIndex,
    key: &StateKey,
    automaton: &Arc<TemporalLiveState>,
) -> Option<ProductStateId> {
    index
        .get(&(state_key_hash(key), Arc::clone(automaton)))?
        .iter()
        .find_map(|(candidate, product)| (candidate == key).then_some(*product))
}

/// The shallowest depth each model state is known at, by its state-key
/// state key: a product state's, or the model-only pass's own.
#[derive(Default)]
struct Depths(BTreeMap<StateKey, usize>);

impl Depths {
    /// Record that `state_key` is reached at `depth`; whether that is new: the
    /// state is new, or this is shallower than where it was known, so a
    /// finding there ranks first (UE-4).
    fn reach(&mut self, state_key: StateKey, depth: usize) -> bool {
        match self.0.entry(state_key) {
            std::collections::btree_map::Entry::Vacant(slot) => {
                slot.insert(depth);
                true
            }
            std::collections::btree_map::Entry::Occupied(mut known) => {
                if depth < *known.get() {
                    known.insert(depth);
                    true
                } else {
                    false
                }
            }
        }
    }
}

/// A model state of the model-only pass over the states a dead automaton
/// leaves: how it was reached, from a root or from another such state.
struct DeadNode<State, T> {
    model: State,
    reading: Option<Reading>,
    parent: Option<(usize, T)>,
    root: usize,
}

/// What the model-only pass found.
struct DeadPhase<T: SubjectTransition> {
    hit: Option<Ranked<T>>,
    cut: bool,
    stopped: Option<Ending>,
}

impl<T: SubjectTransition> Default for DeadPhase<T> {
    fn default() -> Self {
        Self {
            hit: None,
            cut: false,
            stopped: None,
        }
    }
}

/// The annotated quotient of one reduced product and its constraints.
type AnnotatedFor<T> = (Quotient<T>, Vec<QuotientConstraint<T>>);
type Annotated = AnnotatedFor<ModelTransition>;

/// Why a lasso's loop was not built: its concretisation stopped, or the
/// annotated quotient's loop search did.
enum LoopStop {
    Lift(LiftStop),
    Quotient(QuotientStop),
}

impl From<LiftStop> for LoopStop {
    fn from(stop: LiftStop) -> Self {
        Self::Lift(stop)
    }
}

impl From<ModelCheckRefusal> for LoopStop {
    fn from(refusal: ModelCheckRefusal) -> Self {
        Self::Lift(LiftStop::Refusal(refusal))
    }
}

/// What the second phase found in one graph.
enum Second<T: SubjectTransition> {
    Refuted(ModelCheckOutcome<T>),
    IgnoringConstraints,
    Cancelled(CancelCause),
    /// A limit stopped the annotated quotient's analysis or the lasso's
    /// concretisation.
    Stopped(StopRecord),
    Incomplete(IncompleteCause),
    /// A concrete lasso path exhausted the shared transition budget.
    ConcretisationStopped(StopRecord),
    NoneFair,
}

impl<T: SubjectTransition> From<Built<T>> for Second<T> {
    fn from(built: Built<T>) -> Self {
        match built {
            Built::Counterexample(counterexample) => Self::Refuted(ModelCheckOutcome::Violated {
                counterexample,
                stats: RunStats::default(),
            }),
            Built::Stopped(stop) => Self::Stopped(stop),
            Built::Incomplete(cause) => Self::Incomplete(cause),
            Built::ConcretisationStopped(stop) => Self::ConcretisationStopped(stop),
        }
    }
}

/// The run: the subject's system, the item and the request.
struct Run<'r, S: LiveSubject> {
    spill: Option<super::graph::AdmittedSpill>,
    system: &'r S,
    clause: &'r CheckedTemporalClause,
    /// The clause's fairness set over the subject (FR-123, FR-212).
    fairness: &'r [Fair<S>],
    diagnostic_fairness: Option<&'r [Fair<S>]>,
    letters: &'r dyn ModelLetters,
    temporal_template: OnceCell<TemporalProduct<'r, 'r, 'r>>,
    bindings: &'r [Binding],
    memory_bound: Option<MemoryBound>,
    message_bound: Option<MemoryBound>,
    /// The request's state constraint (FR-158).
    constraint: Option<&'r str>,
    /// The item's `analysis.retained_bytes` allowance, one for all bindings.
    retained: &'r Budget,
    /// Raw model expansions shared by every binding in this liveness run.
    expansions: SharedExpansions<S>,
    /// The model states the constraint cut in the model-only passes.
    dead_constrained: RefCell<StateKeySet>,
    instance_bound: Option<InstanceBound>,
    request: RunRequest<'r>,
    /// What was left of the run's `max_transitions` when the products'
    /// exploration and the lifted steps were last charged to the totals.
    /// Every binding's concretisation draws on this one budget (FR-161
    /// "Length and limits").
    transitions_left: Cell<usize>,
    /// The concrete steps lifted since that charge.
    lifted: Cell<usize>,
    /// The model states the memory bound cut a store of in the model-only
    /// passes.
    dead_limited: RefCell<StateKeySet>,
    /// The model states whose send the channel bound cut in the model-only pass.
    dead_message_limited: RefCell<StateKeySet>,
    certify: Certify<'r>,
}

impl<'r, S: LiveSubject> Run<'r, S> {
    fn prepare_live_product(
        &self,
        binding: &'r Binding,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(LiveTemporalProduct<'r, 'r, 'r>, C4MaterializedRead<'r>), TemporalProductError>
    {
        use filament_checked::model::temporal::Activation;
        use tl_mltl::discrete::{
            DistanceMode, ExecutionRegistryIdentity, ExecutionStream, PreparationLimits,
            TemporalActivationMode, TemporalBindingContext, TemporalBindingIdentity,
            TemporalLimits,
        };
        use tl_syntax::formula::discrete::{
            DiscreteExtent, DiscreteGraphLimits, PreparedFormulaIdentity,
        };

        let ordinal = self
            .bindings
            .iter()
            .position(|candidate| std::ptr::eq(candidate, binding))
            .and_then(|ordinal| u64::try_from(ordinal).ok())
            .ok_or(TemporalRowError::Index)?;
        let activation = match self.clause.activation() {
            Activation::Origin => TemporalActivationMode::Origin,
            Activation::Each { .. } => TemporalActivationMode::Each,
        };
        let binding = TemporalProductBinding {
            instance: &binding.instance,
            captures: &[],
            identity: TemporalBindingIdentity::new(ordinal),
            context: TemporalBindingContext {
                stream: ExecutionStream {
                    extent: DiscreteExtent::Open { origin: 0 },
                    origin: 0,
                    cutoff: None,
                    active: true,
                },
                distance: if S::COUNTED_STEPS {
                    DistanceMode::Counted
                } else {
                    DistanceMode::Position
                },
                activation,
            },
            limits: TemporalLimits {
                max_states: self.request.limits.max_automaton_states,
                max_marks: u64::MAX,
                max_work: u64::MAX,
                max_past_positions: u64::MAX,
            },
            negated: true,
        };
        let prepared = self.letters.prepared_clause().ok_or_else(|| {
            TemporalRowError::Observation(
                fsl_eval::model_subject::AtomStop::Fault(InternalFault::new(
                    "liveness",
                    "missing-checked-c4-preparation",
                ))
                .into(),
            )
        })?;
        let c4_read = self
            .system
            .bind_c4_reader(prepared)
            .map_err(TemporalRowError::Observation)?;
        if let Some(template) = self.temporal_template.get() {
            return Ok((template.with_binding(binding).for_liveness()?, c4_read));
        }
        let template = TemporalProduct::prepare(
            prepared,
            ExecutionRegistryIdentity::new(0),
            PreparedFormulaIdentity::new(0),
            PreparationLimits {
                graph: DiscreteGraphLimits {
                    max_nodes: u64::MAX,
                    max_atom_slots: u64::MAX,
                    max_work: u64::MAX,
                },
                max_work: u64::MAX,
                max_plan_bytes: u64::MAX,
            },
            binding,
            ctx,
        )?;
        let product = self
            .temporal_template
            .get_or_init(|| template)
            .with_binding(binding)
            .for_liveness()?;
        Ok((product, c4_read))
    }

    /// Fairness set retained with counterexamples and consumed by any
    /// certificate, independent of a diagnostic search selection.
    fn recorded_fairness(&self) -> &[Fair<S>] {
        self.diagnostic_fairness.unwrap_or(self.fairness)
    }

    /// FR-153's retained-graph SCC phase for a protocol POR run. Protocol
    /// subjects do not offer symmetry, so transition labels need no orbit
    /// closure; the complete enabled identities and retained edges still
    /// feed each fairness constraint.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn protocol_quotient_phase(
        &self,
        run: &Explored<'_, S>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Second<Tr<S>>, ModelCheckRefusal> {
        let (quotient, constraints) = match self.protocol_quotient(run)? {
            Ok(built) => built,
            Err(stop) => return self.quotient_stop(stop, ctx),
        };
        let permuter = self.system.permuter();
        let identity = run.product.identity;
        let all: BTreeSet<QuotientStateId> = (0..quotient.enabled.len())
            .filter_map(|index| quotient.id_at(index))
            .collect();
        // The filter reads the route's context while it lives, so the loop's
        // pass builds it again once the stem's lift has used the context.
        let analyses = {
            let shared: &EvalContext<'_> = ctx;
            // Fairness analysis is not model exploration: its quotient
            // traversals must poll cancellation without spending the run's
            // `max_transitions` counter. Give the analyzer an isolated route
            // counter and no finite visit cap.
            let quotient_exec = fsl_foundation::exec::Exec::route_root(
                shared.bounds(),
                shared.route().storage().clone(),
            );
            let renamed = |transition: &Tr<S>, permutation: &Permutation| match permuter {
                Some(permuter) => {
                    permuter.permute_transition(transition, permutation, identity, shared)
                }
                None => Ok(transition.clone()),
            };
            let analyzed =
                Analyzer::new(&quotient, &constraints, &renamed, &quotient_exec, u64::MAX)
                    .and_then(|mut analyzer| analyzer.analyze(&all));
            match analyzed {
                Ok(analyses) => analyses,
                Err(stop) => return self.quotient_stop(stop, shared),
            }
        };
        let Some(fair) = QuotientAnalysis::first_fair_in(&analyses) else {
            return Ok(Second::NoneFair);
        };
        let quotient_entry = *fair
            .states
            .first()
            .ok_or_else(|| fault("a-component-has-a-state"))?;
        let entry = run
            .graph
            .id_at(
                quotient
                    .index_of(quotient_entry)
                    .ok_or_else(|| fault("a-fair-entry-is-in-the-quotient"))?,
            )
            .expect("quotient entry names a retained state");
        let greedy = constraints.iter().all(|constraint| {
            constraint.strength == Strength::Weak
                && constraint.granularity == FairnessGranularity::Whole
        });
        self.lasso(
            run,
            entry,
            |sigma, ctx| {
                if greedy {
                    let fair_model = build_fair_model(self.system, self.fairness, run)?;
                    let vertices: Vec<Vertex> = fair_model.vertices().collect();
                    let vertex = |id: &QuotientStateId| {
                        vertices
                            .get(
                                quotient
                                    .index_of(*id)
                                    .ok_or_else(|| fault("a-fair-state-is-in-the-quotient"))?,
                            )
                            .copied()
                            .ok_or_else(|| fault("a-state-is-a-vertex"))
                    };
                    let component = fair
                        .states
                        .iter()
                        .map(vertex)
                        .collect::<Result<BTreeSet<Vertex>, _>>()?;
                    let walk = fair_model.greedy_loop(
                        &component,
                        &BTreeSet::new(),
                        vertex(&quotient_entry)?,
                    )?;
                    return Ok(fair_model.loop_edges(&walk)?);
                }
                let shared: &EvalContext<'_> = ctx;
                let quotient_exec = fsl_foundation::exec::Exec::route_root(
                    shared.bounds(),
                    shared.route().storage().clone(),
                );
                let renamed = |transition: &Tr<S>, permutation: &Permutation| match permuter {
                    Some(permuter) => {
                        permuter.permute_transition(transition, permutation, identity, shared)
                    }
                    None => Ok(transition.clone()),
                };
                Analyzer::new(&quotient, &constraints, &renamed, &quotient_exec, u64::MAX)
                    .and_then(|mut analyzer| analyzer.fair_loop(fair, sigma))
                    .map(|edges| {
                        edges
                            .into_iter()
                            .map(|(source, position)| {
                                let index = quotient
                                    .index_of(source)
                                    .expect("quotient edge source belongs to its store");
                                let source = run
                                    .graph
                                    .id_at(index)
                                    .expect("quotient edge source names a retained state");
                                (source, position)
                            })
                            .collect()
                    })
                    .map_err(LoopStop::Quotient)
            },
            ctx,
        )
    }

    fn protocol_quotient(
        &self,
        run: &Explored<'_, S>,
    ) -> Result<Result<AnnotatedFor<Tr<S>>, QuotientStop>, ModelCheckRefusal> {
        let graph = &run.graph;
        let ids = QuotientStateIds::new();
        let mut enabled = Vec::with_capacity(graph.states().len());
        let mut edges = Vec::with_capacity(graph.states().len());
        let mut seen: BTreeSet<Tr<S>> = BTreeSet::new();
        for (index, state) in graph.states().iter().enumerate() {
            let mut here = BTreeSet::new();
            for finding in &state.findings {
                if let Finding::Enabled(transitions) = finding {
                    here.extend(transitions.iter().cloned());
                }
            }
            seen.extend(here.iter().cloned());
            enabled.push(here);
            let mut outgoing = Vec::new();
            let source = graph
                .id_at(index)
                .expect("quotient indices name retained states");
            for edge in graph.outgoing(source) {
                let transition = graph
                    .transition(edge)
                    .ok_or_else(|| fault("a-retained-edge-has-a-transition"))?;
                let label = match transition {
                    ProductTransition::Model(transition) => {
                        seen.insert(transition.clone());
                        Some(transition.clone())
                    }
                    ProductTransition::TerminalStutter | ProductTransition::StutterClosure => None,
                };
                outgoing.push(QuotientEdge {
                    label,
                    target: ids.issue(edge.target.index()),
                    permutation: graph
                        .permutation(edge)
                        .ok_or_else(|| fault("a-retained-edge-belongs-to-the-graph"))?,
                });
            }
            edges.push(outgoing);
        }
        let acceptance_set_count = run.product.temporal.acceptance_catalog().len();
        let mut acceptance = Vec::with_capacity(acceptance_set_count);
        for set in 0..acceptance_set_count {
            let mut members = Vec::new();
            for (index, state) in graph.states().iter().enumerate() {
                let is_accepting = match &state.reconstruction.property {
                    Property::After(at) => at.proof_view().accepting[set],
                    Property::Undefined { .. } => false,
                };
                if is_accepting {
                    members.push(ids.issue(index));
                }
            }
            acceptance.push(members.into_iter().collect());
        }
        // Protocol POR deliberately declines reduction whenever fairness is
        // present, so a reduced protocol liveness graph has no fairness
        // constraints to quotient. Fair runs use the ordinary second phase.
        if !self.fairness.is_empty() {
            return Err(fault("protocol-por-liveness-has-no-fairness"));
        }
        let constraints: Vec<QuotientConstraint<Tr<S>>> = Vec::new();
        Ok(Ok((
            Quotient {
                ids,
                enabled,
                edges,
                acceptance,
            },
            constraints,
        )))
    }

    /// Decide the bindings in canonical order and settle the run. Reduced
    /// lassos are retained while later bindings are checked so every
    /// concretisation consumes the shared transition budget; a later run
    /// limit preserves the retained refutation, while a concretisation stop
    /// does not (FR-126-AC-28, FR-161-AC-5).
    #[implements(
        "FR-126-AC-14",
        "FR-126-AC-15",
        "FR-126-AC-28",
        "FR-126-AC-27",
        "FR-156-AC-1",
        "FR-160-AC-6",
        "FR-161-AC-5",
        "FR-126-AC-26"
    )]
    #[implements("FR-621-AC-37")]
    fn decide(
        &self,
        mut totals: Totals,
        mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelCheckOutcome<Tr<S>>, ModelCheckRefusal> {
        if let Some(accounting) = accounting.as_deref_mut() {
            fsl_engine_kernel::analyze::accounting::update(accounting, |record| {
                record.set_limit("max_candidates", self.request.max_candidates)
            });
        }
        let count = NonZeroUsize::new(self.bindings.len())
            .ok_or_else(|| fault("a-liveness-run-has-a-binding"))?;
        let mut fold = fsl_engine_kernel::instance_records::InstanceFold::new(count);
        let mut explored = Vec::with_capacity(self.bindings.len());
        let mut reduced_refutation = None;
        for binding in self.bindings {
            let mut concretisation_stopped = false;
            let verdict = self.decide_binding(
                binding,
                &mut totals,
                &mut explored,
                &mut concretisation_stopped,
                accounting.as_deref_mut(),
                ctx,
            )?;
            let verdict = match verdict {
                InstanceVerdict::Refuted(Some(
                    outcome @ (ModelCheckOutcome::Violated { .. }
                    | ModelCheckOutcome::ViolatedUnchecked { .. }),
                )) if binding.applied.is_some() => {
                    if reduced_refutation.is_none() {
                        reduced_refutation = Some(outcome);
                    }
                    InstanceVerdict::Proved(None)
                }
                InstanceVerdict::RunStop {
                    outcome: Some(ModelCheckOutcome::Stopped { stop, .. }),
                    cancel: true,
                } if reduced_refutation.is_some() => {
                    return Ok(stopped(stop, totals.stats(self.system)));
                }
                InstanceVerdict::RunStop { cancel, .. }
                    if reduced_refutation.is_some() && !cancel && !concretisation_stopped =>
                {
                    let Some(outcome) = reduced_refutation else {
                        return Err(fault("a-kept-reduced-refutation-is-held"));
                    };
                    return Ok(outcome.with_stats(totals.stats(self.system)));
                }
                InstanceVerdict::RunStop { outcome, .. }
                    if reduced_refutation.is_some() && concretisation_stopped =>
                {
                    let Some(ModelCheckOutcome::Stopped { stop, .. }) = outcome else {
                        return Err(fault("a-concretisation-stop-is-a-stop"));
                    };
                    return Ok(stopped(stop, totals.stats(self.system)));
                }
                other => other,
            };
            if fold.push(verdict) == InstanceRecordStep::Stop {
                break;
            }
        }
        if let Some(outcome) = reduced_refutation {
            return Ok(outcome.with_stats(totals.stats(self.system)));
        }
        let combined = fold
            .finish()
            .map_err(|_| fault("every-binding-was-decided"))?;
        self.settle(combined, &explored, totals, ctx)
    }

    /// One binding's verdict (FR-126 "TP-4 items"): a refutation, a proof, a
    /// stop that ends only this binding, or a run-level end.
    #[implements("FR-126-AC-30", "FR-126-AC-31", "FR-161-AC-5")]
    #[implements("FR-621-AC-37")]
    fn decide_binding(
        &self,
        binding: &'r Binding,
        totals: &mut Totals,
        explored: &mut Vec<Explored<'r, S>>,
        concretisation_stopped: &mut bool,
        accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Verdict<Tr<S>>, ModelCheckRefusal> {
        // The model-only passes' sets are this binding's own.
        self.dead_limited.take();
        self.dead_message_limited.take();
        self.dead_constrained.take();
        let mut run = match self.explore(binding, totals, accounting, ctx)? {
            Ok(run) => run,
            Err(ModelCheckOutcome::Stopped { stop, .. }) => {
                return Ok(stop_verdict(stop));
            }
            Err(_) => return Err(fault("an-unexplored-binding-ends-stopped")),
        };
        let live = self.first_phase(&run, ctx)?;
        if live
            .as_ref()
            .is_some_and(|(_, hit)| matches!(hit, FirstHit::ConcretisationStopped(..)))
        {
            *concretisation_stopped = true;
        }
        if let Ending::Stopped(..) = &run.ending {
            // A stopped binding can still settle its own canonical
            // finding, but cannot be used to rank or cap another binding.
            let mut canonical = live.is_some();
            if let Some((depth, _)) = &live {
                for state in run.graph.states() {
                    if state.reconstruction.depth < *depth
                        && !state.findings.iter().any(|finding| {
                            matches!(
                                finding,
                                Finding::Enabled(_)
                                    | Finding::ConstraintBoundary
                                    | Finding::ConstraintUndefined(_)
                            )
                        })
                    {
                        canonical = false;
                        break;
                    }
                }
            }
            return match live {
                Some((depth, hit)) if canonical => {
                    // The binding's model-only pass has not run: a dead
                    // root below the finding may hold a shallower one.
                    let dead = self.dead_phase(&run, Some(depth), totals, ctx)?;
                    if dead
                        .hit
                        .as_ref()
                        .is_some_and(|(_, hit)| matches!(hit, FirstHit::ConcretisationStopped(..)))
                    {
                        *concretisation_stopped = true;
                    }
                    if let Some(Ending::Stopped(stop)) = dead.stopped {
                        return Ok(stop_verdict(stop));
                    }
                    let hit = match dead.hit {
                        Some((dead_depth, dead_hit)) if dead_depth < depth => dead_hit,
                        _ => hit,
                    };
                    Ok(hit_verdict(hit))
                }
                _ => {
                    let Ending::Stopped(stop) = run.ending else {
                        return Err(fault("a-stopped-binding-retains-its-ending"));
                    };
                    Ok(stop_verdict(stop))
                }
            };
        }
        let dead = self.dead_phase(&run, live.as_ref().map(|(depth, _)| *depth), totals, ctx)?;
        if dead
            .hit
            .as_ref()
            .is_some_and(|(_, hit)| matches!(hit, FirstHit::ConcretisationStopped(..)))
        {
            *concretisation_stopped = true;
        }
        run.dead_cut = dead.cut;
        if let Some(Ending::Stopped(stop)) = dead.stopped {
            // The pass did not finish, so a shallower finding may be
            // hidden: the stop is the answer.
            return Ok(stop_verdict(stop));
        }
        match (live, dead.hit) {
            (Some((live_depth, _)), Some((dead_depth, hit))) if dead_depth < live_depth => {
                return Ok(hit_verdict(hit));
            }
            (Some((_, hit)), _) => return Ok(hit_verdict(hit)),
            (None, Some((_, hit))) => return Ok(hit_verdict(hit)),
            (None, None) => {}
        }
        // A pass that ended incomplete explored part of the graph, so without
        // a finding neither a proof nor a bound follows from it.
        let ending = std::mem::replace(&mut run.ending, Ending::Complete);
        for ending in [Some(ending), dead.stopped].into_iter().flatten() {
            if let Ending::Incomplete(cause) = ending {
                return Ok(InstanceVerdict::NotProved(Some(
                    ModelCheckOutcome::Incomplete {
                        cause,
                        stats: RunStats::default(),
                    },
                )));
            }
        }
        let horizon = run.dead_cut
            || run.graph.states().iter().any(|state| {
                state
                    .findings
                    .iter()
                    .any(|finding| matches!(finding, Finding::HorizonCut))
            });
        let mut ignored_fairness_lasso = false;
        let reduced_refutation = match self.second_phase(&run, ctx)? {
            Second::Refuted(outcome) => {
                if run.binding.applied.is_none() {
                    return Ok(InstanceVerdict::Refuted(Some(outcome)));
                }
                // The reduced binding's own states may still settle it
                // first (ADR-025 MB-4); charge the concrete steps of its
                // lasso before the next binding uses the shared budget.
                self.charge_lifted(totals);
                Some(outcome)
            }
            Second::IgnoringConstraints => {
                ignored_fairness_lasso = true;
                None
            }
            Second::Cancelled(source) => {
                return Ok(stop_verdict(cancelled_stop(source)));
            }
            Second::Stopped(stop) => return Ok(stop_verdict(stop)),
            Second::Incomplete(cause) => {
                return Ok(InstanceVerdict::NotProved(Some(
                    ModelCheckOutcome::Incomplete {
                        cause,
                        stats: RunStats::default(),
                    },
                )));
            }
            Second::ConcretisationStopped(stop) => {
                *concretisation_stopped = true;
                return Ok(stop_verdict(stop));
            }
            Second::NoneFair => None,
        };
        let chain = self.binding_chain(&run, ignored_fairness_lasso, totals)?;
        explored.push(run);
        Ok(if let Some(outcome) = chain {
            InstanceVerdict::NotProved(Some(outcome))
        } else if let Some(outcome) = reduced_refutation {
            InstanceVerdict::Refuted(Some(outcome))
        } else {
            match (horizon, self.request.max_depth) {
                // ADR-021 RV-5: a reduced graph does not keep short
                // counterexamples short, so a partial-order run that
                // completes to the horizon proves no bound.
                (true, Some(depth)) if self.request.partial_order => {
                    InstanceVerdict::NotProved(Some(ModelCheckOutcome::Reduction {
                        cause: ReductionCause::Horizon {
                            max_depth: widen(depth),
                        },
                        stats: RunStats::default(),
                    }))
                }
                (true, Some(depth)) => {
                    InstanceVerdict::NotProved(Some(ModelCheckOutcome::BoundReached {
                        depth: widen(depth),
                        stats: RunStats::default(),
                    }))
                }
                _ => InstanceVerdict::Proved(None),
            }
        })
    }

    /// ADR-025 MB-4 within one binding: a constraint boundary, a memory or
    /// channel bound, an ignored fairness lasso or the instance bound that
    /// this binding's own states reached settles the binding before a
    /// reduced lasso or a proof (FR-126 "TP-4 items").
    #[implements("FR-126-AC-30")]
    fn binding_chain(
        &self,
        run: &Explored<'_, S>,
        ignored_fairness_lasso: bool,
        totals: &mut Totals,
    ) -> Result<Option<ModelCheckOutcome<Tr<S>>>, ModelCheckRefusal> {
        let mut limited = self.dead_limited.take();
        let mut message_limited = self.dead_message_limited.take();
        let mut constrained = self.dead_constrained.take();
        let mut instance_limited = StateKeySet::default();
        for state in run.graph.states() {
            for (finding, set) in [
                (&Finding::<Tr<S>>::BoundLimited, &mut limited),
                (
                    &Finding::<Tr<S>>::MessagesBoundLimited,
                    &mut message_limited,
                ),
                (&Finding::<Tr<S>>::ConstraintBoundary, &mut constrained),
                (
                    &Finding::<Tr<S>>::InstanceBoundLimited,
                    &mut instance_limited,
                ),
            ] {
                if state.findings.iter().any(|actual| {
                    matches!(
                        (actual, finding),
                        (Finding::BoundLimited, Finding::BoundLimited)
                            | (Finding::MessagesBoundLimited, Finding::MessagesBoundLimited)
                            | (Finding::ConstraintBoundary, Finding::ConstraintBoundary)
                            | (Finding::InstanceBoundLimited, Finding::InstanceBoundLimited)
                    )
                }) {
                    set.insert(state.reconstruction.model_key.clone());
                }
            }
        }
        totals
            .message_limited
            .extend(message_limited.iter().cloned());
        let stats = RunStats::default();
        // FR-158 (ADR-025 MB-4, ADR-027 AE-4): a binding that found no
        // violation and stored a boundary state settles `ConstraintReached`
        // first, never a proof.
        if !constrained.is_empty() {
            return Ok(Some(ModelCheckOutcome::Reduction {
                cause: ReductionCause::ConstraintReached {
                    boundary_states: widen(constrained.len()),
                },
                stats,
            }));
        }
        if let (Some(bound), false) = (self.memory_bound, limited.is_empty()) {
            return Ok(Some(ModelCheckOutcome::Memory {
                cause: MemoryCause::BoundReached {
                    bound,
                    states: widen(limited.len()),
                },
                stats,
            }));
        }
        if let (Some(bound), false) = (self.message_bound, message_limited.is_empty()) {
            return Ok(Some(ModelCheckOutcome::Memory {
                cause: MemoryCause::ChannelBoundReached {
                    bound,
                    states: widen(message_limited.len()),
                },
                stats,
            }));
        }
        if ignored_fairness_lasso {
            return Ok(Some(ModelCheckOutcome::RefutedIgnoringConstraints {
                stats,
            }));
        }
        if let (Some(bound), false) = (self.instance_bound, instance_limited.is_empty()) {
            return Ok(Some(ModelCheckOutcome::Undecided {
                cause: UndecidedCause::InstanceBoundReached {
                    bound,
                    states: widen(instance_limited.len()),
                },
                stats,
            }));
        }
        Ok(None)
    }

    /// The item's outcome from the fold: the reported binding's own outcome
    /// with the run's totals, or, when every binding is proved, the proof.
    fn settle(
        &self,
        combined: Combined<Option<ModelCheckOutcome<Tr<S>>>>,
        explored: &[Explored<'r, S>],
        totals: Totals,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelCheckOutcome<Tr<S>>, ModelCheckRefusal> {
        let stats = totals.stats(self.system);
        let (Combined::Refuted { outcome, .. }
        | Combined::Stopped { outcome, .. }
        | Combined::NotProved { outcome, .. }) = combined
        else {
            return self.proof(explored, stats, ctx);
        };
        outcome
            .map(|outcome| outcome.with_stats(stats))
            .ok_or_else(|| fault("a-settled-binding-has-an-outcome"))
    }

    /// Every binding is proved: the reductions in the order symmetry,
    /// partial-order (ADR-021 RV-1), else the component certificate.
    #[implements("FR-126-AC-33")]
    fn proof(
        &self,
        explored: &[Explored<'r, S>],
        stats: RunStats,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelCheckOutcome<Tr<S>>, ModelCheckRefusal> {
        if let Some(options) = self.request.fingerprint {
            let fingerprint_key_inputs = explored.iter().fold(0_u64, |total, run| {
                total.saturating_add(run.graph.fingerprint_key_inputs())
            });
            return Ok(ModelCheckOutcome::FingerprintComplete {
                fingerprint_bits: options.bits.get(),
                fingerprint_seed: options.seed.bytes(),
                fingerprint_key_inputs,
                stats,
            });
        }
        let mut reductions: Vec<AppliedReduction> = explored
            .iter()
            .filter_map(|run| run.binding.applied.clone())
            .collect();
        if self.request.partial_order {
            reductions.push(AppliedReduction::PartialOrder {
                proviso: Proviso::BreadthFirstRevisit,
            });
        }
        // ADR-021 RV-1: a reduced run that completes with no fair accepting
        // component is a reduced proof, which no certificate covers.
        if !reductions.is_empty() {
            return Ok(ModelCheckOutcome::HoldsReduced { reductions, stats });
        }
        if !self.request.evidence.is_checked() {
            return Ok(ModelCheckOutcome::HoldsUnchecked { stats });
        }
        Ok(match self.component_certificate(explored, ctx)? {
            Ok(certificate) => ModelCheckOutcome::Holds {
                certificate: ProofCertificate::Component(certificate),
                stats,
            },
            Err(source) => stopped(cancelled_stop(source), stats),
        })
    }

    /// Explore `binding`'s product, through the request's horizon.
    /// `Err(outcome)` is a run that ended before it had a graph to examine.
    #[implements("FR-126-AC-35")]
    #[implements("FR-126-AC-26")]
    #[implements("FR-621-AC-37")]
    fn explore(
        &self,
        binding: &'r Binding,
        totals: &mut Totals,
        mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Explored<'r, S>, ModelCheckOutcome<Tr<S>>>, ModelCheckRefusal> {
        let (temporal, c4_read) = match self.prepare_live_product(binding, ctx) {
            Ok(product) => product,
            Err(TemporalProductError::Read(TemporalRowError::Stopped(stop))) => {
                let record = exec::record(ctx, stop).map_err(stopped_refusal)?;
                return Ok(Err(stopped(*record, totals.stats(self.system))));
            }
            Err(TemporalProductError::Read(TemporalRowError::Observation(error))) => {
                return match atom_refusal(self.letters.c4_stop(error), ctx) {
                    Ok(refusal) => Err(refusal),
                    Err(stop) => Ok(Err(stopped(*stop, totals.stats(self.system)))),
                };
            }
            Err(_) => return Err(fault("en1-temporal-preparation")),
        };
        let atoms: Vec<_> = self
            .clause
            .formula()
            .nodes()
            .iter()
            .enumerate()
            .filter_map(|(index, node)| {
                matches!(node, filament_checked::model::temporal::FormulaNode::Holds)
                    .then_some(EvaluatorFormulaNodeId::from_arena_index(index))
            })
            .collect();
        let source_atoms: Vec<_> = atoms
            .iter()
            .map(|atom| SourceFormulaNodeId::from_arena_index(atom.index()))
            .collect();
        let anchor_reads = super::check::protocol_anchor_reads(
            self.clause,
            &source_atoms,
            &self.letters.step_reads(),
        );
        let mut product = LassoSystem {
            identity: self.request.limits.identity,
            system: self.system,
            #[cfg(feature = "engine-probe")]
            probe: self.request.probe,
            letters: self.letters,
            binding: &binding.instance,
            c4_read,
            atoms,
            anchor_reads,
            temporal,
            max_automaton_states: self.request.limits.max_automaton_states,
            remainders: RefCell::new(HashSet::new()),
            guarded: matches!(
                self.clause.activation(),
                filament_checked::model::temporal::Activation::Each { guarded: true }
            ),
            each: matches!(
                self.clause.activation(),
                filament_checked::model::temporal::Activation::Each { .. }
            ),
            expansions: Rc::clone(&self.expansions),
            retained: self.retained,
            successor_keys: RefCell::new(ByteCache::new(LASSO_CACHE_BYTES_PER_MAP)),
            captured: self.clause.capture_site(),
            initial: Vec::new(),
            dead: RefCell::new(Vec::new()),
            max_depth: self.request.max_depth,
            constraint: self.constraint,
            enforce: self.request.partial_order,
            stutter_closure: self.request.stutter_closure,
            found: Cell::new(None),
            undefined_sources: RefCell::new(BTreeSet::new()),
            halt: RefCell::new(None),
        };
        // The budgets are the run's, shared by every binding.
        let spent = self.request.limits.limits;
        let (max_states, max_transitions) = totals.remaining(spent);
        let Ok(()) = product.start_states(
            &binding.group,
            max_states,
            self.request.spill_memory_ceiling_bytes,
            ctx,
        ) else {
            return self.halted(&product, totals, ctx).map(Err);
        };
        let remaining = ExplorationLimits {
            max_states,
            max_transitions,
        };
        let exploration = S::retain(self, &product, binding, remaining, accounting, ctx)?;
        let transitions = match &exploration.outcome {
            Outcome::Exhaustive(stats) => stats.transitions,
            Outcome::BoundReached { stats, .. }
            | Outcome::Bounded { stats, .. }
            | Outcome::Cancelled { stats, .. }
            | Outcome::Stopped { stats, .. } => stats.transitions,
        };
        let automaton_states = widen(
            exploration
                .graph
                .states()
                .iter()
                .filter_map(|state| match &state.reconstruction.property {
                    Property::After(at) => Some(at),
                    Property::Undefined { .. } => None,
                })
                .collect::<HashSet<_>>()
                .len(),
        );
        totals.add::<S>(&exploration.graph, transitions, automaton_states);
        for state in exploration.graph.states() {
            if state
                .findings
                .iter()
                .any(|finding| matches!(finding, Finding::InstanceBoundLimited))
            {
                totals
                    .instance_limited
                    .insert(state.reconstruction.model_key.clone());
            }
        }
        self.charge_lifted(totals);
        let initial_limit = matches!(product.halt.borrow().as_ref(), Some(Halt::InitialStates));
        let ending = if initial_limit {
            self.ending(Halt::InitialStates, ctx)?
        } else {
            match &exploration.outcome {
                Outcome::Exhaustive(_) => Ending::Complete,
                Outcome::Bounded { limit, .. } => {
                    let (limit, value) = match limit {
                        Limit::States(_) => (ModelCheckLimit::MaxStates, widen(spent.max_states)),
                        Limit::Transitions(_) => (
                            ModelCheckLimit::MaxTransitions,
                            widen(spent.max_transitions),
                        ),
                    };
                    Ending::Stopped(limit.stop_record(value, None))
                }
                Outcome::Cancelled { .. } => match ctx.bounds().cancel().cause() {
                    Some(source) => Ending::Stopped(cancelled_stop(source)),
                    None => return Err(fault("a-cancelled-run-has-a-cause")),
                },
                Outcome::Stopped { .. } => match self.halt_ending(&product, ctx)? {
                    Some(ending) => ending,
                    None => return Err(fault("a-stopped-expansion-recorded-its-halt")),
                },
                Outcome::BoundReached { .. } => {
                    return Err(fault("the-horizon-is-the-product-s-not-the-exploration-s"));
                }
            }
        };
        Ok(Ok(Explored {
            product,
            graph: exploration.graph,
            binding,
            ending,
            dead_cut: false,
        }))
    }

    /// The outcome of a product that halted before it had a graph.
    #[implements("FR-126-AC-26")]
    fn halted(
        &self,
        product: &LassoSystem<'_, S>,
        totals: &Totals,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelCheckOutcome<Tr<S>>, ModelCheckRefusal> {
        match self.halt_ending(product, ctx)? {
            Some(Ending::Stopped(stop)) => Ok(stopped(stop, totals.stats(self.system))),
            Some(Ending::Incomplete(cause)) => Ok(ModelCheckOutcome::Incomplete {
                cause,
                stats: totals.stats(self.system),
            }),
            Some(Ending::Complete) | None => Err(fault("a-halted-start-recorded-its-halt")),
        }
    }

    /// What the product recorded when it stopped the exploration.
    fn halt_ending(
        &self,
        product: &LassoSystem<'_, S>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Ending>, ModelCheckRefusal> {
        let Some(halt) = product.halt.borrow_mut().take() else {
            return Ok(None);
        };
        self.ending(halt, ctx).map(Some)
    }

    /// The ending `halt` settles; a carried kernel stop is recorded at the
    /// route.
    fn ending(&self, halt: Halt, ctx: &EvalContext<'_>) -> Result<Ending, ModelCheckRefusal> {
        let reached =
            |limit: ModelCheckLimit, value| Ending::Stopped(limit.stop_record(value, None));
        Ok(match halt {
            Halt::Stopped(record) => Ending::Stopped(*record),
            Halt::Cancelled(source) => Ending::Stopped(cancelled_stop(source)),
            Halt::FamilyIncomplete(cause) => {
                Ending::Incomplete(IncompleteCause::FamilySemanticIncomplete(Box::new(cause)))
            }
            Halt::ResourceExhausted => Ending::Incomplete(IncompleteCause::ResourceExhausted),
            Halt::Automaton(limit) => reached(ModelCheckLimit::MaxAutomatonStates, limit),
            Halt::RetainedBytes(bound) => reached(ModelCheckLimit::AnalysisRetainedBytes, bound),
            Halt::InitialStates => reached(
                ModelCheckLimit::MaxStates,
                widen(self.request.limits.limits.max_states),
            ),
            Halt::Refusal(refusal) => return Err(refusal),
            Halt::Expansion(stop) => {
                match expansion_stopped(stop, ctx, self.request.max_candidates)? {
                    Some(stop) => Ending::Stopped(stop),
                    None => return Err(fault("model-expansion-invariant")),
                }
            }
        })
    }

    /// The first phase over one graph: the first state in discovery order
    /// whose letter is undefined or whose expansion evaluated a contract
    /// conjunction undefined ends the run; failing that, a refused one
    /// leaves it undecided. The finding comes with the depth it was at.
    #[implements("FR-126-AC-9", "FR-126-AC-11")]
    fn first_phase(
        &self,
        run: &Explored<'_, S>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Ranked<Tr<S>>>, ModelCheckRefusal> {
        let mut refused = false;
        for (index, state) in run.graph.states().iter().enumerate() {
            let id = run
                .graph
                .id_at(index)
                .expect("candidate indices name retained states");
            let violated = |kind, ctx: &mut EvalContext<'_>| {
                let built = self.prefix_counterexample(run, id, kind, ctx)?;
                Ok::<_, ModelCheckRefusal>(Some((
                    state.reconstruction.depth,
                    FirstHit::from(built),
                )))
            };
            if let Property::Undefined { locus, cause } = &state.reconstruction.property {
                let rebuilt = run.state_at(id, ctx)?;
                let site = self.site(&rebuilt, locus.clone(), None, ctx)?;
                return violated(
                    CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                        site,
                        cause: cause.clone(),
                    }),
                    ctx,
                );
            }
            for finding in &state.findings {
                if let (Finding::ConstraintUndefined(cause), Some(name)) =
                    (finding, self.constraint)
                {
                    let rebuilt = run.state_at(id, ctx)?;
                    let site = self.site(
                        &rebuilt,
                        UndefinedLocus::Constraint(name.to_owned()),
                        None,
                        ctx,
                    )?;
                    return violated(
                        CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                            site,
                            cause: cause.clone(),
                        }),
                        ctx,
                    );
                }
                let Finding::Contract(contract) = finding else {
                    continue;
                };
                match guard_stop(std::slice::from_ref(contract)) {
                    Some(GuardStop::Undefined(GuardSite::Contract(contract))) => {
                        let rebuilt = run.state_at(id, ctx)?;
                        let site = self.site(
                            &rebuilt,
                            UndefinedLocus::Contract(contract.clause),
                            contract.guard_of,
                            ctx,
                        )?;
                        return violated(
                            CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                                site,
                                cause: contract.cause,
                            }),
                            ctx,
                        );
                    }
                    Some(GuardStop::Undefined(GuardSite::Protocol { node, cause })) => {
                        let rebuilt = run.state_at(id, ctx)?;
                        let site =
                            self.site(&rebuilt, UndefinedLocus::Protocol(node), None, ctx)?;
                        return violated(
                            CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                                site,
                                cause,
                            }),
                            ctx,
                        );
                    }
                    Some(GuardStop::Refused) => refused = true,
                    None => {}
                }
            }
            if refused {
                return Ok(Some((state.reconstruction.depth, FirstHit::Undecided)));
            }
        }
        Ok(None)
    }

    /// The model-only pass over the states reached where the automaton has
    /// no move (UE-1 reads every position of an admitted behaviour): in
    /// breadth-first order from those states, over the model states no
    /// product state covers, the first whose letter is undefined or whose
    /// expansion evaluates a contract conjunction undefined ends the first
    /// phase, and a refused one leaves it undecided. It stops at `bound`, the
    /// depth of a finding the product already has, which wins ties. Its
    /// states and edges are charged to what is left of the run's
    /// `max_states` and `max_transitions`, though they join no total: a pass
    /// that exhausts either stops the run naming it.
    fn dead_phase(
        &self,
        run: &Explored<'_, S>,
        bound: Option<usize>,
        spent: &mut Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<DeadPhase<Tr<S>>, ModelCheckRefusal> {
        self.charge_lifted(spent);
        let (mut states_left, mut edges_left) = spent.remaining(self.request.limits.limits);
        let (states_before, edges_before) = (states_left, edges_left);
        let phase = self.dead_walk(run, bound, &mut states_left, &mut edges_left, ctx);
        spent.charged_states = spent
            .charged_states
            .saturating_add(widen(states_before - states_left));
        spent.charged_edges = spent
            .charged_edges
            .saturating_add(widen(edges_before - edges_left));
        self.charge_lifted(spent);
        phase
    }

    /// Charge the concrete steps lifted since the last charge to `totals`,
    /// as transitions the run spent, and note what is left of
    /// `max_transitions` (FR-161 "Length and limits").
    fn charge_lifted(&self, totals: &mut Totals) {
        totals.charged_edges = totals
            .charged_edges
            .saturating_add(widen(self.lifted.take()));
        self.transitions_left
            .set(totals.remaining(self.request.limits.limits).1);
    }

    /// `lift`'s concrete steps, noting the ones it charged to the run's
    /// budget.
    fn steps_of(&self, lift: Lift<'_, S>) -> Vec<ModelStep<Tr<S>>> {
        self.lifted
            .set(self.lifted.get().saturating_add(lift.charged()));
        lift.into_steps()
    }

    /// What is left of `max_transitions` for the next concretisation: the
    /// run's budget less the steps lifted since it was charged.
    fn concrete_budget(&self) -> usize {
        self.transitions_left
            .get()
            .saturating_sub(self.lifted.get())
    }

    /// [`Self::dead_phase`]'s walk, decrementing the budget it is given.
    #[implements("FR-126-AC-12")]
    fn dead_walk(
        &self,
        run: &Explored<'_, S>,
        bound: Option<usize>,
        states_left: &mut usize,
        edges_left: &mut usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<DeadPhase<Tr<S>>, ModelCheckRefusal> {
        let roots = std::mem::take(&mut *run.product.dead.borrow_mut());
        let mut phase = DeadPhase::default();
        if roots.is_empty() {
            return Ok(phase);
        }
        let limits = self.request.limits.limits;
        let out_of = |limit: ModelCheckLimit, value: usize| {
            Some(Ending::Stopped(limit.stop_record(widen(value), None)))
        };
        let mut examined = Depths::default();
        let mut live = LiveProductIndex::new();
        for (index, state) in run.graph.states().iter().enumerate() {
            let reconstruction = &state.reconstruction;
            let state_key = reconstruction.model_key.clone();
            examined.reach(state_key.clone(), reconstruction.depth);
            if let Property::After(at) = &reconstruction.property {
                insert_live_product(
                    &mut live,
                    state_key,
                    Arc::clone(at),
                    run.graph
                        .id_at(index)
                        .expect("live index names a retained state"),
                );
            }
        }
        let mut nodes: Vec<DeadNode<S::State, Tr<S>>> = Vec::new();
        let mut frontier: BTreeSet<(usize, usize)> = BTreeSet::new();
        for (root, entry) in roots.iter().enumerate() {
            if bound.is_some_and(|bound| entry.depth >= bound) {
                continue;
            }
            if examined.reach(self.state_key(&entry.model, ctx)?, entry.depth) {
                if *states_left == 0 {
                    phase.stopped = out_of(ModelCheckLimit::MaxStates, limits.max_states);
                    return Ok(phase);
                }
                *states_left -= 1;
                frontier.insert((entry.depth, nodes.len()));
                nodes.push(DeadNode {
                    model: entry.model.clone(),
                    reading: None,
                    parent: None,
                    root,
                });
            }
        }
        let mut found: Option<usize> = None;
        let stop = |phase: &mut DeadPhase<Tr<S>>,
                    ctx: &EvalContext<'_>|
         -> Result<(), ModelCheckRefusal> {
            phase.stopped = self.halt_ending(&run.product, ctx)?;
            Ok(())
        };
        while let Some((depth, index)) = frontier.pop_first() {
            if bound.is_some_and(|live_depth| depth >= live_depth) {
                break;
            }
            let Some(node) = nodes.get(index) else {
                return Err(fault("a-frontier-index-names-a-node"));
            };
            let model = node.model.clone();
            if run.product.poll(ctx).is_err() {
                stop(&mut phase, ctx)?;
                return Ok(phase);
            }
            let reading = match &node.reading {
                Some(reading) => reading.clone(),
                None => {
                    let entry = &roots[node.root];
                    let transition =
                        entry
                            .via
                            .as_ref()
                            .and_then(|(_, _, transition)| match transition {
                                ProductTransition::Model(step) => Some(step),
                                ProductTransition::TerminalStutter
                                | ProductTransition::StutterClosure => None,
                            });
                    match run
                        .product
                        .reading_at(&model, transition, entry.via.is_none(), ctx)
                    {
                        Ok(reading) => reading,
                        Err(_) => {
                            stop(&mut phase, ctx)?;
                            return Ok(phase);
                        }
                    }
                }
            };
            let mut constraint_undefined = None;
            let mut boundary_unexpanded = false;
            if let Some(name) = self.constraint {
                match self.system.constraint_value(&model, name, ctx) {
                    Ok(ConstraintValue::Holds) => {}
                    Ok(ConstraintValue::Boundary) => {
                        self.dead_constrained
                            .borrow_mut()
                            .insert(self.state_key(&model, ctx)?);
                        // FR-158: a boundary state is read, so an undefined
                        // letter still refutes (FR-126 model-only pass).
                        if !matches!(reading, Reading::Undefined { .. }) {
                            continue;
                        }
                        boundary_unexpanded = true;
                    }
                    Ok(ConstraintValue::Undefined { cause, .. }) => {
                        constraint_undefined = Some((name, cause));
                    }
                    Ok(ConstraintValue::FamilyIncomplete(cause)) => {
                        run.product.record(Halt::FamilyIncomplete(*cause));
                        stop(&mut phase, ctx)?;
                        return Ok(phase);
                    }
                    Err(halt) => {
                        run.product.record(Halt::Expansion(halt));
                        stop(&mut phase, ctx)?;
                        return Ok(phase);
                    }
                }
            }
            let (expansion, cut) = if constraint_undefined.is_some() || boundary_unexpanded {
                (
                    Expansion {
                        successors: Vec::new(),
                        findings: Vec::new(),
                    },
                    Cut::default(),
                )
            } else {
                match run.product.expand_model_only(&model, ctx) {
                    Ok((expanded, cut)) => (expanded, cut),
                    Err(_) => {
                        stop(&mut phase, ctx)?;
                        return Ok(phase);
                    }
                }
            };
            if cut.memory {
                self.dead_limited
                    .borrow_mut()
                    .insert(self.state_key(&model, ctx)?);
            }
            if cut.messages {
                self.dead_message_limited
                    .borrow_mut()
                    .insert(self.state_key(&model, ctx)?);
            }
            let finding_stop = guard_stop(&expansion.findings);
            let kind = if let Reading::Undefined { locus, cause } = reading {
                Some((locus, None, cause))
            } else if let Some((name, cause)) = constraint_undefined {
                Some((UndefinedLocus::Constraint(name.to_owned()), None, cause))
            } else {
                match finding_stop.as_ref() {
                    Some(GuardStop::Undefined(GuardSite::Contract(contract))) => Some((
                        UndefinedLocus::Contract(contract.clause.clone()),
                        contract.guard_of.clone(),
                        contract.cause.clone(),
                    )),
                    Some(GuardStop::Undefined(GuardSite::Protocol { node, cause })) => {
                        Some((UndefinedLocus::Protocol(node.clone()), None, cause.clone()))
                    }
                    Some(GuardStop::Refused) | None => None,
                }
            };
            if let Some(found) = kind {
                let (locus, transition, cause) = found;
                let site = UndefinedSite {
                    position: widen(depth),
                    state_key: self.state_key(&model, ctx)?,
                    locus,
                    transition,
                    time: None,
                };
                // The walk's own transitions are charged once it returns;
                // until then they bound the concretisation here. `dead_phase`
                // charged every earlier lift, so none is pending to be
                // subtracted from this budget twice.
                debug_assert_eq!(self.lifted.get(), 0, "no lift pending at a dead walk");
                self.transitions_left.set(*edges_left);
                let counterexample = self.dead_counterexample(
                    run,
                    &roots,
                    &nodes,
                    &live,
                    index,
                    CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation { site, cause }),
                    ctx,
                )?;
                phase.hit = Some((depth, FirstHit::from(counterexample)));
                return Ok(phase);
            }
            if matches!(finding_stop, Some(GuardStop::Refused)) {
                phase.hit = Some((depth, FirstHit::Undecided));
                return Ok(phase);
            }
            if self
                .request
                .max_depth
                .is_some_and(|horizon| depth >= horizon)
            {
                phase.cut = true;
                continue;
            }
            // A state at the bound ranks no better than the finding that set
            // it, so the successors that would sit there are neither created
            // nor charged.
            // The same holds below the depth of an undefined letter the pass
            // has met at a state's creation: the first phase ends at it.
            if [bound, found]
                .into_iter()
                .flatten()
                .any(|limit| depth.saturating_add(1) >= limit)
            {
                continue;
            }
            let root = nodes.get(index).map_or(0, |node| node.root);
            for (transition, next) in expansion.successors {
                if *edges_left == 0 {
                    phase.stopped = out_of(ModelCheckLimit::MaxTransitions, limits.max_transitions);
                    return Ok(phase);
                }
                *edges_left -= 1;
                let next_key = self.state_key(&next, ctx)?;
                if examined.reach(next_key.clone(), depth.saturating_add(1)) {
                    if *states_left == 0 {
                        phase.stopped = out_of(ModelCheckLimit::MaxStates, limits.max_states);
                        return Ok(phase);
                    }
                    *states_left -= 1;
                    let reading = match run.product.reading_at(&next, Some(&transition), false, ctx)
                    {
                        Ok(reading) => reading,
                        Err(_) => {
                            stop(&mut phase, ctx)?;
                            return Ok(phase);
                        }
                    };
                    let undefined = matches!(reading, Reading::Undefined { .. });
                    frontier.insert((depth.saturating_add(1), nodes.len()));
                    nodes.push(DeadNode {
                        model: next,
                        reading: Some(reading),
                        parent: Some((index, transition)),
                        root,
                    });
                    if undefined {
                        found = Some(depth.saturating_add(1));
                        break;
                    }
                }
            }
        }
        Ok(phase)
    }

    /// The counterexample to dead-pass node `at`: the product's tree path to
    /// the state its root was reached from, the root's transition, and the
    /// model path from the root, concretised (FR-161).
    fn dead_counterexample(
        &self,
        run: &Explored<'_, S>,
        roots: &[DeadRoot<S::State, Tr<S>>],
        nodes: &[DeadNode<S::State, Tr<S>>],
        live: &LiveProductIndex,
        at: usize,
        mut kind: CounterexampleKind,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Built<Tr<S>>, ModelCheckRefusal> {
        let mut chain = Vec::new();
        let mut cursor = at;
        while let Some(node) = nodes.get(cursor) {
            chain.push(cursor);
            match &node.parent {
                Some((parent, _)) => cursor = *parent,
                None => break,
            }
        }
        chain.reverse();
        let Some(root) = chain
            .first()
            .and_then(|first| nodes.get(*first))
            .and_then(|node| roots.get(node.root))
        else {
            return Err(fault("a-dead-node-has-a-root"));
        };
        let lifted = (|| -> Result<(usize, Lift<'_, S>), LiftStop> {
            // A dead root and the model path from it were never
            // canonicalised: each is a step with the identity permutation.
            let identity = Permutation::identity();
            let (initial, mut lift) = match &root.via {
                Some((state_key, at, transition)) => {
                    let Some(parent) = live_product(live, state_key, at) else {
                        return Err(fault("a-dead-root-was-reached-from-a-product-state").into());
                    };
                    let (start, path) = tree_path(&run.graph, parent)
                        .ok_or_else(|| fault("a-state-belongs-to-the-retained-graph"))?;
                    let (initial, mut lift) = self.lift_start(run, start, ctx)?;
                    self.lift_edges(run, &mut lift, &path, ctx)?;
                    if let ProductTransition::Model(transition) = transition {
                        lift.edge(transition, &root.model, &identity, ctx)?;
                    }
                    (initial, lift)
                }
                // An initial model state with no automaton move is concrete.
                None => Lift::start(
                    self.system,
                    self.system.permuter(),
                    &SymmetryGroup::default(),
                    &root.model,
                    self.concrete_budget(),
                    self.request.limits.identity,
                    ctx,
                )?,
            };
            for index in chain.iter().skip(1) {
                let Some(node) = nodes.get(*index) else {
                    return Err(fault("a-chain-index-names-a-node").into());
                };
                if let Some((_, transition)) = &node.parent {
                    lift.edge(transition, &node.model, &identity, ctx)?;
                }
            }
            lift.site(&mut kind, ctx)?;
            Ok((initial, lift))
        })();
        let lifted = lifted.map(|(initial_state, lift)| TemporalCounterexample {
            initial_state,
            prefix: self.steps_of(lift),
            over_binding: Some(run.binding.instance.clone()),
            fairness: self.recorded_fairness().to_vec(),
            kind,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        });
        self.built(lifted, ctx)
    }

    fn site(
        &self,
        state: &LState<S::State>,
        locus: UndefinedLocus,
        transition: Option<ModelTransition>,
        ctx: &EvalContext<'_>,
    ) -> Result<UndefinedSite, ModelCheckRefusal> {
        Ok(UndefinedSite {
            position: widen(state.depth),
            state_key: self.state_key(&state.model, ctx)?,
            locus,
            transition,
            time: None,
        })
    }

    #[implements("FR-259-AC-7")]
    fn state_key(
        &self,
        state: &S::State,
        ctx: &EvalContext<'_>,
    ) -> Result<fsl_eval::simulation::StateKey, ModelCheckRefusal> {
        self.system
            .encoded_state_key(state, self.request.limits.identity, ctx)
            .map_err(key_refusal)
    }

    /// The finite-prefix counterexample to product state `at`: its
    /// breadth-first tree path, concretised (FR-161).
    fn prefix_counterexample(
        &self,
        run: &Explored<'_, S>,
        at: ProductStateId,
        mut kind: CounterexampleKind,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Built<Tr<S>>, ModelCheckRefusal> {
        let (root, path) = tree_path(&run.graph, at)
            .ok_or_else(|| fault("a-state-belongs-to-the-retained-graph"))?;
        let lifted = (|| -> Result<(usize, Lift<'_, S>), LiftStop> {
            let (initial, mut lift) = self.lift_start(run, root, ctx)?;
            self.lift_edges(run, &mut lift, &path, ctx)?;
            lift.site(&mut kind, ctx)?;
            Ok((initial, lift))
        })();
        let lifted = lifted.map(|(initial_state, lift)| TemporalCounterexample {
            initial_state,
            prefix: self.steps_of(lift),
            over_binding: Some(run.binding.instance.clone()),
            fairness: self.recorded_fairness().to_vec(),
            kind,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        });
        self.built(lifted, ctx)
    }

    /// FR-161 "Start" at product root `root`, under the binding's group.
    fn lift_start(
        &self,
        run: &Explored<'_, S>,
        root: ProductStateId,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(usize, Lift<'r, S>), LiftStop> {
        let state = run.state_at(root, ctx).map_err(LiftStop::from)?;
        Lift::start(
            self.system,
            self.system.permuter(),
            &run.binding.group,
            &state.model,
            self.concrete_budget(),
            self.request.limits.identity,
            ctx,
        )
    }

    /// FR-161 "Steps" along retained product edges; a terminal stutter edge
    /// is no model step.
    fn lift_edges(
        &self,
        run: &Explored<'_, S>,
        lift: &mut Lift<'_, S>,
        edges: &[&RetainedEdge<PT<Tr<S>>>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), LiftStop> {
        for edge in edges {
            let Some(ProductTransition::Model(transition)) = run.graph.transition(edge) else {
                continue;
            };
            let target = run.state_at(edge.target, ctx).map_err(LiftStop::from)?;
            let permutation = run
                .graph
                .permutation(edge)
                .ok_or_else(|| LiftStop::from(fault("a-retained-edge-belongs-to-the-graph")))?;
            lift.edge(transition, &target.model, &permutation, ctx)?;
        }
        Ok(())
    }

    /// A counterexample, or the stop its concretisation settles: an
    /// expansion's limit as the exploration settles it, or
    /// `max_transitions` (FR-161 "Length and limits").
    #[implements("FR-161-AC-5")]
    fn built(
        &self,
        lifted: Result<TemporalCounterexample<Tr<S>>, LiftStop>,
        ctx: &EvalContext<'_>,
    ) -> Result<Built<Tr<S>>, ModelCheckRefusal> {
        match lifted {
            Ok(counterexample) => Ok(Built::Counterexample(Box::new(counterexample))),
            Err(LiftStop::Expansion(stop)) => match self.ending(Halt::Expansion(stop), ctx)? {
                Ending::Stopped(stop) => Ok(Built::Stopped(stop)),
                Ending::Incomplete(cause) => Ok(Built::Incomplete(cause)),
                Ending::Complete => Err(fault("an-expansion-stop-is-a-stop")),
            },
            Err(LiftStop::Transitions) => Ok(Built::ConcretisationStopped(
                ModelCheckLimit::MaxTransitions
                    .stop_record(widen(self.request.limits.limits.max_transitions), None),
            )),
            Err(LiftStop::Refusal(refusal)) => Err(refusal),
        }
    }

    /// The second phase over one graph: the canonical lasso of its first
    /// passing component, if some component passes. A reduced graph is read
    /// as the annotated quotient.
    fn second_phase(
        &self,
        run: &Explored<'_, S>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Second<Tr<S>>, ModelCheckRefusal> {
        // A reduced run reads its product as the annotated quotient even
        // under a trivial stabiliser: the quotient is what concretises a
        // reduced run's loop and what decides `each` fairness over orbits.
        if run.binding.applied.is_some() {
            return S::reduced_second_phase(self, run, ctx);
        }
        let model = build_fair_model(self.system, self.fairness, run)?;
        let all: BTreeSet<Vertex> = model.vertices().collect();
        let analyses = match analyze(
            &model.graph,
            &all,
            &model.constraints,
            ctx.bounds().cancel(),
        ) {
            Ok(analyses) => analyses,
            Err(FairnessError::Cancelled) => return self.cancelled(ctx),
            Err(FairnessError::UnknownVertex { .. } | FairnessError::EmptyLoop) => {
                return Err(fault("the-fairness-graph-is-built-from-retained-states"));
            }
        };
        let Some(passing) = Analysis::first_fair_in(&analyses) else {
            return Ok(Second::NoneFair);
        };
        if let Some(full_fairness) = self.diagnostic_fairness {
            let full_model = build_fair_model(self.system, full_fairness, run)?;
            let full_vertices: BTreeSet<Vertex> = full_model.vertices().collect();
            let full_analyses = match analyze(
                &full_model.graph,
                &full_vertices,
                &full_model.constraints,
                ctx.bounds().cancel(),
            ) {
                Ok(analyses) => analyses,
                Err(FairnessError::Cancelled) => return self.cancelled(ctx),
                Err(FairnessError::UnknownVertex { .. } | FairnessError::EmptyLoop) => {
                    return Err(fault("the-fairness-graph-is-built-from-retained-states"));
                }
            };
            let Some(full_passing) = Analysis::first_fair_in(&full_analyses) else {
                return Ok(Second::IgnoringConstraints);
            };
            let component: BTreeSet<Vertex> = full_passing.vertices().iter().copied().collect();
            let Some(entry) = full_passing.vertices().first().copied() else {
                return Err(fault("a-component-has-a-vertex"));
            };
            let walk = full_model.greedy_loop(&component, full_passing.removed(), entry)?;
            let loop_edges = full_model.loop_edges(&walk)?;
            let entry = run
                .graph
                .id_at(entry.index())
                .expect("quotient entry names a retained state");
            return self.lasso(run, entry, |_, _| Ok(loop_edges), ctx);
        }
        let component: BTreeSet<Vertex> = passing.vertices().iter().copied().collect();
        let Some(entry) = passing.vertices().first().copied() else {
            return Err(fault("a-component-has-a-vertex"));
        };
        let walk = model.greedy_loop(&component, passing.removed(), entry)?;
        let loop_edges = model.loop_edges(&walk)?;
        let entry = run
            .graph
            .id_at(entry.index())
            .expect("quotient entry names a retained state");
        self.lasso(run, entry, |_, _| Ok(loop_edges), ctx)
    }

    fn cancelled(&self, ctx: &EvalContext<'_>) -> Result<Second<Tr<S>>, ModelCheckRefusal> {
        match ctx.bounds().cancel().cause() {
            Some(source) => Ok(Second::Cancelled(source)),
            None => Err(fault("a-cancelled-run-has-a-cause")),
        }
    }

    /// The outcome of an analysis that stopped: the stop settles V-7
    /// naming it (FR-153 "Limits").
    #[implements("FR-259-AC-7", "FR-259-AC-8")]
    fn quotient_stop(
        &self,
        stop: QuotientStop,
        ctx: &EvalContext<'_>,
    ) -> Result<Second<Tr<S>>, ModelCheckRefusal> {
        let expansion = |stop| match self.ending(Halt::Expansion(stop), ctx)? {
            Ending::Stopped(stop) => Ok(Second::Stopped(stop)),
            Ending::Incomplete(cause) => Ok(Second::Incomplete(cause)),
            Ending::Complete => Err(fault("an-expansion-stop-is-a-stop")),
        };
        match stop {
            QuotientStop::Stopped(record) => Ok(Second::Stopped(*record)),
            QuotientStop::Cancelled => self.cancelled(ctx),
            QuotientStop::Rename(ModelKeyExpansionError::Expansion(stop)) => expansion(stop),
            QuotientStop::Rename(ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop))) => {
                expansion(ExpansionFailure::Stopped(stop))
            }
            QuotientStop::Rename(ModelKeyExpansionError::Key(ModelKeyError::Encoding(error))) => {
                Err(ModelCheckRefusal::Encoding(error))
            }
            QuotientStop::Rename(ModelKeyExpansionError::Key(other)) => {
                Err(ModelCheckRefusal::KeyConstruction(other))
            }
            QuotientStop::Fault(invariant) => Err(fault(invariant)),
        }
    }

    /// The lasso to the component entry `entry`: the stem is the
    /// breadth-first tree path, and `pass` gives one pass of the loop from
    /// the entry, given `σ` there. Both are concretised, and the loop is
    /// repeated until the concrete state equals the concrete entry state,
    /// which it does within the order of the pass's word (FR-161 "Loop
    /// closure"); every pass polls the cancellation and every concrete step
    /// spends `max_transitions`, so no pass count is computed up front.
    #[implements("FR-161-AC-5")]
    fn lasso(
        &self,
        run: &Explored<'_, S>,
        entry: ProductStateId,
        pass: impl FnOnce(&Permutation, &mut EvalContext<'_>) -> Result<Vec<LoopEdge>, LoopStop>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Second<Tr<S>>, ModelCheckRefusal> {
        let (root, stem) = tree_path(&run.graph, entry)
            .ok_or_else(|| fault("a-state-belongs-to-the-retained-graph"))?;
        let lifted = (|| -> Result<TemporalCounterexample<Tr<S>>, LoopStop> {
            let (initial_state, mut lift) = self.lift_start(run, root, ctx)?;
            self.lift_edges(run, &mut lift, &stem, ctx)?;
            let entry_index = lift.len();
            let entry_state = lift.loop_key(ctx)?;
            let loop_edges = pass(lift.sigma(), ctx)?;
            let mut edges = Vec::with_capacity(loop_edges.len());
            for (source, position) in loop_edges {
                let edge = run
                    .graph
                    .outgoing(source)
                    .nth(position)
                    .ok_or_else(|| fault("a-loop-edge-is-retained"))?;
                edges.push(edge);
            }
            // Terminal stutter has no model operation and can appear only
            // alone; closure stutter may join ordinary steps in any loop.
            let terminal_stutters = edges
                .iter()
                .filter(|edge| {
                    run.graph.transition(edge) == Some(&ProductTransition::TerminalStutter)
                })
                .count();
            let terminal_stutter = terminal_stutters > 0;
            // A loop of closure stutters alone is the sole-loop form FSpec
            // FR-364 "Closure stutter" writes: no model step is lifted, so the
            // entry key is kept here, where an initial-state entry has no
            // last step to copy it from. A closure stutter that joins model
            // steps is dropped by the lift (FR-364 "Named limit"), so the lasso
            // is the subject's own without the closure.
            let closure_loop = !edges.is_empty()
                && edges.iter().all(|edge| {
                    run.graph.transition(edge) == Some(&ProductTransition::StutterClosure)
                });
            if terminal_stutter && terminal_stutters != edges.len() {
                return Err(
                    LiftStop::from(fault("a-loop-is-all-stutter-or-all-model-steps")).into(),
                );
            }
            // Each pass of a reduced loop with a model step spends the
            // concrete-step budget, so the repetition ends at the concrete
            // entry or at `max_transitions`; a concrete (trivial-group) loop
            // closes after one pass.
            loop {
                if exec::poll(ctx).is_err() {
                    return Err(LoopStop::Quotient(QuotientStop::Cancelled));
                }
                self.lift_edges(run, &mut lift, &edges, ctx)?;
                if lift.loop_key(ctx)? == entry_state {
                    break;
                }
                if run.binding.group.is_trivial() {
                    return Err(LiftStop::from(fault("a-concrete-loop-closes-in-one-pass")).into());
                }
            }
            Ok(TemporalCounterexample {
                initial_state,
                prefix: self.steps_of(lift),
                over_binding: Some(run.binding.instance.clone()),
                fairness: self.recorded_fairness().to_vec(),
                kind: CounterexampleKind::Formula,
                lasso: Some(Lasso {
                    entry: entry_index,
                    terminal_stutter,
                    terminal_stutter_delay: None,
                }),
                blocked: Vec::new(),
                refinement: None,
                final_delay: None,
                closure_stutters: if closure_loop {
                    vec![ClosureStutter {
                        site: StepSite::Loop(0),
                        post_state: entry_state,
                        delay: None,
                    }]
                } else {
                    Vec::new()
                },
            })
        })();
        match lifted {
            Ok(counterexample) => self.built(Ok(counterexample), ctx).map(Second::from),
            Err(LoopStop::Lift(stop)) => self.built(Err(stop), ctx).map(Second::from),
            Err(LoopStop::Quotient(stop)) => self.quotient_stop(stop, ctx),
        }
    }
}

/// The second phase of a reduced model run (FR-153), which only a model
/// subject has.
impl<'a> Run<'_, ModelSystem<'a>> {
    /// FR-153: the second phase over a symmetry-reduced graph, on the
    /// annotated quotient. The loop of the first fair component is CX-5's
    /// greedy walk when every constraint is weak and `whole` (EI-6), and
    /// AQ-7's otherwise.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn quotient_phase(
        &self,
        run: &Explored<'_, ModelSystem<'a>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Second<ModelTransition>, ModelCheckRefusal> {
        let (quotient, constraints) = match self.quotient(run, ctx)? {
            Ok(built) => built,
            Err(stop) => return self.quotient_stop(stop, ctx),
        };
        let identity = run.product.identity;
        let all: BTreeSet<QuotientStateId> = (0..quotient.enabled.len())
            .filter_map(|index| quotient.id_at(index))
            .collect();
        // The filter reads the route's context while it lives, so the loop's
        // pass builds it again once the stem's lift has used the context.
        let analyses = {
            let shared: &EvalContext<'_> = ctx;
            let quotient_exec = fsl_foundation::exec::Exec::route_root(
                shared.bounds(),
                shared.route().storage().clone(),
            );
            let rename = |transition: &ModelTransition, permutation: &Permutation| {
                self.system.permute_transition_with_identity(
                    transition,
                    permutation,
                    identity,
                    shared.bounds(),
                    shared.builder(),
                )
            };
            let analyzed =
                Analyzer::new(&quotient, &constraints, &rename, &quotient_exec, u64::MAX)
                    .and_then(|mut analyzer| analyzer.analyze(&all));
            match analyzed {
                Ok(analyses) => analyses,
                Err(stop) => return self.quotient_stop(stop, shared),
            }
        };
        let Some(fair) = QuotientAnalysis::first_fair_in(&analyses) else {
            return Ok(Second::NoneFair);
        };
        let quotient_entry = *fair
            .states
            .first()
            .ok_or_else(|| fault("a-component-has-a-state"))?;
        let entry = run
            .graph
            .id_at(
                quotient
                    .index_of(quotient_entry)
                    .ok_or_else(|| fault("a-fair-entry-is-in-the-quotient"))?,
            )
            .expect("quotient entry names a retained state");
        let greedy = constraints.iter().all(|constraint| {
            constraint.strength == Strength::Weak
                && constraint.granularity == FairnessGranularity::Whole
        });
        self.lasso(
            run,
            entry,
            |sigma, ctx| {
                if greedy {
                    let model = build_fair_model(self.system, self.fairness, run)?;
                    let vertices: Vec<Vertex> = model.vertices().collect();
                    let vertex = |id: &QuotientStateId| {
                        vertices
                            .get(
                                quotient
                                    .index_of(*id)
                                    .ok_or_else(|| fault("a-fair-state-is-in-the-quotient"))?,
                            )
                            .copied()
                            .ok_or_else(|| fault("a-state-is-a-vertex"))
                    };
                    let component = fair
                        .states
                        .iter()
                        .map(vertex)
                        .collect::<Result<BTreeSet<Vertex>, _>>()?;
                    // The quotient's own filter removes no edge.
                    let walk = model.greedy_loop(
                        &component,
                        &BTreeSet::new(),
                        vertex(&quotient_entry)?,
                    )?;
                    return Ok(model.loop_edges(&walk)?);
                }
                let shared: &EvalContext<'_> = ctx;
                let quotient_exec = fsl_foundation::exec::Exec::route_root(
                    shared.bounds(),
                    shared.route().storage().clone(),
                );
                let rename = |transition: &ModelTransition, permutation: &Permutation| {
                    self.system.permute_transition_with_identity(
                        transition,
                        permutation,
                        identity,
                        shared.bounds(),
                        shared.builder(),
                    )
                };
                Analyzer::new(&quotient, &constraints, &rename, &quotient_exec, u64::MAX)
                    .and_then(|mut analyzer| analyzer.fair_loop(fair, sigma))
                    .map(|edges| {
                        edges
                            .into_iter()
                            .map(|(source, position)| {
                                let index = quotient
                                    .index_of(source)
                                    .expect("quotient edge source belongs to its store");
                                let source = run
                                    .graph
                                    .id_at(index)
                                    .expect("quotient edge source names a retained state");
                                (source, position)
                            })
                            .collect()
                    })
                    .map_err(LoopStop::Quotient)
            },
            ctx,
        )
    }

    /// The annotated quotient of a reduced graph (FR-153 "Inputs") and its
    /// constraints: each operation's identities are those the product names,
    /// closed under the binding's group, whose steps are visits. An identity
    /// of the operation that no reachable state enables is disabled at every
    /// state, so it passes every test and leaves no verdict changed.
    #[implements("FR-153-AC-1", "FR-259-AC-6", "FR-259-AC-7")]
    fn quotient(
        &self,
        run: &Explored<'_, ModelSystem<'a>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Result<Annotated, QuotientStop>, ModelCheckRefusal> {
        let graph = &run.graph;
        let ids = QuotientStateIds::new();
        let mut enabled = Vec::with_capacity(graph.states().len());
        let mut edges = Vec::with_capacity(graph.states().len());
        let mut seen: BTreeSet<ModelTransition> = BTreeSet::new();
        for (index, state) in graph.states().iter().enumerate() {
            let mut here = BTreeSet::new();
            for finding in &state.findings {
                if let Finding::Enabled(transitions) = finding {
                    here.extend(transitions.iter().cloned());
                }
            }
            seen.extend(here.iter().cloned());
            enabled.push(here);
            let mut outgoing = Vec::new();
            let source = graph
                .id_at(index)
                .expect("quotient indices name retained states");
            for edge in graph.outgoing(source) {
                let transition = graph
                    .transition(edge)
                    .ok_or_else(|| fault("a-retained-edge-has-a-transition"))?;
                let label = match transition {
                    ProductTransition::Model(transition) => {
                        seen.insert(transition.clone());
                        Some(transition.clone())
                    }
                    ProductTransition::TerminalStutter | ProductTransition::StutterClosure => None,
                };
                outgoing.push(QuotientEdge {
                    label,
                    target: ids.issue(edge.target.index()),
                    permutation: graph
                        .permutation(edge)
                        .ok_or_else(|| fault("a-retained-edge-belongs-to-the-graph"))?,
                });
            }
            edges.push(outgoing);
        }
        let acceptance_set_count = run.product.temporal.acceptance_catalog().len();
        let mut acceptance = Vec::with_capacity(acceptance_set_count);
        for set in 0..acceptance_set_count {
            let mut members = Vec::new();
            for (index, state) in graph.states().iter().enumerate() {
                let is_accepting = match &state.reconstruction.property {
                    Property::After(at) => at.proof_view().accepting[set],
                    Property::Undefined { .. } => false,
                };
                if is_accepting {
                    members.push(ids.issue(index));
                }
            }
            acceptance.push(members.into_iter().collect());
        }
        let generators = reduce::generators(&run.binding.group);
        let mut constraints = Vec::new();
        for constraint in self.fairness {
            let operation = constraint.operation();
            let text = self
                .system
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or_else(|| LivenessRefusal::UnknownOperation {
                    name: operation.name().to_owned(),
                })?;
            let mut identities: BTreeSet<ModelTransition> = seen
                .iter()
                .filter(|transition| transition.operation() == text)
                .cloned()
                .collect();
            let mut queue: VecDeque<ModelTransition> = identities.iter().cloned().collect();
            while let Some(identity) = queue.pop_front() {
                for (_, generator) in &generators {
                    if let Err(record) = ctx.route().poll() {
                        return Ok(Err(QuotientStop::Stopped(record)));
                    }
                    let image = match self.system.permute_transition_with_identity(
                        &identity,
                        generator,
                        run.product.identity,
                        ctx.bounds(),
                        ctx.builder(),
                    ) {
                        Ok(image) => image,
                        Err(stop) => return Ok(Err(QuotientStop::Rename(stop))),
                    };
                    if identities.insert(image.clone()) {
                        queue.push_back(image);
                    }
                }
            }
            constraints.push(QuotientConstraint {
                strength: Strength::from(constraint.kind()),
                granularity: constraint.granularity(),
                identities,
            });
        }
        Ok(Ok((
            Quotient {
                ids,
                enabled,
                edges,
                acceptance,
            },
            constraints,
        )))
    }
}

fn build_fair_model<'g, S: LiveSubject>(
    system: &S,
    fairness: &[Fair<S>],
    run: &'g Explored<'_, S>,
) -> Result<FairModel<LiveFairGraph<'g, S>>, ModelCheckRefusal> {
    let graph = &run.graph;
    let mut seen: BTreeSet<&Tr<S>> = BTreeSet::new();
    for edge in graph.edges() {
        if let Some(ProductTransition::Model(transition)) = graph.transition(edge) {
            seen.insert(transition);
        }
    }
    for state in graph.states() {
        for finding in &state.findings {
            if let Finding::Enabled(enabled) = finding {
                seen.extend(enabled);
            }
        }
    }
    let transitions: Vec<Tr<S>> = seen.into_iter().cloned().collect();
    let numbered: BTreeMap<&Tr<S>, Identity> = transitions
        .iter()
        .enumerate()
        .map(|(index, transition)| (transition, Identity::new(widen(index))))
        .collect();
    let identity = |transition: &Tr<S>| {
        numbered
            .get(transition)
            .copied()
            .ok_or_else(|| fault("every-seen-transition-is-numbered"))
    };
    let fair = fair_product_graph(run, &identity, None)?;
    let constraints = system.constraints(fairness, &transitions, &identity)?;
    Ok(FairModel {
        graph: fair,
        constraints,
    })
}

/// The fairness graph of `run`'s retained states, numbering each
/// transition by `identity`.
#[implements("FR-126-AC-13", "FR-126-AC-18")]
fn fair_product_graph<'g, S: LiveSubject>(
    run: &'g Explored<'_, S>,
    identity: &dyn Fn(&Tr<S>) -> Result<Identity, ModelCheckRefusal>,
    proof: Option<&super::temporal_product::proof::LivenessProof<'_>>,
) -> Result<LiveFairGraph<'g, S>, ModelCheckRefusal> {
    let graph = &run.graph;
    let mut enabled_at = Vec::with_capacity(graph.states().len());
    for state in graph.states() {
        let mut enabled = Vec::new();
        for finding in &state.findings {
            if let Finding::Enabled(transitions) = finding {
                for transition in transitions {
                    enabled.push(identity(transition)?);
                }
            }
        }
        enabled_at.push(enabled.into_iter().collect());
    }
    let labels = graph
        .transitions()
        .iter()
        .map(|transition| match transition {
            ProductTransition::Model(transition) => identity(transition).map(EdgeLabel::Transition),
            ProductTransition::TerminalStutter | ProductTransition::StutterClosure => {
                Ok(EdgeLabel::Stutter)
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut acceptance = Vec::new();
    let acceptance_set_count = proof.map_or_else(
        || run.product.temporal.acceptance_catalog().len(),
        |proof| proof.acceptance_sets(),
    );
    for set in 0..acceptance_set_count {
        let mut members = Vec::new();
        for (index, state) in graph.states().iter().enumerate() {
            let is_accepting = match &state.reconstruction.property {
                Property::After(at) => proof.map_or_else(
                    || at.proof_view().accepting[set],
                    |proof| proof.is_accepting(set, at),
                ),
                Property::Undefined { .. } => false,
            };
            if is_accepting {
                members.push(Vertex::new(index));
            }
        }
        acceptance.push(members.into_iter().collect());
    }
    Ok(RetainedFairGraph::new(
        graph, labels, enabled_at, acceptance,
    ))
}
