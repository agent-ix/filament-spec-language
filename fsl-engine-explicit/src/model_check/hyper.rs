// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-176, FR-177, FR-178 (ADR-023 HC-1, HC-2, HC-4, HC-8, HM-7, PA-4; ADR-018
//! EN-1): the explicit-state check of a universal hyperproperty (HP-2) by
//! self-composition, of a forall-exists safety hyperproperty (HP-3) by
//! witness sets and of a projection-aligned universal one (HP-6) by the
//! projected product.
//!
//! [`check_hyper`] decides a `hyper` clause over `behaviours` whose
//! quantifiers are all `forall` (HP-2), or `forall`s then `exists`s over a
//! safety body (HP-3), or all `forall` with `align skip` over a safety body
//! (HP-6). Before any product is built it classifies
//! every root of every subject and explores each distinct subject's reachable
//! graph once under the request's limits, so a subject that alone reaches a
//! limit stops the item there (HC-8). It then explores, for each instance of
//! the clause's object parameters, the [`HyperProduct`] of its subjects with
//! the generalized Büchi automaton of the negated body, retaining every edge
//! (HC-1), in FR-101's canonical order.
//!
//! The first phase is a scan of the retained states in discovery order for the
//! first whose letter is undefined, whose expansion left a joint step on which
//! `μ_U` has no value, or whose component expansion evaluated a contract
//! conjunction undefined (ADR-023 HV-8): the counterexample ends there, one
//! path per trace variable. A refused contract or `match` there leaves the
//! item undecided (`UndecidedSuccessor`, `MatchUndetermined`). Instances are
//! ranked across as FR-126 ranks bindings: the shallowest finding wins, a tie
//! going to the earlier instance.
//!
//! The second phase runs for every body, a safety body included (HC-4): the
//! fairness kernels decompose the retained graph into strongly connected
//! components and pass one that is non-trivial, holds a state of every
//! acceptance set and satisfies every constraint, and the canonical lasso
//! (ADR-018 CX-5) is split into one trace per variable. A constraint of
//! variable `k` is enabled where component `k` enables its operation and is
//! taken by a joint step whose component `k` step is one of its operation
//! (HC-4), so the kernels are the single-model ones, unchanged. A passing
//! component of the shortest lasso across instances is the counterexample.
//!
//! A run whose product has no fair accepting component holds, unless the
//! clause's `μ_U` is non-empty and the product has no fair cycle at all, with
//! the acceptance sets set aside: no tuple of fair behaviours is matched at
//! every joint step, and the item is vacuous (HM-7), never proved.
//!
//! An HP-3 clause is explored as a [`WitnessProduct`] instead: a state is the
//! universal tuple with the set `X` of existential tuples still matched, and
//! the second phase is a scan, over the states whose `X` is empty, for a
//! cycle that is fair for every universal variable (HC-2). The first state in
//! discovery order from which one is reachable ends the run: the universal
//! lasso through it is the counterexample, `position` the first joint
//! position at which `X` is empty. An undefined evaluation, a refused `match`
//! and that violation are ranked by the joint position they are at, in that
//! order on a tie: a refused `match` at or before the empty `X` may have
//! dropped a member of it. An undefined evaluation ends at one path for every
//! universal and existential variable, an existential variable's path being
//! its member's [`Partner`].
//!
//! A clause whose copies of one model can be swapped without changing it (the
//! clause's copy group, FR-174) is explored as the quotient by that group, with
//! no request selecting it: every initial state and successor is replaced by
//! the least member of its orbit, so each unordered pair of runs is stored
//! once. A counterexample found on the quotient is lifted back to the concrete
//! tuple of behaviours it stands for before it is returned (`lift`). A class
//! of copies that carry fairness is not swapped (`fairness_preserving_copy_group`). A request
//! that selects a reduction is settled against ADR-023 §5's rows before any
//! state is expanded (`reductions`).
//! An HP-6 clause is explored as a [`ProjectedProduct`]: a state is the tuple
//! of component states with the body's safety monitor, a skipped step moves one
//! component alone and a visible step moves them all together on a matched
//! joint step (PA-4). It has no second phase: its first phase is the scan, in
//! discovery order, for the first state that is a rejecting monitor state, a
//! joint position with an undefined letter or a visible move with an undefined
//! `μ_U`, those states being states of the product, so the engine's
//! breadth-first order ranks them (HV-8); a refused `μ_U` or contract leaves
//! the item undecided as before. The counterexample is the first path to a
//! rejecting state, split into its components' steps, each marked skipped or
//! visible. Its search horizon `max_depth` counts moves of either kind (PA-5,
//! HV-3).
//!
//! An HP-2 or HP-3 item's search horizon `max_depth` is read as FR-126 reads a
//! liveness item's (ADR-018 UE-4, ADR-023 HV-3): every product state through
//! depth `max_depth` is created and those shallower are expanded, and a run
//! that finds no counterexample in the retained graph returns `BoundReached`
//! rather than `Holds`. For an HP-2 item the bound covers every lasso of at
//! most `max_depth` joint steps. For an HP-3 item it covers the product depth
//! explored and no more: a counterexample's universal lasso is rotated to its
//! canonical form (FR-177) and can be shorter than the depth it was found at,
//! so a joint-step coverage would claim more than the run reached.
//!
//! A single-existential clause (HP-5) is not decided here: it is a possibility
//! claim of the possible family, decided by [`check_single_existential`] in
//! `single`.
//!
//! Not built here, and refused or absent rather than approximated: the
//! product-closure certificate (FR-163), so a `Holds` carries none and settles
//! no `proved`; the reductions a request selects for an HP-6 item; and the
//! facade entry that replays a counterexample from a recompiled package, which
//! waits for S4 to emit a hyper clause. The core of that replay is
//! `fsl_replay::replay_hyper_trace_tuple`.

mod certificate;
mod closed;
mod closed_read;
mod lift;
mod reductions;

use filament_checked::model::hyper::CheckedHyperClause;
use std::cell::{Cell, Ref, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::num::NonZeroUsize;
use std::rc::Rc;

use filament_checked::key::DeclarationKey;
use filament_checked::model::hyper::CopyGroup;
use filament_checked::model::hyper::HyperForm;
use filament_checked::model::temporal::FormulaNodeId as EvaluatorFormulaNodeId;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, Needed};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::FairnessGranularity;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::{AutomatonError, PropertyAutomaton};
use fsl_eval::context::EvalContext;
use fsl_eval::fairness::{
    analyze, Analysis, Constraint, EdgeLabel, FairnessError, Graph, Identity, Strength, Vertex,
};
use fsl_eval::hyper::{
    copy_symmetry, BodySense, ComponentStep, CopySwapInputs, HyperFinding, HyperInputs,
    HyperLetters, HyperProduct, HyperProductHalt, HyperReconstruction, HyperState, HyperTransition,
    ParameterBinding, Partner, PartnerStep, ProjectedInputs, ProjectedProduct, Property, StepMatch,
    WitnessInputs, WitnessProduct,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    check_model_bounds, guard_stop, EmptyClaim, GuardSite, GuardStop, ModelFinding, ModelKey,
    ModelSimState, ModelSystem, NoClaimInstances,
};
use fsl_eval::simulation::{
    Expansion, ExpansionFailure, ExplorationLimits, InitialStream, Limit, Outcome, SymmetryClass,
    SymmetryGroup, TransitionSystem,
};
use fsl_eval::temporal::{
    evaluate_tuple, AtomReading, ComponentPosition, ComponentTrace, LetterStop, TemporalOutcome,
    TemporalPosition, TupleLetters,
};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::stop_record::{StopNeeded, StopRecord, StopUnit};
use fsl_foundation::Setting;
use fsl_replay_base::instance_records::vocabulary::{Combined, InstanceVerdict};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::ModelStep;
use fsl_replay_base::model_check::hyper_counterexample::{
    HyperCounterexample, HyperCounterexampleKind, HyperLocus, HyperStep, HyperTrace, HyperUndefined,
};
use fsl_replay_base::model_check::hyper_outcome::{
    BoundCovers, HyperOutcome, HyperReducedScope, HyperReductionCause,
};
use fsl_replay_base::model_check::outcome::{
    AppliedReduction, ProductStateKey, ReductionCause, RunStats, UndecidedCause,
};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use fsl_replay_base::result::terminal_data::{IncompleteCause, ModelCheckLimit};

use ix_trace_rs::implements;

use super::check::{
    atom_refusal, empty_cause, not_simulated, widen, BOUND_POSITIONS, EN1_STATE_OVERHEAD_BYTES,
};
use super::fair_walk::{tree_path, FairModel};
use super::graph::{
    retain_reduced_admitting_with_accounting, retain_with_fingerprint, GraphExploration,
    ProductStateId, ReconstructionError, Reduction, RetainConfig, RetainedEdge, RetainedGraph,
    RetainedTransitionSystem, StateRebuildError,
};
use super::reduce;
use crate::model_check::exec;
use crate::model_check::refusal::HyperRefusal;
use crate::model_check::refusal::{fault, ModelCheckRefusal};
use fsl_engine_kernel::engine_kernel::subject::published_item_budget;

use filament_semantic_value::catalog::CatalogCode;
use fsl_route::reductions::Reductions;
use lift::{through, Lifted};

mod alias;
mod projected;
mod single;

pub use alias::{alias_provisions, alias_system};
#[cfg(feature = "test-support")]
pub use closed_read::{read_closed_undefined, ClosedRead};
use fsl_engine_kernel::engine_kernel::instance_tuples::{claim_instance_tuples, ParameterRequest};

#[doc(hidden)]
pub use single::check_single_existential_capturing;
pub use single::{check_single_existential, SingleExistentialRequest, SingleExistentialRun};

/// The refusal that an atom's recorded stop settles, as the temporal check
/// maps a letter stop (FR-487). A bound or an interruption is carried as the
/// route's stop, which the entry settles as the run's stopped outcome.
pub(super) fn atom_halt(
    stop: fsl_eval::model_subject::AtomStop,
    ctx: &EvalContext<'_>,
) -> ModelCheckRefusal {
    match stop {
        fsl_eval::model_subject::AtomStop::Stopped(stop) => {
            ModelCheckRefusal::StateUnobservable(ExpansionFailure::Stopped(stop))
        }
        other => atom_refusal(other, ctx)
            .unwrap_or_else(|_| fault("an-atom-stop-other-than-a-kernel-stop-is-no-record")),
    }
}

/// The cause a refused `analysis.retained_bytes` charge gives the exploration
/// engine; the run's [`Ending`] names the limit.
const RETAINED_STOP: CatalogCode = CatalogCode::new("resource_exhausted", "limit-reached");

type HyperGraph = RetainedGraph<HyperState, HyperTransition, HyperFinding, HyperReconstruction>;

/// One EN-1 run over an HP-2, HP-3 or HP-6 item (FR-176, FR-177, FR-178
/// Inputs).
pub struct HyperCheckRequest<'a> {
    /// The checked clause: lockstep, every quantifier `forall` (HP-2) or
    /// `forall`s then `exists`s over a safety body (HP-3), or every quantifier
    /// `forall` aligned on a projection over a safety body (HP-6).
    pub clause: &'a CheckedHyperClause,
    /// The provider projection that owns the evaluator-readable formula and
    /// operation keys for this source clause.
    pub evaluator_clause: &'a filament_checked::model::hyper::CheckedHyperClause,
    /// One model subject per distinct alias, in the order of
    /// `CheckedHyperClause::aliases`. Two variables of one alias range over
    /// the same subject.
    pub subjects: Vec<ModelSubject<'a>>,
    /// The seam to the body's `holds` atoms.
    pub letters: &'a dyn HyperLetters,
    /// The seam to the clause's `match` conjuncts.
    pub matcher: &'a dyn StepMatch,
    /// The run's caller-raisable budgets (FR-184).
    pub limits: ModelCheckLimits,
    /// Opt-in inexact identity for product and witness searches (FR-126-AC-33).
    pub fingerprint: Option<super::FingerprintOptions>,
    /// Positive resident frontier and seen-set ceiling.
    pub spill_memory_ceiling_bytes: Option<u64>,
    /// The search horizon: no counterexample longer than this is looked for
    /// (ADR-023 HV-3): a lasso of more joint steps for an HP-2 or HP-3 item,
    /// more moves for an HP-6 item.
    pub max_depth: Option<usize>,
    /// The reductions the request selects. Copy-swap is not among them: the
    /// compiler applies it when the clause has the symmetry (FR-174).
    pub reductions: Reductions,
    /// The item's `analysis.retained_bytes` allowance (FR-255 "Retained
    /// bytes"); `None` runs on the published default.
    pub retained: Option<&'a Budget>,
}

type CombineHyperInstances = fn(
    NonZeroUsize,
    &mut dyn FnMut() -> Result<Option<InstanceVerdict<Option<HyperOutcome>>>, ModelCheckRefusal>,
) -> Result<
    Option<Combined<Option<HyperOutcome>>>,
    ModelCheckRefusal,
>;

/// Decide an HP-2 (FR-176), HP-3 (FR-177) or HP-6 (FR-178) item.
///
/// The caller supplies faithful producer instance combination: pull native
/// verdicts in canonical order, preserve the instance-selection rules, stop
/// pulling when the item settles, and propagate a pull refusal before finish.
/// Return `None` only for an unfinished combination. The callback type does
/// not enforce faithfulness for arbitrary supplied operations.
/// The caller also supplies trusted producer key encoding: encode the given
/// native key canonically under the supplied identity limit, preserving native
/// refusals. Arbitrary encoders can lie; no supplied callback enters the core
/// certificate checker or authenticates its own output.
///
/// # Errors
///
/// [`ModelCheckRefusal`] as [`check_model`](super::check_model) returns it
/// for a subject that does not admit or has an unbounded root, and
/// [`HyperRefusal`] for a clause this engine does not decide.
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
pub fn check_hyper(
    request: HyperCheckRequest<'_>,
    combine_instances: CombineHyperInstances,
    encode_product_key: fn(
        &fsl_eval::hyper::HyperKey,
        IdentityLimits,
    ) -> Result<ProductStateKey, ModelCheckRefusal>,
    ctx: &mut EvalContext<'_>,
) -> Result<HyperOutcome, ModelCheckRefusal> {
    let result = check_hyper_inner(
        request,
        EvidenceMode::Checked,
        None,
        None,
        combine_instances,
        encode_product_key,
        ctx,
    );
    settle_hyper_stop(result, ctx)
}

/// A stop is never a refusal: a refusal that carries a bound or an
/// interruption of the route settles as the hyper run's stopped outcome,
/// as [`super::check::settle_stop`] does for a model-check outcome.
///
/// # Errors
///
/// The refusal, when it carries no such stop.
pub(super) fn settle_hyper_stop(
    result: Result<HyperOutcome, ModelCheckRefusal>,
    ctx: &EvalContext<'_>,
) -> Result<HyperOutcome, ModelCheckRefusal> {
    let Err(refusal) = result else {
        return result;
    };
    use fsl_eval::simulation::model::{FootprintError, ModelKeyError};
    use fsl_eval::simulation::protocol::ProtocolRefusal;
    use fsl_replay_base::model_check::identity::ClauseRootRefusal;
    use fsl_replay_base::model_check::item::ItemRefusal;
    use fsl_semantics::model::observation::AdmissionFailure;
    let carried = match &refusal {
        ModelCheckRefusal::StateUnobservable(stop) => stop.stop_record().cloned(),
        ModelCheckRefusal::Protocol(ProtocolRefusal::Stopped(stop)) => Some(stop.clone()),
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Stopped(stop))
        | ModelCheckRefusal::Footprint(FootprintError::Stopped(stop))
        | ModelCheckRefusal::Item(ItemRefusal::Stopped(stop)) => Some(stop.clone()),
        ModelCheckRefusal::Item(ItemRefusal::ClauseRoot(ClauseRootRefusal::Stopped(stop))) => {
            exec::record(ctx, stop.clone()).ok().map(|record| *record)
        }
        ModelCheckRefusal::Admission(failure) => failure.stop_record(),
        _ => None,
    };
    let Some(stop) = carried else {
        return Err(refusal);
    };
    Ok(stopped(stop, &Totals::default()))
}

/// The analyzer's accounting-aware producer entry, requiring the same faithful
/// instance combination and trusted key encoding operations as [`check_hyper`].
#[implements("FR-621-AC-37")]
#[doc(hidden)]
pub fn check_hyper_capturing_reductions(
    request: HyperCheckRequest<'_>,
    used: &std::cell::Cell<bool>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    combine_instances: CombineHyperInstances,
    encode_product_key: fn(
        &fsl_eval::hyper::HyperKey,
        IdentityLimits,
    ) -> Result<ProductStateKey, ModelCheckRefusal>,
    ctx: &mut EvalContext<'_>,
) -> Result<HyperOutcome, ModelCheckRefusal> {
    check_hyper_capturing_reductions_with_evidence(
        request,
        EvidenceMode::Checked,
        used,
        accounting,
        combine_instances,
        encode_product_key,
        ctx,
    )
}

/// Run the native hyper item with explicit selection of optional closure evidence.
#[implements("FR-621-AC-37")]
#[doc(hidden)]
pub fn check_hyper_capturing_reductions_with_evidence(
    request: HyperCheckRequest<'_>,
    evidence_mode: EvidenceMode,
    used: &std::cell::Cell<bool>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    combine_instances: CombineHyperInstances,
    encode_product_key: fn(
        &fsl_eval::hyper::HyperKey,
        IdentityLimits,
    ) -> Result<ProductStateKey, ModelCheckRefusal>,
    ctx: &mut EvalContext<'_>,
) -> Result<HyperOutcome, ModelCheckRefusal> {
    let result = check_hyper_inner(
        request,
        evidence_mode,
        Some(used),
        Some(accounting),
        combine_instances,
        encode_product_key,
        ctx,
    );
    settle_hyper_stop(result, ctx)
}

#[implements("FR-126-AC-33", "FR-126-AC-35", "FR-621-AC-37")]
fn check_hyper_inner(
    request: HyperCheckRequest<'_>,
    evidence_mode: EvidenceMode,
    used_reductions: Option<&std::cell::Cell<bool>>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    combine_instances: CombineInstances,
    encode_product_key: EncodeProductKey,
    ctx: &mut EvalContext<'_>,
) -> Result<HyperOutcome, ModelCheckRefusal> {
    let cancel = ctx.bounds().cancel();
    super::check::reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)?;
    let clause = request.clause;
    if !matches!(
        clause.form(),
        Some(HyperForm::Universal | HyperForm::ForallExistsSafety | HyperForm::ProjectionAligned)
    ) {
        return Err(HyperRefusal::FormNotDecided {
            form: clause.form(),
        }
        .into());
    }
    let projected = matches!(clause.form(), Some(HyperForm::ProjectionAligned));
    if request.subjects.len() != clause.identity().aliases().len() {
        return Err(HyperRefusal::SubjectCount {
            expected: clause.identity().aliases().len(),
            found: request.subjects.len(),
        }
        .into());
    }
    if let Some(cause) = reductions::refusal(&request.reductions, clause) {
        return Ok(HyperOutcome::Reduction {
            cause,
            stats: Totals::default().stats(),
        });
    }
    let provisions: Vec<Vec<Option<_>>> = request
        .subjects
        .iter()
        .map(|subject| alias_provisions(&subject.simulation, clause))
        .collect();
    let systems = request
        .subjects
        .iter()
        .zip(clause.identity().aliases())
        .enumerate()
        .map(|(index, (subject, alias))| {
            let provision = provisions
                .get(index)
                .and_then(|owned| owned.get(index))
                .and_then(Option::as_ref);
            alias::alias_system_for_clause(
                &subject.simulation,
                provision,
                clause,
                alias.as_str(),
                ctx,
            )
            .map_err(|failure| ModelCheckRefusal::Admission(Box::new(failure)))
        })
        .collect::<Result<Vec<_>, _>>()?;
    for system in &systems {
        check_model_bounds(system, BOUND_POSITIONS, ctx).map_err(not_simulated)?;
    }
    let slot_of = |alias: &str| {
        clause
            .identity()
            .aliases()
            .iter()
            .position(|known| known.as_str() == alias)
            .ok_or_else(|| fault("a-quantifier-names-an-alias-of-the-clause"))
    };
    let slots = clause
        .quantifiers()
        .iter()
        .map(|quantifier| slot_of(quantifier.model_alias()))
        .collect::<Result<Vec<_>, _>>()?;
    let keys = match admit_reductions(
        &request.reductions,
        &systems,
        request.limits.limits.max_states,
        ctx,
    )? {
        Ok(keys) => keys,
        Err(outcome) => return Ok(outcome),
    };
    let symmetric = !request.reductions.symmetry.is_empty();
    let (instances, empty) = match instances(clause, &systems, &slot_of, ctx)? {
        Ok(tuples) => (tuples, None),
        Err(empty) => (Vec::new(), Some(empty)),
    };
    let admitted = admitted_keys(&instances);
    let instances = if symmetric && clause.parameters().len() == 1 {
        if let Some(used) = used_reductions {
            used.set(true);
        }
        orbit_representatives(instances, &keys, &admitted)
    } else {
        instances
    };
    let copy = clause.fairness_preserving_copy_group();
    let run = Run {
        spill: None,
        evidence_mode,
        combine_instances,
        encode_product_key,
        accounting: accounting.map(RefCell::new),
        used_reductions,
        request: &request,
        systems,
        group: copy_symmetry(copy, ctx.bounds()).map_err(|stop| {
            ModelCheckRefusal::KeyConstruction(fsl_eval::simulation::model::ModelKeyError::from(
                stop,
            ))
        })?,
        keys,
        admitted,
        symmetric,
        copy: copy.clone(),
        slots,
        empty,
        witness: matches!(clause.form(), Some(HyperForm::ForallExistsSafety)),
        projected,
        cancel,
        retained: request
            .retained
            .cloned()
            .unwrap_or_else(|| published_item_budget(cancel)),
        retain_stop: std::cell::RefCell::new(None),
    };
    run.decide(&instances, ctx)
}

/// Whether the clause is decided over closed finite execution tuples rather
/// than an infinite lockstep product. Both execute eligible HP-2 reductions.
fn uses_closed_executions(clause: &CheckedHyperClause) -> bool {
    clause.profile()
        == filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
}

/// FR-174 "Key symmetry" and "State constraint": admit the selected symmetry
/// declarations over the clause's one subject, check the initial states'
/// closure under them, and resolve the selected constraint. `Err` is the
/// outcome that settles the item before any expansion.
fn admit_reductions(
    reductions: &Reductions,
    systems: &[ModelSystem<'_>],
    max_states: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<SymmetryGroup, HyperOutcome>, ModelCheckRefusal> {
    let mut group = SymmetryGroup::default();
    if !reductions.symmetry.is_empty() {
        let system = systems
            .first()
            .ok_or_else(|| fault("a-symmetric-run-has-a-subject"))?;
        group = reduce::admit(system, &reductions.symmetry).map_err(ModelCheckRefusal::Symmetry)?;
        let closed = match reduce::closure_under_limit(system, &group, max_states, ctx) {
            Ok(closed) => closed,
            Err(reduce::ClosureRefusal::OverBudget) => {
                return Ok(Err(exhausted(
                    ModelCheckLimit::MaxStates,
                    widen(max_states),
                    &Totals::default(),
                )));
            }
            Err(reduce::ClosureRefusal::Stopped(stop)) => {
                let stop = super::check::expansion_stopped(stop, ctx, system.max_candidates())?
                    .ok_or_else(|| fault("model-expansion-invariant"))?;
                return Ok(Err(stopped(stop, &Totals::default())));
            }
            Err(reduce::ClosureRefusal::Encoding(refusal)) => return Err(refusal.into()),
            Err(reduce::ClosureRefusal::Initial(_)) => {
                return Err(fault(
                    "model-initial-admission-has-no-protocol-construction-fault",
                ));
            }
            Err(reduce::ClosureRefusal::Unordered) => {
                return Err(fault("a-permuted-collection-is-ordered"));
            }
        };
        match closed {
            None => {}
            Some(ReductionCause::SymmetryBroken { population, cause }) => {
                return Ok(Err(HyperOutcome::Reduction {
                    cause: HyperReductionCause::SymmetryBroken { population, cause },
                    stats: Totals::default().stats(),
                }));
            }
            Some(_) => return Err(fault("a-closure-settles-only-a-broken-symmetry")),
        }
    }
    if let Some(name) = &reductions.constraint {
        if systems.iter().any(|system| !system.has_constraint(name)) {
            return Err(ModelCheckRefusal::UnknownConstraint { name: name.clone() });
        }
    }
    Ok(Ok(group))
}

/// Each population and key some instance of `instances` binds.
fn admitted_keys(instances: &[Vec<ParameterBinding>]) -> BTreeSet<(DeclarationKey, String)> {
    instances
        .iter()
        .flatten()
        .map(|binding| {
            (
                binding.instance.population.clone(),
                binding.instance.key.clone(),
            )
        })
        .collect()
}

/// The keys of `class` that some instance binds: an excluded key is in no
/// orbit (FR-151 "Instances").
fn admitted_class(
    class: &SymmetryClass,
    admitted: &BTreeSet<(DeclarationKey, String)>,
) -> Vec<String> {
    class
        .keys
        .iter()
        .filter(|key| admitted.contains(&(class.population.clone(), (*key).clone())))
        .cloned()
        .collect()
}

/// The instances of a clause with one object parameter, one for each orbit
/// of `keys` (FR-151 "Instances"): the instance bound to the orbit's least
/// admitted key stands for every admitted key of it.
#[implements("FR-151-AC-5")]
fn orbit_representatives(
    instances: Vec<Vec<ParameterBinding>>,
    keys: &SymmetryGroup,
    admitted: &BTreeSet<(DeclarationKey, String)>,
) -> Vec<Vec<ParameterBinding>> {
    instances
        .into_iter()
        .filter(|instance| {
            instance.iter().all(|binding| {
                keys.class_of(&binding.instance.population, &binding.instance.key)
                    .is_none_or(|class| {
                        admitted_class(class, admitted).first() == Some(&binding.instance.key)
                    })
            })
        })
        .collect()
}

/// The instances of the clause's object parameters: one binding of each
/// parameter to a key of its population's universe, over the product of the
/// universes in parameter order (ADR-023 HS-3), through the one rule of
/// FR-125 "Instancing". A subject with no initial state and a clause with no
/// instance are the typed [`EmptyClaim`], in that order: `decide` settles it
/// after the cancellation poll, as before.
fn instances(
    clause: &CheckedHyperClause,
    systems: &[ModelSystem<'_>],
    slot_of: &impl Fn(&str) -> Result<usize, ModelCheckRefusal>,
    ctx: &EvalContext<'_>,
) -> Result<Result<Vec<Vec<ParameterBinding>>, EmptyClaim>, ModelCheckRefusal> {
    let mut requests = Vec::with_capacity(clause.parameters().len());
    for parameter in clause.parameters() {
        let system = systems
            .get(slot_of(parameter.alias())?)
            .ok_or_else(|| fault("a-parameter-names-an-alias-of-the-clause"))?;
        requests.push(ParameterRequest {
            name: parameter.name(),
            object: parameter.object(),
            system,
        });
    }
    let subjects: Vec<&ModelSystem<'_>> = systems.iter().collect();
    match claim_instance_tuples(&subjects, &requests, ctx.bounds(), ctx.builder()) {
        Ok(tuples) => Ok(Ok(tuples)),
        Err(NoClaimInstances::NotSimulated(refusal)) => Err(not_simulated(refusal)),
        Err(NoClaimInstances::NoInitialState) => Ok(Err(EmptyClaim::NoInitialState)),
        Err(NoClaimInstances::NoInstance) => Ok(Err(EmptyClaim::NoInstance)),
    }
}

/// The counts of the products explored so far.
#[derive(Clone, Copy, Debug, Default)]
struct Totals {
    states: u64,
    edges: u64,
    automaton_states: u64,
    depth: u64,
    fingerprint_key_inputs: u64,
    /// The product states the state constraint cut a successor at.
    boundary: u64,
}

impl Totals {
    /// What is left of `max_states` and `max_transitions`.
    fn remaining(&self, limits: ExplorationLimits) -> ExplorationLimits {
        let left = |limit: usize, used: u64| {
            limit.saturating_sub(usize::try_from(used).unwrap_or(usize::MAX))
        };
        ExplorationLimits {
            max_states: left(limits.max_states, self.states),
            max_transitions: left(limits.max_transitions, self.edges),
        }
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
            product_states: self.states,
            product_edges: self.edges,
            stutter_edges: 0,
            automaton_states: self.automaton_states,
            depth: self.depth,
            bound_limited: 0,
            message_bound_limited: 0,
            instance_limited: 0,
            ..RunStats::default()
        }
    }

    fn add(
        &mut self,
        graph: &HyperGraph,
        edges: usize,
        automaton: u64,
        fingerprint_key_inputs: u64,
    ) {
        self.states = self.states.saturating_add(widen(graph.states().len()));
        self.edges = self.edges.saturating_add(widen(edges));
        self.fingerprint_key_inputs = self
            .fingerprint_key_inputs
            .saturating_add(fingerprint_key_inputs);
        // Every instance translates the same body into the same automaton.
        self.automaton_states = self.automaton_states.max(automaton);
        let depth = graph.states().iter().map(|s| s.depth).max().unwrap_or(0);
        self.depth = self.depth.max(widen(depth));
    }
}

fn stopped(stop: StopRecord, totals: &Totals) -> HyperOutcome {
    HyperOutcome::Stopped {
        stop,
        stats: totals.stats(),
    }
}

fn cancelled_stop(source: filament_exact::CancelCause) -> StopRecord {
    StopRecord::from_kernel(
        filament_exact::Stop::Cancelled { cause: source },
        "model.hyper",
    )
    .expect("cancellation is a stop")
}

fn exhausted(limit: ModelCheckLimit, value: u64, totals: &Totals) -> HyperOutcome {
    stopped(limit.stop_record(value, None), totals)
}

/// A subject's own system, recording why an expansion stopped: the engine
/// reports a stop by the limit it ran out of, which an `ExpansionFailure`
/// carries and an exploration `Outcome` does not.
struct Watched<'r, 's> {
    system: &'r ModelSystem<'s>,
    stop: Cell<Option<ExpansionFailure>>,
}

impl TransitionSystem for Watched<'_, '_> {
    type State = ModelSimState;
    type TransitionId = ModelTransition;
    type Key = ModelKey;
    type Finding = ModelFinding;

    type InitialError = ExpansionFailure;

    fn same_successor_payload(&self, left: &ModelSimState, right: &ModelSimState) -> bool {
        self.system.same_successor_payload(left, right)
    }

    fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
        self.system.initial_iter()
    }

    fn key(&self, state: &Self::State) -> Self::Key {
        self.system.key(state)
    }

    fn successors(
        &self,
        state: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure> {
        self.system.successors(state, ctx).inspect_err(|stop| {
            self.stop.set(Some(stop.clone()));
        })
    }
}

impl RetainedTransitionSystem for Watched<'_, '_> {
    type Reconstruction = Vec<u8>;

    fn reconstruction(
        &self,
        state: &Self::State,
        _ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError> {
        Ok(filament_canonical::to_vec(
            &self.system.key(state),
            filament_canonical::Limits::new(IdentityLimits::default().input_bytes),
        )?)
    }

    fn restore(
        &self,
        reconstruction: &Self::Reconstruction,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError> {
        self.system
            .restore_state_key_for_reconstruction(reconstruction, IdentityLimits::default(), ctx)
            .map_err(super::graph::model_restore_error)
    }
}

/// How a product's exploration ended.
enum Ending {
    /// The frontier emptied.
    Complete,
    /// A limit or a cancellation stopped the run.
    Stopped(StopRecord),
    Incomplete(IncompleteCause),
    /// A kernel stop seen where the route context could not be read; it is
    /// recorded as the route's stop by [`Ending::settle`].
    Halted(filament_exact::Stop),
}

impl Ending {
    /// This ending with a kernel stop recorded as the route's stop.
    ///
    /// # Errors
    ///
    /// The stop carried as a refusal when it is no bound or interruption.
    fn settle(self, ctx: &EvalContext<'_>) -> Result<Self, ModelCheckRefusal> {
        match self {
            Self::Halted(stop) => stop_ending(stop, ctx),
            other => Ok(other),
        }
    }

    /// The stopped outcome of an ending that stops the run; `invariant`
    /// names the broken invariant when it does not.
    ///
    /// # Errors
    ///
    /// A fault for a complete ending, or a kernel stop that is no bound or
    /// interruption, carried as a refusal.
    fn stopped_outcome(
        self,
        totals: &Totals,
        ctx: &EvalContext<'_>,
        invariant: &'static str,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        match self.settle(ctx)? {
            Self::Stopped(stop) => Ok(stopped(stop, totals)),
            Self::Incomplete(cause) => Ok(HyperOutcome::Incomplete {
                cause,
                stats: totals.stats(),
            }),
            Self::Complete | Self::Halted(_) => Err(fault(invariant)),
        }
    }
}

/// The ending a kernel stop settles: the route's stop record, or the stop
/// carried as a refusal when it is a semantic or physical failure.
///
/// # Errors
///
/// [`ModelCheckRefusal`] carrying the stop unchanged.
fn stop_ending(
    stop: filament_exact::Stop,
    ctx: &EvalContext<'_>,
) -> Result<Ending, ModelCheckRefusal> {
    match exec::record(ctx, stop) {
        Ok(record) => Ok(Ending::Stopped(*record)),
        Err(other) => Err(super::check::stopped_refusal(other)),
    }
}

/// The product of one instance: the self-composition of an HP-2 clause, the
/// witness-set product of an HP-3 clause or the projected product of an HP-6
/// clause.
enum Built<'r, 's> {
    Universal(HyperProduct<'r, 's>),
    Witness(WitnessProduct<'r, 's>),
    Projected(ProjectedProduct<'r, 's>),
}

impl Built<'_, '_> {
    fn state_at(
        &self,
        graph: &HyperGraph,
        id: ProductStateId,
        ctx: &EvalContext<'_>,
    ) -> Result<HyperState, ModelCheckRefusal> {
        let rebuilt = match self {
            Self::Universal(product) => graph.state_at(product, id, ctx),
            Self::Witness(product) => graph.state_at(product, id, ctx),
            Self::Projected(product) => graph.state_at(product, id, ctx),
        };
        rebuilt.map_err(|error| error.model_refusal(IdentityLimits::default()))
    }
    fn key(&self, state: &HyperState) -> fsl_eval::hyper::HyperKey {
        match self {
            Self::Universal(product) => product.key(state),
            Self::Witness(product) => product.key(state),
            Self::Projected(product) => product.key(state),
        }
    }
    fn take_halt(&self) -> Option<HyperProductHalt> {
        match self {
            Self::Universal(product) => product.take_halt(),
            Self::Witness(product) => product.take_halt(),
            Self::Projected(product) => product.take_halt(),
        }
    }

    fn automaton(&self) -> Ref<'_, PropertyAutomaton> {
        match self {
            Self::Universal(product) => product.automaton(),
            Self::Witness(product) => product.automaton(),
            Self::Projected(product) => product.automaton(),
        }
    }

    /// Whether `transition`, a step of `component`, is skipped; only an HP-6
    /// clause skips steps.
    fn skipped(&self, component: usize, transition: &ModelTransition) -> bool {
        match self {
            Self::Projected(product) => product.skipped(component, transition),
            Self::Universal(_) | Self::Witness(_) => false,
        }
    }

    /// Whether the product canonicalises under the clause's copy group. It
    /// does not when the clause has none, and not when the swap moves one of
    /// the body's acceptance sets to another: the quotient would not keep
    /// acceptance, so that product is stored whole. A projected (HP-6)
    /// product offers none: its states are not tuples the swap acts on.
    fn swaps_copies(&self) -> bool {
        match self {
            Self::Universal(product) => product.swaps_copies(),
            Self::Witness(_) | Self::Projected(_) => false,
        }
    }

    /// The product states the state constraint cut a successor at.
    fn boundary_states(&self) -> u64 {
        match self {
            Self::Universal(product) => product.boundary_states(),
            Self::Witness(_) | Self::Projected(_) => 0,
        }
    }
}

/// One explored instance.
struct Explored<'r, 's> {
    instance: &'r [ParameterBinding],
    product: Built<'r, 's>,
    graph: HyperGraph,
    /// Whether the graph is the quotient by the clause's copy group.
    reduced: bool,
    /// Whether the search horizon cut the exploration short.
    bounded: bool,
}

impl Explored<'_, '_> {
    fn state_at(
        &self,
        id: ProductStateId,
        ctx: &EvalContext<'_>,
    ) -> Result<HyperState, ModelCheckRefusal> {
        self.product.state_at(&self.graph, id, ctx)
    }
}

/// What the first phase found at a state.
enum Found {
    /// The state's own letter has an undefined atom; for an HP-3 clause, at
    /// the joint position of the existential tuple that `partner` reached.
    Atom {
        atom: FormulaNodeId,
        cause: fsl_eval::temporal::UndefinedCause,
        partner: Option<Rc<Partner>>,
    },
    /// `μ_E` has no value on a joint step of an HP-3 member of the state.
    Existential {
        step: HyperTransition,
        posts: Vec<fsl_eval::simulation::StateKey>,
        conjunct: usize,
        cause: fsl_eval::temporal::UndefinedCause,
        partner: Rc<Partner>,
    },
    /// `μ_U` has no value on a joint step out of the state.
    Match {
        step: HyperTransition,
        posts: Vec<fsl_eval::simulation::StateKey>,
        conjunct: usize,
        cause: fsl_eval::temporal::UndefinedCause,
    },
    /// A component's contract conjunction is undefined at the state.
    Contract {
        component: usize,
        clause: String,
        guard_of: Option<ModelTransition>,
        cause: fsl_eval::temporal::UndefinedCause,
    },
    /// HP-3: a contract conjunction of an existential member's component is
    /// undefined at the member's state (ADR-018 UE-6).
    MemberContract {
        component: usize,
        contract: fsl_eval::simulation::model::UndefinedContract,
        partner: Rc<Partner>,
    },
    /// HP-6: `μ_U` has no value on the visible move that reached the state.
    MatchAt {
        conjunct: usize,
        cause: fsl_eval::temporal::UndefinedCause,
    },
}

/// What one instance of a clause gave: its explored product, when it was
/// built, and the outcome it ends with when it does not hold.
type InstanceRun<'r, 'a> = (Option<Explored<'r, 'a>>, Option<HyperOutcome>);

/// The FR-621 reading of what one instance, or one tuple of it, ended with:
/// a refutation stands, a cancellation ends the run, and every other outcome
/// short of holding leaves later instances to be decided (FR-177
/// "Instances"). `None` is an instance that held.
fn instance_verdict(outcome: Option<HyperOutcome>) -> InstanceVerdict<Option<HyperOutcome>> {
    match &outcome {
        None => InstanceVerdict::Proved(outcome),
        Some(HyperOutcome::Violated { .. }) => InstanceVerdict::Refuted(outcome),
        Some(HyperOutcome::Stopped { stop, .. })
            if fsl_foundation::stop_record::is_interruption(stop) =>
        {
            InstanceVerdict::RunStop {
                outcome,
                cancel: true,
            }
        }
        Some(_) => InstanceVerdict::NotProved(outcome),
    }
}

/// The item's outcome over its instances, or `None` when every instance held.
/// A refutation keeps its own counts; an earlier outcome is restated with
/// everything the run explored.
fn combined(combined: Combined<Option<HyperOutcome>>, totals: &Totals) -> Option<HyperOutcome> {
    match combined {
        Combined::Refuted { outcome, .. } => outcome,
        Combined::Stopped { outcome, .. } | Combined::NotProved { outcome, .. } => {
            outcome.map(|outcome| restated(outcome, totals))
        }
        Combined::Proved { .. } => None,
    }
}

/// `outcome` of an earlier instance, with the counts of everything the run
/// explored.
fn restated(outcome: HyperOutcome, totals: &Totals) -> HyperOutcome {
    let stats = totals.stats();
    match outcome {
        HyperOutcome::Undecided { cause, .. } => HyperOutcome::Undecided { cause, stats },
        HyperOutcome::Stopped { stop, .. } => HyperOutcome::Stopped { stop, stats },
        HyperOutcome::BoundReached { depth, covers, .. } => HyperOutcome::BoundReached {
            depth,
            covers,
            stats,
        },
        HyperOutcome::Reduction { cause, .. } => HyperOutcome::Reduction { cause, stats },
        other => other,
    }
}

/// A first-phase finding before its counterexample is built.
enum Candidate {
    /// An undefined evaluation at a state.
    Found(ProductStateId, Found),
    /// HP-6: a rejecting monitor state.
    Rejected(ProductStateId),
    /// A refused contract or `match`.
    Refused(UndecidedCause),
}

/// The first phase's finding.
enum FirstHit {
    Violated(Box<HyperCounterexample>),
    Undecided(UndecidedCause),
    /// The evaluator that confirms a counterexample ran out of a value limit: the
    /// item is stopped, not decided.
    Stopped(HyperOutcome),
    /// An undefined evaluation whose counterexample FR-177 cannot state: an
    /// HP-3 clause's universal side where no witness remains to name an
    /// existential path. It ranks as the undefined evaluation it is, so only
    /// when it comes first does it end the item.
    Unstated,
}

/// Finalize the refused first-phase candidate without making an undefined
/// counterexample.
#[implements("FR-177-AC-7")]
fn finalize_refused_candidate(depth: usize, candidate: Candidate) -> Option<(usize, FirstHit)> {
    match candidate {
        Candidate::Refused(cause) => Some((depth, FirstHit::Undecided(cause))),
        Candidate::Found(..) | Candidate::Rejected(_) => None,
    }
}

/// Keep, of the refused findings of one state, the one at the earliest joint
/// position; the first in the list on a tie.
fn sooner(refused: &mut Option<(usize, UndecidedCause)>, depth: usize, cause: UndecidedCause) {
    if refused.is_none_or(|(known, _)| depth < known) {
        *refused = Some((depth, cause));
    }
}

/// Aggregate an HP-3 member's contract findings for the first phase. An
/// undefined conjunction is a counterexample candidate; a refused-only
/// conjunction makes the member's successors unknown and settles undecided.
#[implements("FR-177-AC-7")]
fn member_contract_candidates(
    id: ProductStateId,
    depth: usize,
    findings: &[HyperFinding],
) -> Vec<(usize, u8, Candidate)> {
    let mut candidates = Vec::new();
    let mut refused = None;
    for finding in findings {
        match finding {
            HyperFinding::MemberUndefined {
                component,
                contract,
                partner,
            } => candidates.push((
                depth,
                0,
                Candidate::Found(
                    id,
                    Found::MemberContract {
                        component: *component,
                        contract: contract.clone(),
                        partner: partner.clone(),
                    },
                ),
            )),
            HyperFinding::MemberContract => {
                sooner(&mut refused, depth, UndecidedCause::UndecidedSuccessor)
            }
            _ => {}
        }
    }
    if let Some((depth, cause)) = refused {
        candidates.push((depth, 1, Candidate::Refused(cause)));
    }
    candidates
}

/// The second phase's result for one instance.
enum Second {
    /// The shortest passing lasso.
    Lasso(Box<HyperCounterexample>),
    NoneFair,
    Stopped(HyperOutcome),
}

/// The second phase's result for one HP-3 instance.
enum Exhausted {
    /// The universal lasso through the first state whose witness set is
    /// empty and from which a fair cycle is reachable, with the joint
    /// position at which the set is first empty.
    Lasso(Box<HyperCounterexample>, usize),
    NoneFair,
    Stopped(HyperOutcome),
}

/// What decided an HP-3 item.
enum Verdict {
    Violated(Box<HyperCounterexample>),
    Undecided(UndecidedCause),
    /// An undefined evaluation FR-177 gives no counterexample for.
    Unstated,
}

/// The existential half of an undefined-evaluation counterexample's paths: the
/// partner's path, then the existential components of the last joint step.
struct PartnerPath<'p> {
    partner: &'p Partner,
    last: Option<PartnerStep<'p>>,
}

type CombineInstances = fn(
    NonZeroUsize,
    &mut dyn FnMut() -> Result<Option<InstanceVerdict<Option<HyperOutcome>>>, ModelCheckRefusal>,
) -> Result<Option<Combined<Option<HyperOutcome>>>, ModelCheckRefusal>;

type EncodeProductKey =
    fn(&fsl_eval::hyper::HyperKey, IdentityLimits) -> Result<ProductStateKey, ModelCheckRefusal>;

struct Run<'r, 'a> {
    spill: Option<super::graph::AdmittedSpill>,
    evidence_mode: EvidenceMode,
    combine_instances: CombineInstances,
    encode_product_key: EncodeProductKey,
    accounting: Option<RefCell<&'r mut Result<ItemAccounting, AccountingError>>>,
    used_reductions: Option<&'r std::cell::Cell<bool>>,
    request: &'r HyperCheckRequest<'a>,
    systems: Vec<ModelSystem<'a>>,
    /// The group the products are reduced by: the clause's copy group
    /// (FR-174), trivial when it has none.
    group: SymmetryGroup,
    /// The key symmetry the request selects, as admitted over the subject
    /// (FR-174 "Key symmetry"); trivial when none is selected.
    keys: SymmetryGroup,
    /// Each population and key some instance binds.
    admitted: BTreeSet<(DeclarationKey, String)>,
    /// Whether the request selects a key symmetry.
    symmetric: bool,
    /// The classes of the clause's copy group the run reduces by (FR-174):
    /// those whose variables carry no fairness.
    copy: CopyGroup,
    /// The index in `systems` of each trace variable's subject.
    slots: Vec<usize>,
    /// Why the clause has no instance (FR-125-AC-13), settled by `decide`
    /// before any state is explored.
    empty: Option<EmptyClaim>,
    /// Whether the clause is HP-3: its leading `universals` variables are
    /// universal and the rest existential.
    witness: bool,
    /// Whether the clause is HP-6.
    projected: bool,
    cancel: &'r Cancel,
    /// The item's `analysis.retained_bytes` allowance, one for every instance.
    retained: Budget,
    /// Why a charge to `retained` stopped the run, for [`Self::explore`].
    retain_stop: std::cell::RefCell<Option<Ending>>,
}

impl<'a> Run<'_, 'a> {
    fn decide<'b>(
        mut self,
        instances: &[Vec<ParameterBinding>],
        ctx: &mut EvalContext<'b>,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        let mut totals = Totals::default();
        if self.cancel.poll() {
            if let Some(source) = self.cancel.cause() {
                return Ok(stopped(cancelled_stop(source), &totals));
            }
        }
        if let Some(empty) = self.empty {
            return Ok(HyperOutcome::Undecided {
                cause: empty_cause(empty),
                stats: totals.stats(),
            });
        }
        if instances.is_empty() {
            return Ok(HyperOutcome::Undecided {
                cause: UndecidedCause::NoInstance,
                stats: totals.stats(),
            });
        }
        if uses_closed_executions(self.request.clause) {
            return self.decide_closed(instances, totals, ctx);
        }
        self.spill = match super::graph::admit_spill(
            self.request.spill_memory_ceiling_bytes,
            self.request.fingerprint,
            self.accounting
                .as_mut()
                .map(|capture| &mut **capture.get_mut()),
        ) {
            Ok(spill) => spill,
            Err(bytes) => return Ok(exhausted(ModelCheckLimit::SpillMemoryBytes, bytes, &totals)),
        };
        if let Some(outcome) = self.precheck(&mut totals, ctx)? {
            return Ok(outcome);
        }
        if self.witness {
            return self.decide_witness(instances, totals, ctx);
        }
        if self.projected {
            return self.decide_projected(instances, totals, ctx);
        }
        self.each_instance(
            instances,
            totals,
            |instance, totals, ctx| self.universal_instance(instance, totals, ctx),
            |explored, totals, ctx| self.clean(explored, totals, ctx),
            ctx,
        )
    }

    /// FR-176 and FR-177 "Instances": decide each instance in order from its
    /// own findings alone. The first refuted instance ends the item. An
    /// instance that is undecided, stopped or cut by a bound does not end
    /// the search, and when none is refuted the item takes the first such
    /// outcome. `holds` builds the outcome of a run whose instances all
    /// held.
    #[implements("FR-176-AC-8", "FR-177-AC-11", "FR-177-AC-12")]
    fn each_instance<'x, 'b>(
        &'x self,
        instances: &'x [Vec<ParameterBinding>],
        mut totals: Totals,
        mut decide: impl FnMut(
            &'x [ParameterBinding],
            &mut Totals,
            &mut EvalContext<'b>,
        ) -> Result<InstanceRun<'x, 'a>, ModelCheckRefusal>,
        holds: impl FnOnce(
            &[Explored<'x, 'a>],
            &Totals,
            &mut EvalContext<'b>,
        ) -> Result<HyperOutcome, ModelCheckRefusal>,
        ctx: &mut EvalContext<'b>,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        let mut explored = Vec::with_capacity(instances.len());
        let count = NonZeroUsize::new(instances.len())
            .ok_or_else(|| fault("a-decided-clause-has-an-instance"))?;
        let combine_instances = self.combine_instances;
        let mut remaining = instances.iter();
        let mut next = || {
            let Some(instance) = remaining.next() else {
                return Ok(None);
            };
            let (run, outcome) = decide(instance, &mut totals, &mut *ctx)?;
            explored.extend(run);
            Ok(Some(instance_verdict(outcome)))
        };
        let selected = combine_instances(count, &mut next)?
            .ok_or_else(|| fault("every-instance-was-decided"))?;
        match combined(selected, &totals) {
            Some(outcome) => Ok(outcome),
            None => holds(&explored, &totals, ctx),
        }
    }

    /// One instance of an HP-2 item: its first phase's finding, else its
    /// second phase's lasso, else the state constraint or search horizon
    /// that cut it.
    fn universal_instance<'x>(
        &'x self,
        instance: &'x [ParameterBinding],
        totals: &mut Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<InstanceRun<'x, 'a>, ModelCheckRefusal> {
        let horizon = self.request.max_depth;
        let cut = totals.boundary;
        let run = match self.explore(instance, horizon, totals, ctx)? {
            Ok(run) => run,
            Err(outcome) => return Ok((None, Some(outcome))),
        };
        if let Some((_, hit)) = self.first_phase(&run, totals, ctx)? {
            let outcome = Self::finding(hit, totals)?;
            return Ok((Some(run), Some(outcome)));
        }
        let outcome = match self.second_phase(&run, totals, ctx)? {
            Second::Lasso(counterexample) => Some(HyperOutcome::Violated {
                counterexample,
                stats: totals.stats(),
            }),
            Second::Stopped(outcome) => Some(outcome),
            Second::NoneFair if totals.boundary > cut => Some(Self::constraint_reached(totals)),
            Second::NoneFair => match horizon {
                Some(depth) if run.bounded => Some(HyperOutcome::BoundReached {
                    depth: widen(depth),
                    covers: BoundCovers::JointSteps,
                    stats: totals.stats(),
                }),
                _ => None,
            },
        };
        Ok((Some(run), outcome))
    }

    /// FR-174 "Outcomes": a run that found no violation but cut a successor at
    /// its state constraint proves nothing, since a cut state may hide one.
    fn constraint_reached(totals: &Totals) -> HyperOutcome {
        HyperOutcome::Reduction {
            cause: HyperReductionCause::ConstraintReached {
                boundary_states: totals.boundary,
            },
            stats: totals.stats(),
        }
    }

    /// The outcome of a first-phase finding.
    fn finding(hit: FirstHit, totals: &Totals) -> Result<HyperOutcome, ModelCheckRefusal> {
        Ok(match hit {
            FirstHit::Violated(counterexample) => HyperOutcome::Violated {
                counterexample,
                stats: totals.stats(),
            },
            FirstHit::Undecided(cause) => HyperOutcome::Undecided {
                cause,
                stats: totals.stats(),
            },
            FirstHit::Stopped(outcome) => outcome,
            FirstHit::Unstated => return Err(HyperRefusal::NoPartnerPath.into()),
        })
    }

    /// Decide an HP-3 item (FR-177), one instance at a time.
    fn decide_witness<'b>(
        &self,
        instances: &[Vec<ParameterBinding>],
        totals: Totals,
        ctx: &mut EvalContext<'b>,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        self.each_instance(
            instances,
            totals,
            |instance, totals, ctx| self.witness_instance(instance, totals, ctx),
            |explored, totals, ctx| self.clean(explored, totals, ctx),
            ctx,
        )
    }

    /// One instance of an HP-3 item: the first phase's undefined evaluations
    /// and refused `match`es, and the second phase's empty witness sets with
    /// a fair universal cycle, ranked together by the joint position they
    /// are at (ADR-023 HV-8). An undefined evaluation ranks before a refused
    /// `match` at one position, and a refused `match` before an empty
    /// witness set, which it may have dropped a member of.
    fn witness_instance<'x>(
        &'x self,
        instance: &'x [ParameterBinding],
        totals: &mut Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<InstanceRun<'x, 'a>, ModelCheckRefusal> {
        let horizon = self.request.max_depth;
        let run = match self.explore(instance, horizon, totals, ctx)? {
            Ok(run) => run,
            Err(outcome) => return Ok((None, Some(outcome))),
        };
        // The least (position, rank) so far.
        let mut best: Option<(usize, u8, Verdict)> = None;
        match self.first_phase(&run, totals, ctx)? {
            Some((depth, FirstHit::Violated(counterexample))) => {
                Self::offer(&mut best, depth, 0, Verdict::Violated(counterexample));
            }
            Some((_, FirstHit::Stopped(outcome))) => return Ok((Some(run), Some(outcome))),
            Some((depth, FirstHit::Undecided(cause))) => {
                Self::offer(&mut best, depth, 1, Verdict::Undecided(cause));
            }
            Some((depth, FirstHit::Unstated)) => {
                Self::offer(&mut best, depth, 0, Verdict::Unstated);
            }
            None => {}
        }
        match self.exhaustion(&run, totals, ctx)? {
            Exhausted::Lasso(counterexample, position) => {
                Self::offer(&mut best, position, 2, Verdict::Violated(counterexample));
            }
            Exhausted::NoneFair => {}
            Exhausted::Stopped(outcome) => return Ok((Some(run), Some(outcome))),
        }
        let outcome = match best {
            Some((_, _, Verdict::Violated(counterexample))) => Some(HyperOutcome::Violated {
                counterexample,
                stats: totals.stats(),
            }),
            Some((_, _, Verdict::Undecided(cause))) => Some(HyperOutcome::Undecided {
                cause,
                stats: totals.stats(),
            }),
            Some((_, _, Verdict::Unstated)) => return Err(HyperRefusal::NoPartnerPath.into()),
            None => match horizon {
                Some(depth) if run.bounded => Some(HyperOutcome::BoundReached {
                    depth: widen(depth),
                    covers: BoundCovers::ProductDepth,
                    stats: totals.stats(),
                }),
                _ => None,
            },
        };
        Ok((Some(run), outcome))
    }

    /// Keep `verdict` when it is at a strictly earlier (position, rank) than
    /// `best`.
    fn offer(best: &mut Option<(usize, u8, Verdict)>, position: usize, rank: u8, verdict: Verdict) {
        if best
            .as_ref()
            .is_none_or(|(known, known_rank, _)| (position, rank) < (*known, *known_rank))
        {
            *best = Some((position, rank, verdict));
        }
    }

    /// The fairness analysis of `model` within `within`; `Err(outcome)` is a
    /// cancelled run.
    fn analysed(
        &self,
        model: &FairModel,
        within: &BTreeSet<Vertex>,
        totals: &Totals,
    ) -> Result<Result<Vec<Analysis>, HyperOutcome>, ModelCheckRefusal> {
        match analyze(&model.graph, within, &model.constraints, self.cancel) {
            Ok(analyses) => Ok(Ok(analyses)),
            Err(FairnessError::Cancelled) => self.cancelled(totals).map(Err),
            Err(FairnessError::UnknownVertex { .. } | FairnessError::EmptyLoop) => {
                Err(fault("the-fairness-graph-is-built-from-retained-states"))
            }
        }
    }

    /// The retained edges of the canonical loop (ADR-018 CX-5) of the fair
    /// component `passing` from its vertex `entry`.
    fn loop_path<'g>(
        model: &FairModel,
        graph: &'g HyperGraph,
        passing: &Analysis,
        entry: Vertex,
    ) -> Result<Vec<&'g RetainedEdge<HyperTransition>>, ModelCheckRefusal> {
        let component: BTreeSet<Vertex> = passing.vertices().iter().copied().collect();
        let walk = model.greedy_loop(&component, passing.removed(), entry)?;
        model
            .loop_edges_with(&walk, |vertex| graph.id_at(vertex.index()))?
            .into_iter()
            .map(|(source, position)| {
                graph
                    .outgoing(source)
                    .nth(position)
                    .ok_or_else(|| fault("a-loop-edge-is-retained"))
            })
            .collect()
    }

    /// The second phase over one HP-3 instance (ADR-023 HC-2): among the
    /// states whose witness set is empty, which is absorbing, the first in
    /// discovery order from which a cycle that is fair for every universal
    /// variable is reachable. The universal lasso is the tree path to it, the
    /// shortest path on to the nearest state of a fair component and that
    /// component's canonical loop (ADR-018 CX-5), with its entry moved back
    /// while the lasso it describes does not change.
    fn exhaustion(
        &self,
        run: &Explored<'_, '_>,
        totals: &Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Exhausted, ModelCheckRefusal> {
        let graph = &run.graph;
        let mut empty = BTreeSet::new();
        for index in 0..graph.states().len() {
            let id = graph
                .id_at(index)
                .expect("exhaustion indices name retained states");
            if matches!(&run.state_at(id, ctx)?.property, Property::Witnesses(set) if set.is_empty())
            {
                empty.insert(id);
            }
        }
        if empty.is_empty() {
            return Ok(Exhausted::NoneFair);
        }
        let (base, constraints) = self.fair_graph(run)?;
        let model = FairModel {
            graph: base,
            constraints,
        };
        let within: BTreeSet<Vertex> = model
            .graph
            .vertices()
            .filter(|vertex| {
                graph
                    .id_at(vertex.index())
                    .is_some_and(|id| empty.contains(&id))
            })
            .collect();
        let analyses = match self.analysed(&model, &within, totals)? {
            Ok(analyses) => analyses,
            Err(outcome) => return Ok(Exhausted::Stopped(outcome)),
        };
        let fair: Vec<&Analysis> = Analysis::fair_in(&analyses).collect();
        let fair_states: BTreeSet<ProductStateId> = fair
            .iter()
            .flat_map(|analysis| analysis.vertices())
            .filter_map(|vertex| graph.id_at(vertex.index()))
            .collect();
        // The empty-`X` states from which a fair component is reachable, by
        // walking the empty part of the graph backwards.
        let mut before: BTreeMap<ProductStateId, Vec<ProductStateId>> = BTreeMap::new();
        for edge in graph.edges() {
            if empty.contains(&edge.source) {
                before.entry(edge.target).or_default().push(edge.source);
            }
        }
        let mut reaches = fair_states.clone();
        let mut queue: VecDeque<ProductStateId> = fair_states.iter().copied().collect();
        while let Some(state) = queue.pop_front() {
            for source in before.get(&state).into_iter().flatten() {
                if reaches.insert(*source) {
                    queue.push_back(*source);
                }
            }
        }
        let Some(first) = reaches.first().copied() else {
            return Ok(Exhausted::NoneFair);
        };
        // The nearest state of a fair component from `first`, by the
        // breadth-first order of the retained edges.
        let mut found_by: BTreeMap<ProductStateId, &RetainedEdge<HyperTransition>> =
            BTreeMap::new();
        let mut seen = BTreeSet::from([first]);
        let mut queue = VecDeque::from([first]);
        let mut entry = None;
        while let Some(state) = queue.pop_front() {
            if fair_states.contains(&state) {
                entry = Some(state);
                break;
            }
            for edge in graph.outgoing(state) {
                if seen.insert(edge.target) {
                    found_by.insert(edge.target, edge);
                    queue.push_back(edge.target);
                }
            }
        }
        let entry = entry.ok_or_else(|| fault("a-reaching-state-reaches-a-fair-component"))?;
        let mut connect = Vec::new();
        let mut cursor = entry;
        while let Some(edge) = found_by.get(&cursor) {
            connect.push(*edge);
            cursor = edge.source;
        }
        connect.reverse();
        let passing = fair
            .iter()
            .find(|analysis| {
                analysis
                    .vertices()
                    .iter()
                    .any(|vertex| graph.id_at(vertex.index()) == Some(entry))
            })
            .ok_or_else(|| fault("an-entry-lies-in-a-fair-component"))?;
        let vertex = passing
            .vertices()
            .iter()
            .copied()
            .find(|vertex| graph.id_at(vertex.index()) == Some(entry))
            .ok_or_else(|| fault("an-entry-is-a-vertex"))?;
        let loop_path = Self::loop_path(&model, graph, passing, vertex)?;
        let (root, mut stem) = tree_path(graph, first)
            .ok_or_else(|| fault("a-state-belongs-to-the-retained-graph"))?;
        stem.extend(connect);
        let mut path = stem.clone();
        path.extend(loop_path.iter().copied());
        // The joint position of the first state whose `X` is empty.
        let mut positions = vec![root];
        positions.extend(path.iter().map(|edge| edge.target));
        let position = positions
            .iter()
            .position(|id| empty.contains(id))
            .ok_or_else(|| fault("a-lasso-through-an-empty-set-has-one"))?;
        let mut entry_at = stem.len();
        let mut length = path.len();
        // The lasso is the same word when its last step repeats the stem's
        // last step from a universal state that equals the one that step left.
        while entry_at > 0 && entry_at < length {
            let (Some(last), Some(left)) = (path.get(length - 1), path.get(entry_at - 1)) else {
                return Err(fault("a-lasso-step-is-a-path-edge"));
            };
            let from_last = run.state_at(last.source, ctx)?;
            let from_left = run.state_at(left.source, ctx)?;
            let same = last.transition == left.transition
                && self.state_keys(&from_last, ctx)? == self.state_keys(&from_left, ctx)?;
            if !same {
                break;
            }
            entry_at -= 1;
            length -= 1;
        }
        let lifted = self.lift(run, root, &path[..length], ctx)?;
        let traces = self.traces(run, &lifted, None, None, false, ctx)?;
        let counterexample = HyperCounterexample {
            kind: HyperCounterexampleKind::WitnessExhausted {
                loop_entry: widen(entry_at),
                position: widen(position),
            },
            instance: Self::instance_of(run.instance),
            traces,
            trace_position: widen(position),
        };
        Ok(Exhausted::Lasso(Box::new(counterexample), position))
    }

    /// The outcome of an item no phase refuted or left undecided: vacuous
    /// when its non-empty `μ_U` is matched by no fair tuple of universal
    /// behaviours (ADR-023 HM-7), otherwise holding.
    fn clean(
        &self,
        explored: &[Explored<'_, '_>],
        totals: &Totals,
        ctx: &EvalContext<'_>,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        if fsl_semantics::source::has_universal_match(self.request.clause) {
            let mut matched = false;
            for run in explored {
                match self.fair_cycle(run)? {
                    Some(true) => {
                        matched = true;
                        break;
                    }
                    Some(false) => {}
                    None => return self.cancelled(totals),
                }
            }
            if !matched {
                return Ok(HyperOutcome::Undecided {
                    cause: UndecidedCause::VacuousMatch,
                    stats: totals.stats(),
                });
            }
        }
        let mut reductions = Vec::new();
        if self.symmetric {
            reductions.extend(explored.iter().map(|run| AppliedReduction::Symmetry {
                groups: self.keys.classes.clone(),
                orbit: self.orbit_of(run.instance),
                stabiliser: self.stabiliser_of(run.instance).classes,
            }));
        }
        if explored.iter().any(|run| run.reduced) {
            reductions.push(AppliedReduction::CopySwap {
                classes: self.copy.classes().to_vec(),
            });
        }
        if let Some(options) = self.request.fingerprint {
            return Ok(HyperOutcome::FingerprintComplete {
                fingerprint_bits: options.bits.get(),
                fingerprint_seed: options.seed.bytes(),
                fingerprint_key_inputs: totals.fingerprint_key_inputs,
                stats: totals.stats(),
            });
        }
        let reduced = !reductions.is_empty() || self.request.reductions.constraint.is_some();
        if !self.evidence_mode.is_checked() {
            return Ok(HyperOutcome::HoldsProductUnchecked {
                reductions: reduced.then_some(reductions),
                stats: totals.stats(),
            });
        }
        Ok(if !reduced {
            HyperOutcome::Holds {
                certificates: self.certificates(explored, ctx)?,
                stats: totals.stats(),
            }
        } else {
            HyperOutcome::HoldsReduced {
                certificates: self.certificates(explored, ctx)?,
                scope: HyperReducedScope::Product,
                reductions,
                stats: totals.stats(),
            }
        })
    }

    fn cancelled(&self, totals: &Totals) -> Result<HyperOutcome, ModelCheckRefusal> {
        match self.cancel.cause() {
            Some(source) => Ok(stopped(cancelled_stop(source), totals)),
            None => Err(fault("a-cancelled-run-has-a-cause")),
        }
    }

    /// HC-8: explore each distinct subject's reachable graph once under the
    /// request's limits. A subject that alone reaches a limit stops the item
    /// before any product is built.
    #[implements("FR-621-AC-37")]
    fn precheck(
        &self,
        totals: &mut Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<HyperOutcome>, ModelCheckRefusal> {
        let limits = self.request.limits.limits;
        for system in &self.systems {
            let watched = Watched {
                system,
                stop: Cell::new(None),
            };
            // Each subject state is charged to the item's retained-bytes
            // allowance before the graph stores it (FR-255-AC-43).
            let mut accounting = self.accounting.as_ref().map(RefCell::borrow_mut);
            let exploration = retain_reduced_admitting_with_accounting(
                &watched,
                Reduction {
                    group: &SymmetryGroup::default(),
                    ample: None,
                },
                RetainConfig {
                    limits,
                    identity: IdentityLimits::default(),
                    max_depth: None,
                    fingerprint: self.request.fingerprint,
                    spill_memory_ceiling_bytes: self.spill,
                },
                || self.cancel.poll() && self.cancel.cause().is_some(),
                |_: &_, key_len: usize| self.admit(key_len),
                accounting.as_mut().map(|capture| &mut ***capture),
                ctx,
            )
            .map_err(|error| error.model_refusal(IdentityLimits::default()))?;
            totals.fingerprint_key_inputs = totals
                .fingerprint_key_inputs
                .saturating_add(exploration.fingerprint_key_inputs);
            match exploration.outcome {
                Outcome::Exhaustive(_) => {}
                Outcome::Bounded { limit, .. } => {
                    let (limit, value) = match limit {
                        Limit::States(_) => (ModelCheckLimit::MaxStates, widen(limits.max_states)),
                        Limit::Transitions(_) => (
                            ModelCheckLimit::MaxTransitions,
                            widen(limits.max_transitions),
                        ),
                    };
                    return Ok(Some(exhausted(limit, value, totals)));
                }
                Outcome::Cancelled { .. } => return self.cancelled(totals).map(Some),
                Outcome::Stopped { .. } => {
                    let ending = match (self.retain_stop.borrow_mut().take(), watched.stop.take()) {
                        (Some(ending), _) => ending,
                        (None, Some(stop)) => self.expansion_ending(None, stop, ctx)?,
                        (None, None) => {
                            return Err(fault("a-stopped-expansion-recorded-its-stop"));
                        }
                    };
                    return ending
                        .stopped_outcome(totals, ctx, "a-stop-is-an-ending-that-stops")
                        .map(Some);
                }
                Outcome::BoundReached { .. } => {
                    return Err(fault("the-precheck-sets-no-horizon"));
                }
            }
        }
        Ok(None)
    }

    /// The ending a component's expansion stop settles; `component` is the
    /// stopped component, `None` when it is a subject's own exploration.
    fn expansion_ending(
        &self,
        component: Option<usize>,
        stop: ExpansionFailure,
        ctx: &EvalContext<'_>,
    ) -> Result<Ending, ModelCheckRefusal> {
        let subject = component
            .and_then(|component| self.slots.get(component).copied())
            .unwrap_or(0);
        let max_candidates = self.request.subjects.get(subject).map_or(0, |subject| {
            subject.simulation.limits.expansion.max_candidates
        });
        let stop = super::check::expansion_stopped(stop, ctx, max_candidates)?
            .ok_or_else(|| fault("model-expansion-invariant"))?;
        Ok(Ending::Stopped(stop))
    }

    /// The ending a product's recorded halt settles.
    fn halt_ending(
        &self,
        halt: HyperProductHalt,
        ctx: &EvalContext<'_>,
    ) -> Result<Ending, ModelCheckRefusal> {
        Ok(match halt {
            HyperProductHalt::Expansion { component, stop } => {
                self.expansion_ending(Some(component), stop, ctx)?
            }
            HyperProductHalt::Stopped(stop)
            | HyperProductHalt::Atom(fsl_eval::model_subject::AtomStop::Stopped(stop)) => {
                Ending::Stopped(stop)
            }
            HyperProductHalt::WitnessSet(count) => {
                Ending::Stopped(ModelCheckLimit::MaxWitnessSet.stop_record(
                    self.request.limits.max_witness_set,
                    Some(StopNeeded {
                        amount: Needed::Exact(count),
                        unit: StopUnit::Count,
                    }),
                ))
            }
            HyperProductHalt::Cancelled(source) => Ending::Stopped(cancelled_stop(source)),
            HyperProductHalt::ConstraintFamilyIncomplete(cause) => {
                Ending::Incomplete(IncompleteCause::FamilySemanticIncomplete(cause))
            }
            HyperProductHalt::Automaton(limit) => {
                Ending::Stopped(ModelCheckLimit::MaxAutomatonStates.stop_record(limit, None))
            }
            HyperProductHalt::AutomatonKey(error) => {
                return Err(HyperRefusal::Automaton(error).into())
            }
            HyperProductHalt::ConstraintUndefined(cause) => {
                return Err(HyperRefusal::ConstraintUndefined { cause }.into());
            }
            HyperProductHalt::Atom(stop) => return Err(atom_halt(stop, ctx)),
            HyperProductHalt::Encoding(refusal) => {
                return Err(ModelCheckRefusal::Encoding(refusal))
            }
            HyperProductHalt::Fault(internal) => return Err(ModelCheckRefusal::Fault(internal)),
        })
    }

    /// The product of `instance`, with its initial states read. `Err(outcome)`
    /// is a run that ended before it had a graph to explore.
    fn build<'x>(
        &'x self,
        instance: &'x [ParameterBinding],
        totals: &Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Built<'x, 'a>, HyperOutcome>, ModelCheckRefusal> {
        let clause = self.request.clause;
        let evaluator_clause = self.request.evaluator_clause;
        let limits = &self.request.limits;
        let systems = self.slots.iter().map(|slot| &self.systems[*slot]).collect();
        let built = if self.projected {
            ProjectedProduct::new(
                ProjectedInputs {
                    systems,
                    instance,
                    body: evaluator_clause.formula(),
                    profile: evaluator_clause.profile(),
                    align_skip: evaluator_clause.align_skip(),
                    letters: self.request.letters,
                    matcher: fsl_semantics::source::has_universal_match(clause)
                        .then_some(self.request.matcher),
                    max_automaton_states: limits.max_automaton_states,
                },
                ctx,
            )
            .map(Built::Projected)
        } else if self.witness {
            WitnessProduct::new(
                WitnessInputs {
                    systems,
                    universal: fsl_semantics::source::hyper_universals(clause),
                    instance,
                    body: evaluator_clause.formula(),
                    profile: evaluator_clause.profile(),
                    letters: self.request.letters,
                    universal_match: fsl_semantics::source::has_universal_match(clause)
                        .then_some(self.request.matcher),
                    existential_match: fsl_semantics::source::has_existential_match(clause)
                        .then_some(self.request.matcher),
                    max_automaton_states: limits.max_automaton_states,
                    max_witness_set: limits.max_witness_set,
                },
                ctx,
            )
            .map(Built::Witness)
        } else {
            HyperProduct::new(
                HyperInputs {
                    systems,
                    instance,
                    body: evaluator_clause.formula(),
                    profile: evaluator_clause.profile(),
                    sense: BodySense::Negated,
                    letters: self.request.letters,
                    matcher: fsl_semantics::source::has_universal_match(clause)
                        .then_some(self.request.matcher),
                    max_automaton_states: limits.max_automaton_states,
                    key_generators: reduce::generators(&self.stabiliser_of(instance))
                        .into_iter()
                        .map(|(_, generator)| generator)
                        .collect(),
                    constraint: self.request.reductions.constraint.as_deref(),
                    copy_swap: (!self.group.is_trivial()).then(|| CopySwapInputs {
                        variables: clause
                            .quantifiers()
                            .iter()
                            .map(|quantifier| quantifier.variable())
                            .collect(),
                        group: &self.copy,
                    }),
                },
                ctx,
            )
            .map(Built::Universal)
        };
        let mut built = match built {
            Ok(built) => built,
            Err(AutomatonError::StateLimit { limit }) => {
                return Ok(Err(exhausted(
                    ModelCheckLimit::MaxAutomatonStates,
                    limit,
                    totals,
                )));
            }
            Err(AutomatonError::Cancelled(source)) => {
                return Ok(Err(stopped(cancelled_stop(source), totals)));
            }
            Err(other) => return Err(HyperRefusal::Automaton(other).into()),
        };
        let started = match &mut built {
            Built::Universal(product) => product.start(ctx),
            Built::Witness(product) => product.start(ctx),
            Built::Projected(product) => product.start(ctx),
        };
        if started.is_err() {
            return self.halted(&built, totals, ctx).map(Err);
        }
        Ok(Ok(built))
    }

    /// The retained graph of `product` under the limits `totals` leave.
    #[implements("FR-126-AC-34")]
    #[implements("FR-621-AC-37")]
    fn retained<P>(
        &self,
        product: &P,
        group: &SymmetryGroup,
        cap: Option<usize>,
        totals: &Totals,
        take_halt: impl FnOnce() -> Option<HyperProductHalt>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        GraphExploration<HyperState, HyperTransition, HyperFinding, HyperReconstruction>,
        ModelCheckRefusal,
    >
    where
        P: RetainedTransitionSystem<
            State = HyperState,
            TransitionId = HyperTransition,
            Finding = HyperFinding,
            Reconstruction = HyperReconstruction,
        >,
    {
        let identity = IdentityLimits::default();
        let mut accounting = self.accounting.as_ref().map(RefCell::borrow_mut);
        let retained = retain_reduced_admitting_with_accounting(
            product,
            Reduction { group, ample: None },
            RetainConfig {
                limits: totals.remaining(self.request.limits.limits),
                identity,
                max_depth: cap,
                fingerprint: self.request.fingerprint,
                spill_memory_ceiling_bytes: self.spill,
            },
            || self.cancel.poll() && self.cancel.cause().is_some(),
            |_: &HyperState, key_len: usize| self.admit(key_len),
            accounting.as_mut().map(|capture| &mut ***capture),
            ctx,
        );
        match retained {
            Ok(graph) => Ok(graph),
            Err(error) => match take_halt() {
                Some(HyperProductHalt::AutomatonKey(error)) => {
                    Err(HyperRefusal::Automaton(error).into())
                }
                _ => Err(error.model_refusal(IdentityLimits::default())),
            },
        }
    }

    /// Charge a product state to the item's `analysis.retained_bytes` before
    /// the graph stores it: the fixed entry overhead and its key, as the graph
    /// and the index each hold it (FR-255 "Retained bytes").
    #[implements("FR-255-AC-43")]
    fn admit(&self, key_len: usize) -> Result<(), CatalogCode> {
        let bytes = widen(key_len)
            .saturating_mul(2)
            .saturating_add(EN1_STATE_OVERHEAD_BYTES);
        let ending = match self.retained.charge(Setting::AnalysisRetainedBytes, bytes) {
            Ok(()) => return Ok(()),
            Err(BudgetStop::Limit(limit)) => Ending::Stopped(
                ModelCheckLimit::AnalysisRetainedBytes.stop_record(limit.configured_bound(), None),
            ),
            Err(BudgetStop::Cancelled(source)) => Ending::Stopped(cancelled_stop(source)),
            // The admission hook has no route context: the kernel stop is
            // kept as it is and recorded when the run's ending is settled.
            Err(BudgetStop::Kernel(stop)) => Ending::Halted(stop),
            Err(BudgetStop::NotHeld(_)) => Ending::Incomplete(IncompleteCause::ResourceExhausted),
        };
        let mut slot = self.retain_stop.borrow_mut();
        if slot.is_none() {
            *slot = Some(ending);
        }
        Err(RETAINED_STOP)
    }

    /// The stabiliser of the keys `instance` binds in the selected key
    /// symmetry (FR-151 "Instances"): the group its product runs under.
    fn stabiliser_of(&self, instance: &[ParameterBinding]) -> SymmetryGroup {
        // A bound key names one object in every population that holds it, so
        // it is fixed in each class that lists it.
        instance.iter().fold(self.keys.clone(), |group, binding| {
            self.keys
                .classes
                .iter()
                .filter(|class| class.keys.contains(&binding.instance.key))
                .fold(group, |group, class| {
                    group.stabiliser(&class.population, &binding.instance.key)
                })
        })
    }

    /// The keys `instance` stands for: its orbit under the selected key
    /// symmetry when the clause has one object parameter, the keys it binds
    /// otherwise, and none for a clause with no object parameter.
    fn orbit_of(&self, instance: &[ParameterBinding]) -> Vec<String> {
        match instance {
            [binding] => self
                .keys
                .class_of(&binding.instance.population, &binding.instance.key)
                .map_or_else(
                    || vec![binding.instance.key.clone()],
                    |class| admitted_class(class, &self.admitted),
                ),
            bound => bound
                .iter()
                .map(|binding| binding.instance.key.clone())
                .collect(),
        }
    }

    /// The group `product` canonicalises under: the clause's copy classes when
    /// it swaps them, and the stabiliser of the keys `instance` binds in the
    /// selected key symmetry. Only an HP-2 product takes the latter.
    fn reduced_by(&self, product: &Built<'_, '_>, instance: &[ParameterBinding]) -> SymmetryGroup {
        let mut classes = Vec::new();
        if product.swaps_copies() {
            classes.extend(self.group.classes.iter().cloned());
        }
        if matches!(product, Built::Universal(_)) {
            classes.extend(self.stabiliser_of(instance).classes);
        }
        SymmetryGroup { classes }
    }

    /// Explore `instance`'s product. `Err(outcome)` is a run that ended
    /// before it had a graph to examine.
    #[implements("FR-621-AC-37")]
    fn explore<'x>(
        &'x self,
        instance: &'x [ParameterBinding],
        cap: Option<usize>,
        totals: &mut Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Explored<'x, 'a>, HyperOutcome>, ModelCheckRefusal> {
        let product = match self.build(instance, totals, ctx)? {
            Ok(product) => product,
            Err(outcome) => return Ok(Err(outcome)),
        };
        let spent = self.request.limits.limits;
        let reduced = product.swaps_copies() && !self.group.is_trivial();
        let group = self.reduced_by(&product, instance);
        if !group.is_trivial() {
            if let Some(used) = self.used_reductions {
                used.set(true);
            }
        }
        let exploration = match &product {
            Built::Universal(product) => {
                self.retained(product, &group, cap, totals, || product.take_halt(), ctx)?
            }
            Built::Witness(product) => {
                self.retained(product, &group, cap, totals, || product.take_halt(), ctx)?
            }
            Built::Projected(product) => {
                self.retained(product, &group, cap, totals, || product.take_halt(), ctx)?
            }
        };
        let transitions = match &exploration.outcome {
            Outcome::Exhaustive(stats) => stats.transitions,
            Outcome::BoundReached { stats, .. }
            | Outcome::Bounded { stats, .. }
            | Outcome::Cancelled { stats, .. }
            | Outcome::Stopped { stats, .. } => stats.transitions,
        };
        totals.add(
            &exploration.graph,
            transitions,
            widen(product.automaton().reached_states()),
            exploration.fingerprint_key_inputs,
        );
        totals.boundary = totals.boundary.saturating_add(product.boundary_states());
        let ending = match &exploration.outcome {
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
            Outcome::Cancelled { .. } => match self.cancel.cause() {
                Some(source) => Ending::Stopped(cancelled_stop(source)),
                None => return Err(fault("a-cancelled-run-has-a-cause")),
            },
            Outcome::Stopped { .. } => match self.retain_stop.borrow_mut().take() {
                Some(ending) => ending,
                None => match product.take_halt() {
                    Some(halt) => self.halt_ending(halt, ctx)?,
                    None => return Err(fault("a-stopped-expansion-recorded-its-halt")),
                },
            },
            // The horizon is the ranking cap's or the request's: the instance
            // is explored as far as it can still win or be asked for.
            Outcome::BoundReached { .. } if cap.is_some() => Ending::Complete,
            Outcome::BoundReached { .. } => {
                return Err(fault("the-product-sets-no-horizon-without-a-cap"));
            }
        };
        match ending.settle(ctx)? {
            Ending::Stopped(stop) => return Ok(Err(stopped(stop, totals))),
            Ending::Incomplete(cause) => {
                return Ok(Err(HyperOutcome::Incomplete {
                    cause,
                    stats: totals.stats(),
                }))
            }
            Ending::Complete | Ending::Halted(_) => {}
        }
        Ok(Ok(Explored {
            instance,
            product,
            graph: exploration.graph,
            reduced,
            bounded: matches!(exploration.outcome, Outcome::BoundReached { .. }),
        }))
    }

    /// The outcome of a product that halted before it had a graph.
    fn halted(
        &self,
        product: &Built<'_, '_>,
        totals: &Totals,
        ctx: &EvalContext<'_>,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        match product.take_halt() {
            Some(halt) => self.halt_ending(halt, ctx)?.stopped_outcome(
                totals,
                ctx,
                "a-halted-start-is-a-stop",
            ),
            None => Err(fault("a-halted-start-recorded-its-halt")),
        }
    }

    /// The first phase over one instance: the first state in discovery order
    /// whose letter is undefined, or whose expansion found an undefined
    /// `μ_U` or contract, ends the run; failing that, a refused one leaves it
    /// undecided. The finding comes with the depth it was at.
    #[implements("FR-177-AC-7")]
    fn first_phase(
        &self,
        run: &Explored<'_, '_>,
        totals: &Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<(usize, FirstHit)>, ModelCheckRefusal> {
        // The candidates rank by depth, an undefined evaluation before a
        // refused one at one depth, then by discovery order: the first state
        // in discovery order, and within it the first finding, wins a tie.
        let mut best: Option<(usize, u8, Candidate)> = None;
        let mut offer = |depth: usize, rank: u8, candidate: Candidate| {
            if best
                .as_ref()
                .is_none_or(|(known, known_rank, _)| (depth, rank) < (*known, *known_rank))
            {
                best = Some((depth, rank, candidate));
            }
        };
        for (index, state) in run.graph.states().iter().enumerate() {
            let id = run
                .graph
                .id_at(index)
                .expect("candidate indices name retained states");
            let rebuilt = run.state_at(id, ctx)?;
            match &rebuilt.property {
                Property::Undefined {
                    atom,
                    cause,
                    partner,
                } => offer(
                    state.depth,
                    0,
                    Candidate::Found(
                        id,
                        Found::Atom {
                            atom: FormulaNodeId::from_arena_index(atom.index()),
                            cause: cause.clone(),
                            partner: partner.clone(),
                        },
                    ),
                ),
                Property::MatchUndefined { conjunct, cause } => offer(
                    state.depth,
                    0,
                    Candidate::Found(
                        id,
                        Found::MatchAt {
                            conjunct: *conjunct,
                            cause: cause.clone(),
                        },
                    ),
                ),
                Property::Rejected => offer(state.depth, 0, Candidate::Rejected(id)),
                Property::After(_) | Property::Dead | Property::Witnesses(_) => {}
            }
            let mut refused = None;
            for finding in &state.findings {
                match finding {
                    HyperFinding::Contract { component, finding } => {
                        match guard_stop(std::slice::from_ref(finding)) {
                            Some(GuardStop::Undefined(GuardSite::Contract(undefined))) => offer(
                                state.depth,
                                0,
                                Candidate::Found(
                                    id,
                                    Found::Contract {
                                        component: *component,
                                        clause: undefined.clause,
                                        guard_of: undefined.guard_of,
                                        cause: undefined.cause,
                                    },
                                ),
                            ),
                            Some(GuardStop::Undefined(GuardSite::Protocol { .. })) => {
                                return Err(fault("a-model-expansion-has-no-protocol-finding"));
                            }
                            Some(GuardStop::Refused) => sooner(
                                &mut refused,
                                state.depth,
                                UndecidedCause::UndecidedSuccessor,
                            ),
                            None => {}
                        }
                    }
                    HyperFinding::MatchUndefined {
                        step,
                        posts,
                        conjunct,
                        cause,
                    } => offer(
                        state.depth.saturating_add(1),
                        0,
                        Candidate::Found(
                            id,
                            Found::Match {
                                step: step.clone(),
                                posts: posts.clone(),
                                conjunct: *conjunct,
                                cause: cause.clone(),
                            },
                        ),
                    ),
                    HyperFinding::ExistentialMatchUndefined {
                        step,
                        posts,
                        conjunct,
                        cause,
                        partner,
                    } => offer(
                        state.depth.saturating_add(1),
                        0,
                        Candidate::Found(
                            id,
                            Found::Existential {
                                step: step.clone(),
                                posts: posts.clone(),
                                conjunct: *conjunct,
                                cause: cause.clone(),
                                partner: partner.clone(),
                            },
                        ),
                    ),
                    HyperFinding::MatchRefused => {
                        sooner(
                            &mut refused,
                            state.depth.saturating_add(1),
                            UndecidedCause::MatchUndetermined,
                        );
                    }
                    HyperFinding::MemberUndefined { .. } | HyperFinding::MemberContract => {
                        for (depth, rank, candidate) in member_contract_candidates(
                            id,
                            state.depth,
                            std::slice::from_ref(finding),
                        ) {
                            if rank == 0 {
                                offer(depth, rank, candidate);
                            } else if let Candidate::Refused(cause) = candidate {
                                sooner(&mut refused, depth, cause);
                            }
                        }
                    }
                    HyperFinding::Enabled { .. } => {}
                }
            }
            if let Some((depth, cause)) = refused {
                offer(depth, 1, Candidate::Refused(cause));
            }
        }
        Ok(match best {
            None => None,
            Some((depth, _, candidate @ Candidate::Refused(_))) => {
                finalize_refused_candidate(depth, candidate)
            }
            Some((depth, _, Candidate::Rejected(id))) => {
                let hit = match self.confirmed_rejection(run, id, totals, ctx)? {
                    Ok(()) => {
                        FirstHit::Violated(Box::new(self.projected_counterexample(run, id, ctx)?))
                    }
                    Err(outcome) => FirstHit::Stopped(outcome),
                };
                Some((depth, hit))
            }
            Some((depth, _, Candidate::Found(id, found))) => {
                match self.undefined_counterexample(run, id, found, ctx) {
                    Ok(counterexample) => {
                        Some((depth, FirstHit::Violated(Box::new(counterexample))))
                    }
                    Err(ModelCheckRefusal::Hyper(HyperRefusal::NoPartnerPath)) => {
                        Some((depth, FirstHit::Unstated))
                    }
                    Err(other) => return Err(other),
                }
            }
        })
    }

    /// The state key of each component of `state`, in quantifier order.
    fn state_keys(
        &self,
        state: &HyperState,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<fsl_eval::simulation::StateKey>, ModelCheckRefusal> {
        self.slots
            .iter()
            .zip(&state.components)
            .map(|(slot, component)| {
                self.systems[*slot]
                    .state_key(component, IdentityLimits::default(), ctx)
                    .map(|(bytes, _)| fsl_eval::simulation::StateKey::from_canonical_bytes(bytes))
                    .map_err(super::check::key_refusal)
            })
            .collect()
    }

    /// The trace variables with their aliases, in quantifier order.
    fn variables(&self) -> Vec<(String, String)> {
        self.request
            .clause
            .quantifiers()
            .iter()
            .map(|quantifier| {
                (
                    quantifier.variable().to_owned(),
                    quantifier.model_alias().to_owned(),
                )
            })
            .collect()
    }

    /// The instance a counterexample names: each parameter and its key.
    fn instance_of(instance: &[ParameterBinding]) -> Vec<(String, String)> {
        instance
            .iter()
            .map(|binding| (binding.parameter.clone(), binding.instance.key.clone()))
            .collect()
    }

    /// One trace per variable: the lifted path from its root, then the joint
    /// step `last` when there is one. An HP-3 clause's existential variables
    /// take theirs from `partner`; without one the traces are the universal
    /// variables' alone. A component that does not move in a step has no step
    /// in it, and a `marked` trace (HP-6) marks each of its steps skipped or
    /// visible.
    #[implements("FR-262-AC-14")]
    fn traces(
        &self,
        run: &Explored<'_, '_>,
        lifted: &Lifted,
        last: Option<(&HyperTransition, &[fsl_eval::simulation::StateKey])>,
        partner: Option<&PartnerPath<'_>>,
        marked: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<HyperTrace>, ModelCheckRefusal> {
        let root_state = lifted
            .states
            .first()
            .ok_or_else(|| fault("a-lifted-path-starts-at-a-state"))?;
        let universals = fsl_semantics::source::hyper_universals(self.request.clause);
        let count = if partner.is_some() {
            self.slots.len()
        } else {
            universals
        };
        let mut traces = Vec::with_capacity(count);
        for (component, (variable, alias)) in self.variables().into_iter().take(count).enumerate() {
            let (initial, steps, marks) = if component < universals {
                let system = &self.systems[self.slots[component]];
                let start = system
                    .state_key(
                        &root_state.components[component],
                        IdentityLimits::default(),
                        ctx,
                    )
                    .map_err(super::check::key_refusal)?
                    .0;
                let mut initial = None;
                for (index, state) in system
                    .try_initial(ctx)
                    .map_err(ModelCheckRefusal::StateUnobservable)?
                    .iter()
                    .enumerate()
                {
                    // A stop while keying an initial state stays a stop.
                    let (bytes, _) = system
                        .state_key(state, IdentityLimits::default(), ctx)
                        .map_err(super::check::key_refusal)?;
                    if bytes == start {
                        initial = Some(index);
                        break;
                    }
                }
                let initial = initial
                    .and_then(|index| u32::try_from(index).ok())
                    .ok_or_else(|| fault("a-root-component-is-an-initial-state"))?;
                let mut steps = Vec::with_capacity(lifted.steps.len() + 1);
                let mut marks = Vec::new();
                for (transition, posts) in &lifted.steps {
                    if let Some(step) = hyper_step(transition, posts, component)? {
                        steps.push(step);
                        if marked {
                            marks.push(Self::mark(run, component, transition));
                        }
                    }
                }
                if let Some((transition, posts)) = last {
                    if let Some(step) = hyper_step(transition, posts, component)? {
                        steps.push(step);
                        if marked {
                            marks.push(Self::mark(run, component, transition));
                        }
                    }
                }
                (initial, steps, marks)
            } else {
                let path = partner.ok_or_else(|| fault("an-existential-trace-has-a-partner"))?;
                let (initial, steps) = self.partner_trace(path, component - universals)?;
                (initial, steps, Vec::new())
            };
            traces.push(HyperTrace {
                variable,
                alias,
                initial,
                steps,
                results: Vec::new(),
                marks,
            });
        }
        Ok(traces)
    }

    /// The existential variable `offset`'s initial index and steps along
    /// `path`.
    fn partner_trace(
        &self,
        path: &PartnerPath<'_>,
        offset: usize,
    ) -> Result<(u32, Vec<HyperStep>), ModelCheckRefusal> {
        let (indices, moves) = path.partner.path();
        let initial = indices
            .get(offset)
            .copied()
            .ok_or_else(|| fault("a-partner-has-an-initial-index-per-variable"))?;
        let mut steps = Vec::with_capacity(moves.len() + 1);
        for (taken, posts) in moves.into_iter().chain(path.last) {
            let (step, post) = taken
                .get(offset)
                .zip(posts.get(offset))
                .ok_or_else(|| fault("a-partner-step-has-a-component-per-variable"))?;
            steps.push(
                component_step(step, post.clone())
                    .ok_or_else(|| fault("a-partner-component-moves-in-lockstep"))?,
            );
        }
        Ok((initial, steps))
    }

    /// The partner of the first member of `state`'s witness set, which the
    /// existential paths of an undefined evaluation on the universal side
    /// follow.
    ///
    /// # Errors
    ///
    /// [`HyperRefusal::NoPartnerPath`] when the set is empty.
    fn first_partner(state: &HyperState) -> Result<Rc<Partner>, ModelCheckRefusal> {
        match &state.property {
            Property::Witnesses(set) => set
                .members()
                .first()
                .map(|member| Rc::clone(member.partner()))
                .ok_or_else(|| HyperRefusal::NoPartnerPath.into()),
            _ => Err(fault("a-witness-state-holds-a-witness-set")),
        }
    }

    /// The undefined-evaluation counterexample for `found` at `at` (ADR-023
    /// HV-8): the tree path to `at` for every trace variable, then the joint
    /// step a `μ` finding names. An HP-3 clause's existential variables follow
    /// the partner of the member the evaluation was made on.
    fn undefined_counterexample(
        &self,
        run: &Explored<'_, '_>,
        at: ProductStateId,
        found: Found,
        ctx: &mut EvalContext<'_>,
    ) -> Result<HyperCounterexample, ModelCheckRefusal> {
        let (root, path) = tree_path(&run.graph, at)
            .ok_or_else(|| fault("a-state-belongs-to-the-retained-graph"))?;
        let lifted = self.lift(run, root, &path, ctx)?;
        // The stored state the finding was made at, as the concrete tuple of
        // the lifted path (FR-174): its components, and what the finding says
        // of them, are read through the positions the path composes to.
        let state = lifted
            .states
            .last()
            .ok_or_else(|| fault("a-finding-is-at-a-lifted-state"))?;
        let positions = lifted.positions.as_slice();
        let stem = self.position_of(run, &path);
        let variables = self.variables();
        let universals = fsl_semantics::source::hyper_universals(self.request.clause);
        let mut partner: Option<Rc<Partner>> = None;
        let mut partner_last = None;
        let (position, state_keys, named, locus, transition, cause, last) = match found {
            Found::Atom {
                atom,
                cause,
                partner: read,
            } => {
                let evaluator_atom = EvaluatorFormulaNodeId::from_arena_index(atom.index());
                let atom = match &run.product {
                    Built::Universal(product) => product.concrete_atom(evaluator_atom, positions),
                    Built::Witness(_) | Built::Projected(_) => Some(evaluator_atom),
                }
                .ok_or_else(|| fault("a-copy-permutation-is-an-element-of-the-copy-group"))?;
                let mut keys = self.state_keys(state, ctx)?;
                if let Some(read) = &read {
                    keys.extend_from_slice(read.state_keys());
                }
                partner = read;
                (
                    stem,
                    keys,
                    variables,
                    HyperLocus::Atom(FormulaNodeId::from_arena_index(atom.index())),
                    None,
                    cause,
                    None,
                )
            }
            Found::Match {
                step,
                posts,
                conjunct,
                cause,
            } => {
                let step = HyperTransition(through(&step.0, positions));
                // Under a key symmetry the step and its post-states are the
                // stored state's: rename them to the concrete state's.
                let (step, posts) = if lifted.renaming.is_identity() {
                    (step, through(&posts, positions))
                } else {
                    let step = self.renamed_step(&step, &lifted.renaming, ctx)?;
                    let posts = self.concrete_posts(state, &step, ctx)?;
                    (step, posts)
                };
                // An HP-3 clause's existential paths end at the pre-state, the
                // first member's, and the evaluation names every variable
                // with its state there (FSpec FR-400's reader rule).
                let mut keys = posts.clone();
                if self.witness {
                    let first = Self::first_partner(state)?;
                    keys.extend_from_slice(first.state_keys());
                    partner = Some(first);
                }
                (
                    stem.saturating_add(1),
                    keys,
                    variables,
                    HyperLocus::Match { conjunct },
                    None,
                    cause,
                    Some((step, posts)),
                )
            }
            Found::Existential {
                step,
                posts,
                conjunct,
                cause,
                partner: read,
            } => {
                let (universal, existential) = step.0.split_at(universals.min(step.0.len()));
                let (universal_posts, existential_posts) =
                    posts.split_at(universals.min(posts.len()));
                partner_last = Some((existential.to_vec(), existential_posts.to_vec()));
                partner = Some(read);
                let last = Some((
                    HyperTransition(universal.to_vec()),
                    universal_posts.to_vec(),
                ));
                (
                    stem.saturating_add(1),
                    posts,
                    variables,
                    HyperLocus::ExistentialMatch { conjunct },
                    None,
                    cause,
                    last,
                )
            }
            Found::MatchAt { conjunct, cause } => (
                stem,
                self.state_keys(state, ctx)?,
                variables,
                HyperLocus::Match { conjunct },
                None,
                cause,
                None,
            ),
            Found::MemberContract {
                component,
                contract,
                partner: member,
            } => {
                let slot = component
                    .checked_sub(universals)
                    .ok_or_else(|| fault("a-member-contract-is-of-an-existential-component"))?;
                let state_key = member
                    .state_keys()
                    .get(slot)
                    .cloned()
                    .ok_or_else(|| fault("a-member-names-its-component-state"))?;
                let named = variables
                    .get(component)
                    .cloned()
                    .ok_or_else(|| fault("a-contract-finding-names-a-variable"))?;
                partner = Some(member);
                (
                    stem,
                    vec![state_key],
                    vec![named],
                    HyperLocus::Contract(contract.clause),
                    contract.guard_of,
                    contract.cause,
                    None,
                )
            }
            Found::Contract {
                component,
                clause,
                guard_of,
                cause,
            } => {
                if self.witness {
                    partner = Some(Self::first_partner(state)?);
                }
                // The component the finding was made at, as the concrete
                // tuple's variable.
                let component = positions
                    .iter()
                    .position(|stored| *stored == component)
                    .ok_or_else(|| fault("a-lifted-path-holds-every-component"))?;
                let state_keys = self.state_keys(state, ctx)?;
                let state_key = state_keys
                    .get(component)
                    .cloned()
                    .ok_or_else(|| fault("a-contract-finding-names-a-component"))?;
                let named = variables
                    .get(component)
                    .cloned()
                    .ok_or_else(|| fault("a-contract-finding-names-a-variable"))?;
                let guard_of = guard_of
                    .map(|guard| {
                        self.system_of(component)?
                            .permute_transition(
                                &guard,
                                &lifted.renaming,
                                ctx.bounds(),
                                ctx.builder(),
                            )
                            .map_err(|stop| {
                                lift::permute_refusal(stop, "a-key-renaming-permutes-a-transition")
                            })
                    })
                    .transpose()?;
                (
                    stem,
                    vec![state_key],
                    vec![named],
                    HyperLocus::Contract(clause),
                    guard_of,
                    cause,
                    None,
                )
            }
        };
        let path_of = partner.as_deref().map(|partner| PartnerPath {
            partner,
            last: partner_last.as_ref().map(
                |(steps, posts): &(Vec<ComponentStep>, Vec<fsl_eval::simulation::StateKey>)| {
                    (steps.as_slice(), posts.as_slice())
                },
            ),
        });
        let traces = self.traces(
            run,
            &lifted,
            last.as_ref().map(|(step, posts)| (step, posts.as_slice())),
            path_of.as_ref(),
            false,
            ctx,
        )?;
        Ok(HyperCounterexample {
            kind: HyperCounterexampleKind::Undefined(HyperUndefined {
                position,
                state_keys,
                variables: named,
                locus,
                transition,
                cause,
            }),
            instance: Self::instance_of(run.instance),
            traces,
            trace_position: position,
        })
    }

    /// The fairness graph of `run` with no acceptance set, and the clause's
    /// constraints scoped to their own variables (HC-4).
    fn fair_graph(
        &self,
        run: &Explored<'_, '_>,
    ) -> Result<(Graph, Vec<Constraint>), ModelCheckRefusal> {
        let graph = &run.graph;
        let joints: BTreeSet<&HyperTransition> = graph
            .edges()
            .iter()
            .filter_map(|edge| graph.transition(edge))
            .collect();
        let joint_ids: BTreeMap<&HyperTransition, Identity> = joints
            .iter()
            .enumerate()
            .map(|(index, joint)| (*joint, Identity::new(widen(index))))
            .collect();
        let mut enabled_at: BTreeSet<(usize, &ModelTransition)> = BTreeSet::new();
        for state in graph.states() {
            for finding in &state.findings {
                if let HyperFinding::Enabled {
                    component,
                    transitions,
                } = finding
                {
                    enabled_at.extend(transitions.iter().map(|t| (*component, t)));
                }
            }
        }
        // The identities a vertex enables are a space of their own beside the
        // joint steps': a constraint covers the joint steps whose component
        // takes its operation and the (component, transition) pairs that
        // enable it.
        let enabled_ids: BTreeMap<(usize, &ModelTransition), Identity> = enabled_at
            .iter()
            .enumerate()
            .map(|(index, key)| (*key, Identity::new(widen(joint_ids.len() + index))))
            .collect();
        let mut fair = Graph::new();
        let mut vertices = Vec::with_capacity(graph.states().len());
        for state in graph.states() {
            let mut enabled = Vec::new();
            for finding in &state.findings {
                if let HyperFinding::Enabled {
                    component,
                    transitions,
                } = finding
                {
                    for transition in transitions {
                        enabled.push(
                            enabled_ids
                                .get(&(*component, transition))
                                .copied()
                                .ok_or_else(|| fault("every-enabled-transition-is-numbered"))?,
                        );
                    }
                }
            }
            vertices.push(fair.add_vertex(enabled));
        }
        let vertex = |id: ProductStateId| {
            vertices
                .get(id.index())
                .copied()
                .ok_or_else(|| fault("an-edge-names-a-retained-state"))
        };
        for index in 0..graph.states().len() {
            let source = graph
                .id_at(index)
                .expect("fair graph indices name retained states");
            for edge in graph.outgoing(source) {
                let transition = graph
                    .transition(edge)
                    .ok_or_else(|| fault("a-retained-edge-has-a-transition"))?;
                let label = if !transition.0.is_empty()
                    && transition
                        .0
                        .iter()
                        .all(|step| matches!(step, ComponentStep::Stutter))
                {
                    EdgeLabel::Stutter
                } else {
                    EdgeLabel::Transition(
                        joint_ids
                            .get(&transition)
                            .copied()
                            .ok_or_else(|| fault("every-joint-step-is-numbered"))?,
                    )
                };
                fair.add_edge(vertex(source)?, vertex(edge.target)?, label)
                    .map_err(|_| fault("an-edge-joins-two-vertices"))?;
            }
        }
        let mut constraints = Vec::new();
        for (component, quantifier) in self.request.clause.quantifiers().iter().enumerate() {
            let system = &self.systems[self.slots[component]];
            for constraint in quantifier.fairness() {
                let strength = Strength::from(constraint.kind());
                let operation = constraint.operation();
                let text = system
                    .operation_text(operation.declaring_type(), operation.name())
                    .ok_or_else(|| HyperRefusal::UnknownOperation {
                        name: operation.name().to_owned(),
                    })?;
                let covers = |transition: &ModelTransition| transition.operation() == text;
                // The transitions of this component's operation, each with
                // the identities that enable it and the joint steps that take
                // it.
                let mut covered: Vec<(&ModelTransition, Vec<Identity>)> = Vec::new();
                for ((owner, transition), enabled_id) in &enabled_ids {
                    if *owner != component || !covers(transition) {
                        continue;
                    }
                    let mut members = vec![*enabled_id];
                    members.extend(joint_ids.iter().filter_map(|(joint, id)| {
                        matches!(joint.0.get(component),
                            Some(ComponentStep::Model(taken)) if taken == *transition)
                        .then_some(*id)
                    }));
                    covered.push((transition, members));
                }
                match constraint.granularity() {
                    FairnessGranularity::Whole => constraints.push(Constraint::new(
                        strength,
                        covered.into_iter().flat_map(|(_, members)| members),
                    )),
                    FairnessGranularity::Each => {
                        for (_, members) in covered {
                            constraints.push(Constraint::new(strength, members));
                        }
                    }
                }
            }
        }
        Ok((fair, constraints))
    }

    /// `base` with the automaton's acceptance sets added. A negated body with
    /// none (a co-safety body, `eventually p`) accepts every run that has no
    /// bad prefix: the states the automaton still has a run in, so the
    /// `Dead` states the product keeps for UE-1 accept nothing.
    #[implements("FR-126-AC-27")]
    fn accepting(
        &self,
        run: &Explored<'_, '_>,
        base: &Graph,
        ctx: &EvalContext<'_>,
    ) -> Result<Graph, ModelCheckRefusal> {
        let mut graph = base.clone();
        let acceptance_set_count = run.product.automaton().acceptance_set_count();
        let vertices: Vec<Vertex> = graph.vertices().collect();
        if acceptance_set_count == 0 {
            let mut live = Vec::new();
            for (index, _) in run.graph.states().iter().enumerate() {
                if matches!(
                    run.state_at(
                        run.graph
                            .id_at(index)
                            .expect("state indices name retained states"),
                        ctx,
                    )?
                    .property,
                    Property::After(_)
                ) {
                    live.push(
                        vertices
                            .get(index)
                            .copied()
                            .ok_or_else(|| fault("a-member-is-a-vertex"))?,
                    );
                }
            }
            graph
                .add_acceptance_set(live)
                .map_err(|_| fault("an-acceptance-member-is-a-vertex"))?;
        }
        for set in 0..acceptance_set_count {
            let mut members = Vec::new();
            for (index, _) in run.graph.states().iter().enumerate() {
                let state = run.state_at(
                    run.graph
                        .id_at(index)
                        .expect("state indices name retained states"),
                    ctx,
                )?;
                let is_accepting = match &state.property {
                    Property::After(at) => run.product.automaton().is_accepting_in(set, *at),
                    Property::Dead
                    | Property::Undefined { .. }
                    | Property::Witnesses(_)
                    | Property::Rejected
                    | Property::MatchUndefined { .. } => false,
                };
                if is_accepting {
                    members.push(
                        vertices
                            .get(index)
                            .copied()
                            .ok_or_else(|| fault("a-member-is-a-vertex"))?,
                    );
                }
            }
            graph
                .add_acceptance_set(members)
                .map_err(|_| fault("an-acceptance-member-is-a-vertex"))?;
        }
        Ok(graph)
    }

    /// Whether the product has a fair cycle with the acceptance sets set
    /// aside: a tuple of fair behaviours matched at every joint step (HM-7).
    /// `None` when the run was cancelled.
    fn fair_cycle(&self, run: &Explored<'_, '_>) -> Result<Option<bool>, ModelCheckRefusal> {
        let (graph, constraints) = self.fair_graph(run)?;
        let all: BTreeSet<Vertex> = graph.vertices().collect();
        match analyze(&graph, &all, &constraints, self.cancel) {
            Ok(analyses) => Ok(Some(Analysis::first_fair_in(&analyses).is_some())),
            Err(FairnessError::Cancelled) => Ok(None),
            Err(FairnessError::UnknownVertex { .. } | FairnessError::EmptyLoop) => {
                Err(fault("the-fairness-graph-is-built-from-retained-states"))
            }
        }
    }

    /// The second phase over one instance: the canonical lasso of the first
    /// fair accepting component (ADR-018 CX-5), split into one trace per
    /// variable.
    fn second_phase(
        &self,
        run: &Explored<'_, '_>,
        totals: &Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Second, ModelCheckRefusal> {
        let (base, constraints) = self.fair_graph(run)?;
        let model = FairModel {
            graph: self.accepting(run, &base, ctx)?,
            constraints,
        };
        let all: BTreeSet<Vertex> = model.graph.vertices().collect();
        let analyses = match self.analysed(&model, &all, totals)? {
            Ok(analyses) => analyses,
            Err(outcome) => return Ok(Second::Stopped(outcome)),
        };
        let Some(passing) = Analysis::first_fair_in(&analyses) else {
            return Ok(Second::NoneFair);
        };
        let Some(entry) = passing.vertices().first().copied() else {
            return Err(fault("a-component-has-a-vertex"));
        };
        let loop_path = Self::loop_path(&model, &run.graph, passing, entry)?;
        let entry = run
            .graph
            .id_at(entry.index())
            .expect("fair entry names a retained state");
        let (root, stem) = tree_path(&run.graph, entry)
            .ok_or_else(|| fault("a-state-belongs-to-the-retained-graph"))?;
        // Under the copy group the loop may close on a permuted state, and is
        // then traversed until the concrete tuple closes (FR-174).
        let components = run.state_at(root, ctx)?.components.len();
        let repeats = self.repeats(&loop_path, components)?;
        let loop_len = loop_path.len().saturating_mul(repeats);
        let mut path = stem.clone();
        for _ in 0..repeats {
            path.extend(loop_path.iter().copied());
        }
        let lifted = self.lift(run, root, &path, ctx)?;
        let traces = self.traces(run, &lifted, None, None, false, ctx)?;
        // The positions of the lasso: the stem's states, then the loop's but
        // the last, which is the entry again.
        let sequence: Vec<&HyperState> = lifted
            .states
            .iter()
            .take(stem.len().saturating_add(loop_len))
            .collect();
        let at = match self.false_position(run, &sequence, stem.len(), loop_len, totals, ctx)? {
            Ok(at) => at,
            Err(outcome) => return Ok(Second::Stopped(outcome)),
        };
        let counterexample = HyperCounterexample {
            kind: HyperCounterexampleKind::Lockstep {
                loop_entry: widen(stem.len()),
            },
            instance: Self::instance_of(run.instance),
            traces,
            trace_position: at,
        };
        Ok(Second::Lasso(Box::new(counterexample)))
    }

    /// The joint position at which the body's `false` is fixed on the lasso
    /// whose positions are `positions` (FR-175): the counterexample's
    /// `trace_position`, read by the evaluator replay uses, which also
    /// confirms the automaton's verdict.
    fn false_position(
        &self,
        run: &Explored<'_, '_>,
        sequence: &[&HyperState],
        prefix: usize,
        loop_len: usize,
        totals: &Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<u64, HyperOutcome>, ModelCheckRefusal> {
        let component = ComponentTrace::Lasso {
            prefix: widen(prefix),
            loop_len: widen(loop_len),
        };
        let components = vec![component; self.slots.len()];
        let mut letters = Positions {
            letters: self.request.letters,
            instance: run.instance,
            sequence: sequence.to_vec(),
        };
        let evaluator_clause = self.request.clause;
        let outcome = evaluate_tuple(evaluator_clause, &components, &mut letters, ctx)
            .map_err(|_| fault("the-evaluator-reads-the-lasso"))?;
        Ok(match outcome {
            TemporalOutcome::Violated { at } => Ok(at.index()),
            TemporalOutcome::Incomplete(record) => Err(Self::record_stop(record, totals)),
            TemporalOutcome::WindowLimitReached(_) => Err(HyperOutcome::Incomplete {
                cause: IncompleteCause::ResourceExhausted,
                stats: totals.stats(),
            }),
            TemporalOutcome::FamilyIncomplete(cause) => Err(HyperOutcome::Incomplete {
                cause: IncompleteCause::FamilySemanticIncomplete(cause),
                stats: totals.stats(),
            }),
            TemporalOutcome::FamilyIncompleteShared(cause) => Err(HyperOutcome::Incomplete {
                cause: IncompleteCause::SharedFamilySemanticIncomplete(cause),
                stats: totals.stats(),
            }),
            // The automaton rejected the lasso: the evaluator reading it
            // anything but violated is a broken invariant.
            TemporalOutcome::Holds
            | TemporalOutcome::Undefined(_)
            | TemporalOutcome::InsufficientData(_)
            | TemporalOutcome::Pending
            | TemporalOutcome::MissingFairnessPremise { .. } => {
                return Err(fault("the-evaluator-confirms-the-automaton"))
            }
        })
    }
}

#[cfg(test)]
mod tests;

/// A trace's step of `component` in the joint step `transition`, with the
/// state key of its post-state; `None` when the component does not move in it.
fn hyper_step(
    transition: &HyperTransition,
    posts: &[fsl_eval::simulation::StateKey],
    component: usize,
) -> Result<Option<HyperStep>, ModelCheckRefusal> {
    let step = transition
        .0
        .get(component)
        .ok_or_else(|| fault("a-joint-step-has-a-step-per-component"))?;
    let post = posts
        .get(component)
        .ok_or_else(|| fault("a-joint-step-has-a-post-state-per-component"))?;
    Ok(component_step(step, post.clone()))
}

include!("hyper_component_step.rs");

/// The body's atoms on a lasso of retained states: component `c` at joint
/// position `p` reads its own position's state (FR-175 "Indexed atoms").
struct Positions<'r> {
    letters: &'r dyn HyperLetters,
    instance: &'r [ParameterBinding],
    sequence: Vec<&'r HyperState>,
}

impl TupleLetters for Positions<'_> {
    fn atom(
        &mut self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        _joint: TemporalPosition,
        components: &[ComponentPosition],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let mut states: Vec<&ModelSimState> = Vec::with_capacity(components.len());
        for (component, read) in components.iter().enumerate() {
            let index = usize::try_from(read.position.index()).map_err(|_| {
                LetterStop::Fault(InternalFault::new("hyper-check", "a-position-fits-usize"))
            })?;
            let state = self
                .sequence
                .get(index)
                .and_then(|state| state.components.get(component))
                .ok_or_else(|| {
                    LetterStop::Fault(InternalFault::new("hyper-check", "a-position-is-a-state"))
                })?;
            states.push(state);
        }
        self.letters
            .atom(
                EvaluatorFormulaNodeId::from_arena_index(atom.index()),
                self.instance,
                &states,
                ctx,
            )
            .map_err(LetterStop::from)
    }
}
