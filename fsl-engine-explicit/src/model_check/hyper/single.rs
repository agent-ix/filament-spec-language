// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-181 (ADR-023 SE-1 to SE-5, HV-8, HC-8; ADR-022 GV-1, GV-2, GV-5, GV-7,
//! GM-6): EN-1 checks a single-existential hyperproperty (HP-5) through the
//! possible family.
//!
//! [`check_single_existential`] decides a `hyper` clause over `behaviours`
//! whose prefix is exactly one `exists trace b of M` as a possibility claim:
//! from every initial state of the subject some behaviour fair under the
//! clause's fairness set satisfies the body. For each instance of the
//! clause's object parameters it runs, in order:
//!
//! 1. **Phase 0** (FR-166): `witness_samples` seeded walks per initial state,
//!    drawn before any exploration. A walk ends at its first revisit of a
//!    state, which is a candidate lasso; the candidate is a witness only when
//!    its loop is fair under the fairness set and the evaluator reads the body
//!    true on it. Phase 0 settles nothing.
//! 2. **Exploration**: the product of the subject with the generalized Büchi
//!    automaton of the body itself, not its negation ([`BodySense::Itself`]),
//!    retaining every edge, whose `max_states` counts product states (HC-8).
//!    A product state the run did not fully expand is open (GM-6): at the
//!    horizon, partly expanded or undiscovered when a limit stopped the run,
//!    or with a contract conjunction undefined or refused.
//! 3. **Decision**: the first product state, in discovery order, whose letter
//!    is undefined ends the instance `Undefined` (HV-8), unless a trap
//!    precedes it; a trap is the first initial state, in subject order, whose
//!    part of the product is closed and holds no fair accepting cycle; failing
//!    both, every initial state has a witness (the sampled one, else the
//!    canonical lasso of its part) and the instance is `Witnessed` on a run
//!    that completed with no open node and `WitnessedUnchecked` otherwise;
//!    anything else is `NoDecision`.
//!
//! An initial state's part is what is reachable from its product states, and
//! its canonical lasso is ADR-018's: the stem is the first breadth-first path
//! of the part to the first fair accepting component in the part's discovery
//! order, and the loop is CX-5's greedy walk inside it. A lasso whose loop is
//! the terminal stutter step is given as the path to the terminal state with
//! `loop_entry` at the path's length (ADR-018 CX-1): the stutter steps of a
//! path are all at its end and repeat the terminal state, so dropping them
//! leaves the same infinite behaviour.
//!
//! Checked witnessed instances carry the retained product's closure certificate.

use filament_checked::model::hyper::CheckedHyperClause;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[cfg(test)]
static INJECT_CERTIFICATE_KEY_READ_FAILURE_SEED: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);

#[cfg(test)]
const CERTIFICATE_KEY_READ_FAILURE_SEED: u64 = 0x5117_0000_0000_0001;

use filament_checked::model::hyper::HyperForm;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Cancel, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::fairness::{
    analyze, check_loop, Analysis, EdgeLabel, FairnessError, Graph, Identity, LassoFairness,
    LoopStep, Vertex,
};
use fsl_eval::hyper::{
    BodySense, ComponentStep, HyperFinding, HyperInputs, HyperLetters, HyperProduct, HyperState,
    HyperTransition, ParameterBinding, Property,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{check_model_bounds, ModelSimState, ModelSystem, WalkMemo};
use fsl_eval::simulation::{Limit, Outcome, SampleProvenance, StopReason, TransitionSystem};
use fsl_eval::temporal::{evaluate_tuple, ComponentTrace, TemporalOutcome};
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::certificate::product::vocabulary::ProductEvidence;
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::{
    ModelStep, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::model_check::existential_outcome::{
    ExistentialInstanceOutcome, ExistentialOutcome,
};
use fsl_replay_base::model_check::limits::DEFAULT_WITNESS_SEED;
use fsl_replay_base::model_check::outcome::{ProductStateKey, RunStats};
use fsl_replay_base::model_check::state_graph::{
    LassoWitness, ModelLasso, ModelPath, OpenCause, WitnessSource,
};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use fsl_replay_base::proof_result::state_graph_record::RunEnd;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

use ix_trace_rs::implements;

use super::{
    fault, instances, retain_with_fingerprint, tree_path, widen, FairModel, HyperGraph, Positions,
    ProductStateId, RetainedEdge, Totals, BOUND_POSITIONS,
};
use crate::model_check::check::{key_refusal, not_simulated, stopped_refusal};
use crate::model_check::exec;
use crate::model_check::fair_walk::fairness_constraints;
use crate::model_check::refusal::HyperRefusal;
use crate::model_check::refusal::ModelCheckRefusal;
use crate::model_check::state_graph::{
    budget_is_ceiling, cancelled, expansion_stop, halt_of, retained_end, sampler, step_ceiling,
    stopped, trace_index, trace_indices_fit, Budgets, Halt,
};

/// One EN-1 run over an HP-5 item (FR-181 Inputs).
pub struct SingleExistentialRequest<'a> {
    /// The checked clause: one `exists` over the subject's behaviours.
    pub clause: &'a CheckedHyperClause,
    /// The provider clause retained for evaluator product lifetimes.
    pub evaluator_clause: &'a filament_checked::model::hyper::CheckedHyperClause,
    /// The model subject the one trace variable ranges over.
    pub subject: ModelSubject<'a>,
    /// The seam to the body's `holds` atoms.
    pub letters: &'a dyn HyperLetters,
    /// The run's caller-raisable budgets, `witness_samples` among them
    /// (FR-166, FR-184).
    pub limits: ModelCheckLimits,
    /// Opt-in inexact identity for each possible-family product (FR-126-AC-33).
    pub fingerprint: Option<super::super::FingerprintOptions>,
    /// Positive resident frontier and seen-set ceiling.
    pub spill_memory_ceiling_bytes: Option<u64>,
    /// The search horizon, a method parameter and never a limit; it bounds
    /// each phase 0 walk too.
    pub max_depth: Option<usize>,
    /// Phase 0's seed; `None` runs under [`DEFAULT_WITNESS_SEED`].
    pub seed: Option<u64>,
}

/// `steps`, copied under the route's bounds and storage.
fn copy_steps(steps: &[ModelStep], ctx: &EvalContext<'_>) -> Result<Vec<ModelStep>, Stop> {
    let mut copied = Vec::with_capacity(steps.len());
    for step in steps {
        copied.push(step.copy_within(ctx.bounds(), ctx.builder())?);
    }
    Ok(copied)
}

/// `path`, copied under the route's bounds and storage.
fn copy_path(path: &ModelPath, ctx: &EvalContext<'_>) -> Result<ModelPath, Stop> {
    Ok(ModelPath {
        initial: path.initial,
        steps: copy_steps(&path.steps, ctx)?,
    })
}

/// `witness`, copied under the route's bounds and storage.
fn copy_witness(witness: &LassoWitness, ctx: &EvalContext<'_>) -> Result<LassoWitness, Stop> {
    Ok(LassoWitness {
        lasso: ModelLasso {
            path: copy_path(&witness.lasso.path, ctx)?,
            loop_entry: witness.lasso.loop_entry,
        },
        source: witness.source.clone(),
    })
}

/// A witness for every initial state, copied, or `None` when one is missing.
fn copy_witnesses(
    witnesses: &[Option<LassoWitness>],
    ctx: &EvalContext<'_>,
) -> Result<Option<Vec<LassoWitness>>, ModelCheckRefusal> {
    let mut copied = Vec::with_capacity(witnesses.len());
    for witness in witnesses {
        let Some(witness) = witness else {
            return Ok(None);
        };
        copied.push(copy_witness(witness, ctx).map_err(stopped_refusal)?);
    }
    Ok(Some(copied))
}

/// What one HP-5 run returns.
#[derive(Debug)]
pub struct SingleExistentialRun {
    /// Each instance's decision, in the canonical instance order of the
    /// clause's object parameters (ADR-023 HS-3); none for a clause with no
    /// instance (FR-125 `NoInstance`).
    pub instances: Vec<ExistentialInstanceOutcome>,
    /// A run-level stop before any canonical instance could be admitted.
    /// When present, `instances` is empty and callers settle this stop once
    /// for the clause rather than fabricating an instance binding.
    pub run_end: Option<RunEnd>,
    /// The seed selected for this run. It is used only when `phase0_started` is true.
    pub seed: u64,
    /// Whether the native sampler was actually invoked for at least one walk.
    pub phase0_started: bool,
}

/// Decide an HP-5 item (FR-181).
///
/// The execution context funds shared run ends retained across instance decisions.
///
/// # Errors
///
/// [`ModelCheckRefusal`] as [`check_model`](crate::model_check::check_model)
/// returns it for a subject that does not admit or has an unbounded root, and
/// [`HyperRefusal`] for a clause that is not HP-5.
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
pub fn check_single_existential(
    request: SingleExistentialRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<SingleExistentialRun, ModelCheckRefusal> {
    check_single_existential_capturing(request, EvidenceMode::Checked, None, ctx)
}

#[implements("FR-621-AC-37", "FR-173-AC-6")]
#[doc(hidden)]
pub fn check_single_existential_capturing(
    request: SingleExistentialRequest<'_>,
    evidence_mode: EvidenceMode,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<SingleExistentialRun, ModelCheckRefusal> {
    let cancel = ctx.bounds().cancel();
    super::super::check::reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)?;
    let clause = request.clause;
    if !matches!(clause.form(), Some(HyperForm::SingleExistential)) {
        return Err(HyperRefusal::NotSingleExistential {
            form: clause.form(),
        }
        .into());
    }
    let seed = request.seed.unwrap_or(DEFAULT_WITNESS_SEED);
    let budgets = Budgets {
        max_candidates: request.subject.simulation.limits.expansion.max_candidates,
    };
    let no_initial = request.subject.simulation.initial.is_empty();
    let Some(alias) = clause.identity().aliases().first() else {
        return Err(HyperRefusal::NotSingleExistential {
            form: clause.form(),
        }
        .into());
    };
    // Preserve a shared cancellation outcome before model admission can turn
    // the stop into a construction refusal (FR-181-AC-16). No binding has
    // been admitted yet, so this is a run-level no-decision record.
    if cancel.poll() {
        let source = cancel
            .cause()
            .ok_or_else(|| fault("a-polled-cancellation-has-a-cause"))?;
        let record =
            exec::record(ctx, Stop::Cancelled { cause: source }).map_err(stopped_refusal)?;
        let end = halt_of(record).into_end(ctx)?;
        return Ok(SingleExistentialRun {
            phase0_started: false,
            instances: Vec::new(),
            run_end: Some(end),
            seed,
        });
    }
    let system = ModelSystem::for_hyper_alias(
        request.subject.simulation.clone(),
        clause,
        alias.as_str(),
        ctx,
    )
    .map_err(|failure| ModelCheckRefusal::Admission(Box::new(failure)))?;
    check_model_bounds(&system, BOUND_POSITIONS, ctx).map_err(not_simulated)?;
    // An empty claim lists no instance; the run then carries none and its
    // consumer settles the typed outcome from the subject (FR-125-AC-13).
    let bindings =
        instances(clause, std::slice::from_ref(&system), &|_| Ok(0), ctx)?.unwrap_or_default();
    if no_initial {
        return Ok(SingleExistentialRun {
            phase0_started: false,
            instances: bindings
                .iter()
                .map(|binding| ExistentialInstanceOutcome {
                    certificate: None,
                    instance: named(binding),
                    outcome: ExistentialOutcome::NoInitialState,
                    sampled: Vec::new(),
                    walks_stopped: 0,
                    stats: RunStats::default(),
                })
                .collect(),
            run_end: None,
            seed,
        });
    }
    if clause.profile() == TemporalProfile::EventPositionFalseExtension {
        return decide_closed(&request, &system, &bindings, seed, budgets, ctx);
    }
    let mut run = Run {
        request: &request,
        evidence_mode,
        system,
        budgets,
        seed,
        cancel,
        walks: WalkMemo::new(),
        phase0_started: false,
        accounting: accounting.map(RefCell::new),
    };
    run.decide(&bindings, ctx)
}

/// The instance a result names: each parameter and its key.
fn named(binding: &[ParameterBinding]) -> Vec<(String, String)> {
    binding
        .iter()
        .map(|binding| (binding.parameter.clone(), binding.instance.key.clone()))
        .collect()
}

/// Phase 0's result for one instance.
struct Sampled {
    /// The witness of each initial state, where a walk gave one.
    witnesses: Vec<Option<LassoWitness>>,
    /// The walks `max_walk_steps` stopped.
    stopped: u64,
}

/// A walk that revisited a state: the lasso it describes.
struct Candidate {
    /// The states before the revisit, one per position.
    states: Vec<ModelSimState>,
    /// The steps taken to reach the revisit: one per state before it.
    steps: Vec<ModelStep>,
    /// The position the loop re-enters: the first occurrence of the revisited
    /// state.
    entry: usize,
    provenance: SampleProvenance,
}

/// What a walk drew.
struct Walked {
    /// The candidate lasso, when the walk revisited a state.
    candidate: Option<Candidate>,
    /// Whether `max_walk_steps` ended the walk.
    budget_stopped: bool,
}

/// How an instance's exploration ended.
struct Product<'x, 'a> {
    product: HyperProduct<'x, 'a>,
    graph: HyperGraph,
    fingerprint_key_inputs: u64,
    /// Whether the search horizon cut the exploration short.
    horizon_cut: bool,
}

impl Product<'_, '_> {
    fn state_at(
        &self,
        id: ProductStateId,
        ctx: &EvalContext<'_>,
    ) -> Result<HyperState, ModelCheckRefusal> {
        self.graph
            .state_at(&self.product, id, ctx)
            .map_err(|error| error.model_refusal(IdentityLimits::default()))
    }
}

/// The exploration of one instance: its product, or why it has none.
enum Explored<'x, 'a> {
    /// The run stopped before it had a graph.
    Halted(RunEnd),
    /// The retained product and how its exploration ended.
    Product(Box<Product<'x, 'a>>, RunEnd),
}

/// An initial state's part of the product: what is reachable from its product
/// states, in breadth-first discovery order.
struct Part {
    /// The product states, in discovery order.
    members: Vec<ProductStateId>,
    /// The edge that first discovered each member but a root: its source and
    /// its position among the source's edges.
    found_by: BTreeMap<ProductStateId, (ProductStateId, usize)>,
    /// The part's roots.
    roots: Vec<ProductStateId>,
}

/// One instance's decision under way.
struct Decision<'d, 'r, 'x, 'a, 'capture> {
    run: &'d Run<'r, 'a, 'capture>,
    product: &'d Product<'x, 'a>,
    end: &'d RunEnd,
    /// The product states the run did not fully expand, with the reason.
    open: BTreeMap<ProductStateId, OpenCause>,
    /// The state key of each initial state of the subject, in subject order.
    initials: &'d [fsl_eval::simulation::StateKey],
}

struct Run<'r, 'a, 'capture> {
    request: &'r SingleExistentialRequest<'a>,
    evidence_mode: EvidenceMode,
    system: ModelSystem<'a>,
    budgets: Budgets,
    seed: u64,
    cancel: &'r Cancel,
    /// The expansions phase 0's walks share: each state is expanded once.
    walks: WalkMemo,
    phase0_started: bool,
    accounting: Option<RefCell<&'capture mut Result<ItemAccounting, AccountingError>>>,
}

impl<'a> Run<'_, 'a, '_> {
    #[implements("FR-181-AC-1")]
    fn decide<'b>(
        &mut self,
        bindings: &[Vec<ParameterBinding>],
        ctx: &mut EvalContext<'b>,
    ) -> Result<SingleExistentialRun, ModelCheckRefusal> {
        let sampled = match self.sample(bindings, ctx)? {
            Ok(sampled) => sampled,
            Err(halt) => {
                // Phase 0 stopped before any exploration: nothing is decided.
                let end = halt.into_end(ctx)?;
                return Ok(SingleExistentialRun {
                    phase0_started: self.phase0_started,
                    run_end: None,
                    instances: bindings
                        .iter()
                        .map(|binding| {
                            Ok(ExistentialInstanceOutcome {
                                certificate: None,
                                instance: named(binding),
                                outcome: ExistentialOutcome::NoDecision {
                                    end: retained_end(&end)?,
                                    open: BTreeSet::new(),
                                },
                                sampled: Vec::new(),
                                walks_stopped: 0,
                                stats: RunStats::default(),
                            })
                        })
                        .collect::<Result<Vec<_>, ModelCheckRefusal>>()?,
                    seed: self.seed,
                });
            }
        };
        if bindings.is_empty() {
            return Ok(SingleExistentialRun {
                phase0_started: self.phase0_started,
                instances: Vec::new(),
                run_end: None,
                seed: self.seed,
            });
        }
        let initials = match self.initial_keys(ctx)? {
            Ok(initials) => initials,
            Err(end) => {
                return Ok(SingleExistentialRun {
                    phase0_started: self.phase0_started,
                    run_end: None,
                    instances: bindings
                        .iter()
                        .zip(sampled)
                        .map(|(binding, sampled)| {
                            Ok(ExistentialInstanceOutcome {
                                certificate: None,
                                instance: named(binding),
                                outcome: ExistentialOutcome::NoDecision {
                                    end: retained_end(&end)?,
                                    open: BTreeSet::new(),
                                },
                                sampled: sampled.witnesses,
                                walks_stopped: sampled.stopped,
                                stats: RunStats::default(),
                            })
                        })
                        .collect::<Result<Vec<_>, ModelCheckRefusal>>()?,
                    seed: self.seed,
                });
            }
        };
        let mut totals = Totals::default();
        let mut instances = Vec::with_capacity(bindings.len());
        for (binding, sampled) in bindings.iter().zip(sampled) {
            let mut mine = Totals::default();
            let mut explored = self.explore(binding, &mut totals, &mut mine, ctx)?;
            let evaluated = (|| {
                let outcome = match &explored {
                    Explored::Halted(end) => {
                        Self::undecided(&sampled.witnesses, retained_end(end)?, ctx)?
                    }
                    Explored::Product(product, end) => Decision {
                        run: self,
                        product,
                        end,
                        open: Self::open_states(product, ctx)?,
                        initials: &initials,
                    }
                    .decide(&sampled.witnesses, ctx)?,
                };
                // An inexact product still needs closure confirmation before
                // its lassos can establish a well-defined positive result.
                let confirm = self.evidence_mode.is_checked() || self.request.fingerprint.is_some();
                let certificate =
                    if confirm && matches!(outcome, ExistentialOutcome::Witnessed { .. }) {
                        let Explored::Product(product, _) = &explored else {
                            return Err(fault("a-witnessed-instance-has-a-product"));
                        };
                        let members = product
                            .graph
                            .states()
                            .iter()
                            .enumerate()
                            .map(|(index, member)| {
                                let id = product
                                    .graph
                                    .id_at(index)
                                    .expect("certificate indices name retained states");
                                let state = product.state_at(id, ctx)?;
                                #[cfg(test)]
                                if self.seed == CERTIFICATE_KEY_READ_FAILURE_SEED
                                    && INJECT_CERTIFICATE_KEY_READ_FAILURE_SEED
                                        .compare_exchange(
                                            CERTIFICATE_KEY_READ_FAILURE_SEED,
                                            0,
                                            std::sync::atomic::Ordering::Relaxed,
                                            std::sync::atomic::Ordering::Relaxed,
                                        )
                                        .is_ok()
                                {
                                    fsl_replay_base::model_check::spill::inject_failure_once(
                                        "seen-set",
                                        "read",
                                    );
                                }
                                let canonical = product
                                    .graph
                                    .canonical_key(id)
                                    .map_err(super::super::check::product_store_error)?;
                                let key = match canonical {
                                    Some(bytes) => {
                                        fsl_eval::simulation::StateKey::from_canonical_bytes(bytes)
                                    }
                                    None => product
                                        .product
                                        .encoded_state_key(&state, IdentityLimits::default(), ctx)
                                        .map_err(key_refusal)?,
                                };
                                let key = ProductStateKey(key);
                                Ok((key, state.property, member.findings.clone()))
                            })
                            .collect::<Result<Vec<_>, ModelCheckRefusal>>()?;
                        let edges =
                            product
                                .graph
                                .edges()
                                .iter()
                                .map(|edge| {
                                    Ok::<_, ModelCheckRefusal>((
                                        edge.source.index(),
                                        edge.target.index(),
                                        product.graph.transition(edge).cloned().ok_or_else(
                                            || fault("a-retained-edge-has-a-transition"),
                                        )?,
                                    ))
                                })
                                .collect::<Result<Vec<_>, _>>()?;
                        Some(
                            super::certificate::product_certificate(ProductEvidence {
                                clause: self.request.clause,
                                systems: &[&self.system],
                                instance: binding,
                                members: &members,
                                edges: &edges,
                                automaton: &product.product.automaton(),
                                reduction: None,
                                cancel: self.cancel,
                            })
                            .map_err(|_| fault("HP-5-certificate"))?,
                        )
                    } else {
                        None
                    };
                Ok::<_, ModelCheckRefusal>((outcome, certificate))
            })();
            if let Explored::Product(product, _) = &mut explored {
                product
                    .graph
                    .close_storage()
                    .map_err(super::super::check::product_store_error)?;
            }
            let (outcome, certificate) = evaluated?;
            instances.push(ExistentialInstanceOutcome {
                certificate,
                instance: named(binding),
                outcome,
                sampled: sampled.witnesses,
                walks_stopped: sampled.stopped,
                stats: mine.stats(),
            });
        }
        Ok(SingleExistentialRun {
            phase0_started: self.phase0_started,
            run_end: None,
            instances,
            seed: self.seed,
        })
    }

    /// Retain every model initial key in subject order before exploration.
    /// Product roots cannot stand in for this list: automaton starts may
    /// duplicate or omit model roots when a bounded graph stops early.
    fn initial_keys(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Result<Vec<fsl_eval::simulation::StateKey>, RunEnd>, ModelCheckRefusal> {
        let states = match self.system.initial_states(ctx) {
            Ok(states) => states,
            Err(stop)
                if stop
                    .stop_record()
                    .is_some_and(fsl_foundation::stop_record::is_interruption) =>
            {
                let Some(record) = stop.stop_record() else {
                    return Err(fault("a-cancelled-initial-stop-has-a-cause"));
                };
                return Ok(Err(Halt::Stopped(record.clone()).into_end(ctx)?));
            }
            Err(stop) => {
                return Err(not_simulated(
                    fsl_eval::simulation::NotSimulated::native_construction(stop),
                ));
            }
        };
        let mut initials = Vec::with_capacity(states.len());
        for state in states {
            let (bytes, _) = self
                .system
                .state_key(state, IdentityLimits::default(), ctx)
                .map_err(key_refusal)?;
            initials.push(fsl_eval::simulation::StateKey::from_canonical_bytes(bytes));
        }
        Ok(Ok(initials))
    }

    /// Phase 0 for every instance (FR-166): `Err` is the stop that ended it.
    #[implements("FR-621-AC-37")]
    fn sample(
        &mut self,
        bindings: &[Vec<ParameterBinding>],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<Sampled>, Halt>, ModelCheckRefusal> {
        let count = self.request.subject.simulation.initial.len();
        let samples = self.request.limits.witness_samples;
        let mut all = Vec::with_capacity(bindings.len());
        if samples == 0 || bindings.is_empty() {
            return Ok(Ok(bindings
                .iter()
                .map(|_| Sampled {
                    witnesses: Vec::new(),
                    stopped: 0,
                })
                .collect()));
        }
        if !trace_indices_fit(count, samples) {
            return Ok(Err(stopped(ModelCheckLimit::WitnessSamples, samples)));
        }
        let sampler = sampler()?;
        // A walk does not depend on the instance (only whether a candidate is a
        // witness does), so each is drawn once and tested against every
        // instance that has no witness yet for this initial state.
        for _ in bindings {
            all.push(Sampled {
                witnesses: (0..count).map(|_| None).collect(),
                stopped: 0,
            });
        }
        for initial in 0..count {
            for walk in 0..samples {
                if let Some(halt) = cancelled(ctx) {
                    return Ok(Err(halt));
                }
                let trace = trace_index(initial, samples, walk)?;
                let walked = match self.walk(&sampler, initial, trace, ctx)? {
                    Ok(walked) => walked,
                    Err(halt) => return Ok(Err(halt)),
                };
                let mut pending = false;
                for (binding, sampled) in bindings.iter().zip(all.iter_mut()) {
                    if sampled.witnesses.get(initial).is_some_and(Option::is_some) {
                        continue;
                    }
                    let Some(candidate) = &walked.candidate else {
                        if walked.budget_stopped {
                            sampled.stopped = sampled.stopped.saturating_add(1);
                        }
                        pending = true;
                        continue;
                    };
                    match self.witness(binding, initial, candidate, ctx)? {
                        Ok(Some(witness)) => {
                            if let Some(slot) = sampled.witnesses.get_mut(initial) {
                                *slot = Some(witness);
                            }
                        }
                        Ok(None) => pending = true,
                        Err(halt) => return Ok(Err(halt)),
                    }
                }
                if !pending {
                    break;
                }
            }
        }
        Ok(Ok(all))
    }

    /// Walk `trace` from `initial` to its first revisit of a state.
    fn walk(
        &mut self,
        sampler: &filament_semantic_value::selection::DefinitionRef,
        initial: usize,
        trace: u64,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Walked, Halt>, ModelCheckRefusal> {
        let limits = &self.request.limits;
        let horizon = self.request.max_depth;
        let mut seen: BTreeMap<Vec<u8>, usize> = BTreeMap::new();
        let mut states: Vec<ModelSimState> = Vec::new();
        let mut revisit = None;
        let mut stop: Option<Result<Halt, ModelCheckRefusal>> = None;
        if !self.phase0_started {
            self.phase0_started = true;
            if let Some(accounting) = &mut self.accounting {
                fsl_engine_kernel::analyze::accounting::update(accounting.get_mut(), |core| {
                    core.set_sampling(self.seed, Some(limits.witness_samples))?;
                    core.set_limit("max_walk_steps", limits.max_walk_steps)
                });
            }
        }
        // The walk holds the route context; the end test polls the same
        // cancellation handle and reads the key the walk already encoded.
        let cancel = ctx.bounds().cancel();
        let walked = fsl_eval::simulation::model::sample_model_walk_keyed(
            &self.system,
            initial,
            fsl_eval::simulation::model::ModelWalkSettings {
                position_limit: BOUND_POSITIONS,
                sampler,
                seed: self.seed,
                trace,
                max_steps: step_ceiling(limits, horizon),
            },
            &self.walks,
            |state, key| {
                if cancel.poll() {
                    if let Some(source) = cancel.cause() {
                        stop = Some(Ok(Halt::Incomplete(IncompleteCause::Stopped {
                            stop: Box::new(StopRecord::interruption(source)),
                        })));
                        return true;
                    }
                }
                let key = key.as_bytes().to_vec();
                let position = states.len();
                if let Some(entry) = seen.get(&key) {
                    revisit = Some(*entry);
                    return true;
                }
                seen.insert(key, position);
                states.push(state.clone());
                false
            },
            ctx,
        );
        if let Some(stop) = stop {
            return stop.map(Err);
        }
        let trace = match walked {
            Ok(trace) => trace,
            Err(fsl_eval::simulation::NotSimulated::KeyEncoding(refusal)) => {
                return Err(ModelCheckRefusal::Encoding(refusal))
            }
            // A bound or an interruption of the walk stops phase 0.
            Err(fsl_eval::simulation::NotSimulated::Stopped(stop)) => {
                return Ok(Err(Halt::Stopped(stop)));
            }
            Err(_) => return Err(fault("phase-zero-walk-samples")),
        };
        let provenance = trace
            .provenance
            .ok_or_else(|| fault("sampled-trace-has-provenance"))?;
        let budget_stopped =
            budget_is_ceiling(limits, horizon) && provenance.stopped == StopReason::StepLimit;
        let candidate = revisit.map(|entry| {
            let steps = trace
                .steps
                .into_iter()
                .take(states.len())
                .map(|step| ModelStep {
                    transition: step.transition,
                    post_state: step.key,
                    delay: None,
                })
                .collect();
            Candidate {
                states,
                steps,
                entry,
                provenance,
            }
        });
        Ok(Ok(Walked {
            candidate,
            budget_stopped,
        }))
    }

    /// Whether `candidate` is a witness for `initial` (FR-181 Phase 0): its
    /// loop is fair under the clause's fairness set and the evaluator reads
    /// the body true on it. `Err` is a stop of the evaluation.
    #[implements("FR-181-AC-15")]
    fn witness(
        &self,
        instance: &[ParameterBinding],
        initial: usize,
        candidate: &Candidate,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Option<LassoWitness>, Halt>, ModelCheckRefusal> {
        let entry = candidate.entry;
        let length = candidate.states.len();
        let Some(loop_steps) = candidate.steps.get(entry..length) else {
            return Err(fault("a-revisit-has-the-steps-of-its-loop"));
        };
        let mut enabled: Vec<Vec<ModelTransition>> = Vec::with_capacity(loop_steps.len());
        for state in candidate.states.get(entry..).into_iter().flatten() {
            let expansion = match self.walks.successors(&self.system, state, ctx) {
                Ok(expansion) => expansion,
                Err(stop) => return expansion_stop(stop, self.budgets, ctx).map(Err),
            };
            // A contract conjunction with no value, or undecided, leaves what
            // the state enables unknown: the loop is not shown fair.
            if expansion.findings.iter().any(|finding| {
                finding.undefined_contract().is_some() || finding.is_refused_contract()
            }) {
                return Ok(Ok(None));
            }
            let mut here: Vec<ModelTransition> = expansion
                .successors
                .iter()
                .map(|(transition, _)| transition.clone())
                .collect();
            here.sort();
            here.dedup();
            enabled.push(here);
        }
        if !self.loop_is_fair(loop_steps, &enabled)? {
            return Ok(Ok(None));
        }
        let hyper: Vec<HyperState> = candidate
            .states
            .iter()
            .map(|state| HyperState::new(vec![state.clone()], Property::Dead))
            .collect();
        let mut letters = Positions {
            letters: self.request.letters,
            instance,
            sequence: hyper.iter().collect(),
        };
        let component = ComponentTrace::Lasso {
            prefix: widen(entry),
            loop_len: widen(length - entry),
        };
        let outcome = evaluate_tuple(
            self.request.evaluator_clause,
            &[component],
            &mut letters,
            ctx,
        )
        .map_err(|_| fault("the-evaluator-reads-the-candidate"))?;
        match outcome {
            TemporalOutcome::Holds => {}
            TemporalOutcome::Violated { .. } | TemporalOutcome::Undefined(_) => {
                return Ok(Ok(None))
            }
            TemporalOutcome::Incomplete(record) => return Ok(Err(halt_of(record))),
            TemporalOutcome::WindowLimitReached(_) => {
                return Ok(Err(
                    cancelled(ctx).unwrap_or(Halt::Incomplete(IncompleteCause::ResourceExhausted))
                ));
            }
            _ => return Err(fault("the-evaluator-reads-the-candidate-on-a-lasso")),
        }
        let entry = u32::try_from(entry).map_err(|_| fault("loop-entry-fits-u32"))?;
        // The candidate is drawn once and tested for every instance: each
        // witness takes its own checked copy of the steps.
        let steps = match copy_steps(&candidate.steps, ctx) {
            Ok(steps) => steps,
            Err(stop) => {
                return match exec::record(ctx, stop) {
                    Ok(record) => Ok(Err(halt_of(record))),
                    Err(other) => Err(stopped_refusal(other)),
                }
            }
        };
        Ok(Ok(Some(LassoWitness {
            lasso: ModelLasso {
                path: ModelPath {
                    initial: u32::try_from(initial).map_err(|_| fault("initial-index-fits-u32"))?,
                    steps,
                },
                loop_entry: entry,
            },
            source: WitnessSource::Sampled(SampleProvenance {
                stopped: StopReason::Reached,
                ..candidate.provenance.clone()
            }),
        })))
    }

    /// Whether the loop `steps`, leaving states that enable `enabled`, is fair
    /// under the clause's fairness set (ADR-018 FA-3).
    fn loop_is_fair(
        &self,
        steps: &[ModelStep],
        enabled: &[Vec<ModelTransition>],
    ) -> Result<bool, ModelCheckRefusal> {
        let seen: BTreeSet<&ModelTransition> = steps
            .iter()
            .map(|step| &step.transition)
            .chain(enabled.iter().flatten())
            .collect();
        let transitions: Vec<ModelTransition> = seen.into_iter().cloned().collect();
        let numbered: BTreeMap<&ModelTransition, Identity> = transitions
            .iter()
            .enumerate()
            .map(|(index, transition)| (transition, Identity::new(widen(index))))
            .collect();
        let identity = |transition: &ModelTransition| {
            numbered
                .get(transition)
                .copied()
                .ok_or_else(|| fault("every-seen-transition-is-numbered"))
        };
        let constraints =
            fairness_constraints(&self.system, self.fairness(), &transitions, identity)?;
        let loop_steps = steps
            .iter()
            .zip(enabled)
            .map(|(step, enabled)| {
                let taken = identity(&step.transition)?;
                let enabled = enabled
                    .iter()
                    .map(identity)
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(LoopStep::new(enabled, EdgeLabel::Transition(taken)))
            })
            .collect::<Result<Vec<_>, ModelCheckRefusal>>()?;
        match check_loop(&loop_steps, &constraints) {
            Ok(LassoFairness::Fair) => Ok(true),
            Ok(LassoFairness::Unfair { .. }) => Ok(false),
            Err(_) => Err(fault("a-revisit-has-a-loop")),
        }
    }

    /// The fairness set of the clause's one variable.
    fn fairness(&self) -> &[filament_semantic_value::fairness::FairnessConstraint] {
        self.request
            .clause
            .quantifiers()
            .first()
            .map_or(&[], |quantifier| quantifier.fairness())
    }

    /// Explore `instance`'s product under the limits `shared` leaves, adding
    /// its counts to `shared` and to `mine`.
    #[implements("FR-126-AC-34")]
    #[implements("FR-181-AC-16")]
    fn explore<'x>(
        &'x self,
        instance: &'x [ParameterBinding],
        shared: &mut Totals,
        mine: &mut Totals,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Explored<'x, 'a>, ModelCheckRefusal> {
        let limits = &self.request.limits;
        let built = HyperProduct::new(
            HyperInputs {
                systems: vec![&self.system],
                instance,
                body: self.request.evaluator_clause.formula(),
                profile: self.request.evaluator_clause.profile(),
                sense: BodySense::Itself,
                letters: self.request.letters,
                matcher: None,
                max_automaton_states: limits.max_automaton_states,
                copy_swap: None,
                key_generators: Vec::new(),
                constraint: None,
            },
            ctx,
        );
        let mut product = match built {
            Ok(product) => product,
            Err(fsl_eval::automaton::AutomatonError::StateLimit { limit }) => {
                return Ok(Explored::Halted(
                    stopped(ModelCheckLimit::MaxAutomatonStates, limit).into_end(ctx)?,
                ))
            }
            Err(fsl_eval::automaton::AutomatonError::Cancelled(_)) => {
                return Ok(Explored::Halted(self.cancelled_end(None, ctx)?))
            }
            Err(other) => return Err(HyperRefusal::Automaton(other).into()),
        };
        if product.start(ctx).is_err() {
            return Ok(Explored::Halted(self.halt_end(&product, ctx)?));
        }
        let spent = limits.limits;
        let mut accounting = self.accounting.as_ref().map(RefCell::borrow_mut);
        let spill = match super::super::graph::admit_spill(
            self.request.spill_memory_ceiling_bytes,
            self.request.fingerprint,
            accounting.as_mut().map(|capture| &mut ***capture),
        ) {
            Ok(spill) => spill,
            Err(bytes) => {
                return Ok(Explored::Halted(
                    stopped(ModelCheckLimit::SpillMemoryBytes, bytes).into_end(ctx)?,
                ))
            }
        };
        let mut exploration = retain_with_fingerprint(
            &product,
            super::RetainConfig {
                limits: shared.remaining(spent),
                identity: IdentityLimits::default(),
                max_depth: self.request.max_depth,
                fingerprint: self.request.fingerprint,
                spill_memory_ceiling_bytes: spill,
            },
            || {
                #[cfg(feature = "test-support")]
                {
                    use crate::model_check::cancellation_probe::{visit, CancellationPoll};
                    visit(CancellationPoll::Frontier);
                }
                self.cancel.poll() && self.cancel.cause().is_some()
            },
            accounting.as_mut().map(|capture| &mut ***capture),
            ctx,
        )
        .map_err(|error| error.model_refusal(IdentityLimits::default()))?;
        let transitions = match &exploration.outcome {
            Outcome::Exhaustive(stats) => stats.transitions,
            Outcome::BoundReached { stats, .. }
            | Outcome::Bounded { stats, .. }
            | Outcome::Cancelled { stats, .. }
            | Outcome::Stopped { stats, .. } => stats.transitions,
        };
        let automaton = widen(product.automaton().reached_states());
        shared.add(
            &exploration.graph,
            transitions,
            automaton,
            exploration.fingerprint_key_inputs,
        );
        mine.add(
            &exploration.graph,
            transitions,
            automaton,
            exploration.fingerprint_key_inputs,
        );
        let end_result = (|| {
            let (end, horizon_cut) = match &exploration.outcome {
                Outcome::Exhaustive(_) => (RunEnd::Completed, false),
                Outcome::BoundReached { .. } => (RunEnd::Completed, true),
                Outcome::Bounded { limit, .. } => {
                    let (limit, value) = match limit {
                        Limit::States(_) => (ModelCheckLimit::MaxStates, widen(spent.max_states)),
                        Limit::Transitions(_) => (
                            ModelCheckLimit::MaxTransitions,
                            widen(spent.max_transitions),
                        ),
                    };
                    (RunEnd::Stopped(limit.stop_record(value, None)), false)
                }
                Outcome::Cancelled { .. } => (self.cancelled_end(None, ctx)?, false),
                Outcome::Stopped { .. } => (self.halt_end(&product, ctx)?, false),
            };
            let end = end.try_into_shared(ctx.bounds(), ctx.builder()).map_err(
                |(original, failure)| ModelCheckRefusal::GraphStopRetention {
                    original: Box::new(original),
                    failure,
                },
            )?;
            Ok::<_, ModelCheckRefusal>((end, horizon_cut))
        })();
        let (end, horizon_cut) = match end_result {
            Ok(end) => end,
            Err(error) => {
                exploration
                    .graph
                    .close_storage()
                    .map_err(super::super::check::product_store_error)?;
                return Err(error);
            }
        };
        Ok(Explored::Product(
            Box::new(Product {
                product,
                graph: exploration.graph,
                fingerprint_key_inputs: exploration.fingerprint_key_inputs,
                horizon_cut,
            }),
            end,
        ))
    }

    /// Fairness can observe the graph's cancellation again. Reuse that
    /// admitted cause only if the caller and retained end agree.
    #[implements("FR-181-AC-16")]
    fn cancelled_end(
        &self,
        prior: Option<&RunEnd>,
        ctx: &EvalContext<'_>,
    ) -> Result<RunEnd, ModelCheckRefusal> {
        let source = self
            .cancel
            .cause()
            .ok_or_else(|| fault("a-cancelled-run-has-a-cause"))?;
        if let Some(end @ RunEnd::StoppedShared { stop }) = prior {
            if fsl_foundation::stop_record::is_interruption(stop) {
                return retained_end(end);
            }
        }
        Halt::Stopped(StopRecord::interruption(source)).into_end(ctx)
    }

    /// The end a product's recorded halt settles.
    fn halt_end(
        &self,
        product: &HyperProduct<'_, '_>,
        ctx: &EvalContext<'_>,
    ) -> Result<RunEnd, ModelCheckRefusal> {
        use fsl_eval::hyper::HyperProductHalt as ProductHalt;
        let halt = product
            .take_halt()
            .ok_or_else(|| fault("a-stopped-expansion-recorded-its-halt"))?;
        let halt = match halt {
            ProductHalt::Expansion { stop, .. } => expansion_stop(stop, self.budgets, ctx)?,
            // A bound or an interruption is the route's own stop record.
            ProductHalt::Stopped(stop)
            | ProductHalt::Atom(fsl_eval::model_subject::AtomStop::Stopped(stop)) => {
                Halt::Stopped(stop)
            }
            ProductHalt::Cancelled(source) => Halt::Stopped(StopRecord::interruption(source)),
            ProductHalt::ConstraintFamilyIncomplete(cause) => {
                Halt::Incomplete(IncompleteCause::FamilySemanticIncomplete(cause))
            }
            ProductHalt::Automaton(limit) => stopped(ModelCheckLimit::MaxAutomatonStates, limit),
            ProductHalt::AutomatonKey(error) => return Err(HyperRefusal::Automaton(error).into()),
            ProductHalt::Atom(stop) => return Err(super::atom_halt(stop, ctx)),
            ProductHalt::Encoding(refusal) => return Err(ModelCheckRefusal::Encoding(refusal)),
            ProductHalt::Fault(internal) => return Err(ModelCheckRefusal::Fault(internal)),
            ProductHalt::WitnessSet(_) => return Err(fault("a-single-trace-has-no-witness-set")),
            ProductHalt::ConstraintUndefined(_) => {
                return Err(fault("a-single-trace-selects-no-state-constraint"))
            }
        };
        halt.into_end(ctx)
    }

    /// The product states the run did not fully expand (ADR-022 GM-6).
    fn open_states(
        product: &Product<'_, '_>,
        ctx: &EvalContext<'_>,
    ) -> Result<BTreeMap<ProductStateId, OpenCause>, ModelCheckRefusal> {
        let mut open = BTreeMap::new();
        for (index, state) in product.graph.states().iter().enumerate() {
            let id = product
                .graph
                .id_at(index)
                .expect("open-state indices name retained states");
            if matches!(
                product.state_at(id, ctx)?.property,
                Property::Undefined { .. }
            ) {
                // The first position it reads is undefined: nothing follows.
                continue;
            }
            if !state.expanded {
                let cause = if product.horizon_cut {
                    OpenCause::MaxDepth
                } else {
                    OpenCause::NotExpanded
                };
                open.insert(id, cause);
            } else if state
                .findings
                .iter()
                .any(HyperFinding::leaves_successors_unknown)
            {
                open.insert(id, OpenCause::UndecidedSuccessor);
            }
        }
        Ok(open)
    }

    /// The outcome of a run that has no graph to decide from: a witness for
    /// every initial state, sampled, is not checked for well-definedness;
    /// anything else decides nothing.
    fn undecided(
        witnesses: &[Option<LassoWitness>],
        end: RunEnd,
        ctx: &EvalContext<'_>,
    ) -> Result<ExistentialOutcome, ModelCheckRefusal> {
        let open = BTreeSet::new();
        // The sampled witnesses stay on the instance too: the outcome takes
        // its own checked copy.
        Ok(match copy_witnesses(witnesses, ctx)? {
            Some(lassos) if !lassos.is_empty() => {
                ExistentialOutcome::WitnessedUnchecked { lassos, end, open }
            }
            _ => ExistentialOutcome::NoDecision { end, open },
        })
    }
}

impl<'a> Decision<'_, '_, '_, 'a, '_> {
    /// Decide the instance (FR-181 Outcomes).
    #[implements("FR-181-AC-13")]
    fn decide(
        &self,
        sampled: &[Option<LassoWitness>],
        ctx: &EvalContext<'_>,
    ) -> Result<ExistentialOutcome, ModelCheckRefusal> {
        let graph = &self.product.graph;
        let count = self.initials.len();
        // The sampled witnesses stay on the instance: the decision works on
        // its own checked copies.
        let mut wanted: Vec<Option<LassoWitness>> = Vec::with_capacity(count);
        for initial in 0..count {
            wanted.push(match sampled.get(initial) {
                Some(Some(witness)) => Some(copy_witness(witness, ctx).map_err(stopped_refusal)?),
                _ => None,
            });
        }
        // The first trap, in subject order, and the rank in discovery order
        // it takes: the first product state of its initial state. An
        // undefined letter at that very state comes first: a position's
        // letter is read before the automaton steps on it (ADR-018 UE-4).
        let mut trap: Option<(usize, usize)> = None;
        let fair = self.fair_model(ctx)?;
        let analyses = if wanted.iter().any(Option::is_none) {
            match self.analyses(&fair, ctx)? {
                Ok(analyses) => analyses,
                Err(end) => {
                    return Ok(ExistentialOutcome::NoDecision {
                        end,
                        open: self.open_causes(),
                    })
                }
            }
        } else {
            Vec::new()
        };
        for (initial, slot) in wanted.iter_mut().enumerate() {
            if slot.is_some() {
                continue;
            }
            let part = self.part(initial, ctx)?;
            match self.lasso(&fair, &analyses, &part, initial, ctx)? {
                Ok(Some(witness)) => *slot = Some(witness),
                Ok(None) => {
                    let mut closed = !part.roots.is_empty();
                    for id in &part.members {
                        if !self.closed_for_trap(*id, ctx)? {
                            closed = false;
                            break;
                        }
                    }
                    if closed && trap.is_none() {
                        let rank = part.roots.first().map_or(0, |root| root.index());
                        trap = Some((initial, rank));
                    }
                }
                Err(end) => {
                    return Ok(ExistentialOutcome::NoDecision {
                        end,
                        open: self.open_causes(),
                    })
                }
            }
        }
        // The first product state in discovery order with an undefined
        // letter or an undefined contract conjunction; at one state the
        // letter, read first, comes before the contract (ADR-018 UE-4, UE-6).
        let mut undefined = None;
        for (index, state) in graph.states().iter().enumerate() {
            if matches!(
                self.product
                    .state_at(
                        self.product
                            .graph
                            .id_at(index)
                            .expect("state indices name retained states"),
                        ctx,
                    )?
                    .property,
                Property::Undefined { .. }
            ) || Self::undefined_contract_of(&state.findings).is_some()
            {
                undefined = Some(index);
                break;
            }
        }
        match (undefined, trap) {
            (Some(at), Some((_, rank))) if at <= rank => self.undefined(
                self.product
                    .graph
                    .id_at(at)
                    .expect("undefined index names a retained state"),
                ctx,
            ),
            (Some(at), None) => self.undefined(
                self.product
                    .graph
                    .id_at(at)
                    .expect("undefined index names a retained state"),
                ctx,
            ),
            (_, Some((initial, _))) => {
                if let Some(options) = self.run.request.fingerprint {
                    Ok(ExistentialOutcome::FingerprintComplete {
                        fingerprint_bits: options.bits.get(),
                        fingerprint_seed: options.seed.bytes(),
                        fingerprint_key_inputs: self.product.fingerprint_key_inputs,
                    })
                } else {
                    Ok(ExistentialOutcome::Trapped {
                        stem: ModelPath {
                            initial: u32::try_from(initial)
                                .map_err(|_| fault("initial-index-fits-u32"))?,
                            steps: Vec::new(),
                        },
                    })
                }
            }
            (None, None) => Ok(match wanted.into_iter().collect::<Option<Vec<_>>>() {
                Some(lassos) if self.open.is_empty() && matches!(self.end, RunEnd::Completed) => {
                    ExistentialOutcome::Witnessed { lassos }
                }
                Some(lassos) => ExistentialOutcome::WitnessedUnchecked {
                    lassos,
                    end: retained_end(self.end)?,
                    open: self.open_causes(),
                },
                None => ExistentialOutcome::NoDecision {
                    end: retained_end(self.end)?,
                    open: self.open_causes(),
                },
            }),
        }
    }

    fn open_causes(&self) -> BTreeSet<OpenCause> {
        self.open.values().copied().collect()
    }

    /// The index of the initial state of the subject whose state key is
    /// `state_key`: the first with it.
    fn initial_of(&self, key: &fsl_eval::simulation::StateKey) -> Result<usize, ModelCheckRefusal> {
        self.initials
            .iter()
            .position(|known| known == key)
            .ok_or_else(|| fault("a-root-component-is-an-initial-state"))
    }

    /// The state key of the model state of product state `id`.
    fn model_state_key(
        &self,
        id: ProductStateId,
        ctx: &EvalContext<'_>,
    ) -> Result<fsl_eval::simulation::StateKey, ModelCheckRefusal> {
        let rebuilt = self.product.state_at(id, ctx)?;
        let state = rebuilt
            .components
            .first()
            .ok_or_else(|| fault("a-product-state-has-its-component"))?;
        self.run
            .system
            .state_key(state, IdentityLimits::default(), ctx)
            .map(|(bytes, _)| fsl_eval::simulation::StateKey::from_canonical_bytes(bytes))
            .map_err(key_refusal)
    }

    /// `initial`'s part of the product: what is reachable from the product
    /// states whose model state is that initial state's.
    fn part(&self, initial: usize, ctx: &EvalContext<'_>) -> Result<Part, ModelCheckRefusal> {
        let graph = &self.product.graph;
        let state_key = self.initials.get(initial);
        let mut roots = Vec::new();
        for root in graph.initial() {
            if Some(&self.model_state_key(*root, ctx)?) == state_key {
                roots.push(*root);
            }
        }
        let mut members = Vec::new();
        let mut known: BTreeSet<ProductStateId> = roots.iter().copied().collect();
        let mut found_by = BTreeMap::new();
        let mut queue: VecDeque<ProductStateId> = roots.iter().copied().collect();
        while let Some(at) = queue.pop_front() {
            members.push(at);
            for (position, edge) in graph.outgoing(at).enumerate() {
                if known.insert(edge.target) {
                    found_by.insert(edge.target, (at, position));
                    queue.push_back(edge.target);
                }
            }
        }
        Ok(Part {
            members,
            found_by,
            roots,
        })
    }

    /// The edges of the path through `part`'s discovery tree to `at`, and the
    /// root it starts from.
    fn stem(
        &self,
        part: &Part,
        at: ProductStateId,
    ) -> Result<Vec<&RetainedEdge<HyperTransition>>, ModelCheckRefusal> {
        let mut path = Vec::new();
        let mut cursor = at;
        while let Some((source, position)) = part.found_by.get(&cursor) {
            path.push(
                self.product
                    .graph
                    .outgoing(*source)
                    .nth(*position)
                    .ok_or_else(|| fault("a-discovery-edge-is-retained"))?,
            );
            cursor = *source;
        }
        path.reverse();
        Ok(path)
    }

    /// The fairness kernels' view of the product, with the body automaton's
    /// acceptance sets. A body whose automaton has none (a safety body) accepts
    /// every run that has no bad prefix: the states the automaton still has a
    /// run in, so the `Dead` states the product keeps for UE-1 accept nothing.
    fn fair_model(&self, ctx: &EvalContext<'_>) -> Result<FairModel, ModelCheckRefusal> {
        let graph = &self.product.graph;
        let mut seen: BTreeSet<&ModelTransition> = BTreeSet::new();
        for edge in graph.edges() {
            if let Some([ComponentStep::Model(transition)]) = graph
                .transition(edge)
                .map(|transition| transition.0.as_slice())
            {
                seen.insert(transition);
            }
        }
        for state in graph.states() {
            for finding in &state.findings {
                if let HyperFinding::Enabled { transitions, .. } = finding {
                    seen.extend(transitions);
                }
            }
        }
        let transitions: Vec<ModelTransition> = seen.into_iter().cloned().collect();
        let numbered: BTreeMap<&ModelTransition, Identity> = transitions
            .iter()
            .enumerate()
            .map(|(index, transition)| (transition, Identity::new(widen(index))))
            .collect();
        let identity = |transition: &ModelTransition| {
            numbered
                .get(transition)
                .copied()
                .ok_or_else(|| fault("every-seen-transition-is-numbered"))
        };
        let mut fair = Graph::new();
        let mut vertices = Vec::with_capacity(graph.states().len());
        for state in graph.states() {
            let mut enabled = Vec::new();
            for finding in &state.findings {
                if let HyperFinding::Enabled { transitions, .. } = finding {
                    for transition in transitions {
                        enabled.push(identity(transition)?);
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
                let label = match transition.0.as_slice() {
                    [ComponentStep::Model(transition)] => {
                        EdgeLabel::Transition(identity(transition)?)
                    }
                    [ComponentStep::Stutter] => EdgeLabel::Stutter,
                    _ => return Err(fault("a-single-trace-step-is-one-component-step")),
                };
                fair.add_edge(vertex(source)?, vertex(edge.target)?, label)
                    .map_err(|_| fault("an-edge-joins-two-vertices"))?;
            }
        }
        let automaton = self.product.product.automaton();
        let count = automaton.acceptance_set_count();
        let accepting = |set: Option<usize>| -> Result<Vec<Vertex>, ModelCheckRefusal> {
            let mut members = Vec::new();
            for (index, _) in graph.states().iter().enumerate() {
                let state = self.product.state_at(
                    self.product
                        .graph
                        .id_at(index)
                        .expect("state indices name retained states"),
                    ctx,
                )?;
                let accepts = match (&state.property, set) {
                    (Property::After(at), Some(set)) => automaton.is_accepting_in(set, *at),
                    (Property::After(_), None) => true,
                    _ => false,
                };
                if accepts {
                    members.push(
                        vertices
                            .get(index)
                            .copied()
                            .ok_or_else(|| fault("a-member-is-a-vertex"))?,
                    );
                }
            }
            Ok(members)
        };
        let sets: Vec<Vec<Vertex>> = if count == 0 {
            vec![accepting(None)?]
        } else {
            (0..count)
                .map(|set| accepting(Some(set)))
                .collect::<Result<_, _>>()?
        };
        for members in sets {
            fair.add_acceptance_set(members)
                .map_err(|_| fault("an-acceptance-member-is-a-vertex"))?;
        }
        let constraints = fairness_constraints(
            &self.run.system,
            self.run.fairness(),
            &transitions,
            identity,
        )?;
        Ok(FairModel {
            graph: fair,
            constraints,
        })
    }

    /// The fairness analyses of the whole graph over the states the run fully
    /// expanded and left no cause open at, which no state's unknown enabled
    /// operations can have touched (computed once for every part). `Err` is the
    /// end of a cancelled run.
    #[implements("FR-181-AC-16")]
    fn analyses(
        &self,
        fair: &FairModel,
        ctx: &EvalContext<'_>,
    ) -> Result<Result<Vec<Analysis>, RunEnd>, ModelCheckRefusal> {
        let graph = &self.product.graph;
        let vertices: Vec<Vertex> = fair.graph.vertices().collect();
        let within: BTreeSet<Vertex> = graph
            .states()
            .iter()
            .enumerate()
            .filter(|(index, state)| {
                state.expanded
                    && !self.open.contains_key(
                        &self
                            .product
                            .graph
                            .id_at(*index)
                            .expect("open-state index names a retained state"),
                    )
            })
            .filter_map(|(index, _)| vertices.get(index).copied())
            .collect();
        #[cfg(feature = "test-support")]
        {
            use crate::model_check::cancellation_probe::{visit, CancellationPoll};
            visit(CancellationPoll::Fairness);
        }
        match analyze(&fair.graph, &within, &fair.constraints, self.run.cancel) {
            Ok(analyses) => Ok(Ok(analyses)),
            Err(FairnessError::Cancelled) => {
                Ok(Err(self.run.cancelled_end(Some(self.end), ctx)?))
            }
            Err(FairnessError::UnknownVertex { .. } | FairnessError::EmptyLoop) => {
                Err(fault("the-fairness-graph-is-built-from-retained-states"))
            }
        }
    }

    /// The canonical lasso of `initial`'s part (ADR-018 CX-5): the stem is the
    /// path of the part's discovery tree to the first fair accepting component
    /// in the part's discovery order, and the loop is the greedy walk inside it.
    /// `Ok(None)` is a part with no fair accepting cycle among the states the
    /// run fully expanded, `Err` the end of a cancelled run. A cycle through a
    /// state the run did not fully expand is not counted: its enabled
    /// operations are not known.
    fn lasso(
        &self,
        fair: &FairModel,
        analyses: &[Analysis],
        part: &Part,
        initial: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<Result<Option<LassoWitness>, RunEnd>, ModelCheckRefusal> {
        let graph = &self.product.graph;
        let rank: BTreeMap<usize, usize> = part
            .members
            .iter()
            .enumerate()
            .map(|(rank, id)| (id.index(), rank))
            .collect();
        let first = |analysis: &&Analysis| {
            analysis
                .vertices()
                .iter()
                .filter_map(|vertex| rank.get(&vertex.index()))
                .min()
                .copied()
        };
        // A part is closed under successors, so a component of the whole
        // graph lies in it or is disjoint from it.
        let in_part = |analysis: &&Analysis| first(analysis).is_some();
        let Some(passing) = Analysis::fair_in(analyses)
            .filter(in_part)
            .min_by_key(|analysis| first(analysis))
        else {
            return Ok(Ok(None));
        };
        let Some(entry) = passing
            .vertices()
            .iter()
            .copied()
            .min_by_key(|vertex| rank.get(&vertex.index()).copied())
        else {
            return Err(fault("a-component-has-a-vertex"));
        };
        let component: BTreeSet<Vertex> = passing.vertices().iter().copied().collect();
        let walk = fair.greedy_loop(&component, passing.removed(), entry)?;
        let loop_path = fair
            .loop_edges_with(&walk, |vertex| graph.id_at(vertex.index()))?
            .into_iter()
            .map(|(source, position)| {
                graph
                    .outgoing(source)
                    .nth(position)
                    .ok_or_else(|| fault("a-loop-edge-is-retained"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let entry = self
            .product
            .graph
            .id_at(entry.index())
            .expect("fair entry names a retained state");
        let stem = self.stem(part, entry)?;
        let terminal = loop_path.iter().any(|edge| {
            self.product
                .graph
                .transition(edge)
                .is_some_and(|transition| {
                    matches!(transition.0.as_slice(), [ComponentStep::Stutter])
                })
        });
        let mut steps = self.model_steps(&stem, ctx)?;
        let loop_entry = steps.len();
        if !terminal {
            steps.extend(self.model_steps(&loop_path, ctx)?);
        }
        Ok(Ok(Some(LassoWitness {
            lasso: ModelLasso {
                path: ModelPath {
                    initial: u32::try_from(initial).map_err(|_| fault("initial-index-fits-u32"))?,
                    steps,
                },
                loop_entry: u32::try_from(loop_entry).map_err(|_| fault("loop-entry-fits-u32"))?,
            },
            source: WitnessSource::Explored,
        })))
    }

    /// The model steps of `edges`, each with the state key of its post-state. The
    /// terminal stutter steps of a path are all at its end and repeat the
    /// terminal state, so they are left out.
    fn model_steps(
        &self,
        edges: &[&RetainedEdge<HyperTransition>],
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<ModelStep>, ModelCheckRefusal> {
        let mut steps = Vec::with_capacity(edges.len());
        for edge in edges {
            let transition = self
                .product
                .graph
                .transition(edge)
                .ok_or_else(|| fault("a-retained-edge-has-a-transition"))?;
            match transition.0.as_slice() {
                [ComponentStep::Model(transition)] => steps.push(ModelStep {
                    transition: transition.clone(),
                    post_state: self.model_state_key(edge.target, ctx)?,
                    delay: None,
                }),
                [ComponentStep::Stutter] => {}
                _ => return Err(fault("a-single-trace-step-is-one-component-step")),
            }
        }
        Ok(steps)
    }

    /// Whether the state at `id` leaves its part closed for `Trapped`. A
    /// state the body automaton has no run from accepts nothing, and neither
    /// does any state after it, so one the run did not expand hides no
    /// witness, provided its contract conjunctions all have a value: one
    /// without is never read as a disabled step (ADR-018 UE-6). It stays
    /// open for `Witnessed`, which also needs every letter beyond it.
    #[implements("FR-181-AC-13")]
    fn closed_for_trap(
        &self,
        id: ProductStateId,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, ModelCheckRefusal> {
        Ok(match self.open.get(&id) {
            None => true,
            Some(OpenCause::UndecidedSuccessor) => false,
            Some(_) => {
                let state = self.product.state_at(id, ctx)?;
                state.property == Property::Dead && !state.has_unknown_successors()
            }
        })
    }

    /// The `Undefined` outcome for the product state `at`, whose letter has no
    /// value (ADR-023 HV-8): the canonical breadth-first path to it, `where`
    /// naming its position, and the evaluator's cause.
    fn undefined(
        &self,
        at: ProductStateId,
        ctx: &EvalContext<'_>,
    ) -> Result<ExistentialOutcome, ModelCheckRefusal> {
        let graph = &self.product.graph;
        let Some(node) = graph.state(at) else {
            return Err(fault("an-undefined-state-is-retained"));
        };
        let state = self.product.state_at(at, ctx)?;
        let (locus, transition, cause) = match &state.property {
            Property::Undefined { atom, cause, .. } => (
                UndefinedLocus::Atom(
                    filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                        atom.index(),
                    ),
                ),
                None,
                cause.clone(),
            ),
            _ => {
                let Some(contract) = Self::undefined_contract_of(&node.findings) else {
                    return Err(fault("an-undefined-state-is-undefined"));
                };
                (
                    UndefinedLocus::Contract(contract.clause),
                    contract.guard_of,
                    contract.cause,
                )
            }
        };
        let (root, path) =
            tree_path(graph, at).ok_or_else(|| fault("a-state-belongs-to-the-retained-graph"))?;
        let steps = self.model_steps(&path, ctx)?;
        // A stutter step follows a terminal state, which reads its letter once.
        if steps.len() != path.len() {
            return Err(fault("an-undefined-letter-is-reached-by-model-steps"));
        }
        let initial = self.initial_of(&self.model_state_key(root, ctx)?)?;
        let position = widen(steps.len());
        let state_key = self.model_state_key(at, ctx)?;
        Ok(ExistentialOutcome::Undefined {
            stem: ModelPath {
                initial: u32::try_from(initial).map_err(|_| fault("initial-index-fits-u32"))?,
                steps,
            },
            undefined: UndefinedEvaluation {
                site: UndefinedSite {
                    position,
                    state_key,
                    locus,
                    transition,
                    time: None,
                },
                cause,
            },
        })
    }

    /// The first contract conjunction with no value among a state's findings,
    /// in the order its expansion recorded them (ADR-018 UE-6).
    #[implements("FR-181-AC-15")]
    fn undefined_contract_of(
        findings: &[HyperFinding],
    ) -> Option<fsl_eval::simulation::model::UndefinedContract> {
        findings.iter().find_map(|finding| match finding {
            HyperFinding::Contract { finding, .. } => finding.undefined_contract(),
            _ => None,
        })
    }
}

/// The `match` seam of a clause with none: an HP-5 clause admits no `match`
/// block (ADR-023 SE-1), so every joint step is matched.
struct Unmatched;

impl fsl_eval::hyper::StepMatch for Unmatched {
    fn universal(
        &self,
        _instance: &[ParameterBinding],
        _steps: &[fsl_eval::hyper::StepLabel<'_>],
        _ctx: &mut EvalContext<'_>,
    ) -> Result<fsl_eval::hyper::MatchReading, fsl_eval::hyper::MatchIncomplete> {
        Ok(fsl_eval::hyper::MatchReading::Holds)
    }

    fn existential(
        &self,
        _instance: &[ParameterBinding],
        _steps: &[fsl_eval::hyper::StepLabel<'_>],
        _ctx: &mut EvalContext<'_>,
    ) -> Result<fsl_eval::hyper::MatchReading, fsl_eval::hyper::MatchIncomplete> {
        Ok(fsl_eval::hyper::MatchReading::Holds)
    }
}

/// An event-position HP-5 run (FR-173 "Event-position form", ADR-023 SE-4,
/// SE-5): from each initial state, search the closed finite executions of the
/// subject, in the canonical order, for one on which the body holds. The
/// instance is `ClosedWitnessed` with one closed witness per initial state, or
/// `Trapped` at the first initial state from which the exhausted search holds
/// none.
fn decide_closed(
    request: &SingleExistentialRequest<'_>,
    system: &ModelSystem<'_>,
    bindings: &[Vec<ParameterBinding>],
    seed: u64,
    budgets: Budgets,
    ctx: &mut EvalContext<'_>,
) -> Result<SingleExistentialRun, ModelCheckRefusal> {
    use fsl_eval::hyper::{
        closed_executions, horizon, judge_closed_tuple, ClosedInputs, ClosedStop, ClosedVerdict,
    };
    let evaluator_clause = request.evaluator_clause;
    let depth = horizon(evaluator_clause.formula()).ok_or_else(|| fault("a-body-has-a-horizon"))?;
    let limits = request.limits;
    let mut stats = RunStats::default();
    let executions = match closed_executions(
        system,
        depth,
        limits.limits.max_states,
        &std::collections::BTreeSet::new(),
        ctx,
    ) {
        Ok(executions) => executions,
        Err(ClosedStop::Undefined { prefix, contract }) => {
            // The state's contract conjunction has no value: the instance is
            // refuted there, never read as a disabled step (ADR-018 UE-6).
            let steps: Vec<ModelStep> = prefix
                .steps
                .iter()
                .map(|step| ModelStep {
                    transition: step.transition.clone(),
                    post_state: step.post_state.clone(),
                    delay: None,
                })
                .collect();
            let (_, state_key) = prefix
                .states
                .last()
                .ok_or_else(|| fault("a-closed-prefix-has-a-state"))
                .and_then(|state| {
                    system
                        .state_key(state, IdentityLimits::default(), ctx)
                        .map_err(key_refusal)
                })?;
            stats.depth = depth;
            let position = widen(steps.len());
            let stem = ModelPath {
                initial: u32::try_from(prefix.initial).map_err(|_| fault("an-initial-fits-u32"))?,
                steps,
            };
            let undefined = UndefinedEvaluation {
                site: UndefinedSite {
                    position,
                    state_key,
                    locus: UndefinedLocus::Contract(contract.clause),
                    transition: contract.guard_of,
                    time: None,
                },
                cause: contract.cause,
            };
            // Every instance names the same refutation: each takes its own
            // checked copy.
            let mut instances = Vec::with_capacity(bindings.len());
            for binding in bindings {
                instances.push(ExistentialInstanceOutcome {
                    certificate: None,
                    instance: named(binding),
                    outcome: ExistentialOutcome::Undefined {
                        stem: copy_path(&stem, ctx).map_err(stopped_refusal)?,
                        undefined: undefined
                            .copy_within(ctx.bounds(), ctx.builder())
                            .map_err(stopped_refusal)?,
                    },
                    sampled: Vec::new(),
                    walks_stopped: 0,
                    stats,
                });
            }
            return Ok(SingleExistentialRun {
                phase0_started: false,
                run_end: None,
                instances,
                seed,
            });
        }
        Err(stop) => {
            let (end, open) = match stop {
                ClosedStop::Undefined { .. } => return Err(fault("an-undefined-stop-is-handled")),
                ClosedStop::Refused => (
                    RunEnd::Completed,
                    BTreeSet::from([OpenCause::UndecidedSuccessor]),
                ),
                ClosedStop::Encoding(refusal) => return Err(ModelCheckRefusal::Encoding(refusal)),
                ClosedStop::Cancelled(stop) => match exec::record(ctx, stop) {
                    Ok(record) => (halt_of(record).into_end(ctx)?, BTreeSet::new()),
                    Err(other) => return Err(stopped_refusal(other)),
                },
                ClosedStop::Executions { limit } => (
                    RunEnd::Stopped(ModelCheckLimit::MaxStates.stop_record(widen(limit), None)),
                    BTreeSet::new(),
                ),
                ClosedStop::Expansion(stop) => (
                    expansion_stop(stop, budgets, ctx)?.into_end(ctx)?,
                    BTreeSet::new(),
                ),
            };
            let end = end.try_into_shared(ctx.bounds(), ctx.builder()).map_err(
                |(original, failure)| ModelCheckRefusal::GraphStopRetention {
                    original: Box::new(original),
                    failure,
                },
            )?;
            return Ok(SingleExistentialRun {
                phase0_started: false,
                run_end: None,
                instances: bindings
                    .iter()
                    .map(|binding| {
                        Ok(ExistentialInstanceOutcome {
                            certificate: None,
                            instance: named(binding),
                            outcome: ExistentialOutcome::NoDecision {
                                end: retained_end(&end)?,
                                open: open.clone(),
                            },
                            sampled: Vec::new(),
                            walks_stopped: 0,
                            stats,
                        })
                    })
                    .collect::<Result<Vec<_>, ModelCheckRefusal>>()?,
                seed,
            });
        }
    };
    stats.product_states = widen(executions.len());
    stats.depth = depth;
    let initials = system
        .try_initial(ctx)
        .map_err(|stop| {
            if stop.stop_record().is_some() {
                ModelCheckRefusal::StateUnobservable(stop)
            } else {
                not_simulated(fsl_eval::simulation::NotSimulated::native_construction(
                    stop,
                ))
            }
        })?
        .len();
    let matcher = Unmatched;
    let mut outcomes = Vec::with_capacity(bindings.len());
    for binding in bindings {
        let inputs = ClosedInputs {
            clause: evaluator_clause,
            instance: binding,
            letters: request.letters,
            matcher: &matcher,
        };
        let mut paths = Vec::with_capacity(initials);
        let mut trapped = None;
        let mut undefined = None;
        let mut stopped: Option<RunEnd> = None;
        'initials: for initial in 0..initials {
            let mut witness = None;
            for execution in executions
                .iter()
                .filter(|candidate| candidate.initial == initial)
            {
                match judge_closed_tuple(&inputs, &[execution], ctx) {
                    ClosedVerdict::Holds => {
                        witness = Some(execution);
                        break;
                    }
                    // An atom of the body has no value on the execution
                    // (ADR-023 HV-8): the instance is refuted at that position.
                    ClosedVerdict::Undefined(found) => {
                        let fsl_eval::hyper::ClosedLocus::Atom(atom) = found.locus else {
                            return Err(fault("a-single-closed-body-reads-no-match"));
                        };
                        let position = usize::try_from(found.position)
                            .map_err(|_| fault("a-position-fits-usize"))?;
                        let state_key = fsl_eval::hyper::closed_state_key(
                            system,
                            evaluator_clause,
                            execution,
                            found.position,
                            ctx,
                        )
                        .map_err(key_refusal)?
                        .ok_or_else(|| fault("an-undefined-position-is-a-state"))?;
                        undefined = Some((
                            ModelPath {
                                initial: u32::try_from(initial)
                                    .map_err(|_| fault("an-initial-fits-u32"))?,
                                steps: execution
                                    .steps
                                    .iter()
                                    .take(position)
                                    .map(|step| ModelStep {
                                        transition: step.transition.clone(),
                                        post_state: step.post_state.clone(),
                                        delay: None,
                                    })
                                    .collect(),
                            },
                            UndefinedEvaluation {
                                site: UndefinedSite {
                                    position: found.position,
                                    state_key,
                                    locus: UndefinedLocus::Atom(
                                        filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                                            atom.index(),
                                        ),
                                    ),
                                    transition: None,
                                    time: None,
                                },
                                cause: found.cause,
                            },
                        ));
                        break 'initials;
                    }
                    ClosedVerdict::NativeConstruction(outcome) => {
                        return Err(match outcome.allocation_stop() {
                            Some(stop) => not_simulated(
                                fsl_eval::simulation::NotSimulated::native_construction(stop),
                            ),
                            None => fault("a-native-construction-outcome-retains-its-allocation"),
                        });
                    }
                    ClosedVerdict::Fault(internal) => {
                        return Err(ModelCheckRefusal::Fault(internal));
                    }
                    // A reading that stopped settles no witness: the search is
                    // incomplete, never a trap.
                    ClosedVerdict::Incomplete(record) => {
                        stopped = Some(RunEnd::Stopped(*record));
                        break 'initials;
                    }
                    ClosedVerdict::Stopped { stop, .. } => {
                        let record = match exec::record(ctx, stop) {
                            Ok(record) => record,
                            Err(other) => return Err(stopped_refusal(other)),
                        };
                        stopped = Some(RunEnd::Stopped(*record));
                        break 'initials;
                    }
                    ClosedVerdict::FamilyIncomplete(cause) => {
                        stopped = Some(RunEnd::Incomplete(
                            IncompleteCause::FamilySemanticIncomplete(cause),
                        ));
                        break 'initials;
                    }
                    ClosedVerdict::FamilyIncompleteShared(cause) => {
                        stopped = Some(RunEnd::Incomplete(
                            IncompleteCause::SharedFamilySemanticIncomplete(cause),
                        ));
                        break 'initials;
                    }
                    ClosedVerdict::MatchUndetermined { .. } => {
                        stopped = Some(RunEnd::Incomplete(IncompleteCause::ResourceExhausted));
                        break 'initials;
                    }
                    ClosedVerdict::UniversalUnmatched
                    | ClosedVerdict::ExistentialUnmatched
                    | ClosedVerdict::Violated { .. } => {}
                }
            }
            let Some(execution) = witness else {
                trapped = Some(initial);
                break;
            };
            paths.push(ModelPath {
                initial: u32::try_from(initial).map_err(|_| fault("an-initial-fits-u32"))?,
                steps: execution
                    .steps
                    .iter()
                    .map(|step| ModelStep {
                        transition: step.transition.clone(),
                        post_state: step.post_state.clone(),
                        delay: None,
                    })
                    .collect(),
            });
        }
        let outcome = match (stopped, undefined, trapped) {
            (Some(end), _, _) => ExistentialOutcome::NoDecision {
                end,
                open: BTreeSet::new(),
            },
            (None, Some((stem, undefined)), _) => ExistentialOutcome::Undefined { stem, undefined },
            (None, None, Some(initial)) => ExistentialOutcome::Trapped {
                stem: ModelPath {
                    initial: u32::try_from(initial).map_err(|_| fault("an-initial-fits-u32"))?,
                    steps: Vec::new(),
                },
            },
            (None, None, None) => ExistentialOutcome::ClosedWitnessed { paths },
        };
        outcomes.push(ExistentialInstanceOutcome {
            certificate: None,
            instance: named(binding),
            outcome,
            sampled: Vec::new(),
            walks_stopped: 0,
            stats,
        });
    }
    Ok(SingleExistentialRun {
        phase0_started: false,
        run_end: None,
        instances: outcomes,
        seed,
    })
}

#[cfg(test)]
mod certificate_spill_tests {
    use super::*;
    use crate::counter::CounterStarts as _;
    use filament_semantic_value::checking::CheckMode;
    use fsl_eval::hyper::CheckedHyperLetters;
    use fsl_eval::simulation::model::ModelSystem;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-8", "FR-126-AC-34", "FR-126-AC-35", "FR-181-AC-8")]
    fn checked_single_witness_preserves_certificate_spill_read_failure() {
        struct FailureScope;

        impl Drop for FailureScope {
            fn drop(&mut self) {
                INJECT_CERTIFICATE_KEY_READ_FAILURE_SEED
                    .store(0, std::sync::atomic::Ordering::Relaxed);
            }
        }

        let document = crate::counter::document(false);
        let body = concat!(
            "hyper H using t0 over behaviours (v: M::Counter) ",
            "exists trace a of M { always holds((v.value >= 0) @ a) }\n"
        );
        let package = crate::counter::package_with_mode(&document, body, CheckMode::Linked);
        let [clause] = package.checked().hyper_clauses() else {
            panic!("the checked fixture has one single-existential clause");
        };
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let letters_initial = vec![documents.start("letters", &[("a", 0)])];
        let run_initial = vec![documents.start("run", &[("a", 0)])];
        let letters_subject =
            crate::counter::subject(&package, &documents, letters_initial, &["a"]);
        let subject = crate::counter::subject(&package, &documents, run_initial, &["a"]);

        let result = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            let system = ModelSystem::new(letters_subject.simulation, ctx)
                .expect("the hyper letter system is admitted");
            let letters = CheckedHyperLetters::new(&package, clause, vec![&system], ctx)
                .expect("the checked hyper letters are admitted");
            let mut limits = ModelCheckLimits::default();
            limits.witness_samples = 0;
            INJECT_CERTIFICATE_KEY_READ_FAILURE_SEED
                .store(CERTIFICATE_KEY_READ_FAILURE_SEED, std::sync::atomic::Ordering::Relaxed);
            let _failure_scope = FailureScope;
            check_single_existential(
                SingleExistentialRequest {
                    clause,
                    evaluator_clause: clause,
                    subject,
                    letters: &letters,
                    limits,
                    fingerprint: None,
                    spill_memory_ceiling_bytes: Some(
                        fsl_replay_base::model_check::spill::Resident::minimum(),
                    ),
                    max_depth: None,
                    seed: Some(CERTIFICATE_KEY_READ_FAILURE_SEED),
                },
                ctx,
            )
        });

        let Err(ModelCheckRefusal::SpillStorage(error)) = result else {
            panic!("certificate key read failure prevents checked witness publication: {result:?}");
        };
        assert_eq!(error.store, "seen-set");
        assert_eq!(error.operation, "read");
        assert_eq!(error.category, "other");
        assert_eq!(error.segment, Some(1), "the fault reaches the product spill segment");
        assert_eq!(error.requested_bytes, None);
        assert_eq!(
            INJECT_CERTIFICATE_KEY_READ_FAILURE_SEED.load(std::sync::atomic::Ordering::Relaxed),
            0
        );
    }
}
