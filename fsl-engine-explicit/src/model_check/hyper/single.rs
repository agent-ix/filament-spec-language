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
//! A witnessed instance carries its retained product's closure certificate;
//! the core checks closure and replays witnesses during settlement.

use filament_checked::model::hyper::CheckedHyperClause;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use fsl_foundation::budget::OutputAdmission;

use filament_checked::model::hyper::HyperForm;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Cancel, Meter, ScalarLimits};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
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
use fsl_eval::simulation::{
    ExpansionStop, Limit, Outcome, SampleProvenance, StopReason, TransitionSystem,
};
use fsl_eval::temporal::{evaluate_tuple, ComponentTrace, TemporalOutcome};
use fsl_replay_base::certificate::product::vocabulary::ProductEvidence;
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::{
    ModelStep, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::model_check::existential_outcome::{
    ExistentialInstanceOutcome, ExistentialOutcome,
};
use fsl_replay_base::model_check::limits::{meter_bound, DEFAULT_WITNESS_SEED};
use fsl_replay_base::model_check::outcome::{ProductStateKey, RunStats};
use fsl_replay_base::model_check::state_graph::{
    LassoWitness, ModelLasso, ModelPath, OpenCause, WitnessSource,
};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use fsl_replay_base::proof_result::state_graph_record::RunEnd;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};

use ix_trace_rs::implements;

use super::{
    fault, instances, retain_with_fingerprint, tree_path, widen, FairModel, HyperGraph, Positions,
    ProductStateId, RetainedEdge, Totals, BOUND_POSITIONS,
};
use crate::model_check::check::not_simulated;
use crate::model_check::fair_walk::fairness_constraints;
use crate::model_check::refusal::HyperRefusal;
use crate::model_check::refusal::ModelCheckRefusal;
use crate::model_check::state_graph::{
    budget_is_ceiling, cancelled, expansion_stop, retained_end, sampler, step_ceiling, stopped,
    trace_index, trace_indices_fit, Budgets, Halt,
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
    /// The evaluation meter budget of each atom and each candidate's body.
    pub meter: ScalarLimits,
    /// The request's retained-working-state R ledger.
    pub retained: Option<&'a fsl_foundation::budget::Budget>,
}

/// What one HP-5 run returns.
#[derive(Debug)]
pub struct SingleExistentialRun {
    /// Each instance's decision, in the canonical instance order of the
    /// clause's object parameters (ADR-023 HS-3); none for a clause with no
    /// instance (FR-125 `NoInstance`).
    pub instances: Vec<ExistentialInstanceOutcome>,
    /// The seed selected for this run. It is used only when `phase0_started` is true.
    pub seed: u64,
    /// Whether the native sampler was actually invoked for at least one walk.
    pub phase0_started: bool,
}

/// Decide an HP-5 item (FR-181).
///
/// `output_owner` funds shared run ends retained across instance decisions.
///
/// # Errors
///
/// [`ModelCheckRefusal`] as [`check_model`](crate::model_check::check_model)
/// returns it for a subject that does not admit or has an unbounded root, and
/// [`HyperRefusal`] for a clause that is not HP-5.
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
pub fn check_single_existential(
    request: SingleExistentialRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<SingleExistentialRun, ModelCheckRefusal> {
    check_single_existential_capturing(request, output_owner, cancel, None)
}

#[implements("FR-621-AC-37", "FR-173-AC-6")]
#[doc(hidden)]
pub fn check_single_existential_capturing(
    request: SingleExistentialRequest<'_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
) -> Result<SingleExistentialRun, ModelCheckRefusal> {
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
        meter: request.subject.simulation.limits.meter,
        max_candidates: request.subject.simulation.limits.expansion.max_candidates,
    };
    let no_initial = request.subject.simulation.initial.is_empty();
    let Some(alias) = clause.identity().aliases().first() else {
        return Err(HyperRefusal::NotSingleExistential {
            form: clause.form(),
        }
        .into());
    };
    let system =
        ModelSystem::for_hyper_alias(request.subject.simulation.clone(), clause, alias.as_str())
            .map_err(|failure| ModelCheckRefusal::Admission(Box::new(failure)))?;
    check_model_bounds(&system, BOUND_POSITIONS).map_err(not_simulated)?;
    // An empty claim lists no instance; the run then carries none and its
    // consumer settles the typed outcome from the subject (FR-125-AC-13).
    let bindings =
        instances(clause, std::slice::from_ref(&system), &|_| Ok(0))?.unwrap_or_default();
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
            seed,
        });
    }
    if clause.profile() == TemporalProfile::EventPositionFalseExtension {
        return decide_closed(
            &request,
            &system,
            &bindings,
            seed,
            budgets,
            output_owner,
            cancel,
        );
    }
    let mut run = Run {
        request: &request,
        system,
        budgets,
        seed,
        cancel,
        output_owner: RefCell::new(output_owner),
        phase0_started: false,
        accounting: accounting.map(RefCell::new),
    };
    run.decide(&bindings)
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
    fn state_at(&self, id: ProductStateId) -> Result<HyperState, ModelCheckRefusal> {
        self.graph
            .state_at(&self.product, id)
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
    initials: Vec<fsl_eval::simulation::StateKey>,
}

struct Run<'r, 'a, 'capture> {
    request: &'r SingleExistentialRequest<'a>,
    system: ModelSystem<'a>,
    budgets: Budgets,
    seed: u64,
    cancel: &'r Cancel,
    // Sequential retention operations borrow the same request owner only for the admission.
    output_owner: RefCell<&'r mut OutputAdmission>,
    phase0_started: bool,
    accounting: Option<RefCell<&'capture mut Result<ItemAccounting, AccountingError>>>,
}

impl fsl_eval::hyper::HyperWorkAdmission for Run<'_, '_, '_> {
    fn admit_tuple(
        &self,
    ) -> Result<(), fsl_eval::hyper::HyperAdmissionFailure> {
        match self.output_owner.borrow_mut().admit_work(1) {
            Ok(()) => Ok(()),
            Err(fsl_foundation::budget::OutputAdmissionFailure::Work { limit, .. }) => {
                Err(fsl_eval::hyper::HyperAdmissionFailure::Work(limit))
            }
            Err(fsl_foundation::budget::OutputAdmissionFailure::OutputBytes { .. }) => {
                Err(fsl_eval::hyper::HyperAdmissionFailure::Fault(InternalFault::new(
                    "hyper-admission",
                    "tuple-work-cannot-fail-output-bytes",
                )))
            }
        }
    }

    fn admit_retained(
        &self,
        bytes: u64,
    ) -> Result<(), fsl_eval::hyper::HyperAdmissionFailure> {
        let Some(retained) = self.request.retained else {
            return Ok(());
        };
        match retained.charge(
            fsl_foundation::Setting::AnalysisRetainedBytes,
            bytes,
        ) {
            Ok(()) => Ok(()),
            Err(fsl_foundation::budget::BudgetStop::Limit(limit)) => {
                Err(fsl_eval::hyper::HyperAdmissionFailure::Retained(
                    limit.configured_bound(),
                ))
            }
            Err(fsl_foundation::budget::BudgetStop::Cancelled(source)) => {
                Err(fsl_eval::hyper::HyperAdmissionFailure::Cancelled(source))
            }
            Err(fsl_foundation::budget::BudgetStop::Accounting(_)
            | fsl_foundation::budget::BudgetStop::NotHeld(_)) => {
                Err(fsl_eval::hyper::HyperAdmissionFailure::Fault(InternalFault::new(
                    "hyper-admission",
                    "retained-accounting-failed",
                )))
            }
        }
    }
}

impl<'a> Run<'_, 'a, '_> {
    #[implements("FR-181-AC-1")]
    fn decide(
        &mut self,
        bindings: &[Vec<ParameterBinding>],
    ) -> Result<SingleExistentialRun, ModelCheckRefusal> {
        let sampled = match self.sample(bindings)? {
            Ok(sampled) => sampled,
            Err(halt) => {
                // Phase 0 stopped before any exploration: nothing is decided.
                let end = halt.into_end(&mut self.output_owner.borrow_mut())?;
                return Ok(SingleExistentialRun {
                    phase0_started: self.phase0_started,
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
        let mut totals = Totals::default();
        let mut instances = Vec::with_capacity(bindings.len());
        for (binding, sampled) in bindings.iter().zip(sampled) {
            let mut mine = Totals::default();
            let explored = self.explore(binding, &mut totals, &mut mine)?;
            let outcome = match &explored {
                Explored::Halted(end) => Self::undecided(&sampled.witnesses, retained_end(end)?),
                Explored::Product(product, end) => {
                    let initials = self
                        .system
                        .try_initial()
                        .map_err(|stop| {
                            not_simulated(fsl_eval::simulation::NotSimulated::native_construction(
                                stop,
                            ))
                        })?
                        .iter()
                        .map(|state| {
                            self.system
                                .state_key(state, IdentityLimits::default())
                                .map(|(bytes, _)| {
                                    fsl_eval::simulation::StateKey::from_canonical_bytes(bytes)
                                })
                                .map_err(ModelCheckRefusal::Encoding)
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    Decision {
                        run: self,
                        product,
                        end,
                        open: Self::open_states(product)?,
                        initials,
                    }
                    .decide(&sampled.witnesses)?
                }
            };
            let certificate = if matches!(outcome, ExistentialOutcome::Witnessed { .. }) {
                let Explored::Product(product, _) = &explored else {
                    return Err(fault("a-witnessed-instance-has-a-product"));
                };
                let members = product
                    .graph
                    .states()
                    .iter()
                    .enumerate()
                    .map(|(index, member)| {
                        let state = product.state_at(ProductStateId(index))?;
                        let key = match &member.key {
                            Some(bytes) => {
                                fsl_eval::simulation::StateKey::from_canonical_bytes(bytes.clone())
                            }
                            None => product
                                .product
                                .encoded_state_key(&state, IdentityLimits::default())
                                .map_err(ModelCheckRefusal::Encoding)?,
                        };
                        let key = ProductStateKey(key);
                        Ok((key, state.property, member.findings.clone()))
                    })
                    .collect::<Result<Vec<_>, ModelCheckRefusal>>()?;
                let edges = product
                    .graph
                    .edges()
                    .iter()
                    .map(|edge| {
                        Ok::<_, ModelCheckRefusal>((
                            edge.source.index(),
                            edge.target.index(),
                            product
                                .graph
                                .transition(edge)
                                .cloned()
                                .ok_or_else(|| fault("a-retained-edge-has-a-transition"))?,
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
            instances,
            seed: self.seed,
        })
    }

    /// Phase 0 for every instance (FR-166): `Err` is the stop that ended it.
    #[implements("FR-621-AC-37")]
    fn sample(
        &mut self,
        bindings: &[Vec<ParameterBinding>],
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
                witnesses: vec![None; count],
                stopped: 0,
            });
        }
        for initial in 0..count {
            for walk in 0..samples {
                if let Some(halt) = cancelled(self.cancel) {
                    return Ok(Err(halt));
                }
                let trace = trace_index(initial, samples, walk)?;
                let walked = match self.walk(&sampler, initial, trace)? {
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
                    match self.witness(binding, initial, candidate)? {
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
        let walked = fsl_eval::simulation::model::sample_model_walk(
            &self.system,
            initial,
            BOUND_POSITIONS,
            sampler,
            self.seed,
            trace,
            step_ceiling(limits, horizon),
            |state| {
                if let Some(halt) = cancelled(self.cancel) {
                    stop = Some(Ok(halt));
                    return true;
                }
                let key = match self.system.state_key(state, IdentityLimits::default()) {
                    Ok((key, _)) => key,
                    Err(refusal) => {
                        stop = Some(Err(ModelCheckRefusal::Encoding(refusal)));
                        return true;
                    }
                };
                let position = states.len();
                if let Some(entry) = seen.get(&key) {
                    revisit = Some(*entry);
                    return true;
                }
                seen.insert(key, position);
                states.push(state.clone());
                false
            },
        );
        if let Some(stop) = stop {
            return stop.map(Err);
        }
        let trace = walked.map_err(|refusal| match refusal {
            fsl_eval::simulation::NotSimulated::KeyEncoding(refusal) => {
                ModelCheckRefusal::Encoding(refusal)
            }
            _ => fault("phase-zero-walk-samples"),
        })?;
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
    ) -> Result<Result<Option<LassoWitness>, Halt>, ModelCheckRefusal> {
        let entry = candidate.entry;
        let length = candidate.states.len();
        let Some(loop_steps) = candidate.steps.get(entry..length) else {
            return Err(fault("a-revisit-has-the-steps-of-its-loop"));
        };
        let mut enabled: Vec<Vec<ModelTransition>> = Vec::with_capacity(loop_steps.len());
        for state in candidate.states.get(entry..).into_iter().flatten() {
            let expansion = match self.system.successors(state) {
                Ok(expansion) => expansion,
                Err(stop) => return expansion_stop(&stop, self.budgets).map(Err),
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
        let mut meter = Meter::new(self.request.meter).with_cancel(self.cancel.clone());
        let component = ComponentTrace::Lasso {
            prefix: widen(entry),
            loop_len: widen(length - entry),
        };
        let outcome = evaluate_tuple(
            self.request.evaluator_clause,
            &[component],
            &mut letters,
            &mut meter,
        )
        .map_err(|_| fault("the-evaluator-reads-the-candidate"))?;
        match outcome {
            TemporalOutcome::Holds => {}
            TemporalOutcome::Violated { .. } | TemporalOutcome::Undefined(_) => {
                return Ok(Ok(None))
            }
            TemporalOutcome::Incomplete(incomplete) => {
                return Ok(Err(cancelled(self.cancel).unwrap_or_else(|| {
                    stopped(
                        ModelCheckLimit::EvaluationMeter {
                            counter: incomplete.limit_kind,
                        },
                        incomplete.limit,
                    )
                })));
            }
            TemporalOutcome::WindowLimitReached(_) => {
                return Ok(Err(cancelled(self.cancel).unwrap_or_else(|| {
                    stopped(
                        ModelCheckLimit::EvaluationMeter {
                            counter: filament_exact::LimitKind::WorkUnits,
                        },
                        self.request.meter.work_units,
                    )
                })));
            }
            _ => return Err(fault("the-evaluator-reads-the-candidate-on-a-lasso")),
        }
        let entry = u32::try_from(entry).map_err(|_| fault("loop-entry-fits-u32"))?;
        Ok(Ok(Some(LassoWitness {
            lasso: ModelLasso {
                path: ModelPath {
                    initial: u32::try_from(initial).map_err(|_| fault("initial-index-fits-u32"))?,
                    steps: candidate.steps.clone(),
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
    ) -> Result<Explored<'x, 'a>, ModelCheckRefusal> {
        let limits = &self.request.limits;
        let built = HyperProduct::new(HyperInputs {
            systems: vec![&self.system],
            instance,
            body: self.request.evaluator_clause.formula(),
            profile: self.request.evaluator_clause.profile(),
            sense: BodySense::Itself,
            letters: self.request.letters,
            matcher: None,
            max_automaton_states: limits.max_automaton_states,
            meter: self.request.meter,
            work_admission: self,
            cancel: self.cancel,
            copy_swap: None,
            key_generators: Vec::new(),
            constraint: None,
        });
        let mut product = match built {
            Ok(product) => product,
            Err(fsl_eval::automaton::AutomatonError::StateLimit { limit }) => {
                return Ok(Explored::Halted(
                    stopped(ModelCheckLimit::MaxAutomatonStates, limit)
                        .into_end(&mut self.output_owner.borrow_mut())?,
                ))
            }
            Err(fsl_eval::automaton::AutomatonError::Work { limit_kind, limit }) => {
                return Ok(Explored::Halted(
                    stopped(
                        ModelCheckLimit::EvaluationMeter {
                            counter: limit_kind,
                        },
                        limit,
                    )
                    .into_end(&mut self.output_owner.borrow_mut())?,
                ))
            }
            Err(fsl_eval::automaton::AutomatonError::Cancelled(_)) => {
                return Ok(Explored::Halted(self.cancelled_end(None)?))
            }
            Err(other) => return Err(HyperRefusal::Automaton(other).into()),
        };
        if product.start().is_err() {
            return Ok(Explored::Halted(self.halt_end(&product)?));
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
                    stopped(ModelCheckLimit::SpillMemoryBytes, bytes)
                        .into_end(&mut self.output_owner.borrow_mut())?,
                ))
            }
        };
        let exploration = retain_with_fingerprint(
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
                (
                    RunEnd::Stopped {
                        cause: IncompleteCause::ResourceExhausted,
                        limit: Some(ReachedLimit { limit, value }),
                    },
                    false,
                )
            }
            Outcome::Cancelled { .. } => (self.cancelled_end(None)?, false),
            Outcome::Stopped { .. } => (self.halt_end(&product)?, false),
        };
        let end = end
            .try_into_shared(&mut self.output_owner.borrow_mut())
            .map_err(
                |(original, failure)| ModelCheckRefusal::GraphStopRetention {
                    original: Box::new(original),
                    failure,
                },
            )?;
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
    fn cancelled_end(&self, prior: Option<&RunEnd>) -> Result<RunEnd, ModelCheckRefusal> {
        let source = self
            .cancel
            .cause()
            .ok_or_else(|| fault("a-cancelled-run-has-a-cause"))?;
        if let Some(end @ RunEnd::StoppedShared { cause, limit: None }) = prior {
            if matches!(cause.as_ref(), IncompleteCause::Cancelled { source: held } if *held == source)
            {
                return retained_end(end);
            }
        }
        Halt {
            cause: IncompleteCause::Cancelled { source },
            limit: None,
        }
        .into_end(&mut self.output_owner.borrow_mut())
    }

    /// The end a product's recorded halt settles.
    fn halt_end(&self, product: &HyperProduct<'_, '_>) -> Result<RunEnd, ModelCheckRefusal> {
        use fsl_eval::hyper::HyperProductHalt as ProductHalt;
        let halt = product
            .take_halt()
            .ok_or_else(|| fault("a-stopped-expansion-recorded-its-halt"))?;
        let halt = match halt {
            ProductHalt::Expansion { stop, .. } => expansion_stop(&stop, self.budgets)?,
            ProductHalt::Meter(counter) => stopped(
                ModelCheckLimit::EvaluationMeter { counter },
                meter_bound(&self.request.meter, counter),
            ),
            ProductHalt::Work(limit) => stopped(
                ModelCheckLimit::EvaluationMeter {
                    counter: filament_exact::LimitKind::WorkUnits,
                },
                limit,
            ),
            ProductHalt::Retained(limit) => {
                stopped(ModelCheckLimit::AnalysisRetainedBytes, limit)
            }
            ProductHalt::Cancelled(source) => Halt {
                cause: IncompleteCause::Cancelled { source },
                limit: None,
            },
            ProductHalt::RuntimeInvariant(cause) => Halt {
                cause: IncompleteCause::RuntimeInvariant(cause),
                limit: None,
            },
            ProductHalt::ConstraintFamilyIncomplete(cause) => Halt {
                cause: IncompleteCause::FamilySemanticIncomplete(cause),
                limit: None,
            },
            ProductHalt::Automaton(limit) => stopped(ModelCheckLimit::MaxAutomatonStates, limit),
            ProductHalt::AutomatonKey(error) => return Err(HyperRefusal::Automaton(error).into()),
            ProductHalt::Atom(fsl_eval::model_subject::AtomStop::Unobservable(stop))
                if stop.is_internal_failure() =>
            {
                Halt {
                    cause: IncompleteCause::RuntimeInvariant(stop.cause),
                    limit: None,
                }
            }
            ProductHalt::Atom(stop) => return Err(super::atom_halt(stop)),
            ProductHalt::Encoding(refusal) => return Err(ModelCheckRefusal::Encoding(refusal)),
            ProductHalt::Fault(internal) => return Err(ModelCheckRefusal::Fault(internal)),
            ProductHalt::WitnessSet(_) => return Err(fault("a-single-trace-has-no-witness-set")),
            ProductHalt::ConstraintUndefined(_) => {
                return Err(fault("a-single-trace-selects-no-state-constraint"))
            }
        };
        halt.into_end(&mut self.output_owner.borrow_mut())
    }

    /// The product states the run did not fully expand (ADR-022 GM-6).
    fn open_states(
        product: &Product<'_, '_>,
    ) -> Result<BTreeMap<ProductStateId, OpenCause>, ModelCheckRefusal> {
        let mut open = BTreeMap::new();
        for (index, state) in product.graph.states().iter().enumerate() {
            let id = ProductStateId(index);
            if matches!(product.state_at(id)?.property, Property::Undefined { .. }) {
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
    fn undecided(witnesses: &[Option<LassoWitness>], end: RunEnd) -> ExistentialOutcome {
        let open = BTreeSet::new();
        match witnesses.iter().cloned().collect::<Option<Vec<_>>>() {
            Some(lassos) if !lassos.is_empty() => {
                ExistentialOutcome::WitnessedUnchecked { lassos, end, open }
            }
            _ => ExistentialOutcome::NoDecision { end, open },
        }
    }
}

impl<'a> Decision<'_, '_, '_, 'a, '_> {
    /// Decide the instance (FR-181 Outcomes).
    #[implements("FR-181-AC-13")]
    fn decide(
        &self,
        sampled: &[Option<LassoWitness>],
    ) -> Result<ExistentialOutcome, ModelCheckRefusal> {
        let graph = &self.product.graph;
        let count = self.initials.len();
        let mut wanted: Vec<Option<LassoWitness>> = (0..count)
            .map(|initial| sampled.get(initial).cloned().flatten())
            .collect();
        // The first trap, in subject order, and the rank in discovery order
        // it takes: the first product state of its initial state. An
        // undefined letter at that very state comes first: a position's
        // letter is read before the automaton steps on it (ADR-018 UE-4).
        let mut trap: Option<(usize, usize)> = None;
        let fair = self.fair_model()?;
        let analyses = if wanted.iter().any(Option::is_none) {
            match self.analyses(&fair)? {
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
            let part = self.part(initial)?;
            match self.lasso(&fair, &analyses, &part, initial)? {
                Ok(Some(witness)) => *slot = Some(witness),
                Ok(None) => {
                    let mut closed = !part.roots.is_empty();
                    for id in &part.members {
                        if !self.closed_for_trap(*id)? {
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
                self.product.state_at(ProductStateId(index))?.property,
                Property::Undefined { .. }
            ) || Self::undefined_contract_of(&state.findings).is_some()
            {
                undefined = Some(index);
                break;
            }
        }
        match (undefined, trap) {
            (Some(at), Some((_, rank))) if at <= rank => self.undefined(ProductStateId(at)),
            (Some(at), None) => self.undefined(ProductStateId(at)),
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
    ) -> Result<fsl_eval::simulation::StateKey, ModelCheckRefusal> {
        let rebuilt = self.product.state_at(id)?;
        let state = rebuilt
            .components
            .first()
            .ok_or_else(|| fault("a-product-state-has-its-component"))?;
        self.run
            .system
            .state_key(state, IdentityLimits::default())
            .map(|(bytes, _)| fsl_eval::simulation::StateKey::from_canonical_bytes(bytes))
            .map_err(ModelCheckRefusal::Encoding)
    }

    /// `initial`'s part of the product: what is reachable from the product
    /// states whose model state is that initial state's.
    fn part(&self, initial: usize) -> Result<Part, ModelCheckRefusal> {
        let graph = &self.product.graph;
        let state_key = self.initials.get(initial);
        let mut roots = Vec::new();
        for root in graph.initial() {
            if Some(&self.model_state_key(*root)?) == state_key {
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
    fn fair_model(&self) -> Result<FairModel, ModelCheckRefusal> {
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
            let source = ProductStateId(index);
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
                let state = self.product.state_at(ProductStateId(index))?;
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
    ) -> Result<Result<Vec<Analysis>, RunEnd>, ModelCheckRefusal> {
        let graph = &self.product.graph;
        let vertices: Vec<Vertex> = fair.graph.vertices().collect();
        let within: BTreeSet<Vertex> = graph
            .states()
            .iter()
            .enumerate()
            .filter(|(index, state)| {
                state.expanded && !self.open.contains_key(&ProductStateId(*index))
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
            Err(FairnessError::Cancelled) => Ok(Err(self.run.cancelled_end(Some(self.end))?)),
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
            .loop_edges(&walk)?
            .into_iter()
            .map(|(source, position)| {
                graph
                    .outgoing(source)
                    .nth(position)
                    .ok_or_else(|| fault("a-loop-edge-is-retained"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let stem = self.stem(part, ProductStateId(entry.index()))?;
        let terminal = loop_path.iter().any(|edge| {
            self.product
                .graph
                .transition(edge)
                .is_some_and(|transition| {
                    matches!(transition.0.as_slice(), [ComponentStep::Stutter])
                })
        });
        let mut steps = self.model_steps(&stem)?;
        let loop_entry = steps.len();
        if !terminal {
            steps.extend(self.model_steps(&loop_path)?);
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
                    post_state: self.model_state_key(edge.target)?,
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
    fn closed_for_trap(&self, id: ProductStateId) -> Result<bool, ModelCheckRefusal> {
        Ok(match self.open.get(&id) {
            None => true,
            Some(OpenCause::UndecidedSuccessor) => false,
            Some(_) => {
                let state = self.product.state_at(id)?;
                state.property == Property::Dead && !state.has_unknown_successors()
            }
        })
    }

    /// The `Undefined` outcome for the product state `at`, whose letter has no
    /// value (ADR-023 HV-8): the canonical breadth-first path to it, `where`
    /// naming its position, and the evaluator's cause.
    fn undefined(&self, at: ProductStateId) -> Result<ExistentialOutcome, ModelCheckRefusal> {
        let graph = &self.product.graph;
        let Some(node) = graph.state(at) else {
            return Err(fault("an-undefined-state-is-retained"));
        };
        let state = self.product.state_at(at)?;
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
        let (root, path) = tree_path(graph, at);
        let steps = self.model_steps(&path)?;
        // A stutter step follows a terminal state, which reads its letter once.
        if steps.len() != path.len() {
            return Err(fault("an-undefined-letter-is-reached-by-model-steps"));
        }
        let initial = self.initial_of(&self.model_state_key(root)?)?;
        Ok(ExistentialOutcome::Undefined {
            stem: ModelPath {
                initial: u32::try_from(initial).map_err(|_| fault("initial-index-fits-u32"))?,
                steps: steps.clone(),
            },
            undefined: UndefinedEvaluation {
                site: UndefinedSite {
                    position: widen(steps.len()),
                    state_key: self.model_state_key(at)?,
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
        _meter: &mut Meter,
    ) -> Result<fsl_eval::hyper::MatchReading, fsl_eval::hyper::MatchIncomplete> {
        Ok(fsl_eval::hyper::MatchReading::Holds)
    }

    fn existential(
        &self,
        _instance: &[ParameterBinding],
        _steps: &[fsl_eval::hyper::StepLabel<'_>],
        _meter: &mut Meter,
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
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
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
        cancel,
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
                        .state_key(state, IdentityLimits::default())
                        .map_err(ModelCheckRefusal::Encoding)
                })?;
            stats.depth = depth;
            let stem = ModelPath {
                initial: u32::try_from(prefix.initial).map_err(|_| fault("an-initial-fits-u32"))?,
                steps: steps.clone(),
            };
            let undefined = UndefinedEvaluation {
                site: UndefinedSite {
                    position: widen(steps.len()),
                    state_key,
                    locus: UndefinedLocus::Contract(contract.clause),
                    transition: contract.guard_of,
                    time: None,
                },
                cause: contract.cause,
            };
            return Ok(SingleExistentialRun {
                phase0_started: false,
                instances: bindings
                    .iter()
                    .map(|binding| ExistentialInstanceOutcome {
                        certificate: None,
                        instance: named(binding),
                        outcome: ExistentialOutcome::Undefined {
                            stem: stem.clone(),
                            undefined: undefined.clone(),
                        },
                        sampled: Vec::new(),
                        walks_stopped: 0,
                        stats,
                    })
                    .collect(),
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
                ClosedStop::Cancelled => (
                    cancelled(cancel)
                        .ok_or_else(|| fault("a-cancelled-run-has-a-cause"))?
                        .into_end(output_owner)?,
                    BTreeSet::new(),
                ),
                ClosedStop::Executions { limit } => (
                    RunEnd::Stopped {
                        cause: IncompleteCause::ResourceExhausted,
                        limit: Some(ReachedLimit {
                            limit: ModelCheckLimit::MaxStates,
                            value: widen(limit),
                        }),
                    },
                    BTreeSet::new(),
                ),
                ClosedStop::Expansion(stop) => (
                    expansion_stop(&stop, budgets)?.into_end(output_owner)?,
                    BTreeSet::new(),
                ),
            };
            let end = end
                .try_into_shared(output_owner)
                .map_err(
                    |(original, failure)| ModelCheckRefusal::GraphStopRetention {
                        original: Box::new(original),
                        failure,
                    },
                )?;
            return Ok(SingleExistentialRun {
                phase0_started: false,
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
        .try_initial()
        .map_err(|stop| {
            not_simulated(fsl_eval::simulation::NotSimulated::native_construction(
                stop,
            ))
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
            meter: request.meter,
            cancel,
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
                match judge_closed_tuple(&inputs, &[execution]) {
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
                        )
                        .map_err(ModelCheckRefusal::Encoding)?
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
                    ClosedVerdict::RuntimeInvariant(cause) => {
                        stopped = Some(RunEnd::Stopped {
                            cause: IncompleteCause::RuntimeInvariant(cause),
                            limit: None,
                        });
                        break 'initials;
                    }
                    // A reading that stopped settles no witness: the search is
                    // incomplete, never a trap.
                    ClosedVerdict::Incomplete {
                        limit: counter,
                        cancelled,
                        ..
                    } => {
                        stopped = Some(match cancelled {
                            Some(source) => RunEnd::Stopped {
                                cause: IncompleteCause::Cancelled { source },
                                limit: None,
                            },
                            None => RunEnd::Stopped {
                                cause: IncompleteCause::ResourceExhausted,
                                limit: Some(ReachedLimit {
                                    limit: ModelCheckLimit::EvaluationMeter { counter },
                                    value: meter_bound(&request.meter, counter),
                                }),
                            },
                        });
                        break 'initials;
                    }
                    ClosedVerdict::FamilyIncomplete(cause) => {
                        stopped = Some(RunEnd::Stopped {
                            cause: IncompleteCause::FamilySemanticIncomplete(cause),
                            limit: None,
                        });
                        break 'initials;
                    }
                    ClosedVerdict::FamilyIncompleteShared(cause) => {
                        stopped = Some(RunEnd::Stopped {
                            cause: IncompleteCause::SharedFamilySemanticIncomplete(cause),
                            limit: None,
                        });
                        break 'initials;
                    }
                    ClosedVerdict::MatchUndetermined { .. } => {
                        stopped = Some(RunEnd::Stopped {
                            cause: IncompleteCause::ResourceExhausted,
                            limit: None,
                        });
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
        instances: outcomes,
        seed,
    })
}
