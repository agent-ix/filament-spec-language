// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-170's HP-5 evidence arms, routed through FR-181's product semantics.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::certificate::scc::{has_fair_cycle, ProductGraph};
use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::hyper::HyperForm;
use filament_checked::model::state_graph::PredicateRole;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::{FormulaNodeId, TemporalProfile};
use filament_exact::{Cancel, LimitKind, Meter, ScalarLimits, ValueType};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::fairness::FairnessGranularity;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::fairness::{Constraint, EdgeLabel, Identity, Vertex};
use fsl_eval::hyper::{
    horizon, judge_closed_tuple, BodySense, CheckedHyperLetters, CheckedStepMatch, ClosedExecution,
    ClosedInputs, ClosedStep, ClosedVerdict, ComponentStep, HyperFinding, HyperInputs,
    HyperLetters, HyperProduct, HyperProductHalt, HyperState, HyperTransition,
    OutputHyperWorkAdmission, ParameterBinding, Property,
};
use fsl_eval::model_subject::AtomStop;
use fsl_eval::simulation::model::{
    guard_stop, GuardStop, ModelEvaluator, ModelSimState, ModelSystem,
};
use fsl_eval::simulation::{ExpansionLimit, TransitionSystem};
use fsl_eval::simulation::{IdentityMap, StateKey};
use fsl_eval::temporal::{
    evaluate_tuple, AtomReading, ComponentPosition, ComponentTrace, LetterStop, TemporalOutcome,
    TemporalPosition, TupleLetters,
};
use fsl_foundation::budget::OutputAdmission;
use ix_trace_rs::implements;

use crate::execute::refusal::ReplayRefusal;
use crate::model_check::counterexample::Lasso;
use crate::model_check::graph_replay::{inconclusive, replay_path, result, Position};
use crate::model_check::replay::{
    close_loop, fault, refused, unfair_constraint, LoopState, ModelTraceRefusal,
    Position as ReplayPosition,
};
use crate::model_check::state_graph::{
    GraphEvidence, ModelLasso, ModelPath, TrapClosure, WitnessPath, WitnessSource,
};
use fsl_replay_base::result::replay_values::{GraphReplayResult, GraphReplaySettlement};
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};

use crate::certificate::product::{
    ProductClosureRefusal, ProductClosureRequest, ProductInputs as _,
};
use crate::certificate::subject::SubjectPackage;
use fsl_eval::simulation::model::{ClaimInstances, NoClaimInstances};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use std::borrow::Cow;

/// The HP-5 alias and authored clause, both read by the checker from one owner.
#[doc(hidden)]
pub struct ExistentialCheckSubject<'a> {
    clause: Cow<'a, CheckedHyperClause>,
    system: ModelSystem<'a>,
    package: Option<&'a fsl_package_base::CheckedPackage>,
    max_candidates: u64,
    meter: ScalarLimits,
}

impl<'a> ExistentialCheckSubject<'a> {
    /// Rebuild the single alias without accepting a caller's model or evaluator.
    #[implements("FR-1051-AC-4", "FR-181-AC-5", "FR-940-AC-17")]
    #[doc(hidden)]
    pub fn from_request(
        request: &ProductClosureRequest<'a>,
    ) -> Result<Self, ProductClosureRefusal> {
        let clause = request.hyper_clause()?;
        let [subject] = request.subject.subjects.as_slice() else {
            return Err(ProductClosureRefusal::Input("HP-5-subject"));
        };
        let alias = clause
            .identity()
            .aliases()
            .first()
            .ok_or(ProductClosureRefusal::Input("HP-5-subject"))?;
        let simulation = crate::certificate::subject::subject_simulation(subject);
        let max_candidates = simulation.limits.expansion.max_candidates;
        let system = ModelSystem::for_hyper_alias(simulation, &clause, alias.as_str())
            .map_err(|_| ProductClosureRefusal::Input("HP-5-subject"))?;
        let package = match subject.package {
            SubjectPackage::Source { package, .. } => Some(package),
            SubjectPackage::Package(_) => None,
        };
        Ok(Self {
            clause,
            system,
            package,
            max_candidates,
            meter: request.meter,
        })
    }

    /// The authenticated clause whose parameters are bound by settlement.
    #[doc(hidden)]
    pub fn clause(&self) -> &CheckedHyperClause {
        &self.clause
    }

    /// Admit a parameter domain on this alias, retaining its original refusal.
    #[implements("FR-181-AC-8")]
    #[doc(hidden)]
    pub fn claim_instances(&self, over: &ValueType) -> Result<ClaimInstances, NoClaimInstances> {
        self.system.claim_instances(over)
    }

    /// Recheck the native witness or trap on the same system as the binding.
    #[implements("FR-181-AC-12", "FR-940-AC-17")]
    #[implements("FR-170-AC-12")]
    #[doc(hidden)]
    pub fn replay(
        &self,
        contract: Option<&str>,
        evidence: &GraphEvidence,
        limits: &ModelCheckLimits,
        cancel: &Cancel,
        output_owner: &mut OutputAdmission,
        retained: Option<&fsl_foundation::budget::Budget>,
    ) -> Result<GraphReplayResult, ReplayRefusal> {
        // This typed entry bypasses the FR-393 wire reader.
        if self.clause.profile() == TemporalProfile::EventPositionFalseExtension
            && matches!(evidence, GraphEvidence::Witness { paths, .. }
                if paths.iter().any(|(_, source)| !matches!(source, WitnessSource::Explored)))
        {
            return Err(closed_shape("a closed HP-5 witness must be explored"));
        }
        replay_evidence_with_owner(
            &self.system,
            self.system.input().evaluator,
            self.package,
            contract,
            &self.clause,
            evidence,
            limits.limits.max_states,
            limits.limits.max_transitions,
            limits.max_automaton_states,
            self.max_candidates,
            self.meter,
            cancel,
            output_owner,
            retained,
        )
    }
}
/// Replay HP-5 under the profile of the independently resolved clause.
#[implements("FR-940-AC-17")]
#[implements("FR-170-AC-12")]
#[allow(clippy::too_many_arguments)]
pub(super) fn replay_evidence<S>(
    system: &ModelSystem<'_>,
    evaluator: &dyn ModelEvaluator,
    checked_package: Option<&fsl_package_base::CheckedPackage>,
    contract_name: Option<&str>,
    clause: &CheckedHyperClause,
    evidence: &GraphEvidence<S>,
    max_states: usize,
    max_transitions: usize,
    max_automaton_states: u64,
    max_candidates: u64,
    accounting: ScalarLimits,
    cancel: &Cancel,
) -> Result<GraphReplayResult, ReplayRefusal> {
    replay_evidence_with_admission(
        system,
        evaluator,
        checked_package,
        contract_name,
        clause,
        evidence,
        max_states,
        max_transitions,
        max_automaton_states,
        max_candidates,
        accounting,
        cancel,
        &fsl_eval::hyper::UNLIMITED_HYPER_WORK_ADMISSION,
    )
}

/// Replay HP-5 evidence with its originating settlement request's owner.
#[allow(clippy::too_many_arguments)]
pub(super) fn replay_evidence_with_owner<S>(
    system: &ModelSystem<'_>,
    evaluator: &dyn ModelEvaluator,
    checked_package: Option<&fsl_package_base::CheckedPackage>,
    contract_name: Option<&str>,
    clause: &CheckedHyperClause,
    evidence: &GraphEvidence<S>,
    max_states: usize,
    max_transitions: usize,
    max_automaton_states: u64,
    max_candidates: u64,
    accounting: ScalarLimits,
    cancel: &Cancel,
    output_owner: &mut OutputAdmission,
    retained: Option<&fsl_foundation::budget::Budget>,
) -> Result<GraphReplayResult, ReplayRefusal> {
    let admission = OutputHyperWorkAdmission::with_optional_retained(output_owner, retained);
    replay_evidence_with_admission(
        system,
        evaluator,
        checked_package,
        contract_name,
        clause,
        evidence,
        max_states,
        max_transitions,
        max_automaton_states,
        max_candidates,
        accounting,
        cancel,
        &admission,
    )
}

#[allow(clippy::too_many_arguments)]
fn replay_evidence_with_admission<S>(
    system: &ModelSystem<'_>,
    evaluator: &dyn ModelEvaluator,
    checked_package: Option<&fsl_package_base::CheckedPackage>,
    contract_name: Option<&str>,
    clause: &CheckedHyperClause,
    evidence: &GraphEvidence<S>,
    max_states: usize,
    max_transitions: usize,
    max_automaton_states: u64,
    max_candidates: u64,
    accounting: ScalarLimits,
    cancel: &Cancel,
    admission: &dyn fsl_eval::hyper::HyperWorkAdmission,
) -> Result<GraphReplayResult, ReplayRefusal> {
    if clause.form() != Some(HyperForm::SingleExistential) {
        return Err(refused(ModelTraceRefusal::HyperShape {
            reason: "names a hyper clause that is not HP-5",
        }));
    }
    let Some(quantifier) = clause.quantifiers().first() else {
        return Err(fault("an-HP-5-clause-has-one-quantifier"));
    };
    let evaluator_clause = clause;
    let bindings = hyper_bindings(system, clause, evidence.over())?;
    let letters = CheckedHyperLetters::for_evaluator(evaluator, evaluator_clause, vec![system])
        .map_err(|_| fault("the-HP-5-letters-match-the-subject"))?;
    if clause.profile() == TemporalProfile::EventPositionFalseExtension
        && matches!(
            evidence,
            GraphEvidence::Witness { .. } | GraphEvidence::Trap { .. }
        )
    {
        let matcher = CheckedStepMatch::for_evaluator(evaluator, clause);
        return ClosedReplay {
            system,
            inputs: ClosedInputs {
                clause,
                instance: &bindings,
                letters: &letters,
                matcher: &matcher,
                meter: accounting,
                cancel,
            },
            horizon: horizon(clause.formula())
                .ok_or_else(|| fault("a-closed-body-has-a-horizon"))?,
            max_states,
            max_transitions,
            max_candidates,
        }
        .check(evidence);
    }
    match evidence {
        GraphEvidence::Witness { paths, .. } => {
            let initial_count = system
                .try_initial()
                .map_err(crate::model_check::replay::native_construction)?
                .len();
            if paths.len() != initial_count {
                return Err(refused(ModelTraceRefusal::InitialState {
                    index: paths.len(),
                    count: initial_count,
                }));
            }
            for (index, (path, _source)) in paths.iter().enumerate() {
                let WitnessPath::Lasso(lasso) = path else {
                    return Err(refused(ModelTraceRefusal::HyperShape {
                        reason: "an HP-5 witness is not a lasso",
                    }));
                };
                if path_initial(path) != index {
                    return Err(refused(ModelTraceRefusal::InitialState {
                        index: path_initial(path),
                        count: initial_count,
                    }));
                }
                match replay_lasso(
                    system,
                    clause,
                    &letters,
                    &bindings,
                    lasso,
                    quantifier.variable(),
                    accounting,
                    cancel,
                )? {
                    Some(true) => {}
                    Some(false) | None => {
                        return Ok(result(
                            inconclusive(Category::Success, Category::Violation),
                            Vec::new(),
                            None,
                            None,
                        ));
                    }
                }
            }
            Ok(result(
                GraphReplaySettlement::Reproduced,
                Vec::new(),
                None,
                None,
            ))
        }
        GraphEvidence::Trap {
            stem,
            closure: TrapClosure::Product,
            ..
        } => {
            if !stem.steps.is_empty() {
                return Err(refused(ModelTraceRefusal::HyperShape {
                    reason: "an HP-5 product trap has a non-empty stem",
                }));
            }
            replay_product_trap(
                system,
                clause,
                &letters,
                &bindings,
                stem,
                max_states,
                max_transitions,
                max_automaton_states,
                max_candidates,
                accounting,
                cancel,
                admission,
            )
        }
        GraphEvidence::Trap { .. } => Err(refused(ModelTraceRefusal::HyperShape {
            reason: "an HP-5 trap does not name product closure",
        })),
        GraphEvidence::Undefined {
            stem, undefined, ..
        } => {
            let positions = replay_path(system, stem)?;
            let reproduced = replay_undefined(
                system,
                checked_package,
                contract_name,
                clause,
                &letters,
                &bindings,
                &positions,
                undefined,
                accounting,
                cancel,
            )?;
            Ok(if reproduced {
                result(GraphReplaySettlement::Reproduced, Vec::new(), None, None)
            } else {
                result(
                    inconclusive(Category::Violation, Category::Success),
                    Vec::new(),
                    None,
                    None,
                )
            })
        }
        GraphEvidence::PathPair { .. } => Err(refused(ModelTraceRefusal::HyperShape {
            reason: "an HP-5 path-pair arm is not admitted by FR-181",
        })),
    }
}

/// Event-position HP-5 has exactly one trace, without alignment or fairness.
/// A trap ranges over histories, so two prefixes reaching the same model
/// state must still be judged separately.
struct ClosedReplay<'a, 'p> {
    system: &'a ModelSystem<'p>,
    inputs: ClosedInputs<'a>,
    horizon: u64,
    max_states: usize,
    max_transitions: usize,
    max_candidates: u64,
}

fn closed_shape(reason: &'static str) -> ReplayRefusal {
    refused(ModelTraceRefusal::HyperShape { reason })
}

#[implements("FR-170-AC-12")]
fn closed_poll(cancel: &Cancel) -> Result<(), ReplayRefusal> {
    if cancel.poll() {
        return Err(cancel
            .tripped()
            .map(ReplayRefusal::Cancelled)
            .unwrap_or_else(|| fault("a-cancelled-closed-replay-has-a-cause")));
    }
    Ok(())
}

/// A single tree has one fewer edge than nodes. Check each edge before
/// admitting its child, with the root consuming only a state.
#[implements("FR-170-AC-12")]
fn closed_limit(
    nodes: usize,
    max_states: usize,
    max_transitions: usize,
) -> Option<GraphReplayResult> {
    if nodes > max_transitions {
        Some(stopped_result(
            ModelCheckLimit::MaxTransitions,
            max_transitions as u64,
        ))
    } else if nodes >= max_states {
        Some(stopped_result(
            ModelCheckLimit::MaxStates,
            max_states as u64,
        ))
    } else {
        None
    }
}

impl ClosedReplay<'_, '_> {
    #[implements("FR-170-AC-12")]
    fn check<S>(&self, evidence: &GraphEvidence<S>) -> Result<GraphReplayResult, ReplayRefusal> {
        closed_poll(self.inputs.cancel)?;
        let initials = self
            .system
            .try_initial()
            .map_err(super::replay::native_construction)?;
        let count = initials.len();
        let bad_initial = |index| refused(ModelTraceRefusal::InitialState { index, count });
        match evidence {
            GraphEvidence::Witness { paths, .. } => {
                if count == 0 || paths.len() != count {
                    return Err(bad_initial(paths.len()));
                }
                let mut disagreement = None;
                for (index, ((path, _), initial)) in paths.iter().zip(initials).enumerate() {
                    let WitnessPath::Path(path) = path else {
                        return Err(closed_shape("an event-position witness cannot loop"));
                    };
                    if path.initial as usize != index {
                        return Err(bad_initial(path.initial as usize));
                    }
                    if path.steps.len() as u64 > self.horizon {
                        return Err(closed_shape(
                            "an event-position witness exceeds its horizon",
                        ));
                    }
                    // A disagreement is provisional until every remaining
                    // path has passed the common step and closure checks.
                    let checked = self.walk(index, initial, Some(path))?;
                    match checked.settlement {
                        GraphReplaySettlement::Reproduced => {}
                        GraphReplaySettlement::Inconclusive(_) => {
                            disagreement.get_or_insert(checked);
                        }
                        GraphReplaySettlement::Stopped(_) => return Ok(checked),
                    }
                }
                Ok(disagreement.unwrap_or_else(|| {
                    result(GraphReplaySettlement::Reproduced, Vec::new(), None, None)
                }))
            }
            GraphEvidence::Trap {
                stem,
                closure: TrapClosure::Product,
                ..
            } if stem.steps.is_empty() => {
                let index = stem.initial as usize;
                let initial = initials
                    .into_iter()
                    .nth(index)
                    .ok_or_else(|| bad_initial(index))?;
                self.walk(index, initial, None)
            }
            _ => Err(closed_shape(
                "an HP-5 trap requires product closure and an empty stem",
            )),
        }
    }

    /// Keep one current trace and a stack of remaining branches. A witness
    /// follows only its recorded steps, irrespective of how it was found.
    #[implements("FR-170-AC-12")]
    fn walk(
        &self,
        index: usize,
        initial: ModelSimState,
        witness: Option<&ModelPath>,
    ) -> Result<GraphReplayResult, ReplayRefusal> {
        let trap = witness.is_none();
        let expected = if trap {
            Category::Violation
        } else {
            Category::Success
        };
        let disagreement = |actual| result(inconclusive(expected, actual), Vec::new(), None, None);
        let mut nodes = 0;
        if trap {
            if let Some(stop) = closed_limit(nodes, self.max_states, self.max_transitions) {
                return Ok(stop);
            }
            nodes = 1;
        }
        let mut pending = Vec::new();
        let mut trace = ClosedExecution {
            initial: index,
            states: vec![initial],
            steps: Vec::new(),
        };
        let identity = self.system.identity_limits();
        loop {
            closed_poll(self.inputs.cancel)?;
            let current = trace
                .states
                .last()
                .ok_or_else(|| fault("a-closed-prefix-has-a-state"))?;
            let depth = trace.steps.len();
            let successors = if depth as u64 == self.horizon {
                Vec::new()
            } else {
                let expansion = match super::replay::expand(self.system, current)? {
                    Ok(expansion) => expansion,
                    Err(stop) => {
                        return graph_halt_result(
                            HyperProductHalt::Expansion { component: 0, stop },
                            self.max_candidates,
                            self.inputs.meter,
                        )
                    }
                };
                if let Some(stop) = guard_stop(&expansion.findings) {
                    return Ok(disagreement(match stop {
                        GuardStop::Undefined(_) => Category::Undefined,
                        GuardStop::Refused => Category::Refusal,
                    }));
                }
                expansion.successors
            };
            if let Some(step) = witness.and_then(|path| path.steps.get(depth)) {
                if step.delay.is_some() {
                    return Err(refused(ModelTraceRefusal::UntimedDelay {
                        step: Some(depth),
                    }));
                }
                let mut reached = Vec::new();
                for (transition, next) in successors {
                    closed_poll(self.inputs.cancel)?;
                    if transition != step.transition {
                        continue;
                    }
                    let key = self
                        .system
                        .encoded_state_key(&next, identity)
                        .map_err(|error| refused(ModelTraceRefusal::Identity(error)))?;
                    if key == step.post_state {
                        trace.steps.push(ClosedStep {
                            transition,
                            post_state: key,
                            skipped: false,
                        });
                        trace.states.push(next);
                        break;
                    }
                    reached.push(key);
                }
                if trace.steps.len() == depth {
                    return Err(refused(if reached.is_empty() {
                        ModelTraceRefusal::NotEnabled {
                            step: depth,
                            transition: Box::new(step.transition.clone()),
                        }
                    } else {
                        ModelTraceRefusal::PostState {
                            step: depth,
                            recorded: step.post_state.clone(),
                            reached,
                        }
                    }));
                }
                continue;
            }
            if successors.is_empty() {
                let verdict = judge_closed_tuple(&self.inputs, &[&trace]);
                match verdict {
                    ClosedVerdict::Holds if trap => return Ok(disagreement(Category::Success)),
                    ClosedVerdict::Violated { .. } if !trap => {
                        return Ok(disagreement(Category::Violation))
                    }
                    ClosedVerdict::Holds | ClosedVerdict::Violated { .. } => {}
                    ClosedVerdict::Undefined(_) => return Ok(disagreement(Category::Undefined)),
                    ClosedVerdict::MatchUndetermined { .. }
                    | ClosedVerdict::UniversalUnmatched
                    | ClosedVerdict::ExistentialUnmatched => {
                        return Err(fault("HP-5-has-no-match"))
                    }
                    ClosedVerdict::NativeConstruction(outcome) => {
                        return Err(ReplayRefusal::ObservedTemporalRefusal(
                            fsl_eval::temporal::TemporalRefusal::NativeConstruction(outcome),
                        ))
                    }
                    ClosedVerdict::Incomplete {
                        limit, cancelled, ..
                    } => {
                        if let Some(cause) = cancelled {
                            return Err(ReplayRefusal::Cancelled(cause));
                        }
                        return graph_halt_result(
                            HyperProductHalt::Meter(limit),
                            self.max_candidates,
                            self.inputs.meter,
                        );
                    }
                    ClosedVerdict::FamilyIncomplete(cause) => {
                        return Err(ReplayRefusal::FamilyIncomplete(cause))
                    }
                    ClosedVerdict::FamilyIncompleteShared(_) => {
                        return Ok(disagreement(Category::Incomplete))
                    }
                    ClosedVerdict::Fault(error) => return Err(ReplayRefusal::Fault(error)),
                    ClosedVerdict::RuntimeInvariant(cause) => {
                        return Err(ReplayRefusal::RuntimeInvariant(cause))
                    }
                }
            } else if !trap {
                return Err(closed_shape(
                    "an event-position witness ends before closure",
                ));
            }

            // After a leaf, resume the nearest branch with an unseen edge.
            pending.push(successors.into_iter());
            loop {
                let Some(branch) = pending.last_mut() else {
                    return Ok(result(
                        GraphReplaySettlement::Reproduced,
                        Vec::new(),
                        trap.then_some(nodes as u64),
                        None,
                    ));
                };
                if let Some((transition, next)) = branch.next() {
                    if let Some(stop) = closed_limit(nodes, self.max_states, self.max_transitions) {
                        return Ok(stop);
                    }
                    nodes += 1;
                    let post_state = self
                        .system
                        .encoded_state_key(&next, identity)
                        .map_err(|error| refused(ModelTraceRefusal::Identity(error)))?;
                    trace.steps.push(ClosedStep {
                        transition,
                        post_state,
                        skipped: false,
                    });
                    trace.states.push(next);
                    break;
                }
                pending.pop();
                if !pending.is_empty() {
                    trace.states.pop();
                    trace.steps.pop();
                }
            }
        }
    }
}

fn hyper_bindings(
    system: &ModelSystem<'_>,
    clause: &CheckedHyperClause,
    over: &[fsl_eval::model_subject::ModelInstance],
) -> Result<Vec<ParameterBinding>, ReplayRefusal> {
    let parameters = clause.parameters();
    if parameters.len() != over.len() {
        return Err(refused(ModelTraceRefusal::OverBinding));
    }
    parameters
        .iter()
        .zip(over)
        .map(|(parameter, instance)| {
            let admitted = super::replay::claim_instances_for_replay(
                system,
                &ValueType::Reference(parameter.object().clone()),
            )?;
            if !admitted.as_slice().iter().any(|candidate| {
                candidate.population == instance.population && candidate.key == instance.key
            }) {
                return Err(refused(ModelTraceRefusal::OverBinding));
            }
            Ok(ParameterBinding {
                parameter: parameter.name().to_owned(),
                instance: instance.clone(),
            })
        })
        .collect()
}

fn path_initial(path: &WitnessPath) -> usize {
    match path {
        WitnessPath::Path(path) => path.initial as usize,
        WitnessPath::Lasso(lasso) => lasso.path.initial as usize,
    }
}

struct OneTraceLetters<'a> {
    letters: &'a dyn fsl_eval::hyper::HyperLetters,
    instance: &'a [ParameterBinding],
    positions: &'a [Position],
}

impl TupleLetters for OneTraceLetters<'_> {
    fn atom(
        &mut self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        _joint: TemporalPosition,
        components: &[ComponentPosition],
        meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let [component] = components else {
            return Err(LetterStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "replay-model-graph-hyper",
                    "an-HP-5-letter-has-one-component",
                ),
            ));
        };
        let index = usize::try_from(component.position.index()).map_err(|_| {
            LetterStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                "replay-model-graph-hyper",
                "an-HP-5-position-fits-usize",
            ))
        })?;
        let state = self
            .positions
            .get(index)
            .map(|position| &position.0)
            .ok_or_else(|| {
                LetterStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                    "replay-model-graph-hyper",
                    "an-HP-5-position-names-a-state",
                ))
            })?;
        self.letters
            .atom(atom, self.instance, &[state], meter)
            .map_err(LetterStop::from)
    }
}

#[allow(clippy::too_many_arguments)]
fn replay_lasso(
    system: &ModelSystem<'_>,
    clause: &CheckedHyperClause,
    letters: &CheckedHyperLetters<'_, '_>,
    bindings: &[ParameterBinding],
    lasso: &ModelLasso,
    variable: &str,
    accounting: ScalarLimits,
    cancel: &Cancel,
) -> Result<Option<bool>, ReplayRefusal> {
    let positions = replay_path(system, &lasso.path)?;
    let entry =
        usize::try_from(lasso.loop_entry).map_err(|_| fault("HP-5-loop-entry-fits-usize"))?;
    let steps = lasso.path.steps.len();
    let terminal_stutter = entry == steps;
    let trace_lasso = Lasso {
        entry,
        terminal_stutter,
        terminal_stutter_delay: None,
    };
    let replay_positions: Vec<ReplayPosition> = positions
        .iter()
        .map(|(state, state_key)| ReplayPosition {
            state: state.clone(),
            state_key: state_key.clone(),
        })
        .collect();
    close_loop(system, &replay_positions, trace_lasso.clone())?;
    let mut loop_states = Vec::new();
    if !terminal_stutter {
        for index in entry..steps {
            let state = &positions
                .get(index)
                .ok_or_else(|| fault("HP-5-loop-position-exists"))?
                .0;
            let expansion = match system.successors(state) {
                Ok(expansion) => expansion,
                Err(_) => return Ok(None),
            };
            let step = lasso
                .path
                .steps
                .get(index)
                .ok_or_else(|| fault("HP-5-loop-step-exists"))?;
            loop_states.push(LoopState {
                position: index - entry,
                enabled: expansion
                    .successors
                    .into_iter()
                    .map(|(transition, _)| transition)
                    .collect(),
                taken: Some(step.transition.clone()),
            });
        }
    }
    if unfair_constraint(
        system,
        &loop_states,
        trace_lasso.clone(),
        clause.quantifiers()[0].fairness(),
    )?
    .is_some()
    {
        return Err(refused(ModelTraceRefusal::HyperUnfair {
            variable: variable.to_owned(),
        }));
    }
    let component = if terminal_stutter {
        ComponentTrace::Terminal {
            len: u64::try_from(positions.len()).map_err(|_| fault("HP-5-trace-length-fits-u64"))?,
        }
    } else {
        ComponentTrace::Lasso {
            prefix: u64::try_from(entry).map_err(|_| fault("HP-5-loop-entry-fits-u64"))?,
            loop_len: u64::try_from(steps - entry)
                .map_err(|_| fault("HP-5-loop-length-fits-u64"))?,
        }
    };
    let positions = replay_positions_as_positions(&replay_positions);
    let mut tuple_letters = OneTraceLetters {
        letters,
        instance: bindings,
        positions: &positions,
    };
    let mut meter = Meter::new(accounting).with_cancel(cancel.clone());
    let evaluator_clause = clause;
    match evaluate_tuple(
        evaluator_clause,
        &[component],
        &mut tuple_letters,
        &mut meter,
    )
    .map_err(|_| fault("the-HP-5-body-evaluates-on-its-lasso"))?
    {
        TemporalOutcome::Holds => Ok(Some(true)),
        TemporalOutcome::Violated { .. } => Ok(Some(false)),
        TemporalOutcome::Incomplete(_)
        | TemporalOutcome::FamilyIncomplete(_)
        | TemporalOutcome::FamilyIncompleteShared(_)
        | TemporalOutcome::WindowLimitReached(_) => Ok(None),
        TemporalOutcome::Undefined(_) => Ok(Some(false)),
        _ => Err(fault("the-HP-5-infinite-body-has-a-lasso-outcome")),
    }
}

fn replay_positions_as_positions(positions: &[ReplayPosition]) -> Vec<Position> {
    positions
        .iter()
        .map(|position| (position.state.clone(), position.state_key.clone()))
        .collect()
}

/// The `locus` of an undefined HP-5 evaluation: where the condition of the
/// `holds` atom `atom` is. The settlement writes it and replay compares it.
fn atom_location(clause: &CheckedHyperClause, atom: FormulaNodeId) -> Option<&ExpressionLocation> {
    clause
        .condition(atom)
        .map(|condition| condition.body().root().location())
}

#[implements("FR-090-AC-27")]
#[allow(clippy::too_many_arguments)]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
fn replay_undefined(
    system: &ModelSystem<'_>,
    package: Option<&fsl_package_base::CheckedPackage>,
    contract_name: Option<&str>,
    clause: &CheckedHyperClause,
    letters: &CheckedHyperLetters<'_, '_>,
    bindings: &[ParameterBinding],
    positions: &[Position],
    undefined: &crate::model_check::state_graph::GraphUndefined,
    accounting: ScalarLimits,
    cancel: &Cancel,
) -> Result<bool, ReplayRefusal> {
    let Some((_, state_key)) = positions.last() else {
        return Err(fault("an-HP-5-undefined-path-has-an-initial-state"));
    };
    if *state_key != undefined.state_key {
        return Ok(false);
    }
    // A contract conjunction with no value: no claim predicate. A
    // precondition names the transition it guards; a postcondition names
    // none (ADR-018 UE-6).
    if undefined.predicate.is_none() {
        let clause_name = contract_name.map(str::to_owned).or_else(|| {
            let expected_locus = undefined.locus.as_ref()?;
            package?
                .checked()
                .state_clauses()
                .iter()
                .find(|candidate| candidate.body().root().location() == expected_locus)
                .map(|candidate| candidate.name().to_owned())
        });
        let Some(clause_name) = clause_name else {
            return Ok(false);
        };
        if let Some(transition) = &undefined.transition {
            let last = positions
                .last()
                .ok_or_else(|| fault("an-HP-5-undefined-path-has-an-initial-state"))?;
            super::graph_replay::admit_tested_transition(system, &last.0, transition)?;
        }
        for (index, (state, _)) in positions.iter().enumerate() {
            let expansion = system
                .successors(state)
                .map_err(|_| fault("an-HP-5-undefined-guard-expansion"))?;
            let matched = expansion
                .findings
                .iter()
                .filter_map(|finding| finding.undefined_contract())
                .any(|contract| {
                    contract.clause == clause_name
                        && contract.guard_of.as_ref() == undefined.transition.as_ref()
                        && undefined.has_cause(&contract.cause)
                });
            if matched {
                return Ok(index + 1 == positions.len());
            }
        }
        return Ok(false);
    }
    let Some(expected_locus) = undefined.locus.as_ref() else {
        return Ok(false);
    };
    if undefined.predicate != Some(PredicateRole::Target) || undefined.transition.is_some() {
        return Ok(false);
    }
    let mut meter = Meter::new(accounting).with_cancel(cancel.clone());
    for (position_index, (state, _)) in positions.iter().enumerate() {
        for (index, node) in clause.formula().nodes().iter().enumerate() {
            if !matches!(node, FormulaNode::Holds) {
                continue;
            }
            let atom = clause
                .formula()
                .node_id(index)
                .ok_or_else(|| fault("a-formula-node-has-an-id"))?;
            let Some(location) = atom_location(clause, atom) else {
                return Err(fault("an-HP-5-holds-node-has-a-condition"));
            };
            let evaluator_atom =
                filament_checked::model::temporal::FormulaNodeId::from_arena_index(atom.index());
            let reading = match letters.atom(evaluator_atom, bindings, &[state], &mut meter) {
                Ok(reading) => reading,
                Err(AtomStop::Encoding(error)) => {
                    return Err(ReplayRefusal::ObservedTemporalRefusal(
                        fsl_eval::temporal::TemporalRefusal::Encoding(error),
                    ))
                }
                Err(AtomStop::Fault(fault)) => return Err(ReplayRefusal::Fault(fault)),
                Err(AtomStop::FamilyIncomplete(cause)) => {
                    return Err(ReplayRefusal::FamilyIncomplete(cause));
                }
                Err(AtomStop::Incomplete(_) | AtomStop::Refused(_) | AtomStop::Unobservable(_)) => {
                    return Ok(false);
                }
            };
            if let AtomReading::Undefined(cause) = reading {
                return Ok(position_index + 1 == positions.len()
                    && undefined.has_cause(&cause)
                    && location == expected_locus);
            }
        }
    }
    Ok(false)
}

#[derive(Clone)]
struct ProductNode {
    state: HyperState,
    enabled: Vec<ModelTransition>,
    edges: Vec<(HyperTransition, usize)>,
}

#[implements("FR-181-AC-13")]
#[allow(clippy::too_many_arguments)]
#[implements("FR-128-AC-20")]
fn replay_product_trap(
    system: &ModelSystem<'_>,
    clause: &CheckedHyperClause,
    letters: &CheckedHyperLetters<'_, '_>,
    bindings: &[ParameterBinding],
    stem: &ModelPath,
    max_states: usize,
    max_transitions: usize,
    max_automaton_states: u64,
    max_candidates: u64,
    accounting: ScalarLimits,
    cancel: &Cancel,
    work_admission: &dyn fsl_eval::hyper::HyperWorkAdmission,
) -> Result<GraphReplayResult, ReplayRefusal> {
    let evaluator_clause = clause;
    let built = HyperProduct::new(HyperInputs {
        systems: vec![system],
        instance: bindings,
        body: evaluator_clause.formula(),
        profile: evaluator_clause.profile(),
        sense: BodySense::Itself,
        letters,
        matcher: None,
        max_automaton_states,
        meter: accounting,
        work_admission,
        cancel,
        copy_swap: None,
        key_generators: Vec::new(),
        constraint: None,
    });
    let mut product = match built {
        Ok(product) => product,
        Err(fsl_eval::automaton::AutomatonError::StateLimit { limit }) => {
            return Ok(stopped_result(ModelCheckLimit::MaxAutomatonStates, limit));
        }
        Err(fsl_eval::automaton::AutomatonError::Cancelled(cause)) => {
            return Err(ReplayRefusal::Cancelled(cause));
        }
        Err(_) => return Err(fault("the-HP-5-body-translates")),
    };
    if product.start().is_err() {
        return product_halt_result(&product, max_candidates, accounting);
    }
    let initials = system
        .try_initial()
        .map_err(crate::model_check::replay::native_construction)?;
    let initial = initials
        .get(stem.initial as usize)
        .cloned()
        .ok_or_else(|| {
            refused(ModelTraceRefusal::InitialState {
                index: stem.initial as usize,
                count: initials.len(),
            })
        })?;
    if !stem.steps.is_empty() {
        return Err(refused(ModelTraceRefusal::HyperShape {
            reason: "an HP-5 product trap names an initial state with an empty stem",
        }));
    }
    let wanted = system
        .state_key(
            &initial,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .map_err(|_| fault("HP-5-initial-state-key"))?
        .1;
    let roots: Vec<HyperState> = product
        .initial()
        .into_iter()
        .filter(|state| {
            state.components.first().is_some_and(|component| {
                system
                    .state_key(
                        component,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                    )
                    .is_ok_and(|(_, state_key)| state_key == wanted)
            })
        })
        .collect();
    if roots.is_empty() {
        return Err(fault("the-HP-5-product-has-an-initial-root"));
    }
    // A root whose letter has no value is undefined-evaluation evidence, not
    // a trap.
    if roots
        .iter()
        .any(|root| matches!(root.property, Property::Undefined { .. }))
    {
        return Ok(result(
            inconclusive(Category::Violation, Category::Success),
            Vec::new(),
            None,
            None,
        ));
    }

    let mut nodes = Vec::<ProductNode>::new();
    let mut by_key = IdentityMap::<(StateKey, Option<usize>), usize>::default();
    let mut queue = VecDeque::<usize>::new();
    for root in roots {
        let key = product_key(system, &root)?;
        if by_key.contains_key(&key) {
            continue;
        }
        if nodes.len() >= max_states {
            return Ok(stopped_result(
                ModelCheckLimit::MaxStates,
                max_states as u64,
            ));
        }
        let id = nodes.len();
        by_key.insert(key, id);
        nodes.push(ProductNode {
            state: root,
            enabled: Vec::new(),
            edges: Vec::new(),
        });
        queue.push_back(id);
    }
    let mut transitions = 0usize;
    while let Some(id) = queue.pop_front() {
        if let Some(cause) = cancel.cause() {
            return Err(ReplayRefusal::Cancelled(cause));
        }
        let state = nodes
            .get(id)
            .map(|node| node.state.clone())
            .ok_or_else(|| fault("a-product-queue-entry-is-a-node"))?;
        // A state whose letter has no value has no step after it.
        if matches!(state.property, Property::Undefined { .. }) {
            continue;
        }
        // A state the body automaton has no run from lies on no accepting
        // cycle, and nor does any state after it, so it is not expanded. Its
        // contract conjunctions still need a value, which the product read
        // when it created the state, as the engine requires.
        if state.property == Property::Dead {
            if state.has_unknown_successors() {
                return Ok(result(
                    inconclusive(Category::Violation, Category::Success),
                    Vec::new(),
                    Some(nodes.len() as u64),
                    None,
                ));
            }
            continue;
        }
        let expansion = match product.successors(&state) {
            Ok(expansion) => expansion,
            Err(_) => return product_halt_result(&product, max_candidates, accounting),
        };
        if state_has_open_finding(&expansion.findings) {
            return Ok(result(
                inconclusive(Category::Violation, Category::Success),
                Vec::new(),
                Some(nodes.len() as u64),
                None,
            ));
        }
        let enabled = expansion
            .findings
            .iter()
            .filter_map(|finding| match finding {
                HyperFinding::Enabled {
                    component: 0,
                    transitions,
                } => Some(transitions.as_slice()),
                _ => None,
            })
            .flatten()
            .cloned()
            .collect::<Vec<_>>();
        nodes[id].enabled = enabled;
        for (transition, next) in expansion.successors {
            transitions = transitions.saturating_add(1);
            if transitions > max_transitions {
                return Ok(stopped_result(
                    ModelCheckLimit::MaxTransitions,
                    max_transitions as u64,
                ));
            }
            let key = product_key(system, &next)?;
            let target = if let Some(target) = by_key.get(&key) {
                *target
            } else {
                if nodes.len() >= max_states {
                    return Ok(stopped_result(
                        ModelCheckLimit::MaxStates,
                        max_states as u64,
                    ));
                }
                let target = nodes.len();
                by_key.insert(key, target);
                nodes.push(ProductNode {
                    state: next,
                    enabled: Vec::new(),
                    edges: Vec::new(),
                });
                queue.push_back(target);
                target
            };
            nodes[id].edges.push((transition, target));
        }
    }
    let (fair, constraints, vertices) = fairness_graph(system, clause, &product, &nodes)?;
    let within: BTreeSet<Vertex> = vertices.iter().copied().collect();
    let fair =
        has_fair_cycle(&fair, &within, &constraints, cancel).map_err(|error| match error {
            fsl_eval::fairness::FairnessError::Cancelled => cancel
                .tripped()
                .map(ReplayRefusal::Cancelled)
                .unwrap_or_else(|| fault("a-cancelled-fairness-filter-has-its-original-cause")),
            _ => fault("the-HP-5-fairness-filter-completes"),
        })?;
    if fair {
        Ok(result(
            inconclusive(Category::Violation, Category::Success),
            Vec::new(),
            Some(nodes.len() as u64),
            None,
        ))
    } else {
        Ok(result(
            GraphReplaySettlement::Reproduced,
            Vec::new(),
            Some(nodes.len() as u64),
            None,
        ))
    }
}

fn product_key(
    system: &ModelSystem<'_>,
    state: &HyperState,
) -> Result<(StateKey, Option<usize>), ReplayRefusal> {
    let component = state
        .components
        .first()
        .ok_or_else(|| fault("an-HP-5-product-state-has-one-component"))?;
    let (bytes, _) = system
        .state_key(
            component,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .map_err(|_| fault("HP-5-product-model-state-key"))?;
    let key = StateKey::from_canonical_bytes(bytes);
    let property = match &state.property {
        Property::After(state) => Some(state.index()),
        Property::Dead | Property::Undefined { .. } => None,
        Property::Witnesses(_) | Property::Rejected | Property::MatchUndefined { .. } => {
            return Err(fault("an-HP-5-product-has-an-ordinary-property-state"));
        }
    };
    Ok((key, property))
}

fn state_has_open_finding(findings: &[HyperFinding]) -> bool {
    findings
        .iter()
        .any(|finding| !matches!(finding, HyperFinding::Enabled { .. }))
}

type FairnessGraph = (ProductGraph<usize>, Vec<Constraint>, Vec<Vertex>);

#[implements("FR-181-AC-13")]
fn fairness_graph(
    system: &ModelSystem<'_>,
    clause: &CheckedHyperClause,
    product: &HyperProduct<'_, '_>,
    nodes: &[ProductNode],
) -> Result<FairnessGraph, ReplayRefusal> {
    let transitions: BTreeSet<ModelTransition> = nodes
        .iter()
        .flat_map(|node| {
            node.enabled
                .iter()
                .cloned()
                .chain(node.edges.iter().filter_map(
                    |(transition, _)| match transition.0.as_slice() {
                        [ComponentStep::Model(transition)] => Some(transition.clone()),
                        _ => None,
                    },
                ))
        })
        .collect();
    let identities: BTreeMap<ModelTransition, Identity> = transitions
        .iter()
        .enumerate()
        .map(|(index, transition)| {
            (
                transition.clone(),
                Identity::new(u64::try_from(index).unwrap_or(u64::MAX)),
            )
        })
        .collect();
    let mut graph = ProductGraph::<usize>::new();
    let mut vertices = Vec::with_capacity(nodes.len());
    for (index, node) in nodes.iter().enumerate() {
        let enabled = node
            .enabled
            .iter()
            .filter_map(|transition| identities.get(transition).copied())
            .collect::<Vec<_>>();
        vertices.push(
            graph
                .add_state(index, enabled)
                .map_err(|_| fault("HP-5-node-has-one-fairness-vertex"))?,
        );
    }
    for (source, node) in nodes.iter().enumerate() {
        let source = *vertices
            .get(source)
            .ok_or_else(|| fault("HP-5-node-has-a-fairness-vertex"))?;
        for (transition, target) in &node.edges {
            let label = match transition.0.as_slice() {
                [ComponentStep::Model(model)] => EdgeLabel::Transition(
                    *identities
                        .get(model)
                        .ok_or_else(|| fault("HP-5-edge-transition-has-an-identity"))?,
                ),
                [ComponentStep::Stutter] => EdgeLabel::Stutter,
                _ => return Err(fault("HP-5-transition-has-one-component")),
            };
            let target = *vertices
                .get(*target)
                .ok_or_else(|| fault("HP-5-edge-target-has-a-fairness-vertex"))?;
            graph
                .add_edge(source, target, label)
                .map_err(|_| fault("HP-5-fairness-edge-joins-known-vertices"))?;
        }
    }
    let automaton = product.automaton();
    if automaton.acceptance_set_count() == 0 {
        graph
            .add_acceptance_set(nodes.iter().enumerate().filter_map(|(index, node)| {
                matches!(node.state.property, Property::After(_))
                    .then(|| vertices.get(index).copied())
                    .flatten()
            }))
            .map_err(|_| fault("HP-5-live-acceptance-members-are-vertices"))?;
    } else {
        for acceptance in 0..automaton.acceptance_set_count() {
            graph
                .add_acceptance_set(nodes.iter().enumerate().filter_map(|(index, node)| {
                    let Property::After(state) = &node.state.property else {
                        return None;
                    };
                    automaton
                        .is_accepting_in(acceptance, *state)
                        .then(|| vertices.get(index).copied())
                        .flatten()
                }))
                .map_err(|_| fault("HP-5-acceptance-members-are-vertices"))?;
        }
    }
    let constraints = fairness_constraints(system, clause, &identities)?;
    Ok((graph, constraints, vertices))
}

#[implements("FR-131-AC-1", "FR-131-AC-2")]
fn fairness_constraints(
    system: &ModelSystem<'_>,
    clause: &CheckedHyperClause,
    identities: &BTreeMap<ModelTransition, Identity>,
) -> Result<Vec<Constraint>, ReplayRefusal> {
    let fairness = clause
        .quantifiers()
        .first()
        .map_or(&[][..], |quantifier| quantifier.fairness());
    let mut constraints = Vec::new();
    for constraint in fairness {
        let operation = constraint.operation();
        let text = system
            .operation_text(operation.declaring_type(), operation.name())
            .ok_or_else(|| {
                refused(ModelTraceRefusal::UnknownFairnessOperation {
                    name: operation.name().to_owned(),
                })
            })?;
        let covered: Vec<Identity> = identities
            .iter()
            .filter_map(|(transition, identity)| {
                (transition.operation() == text).then_some(*identity)
            })
            .collect();
        match constraint.granularity() {
            FairnessGranularity::Whole => constraints.push(
                crate::certificate::fairness::enablement_constraint(constraint.kind(), covered),
            ),
            FairnessGranularity::Each => {
                for identity in covered {
                    constraints.push(crate::certificate::fairness::enablement_constraint(
                        constraint.kind(),
                        [identity],
                    ));
                }
            }
        }
    }
    Ok(constraints)
}

#[implements("FR-090-AC-27")]
#[implements("FR-255-AC-1")]
fn product_halt_result(
    product: &HyperProduct<'_, '_>,
    max_candidates: u64,
    accounting: ScalarLimits,
) -> Result<GraphReplayResult, ReplayRefusal> {
    let halt = product
        .take_halt()
        .ok_or_else(|| fault("a-stopped-HP-5-product-records-its-halt"))?;
    graph_halt_result(halt, max_candidates, accounting)
}

#[implements("FR-255-AC-1")]
fn graph_halt_result(
    halt: fsl_eval::hyper::HyperProductHalt,
    max_candidates: u64,
    accounting: ScalarLimits,
) -> Result<GraphReplayResult, ReplayRefusal> {
    use fsl_eval::hyper::HyperProductHalt;
    let reached = match halt {
        HyperProductHalt::Atom(fsl_eval::model_subject::AtomStop::Refused(outcome))
            if matches!(
                outcome.as_ref(),
                fsl_eval::simulation::model::ClauseOutcome::Allocation { .. }
            ) =>
        {
            return Err(ReplayRefusal::ObservedTemporalRefusal(
                fsl_eval::temporal::TemporalRefusal::NativeConstruction(outcome),
            ))
        }
        HyperProductHalt::Expansion { stop, .. } if stop.allocation_requested.is_some() => {
            return Err(crate::model_check::replay::native_construction(stop))
        }
        HyperProductHalt::Automaton(value) => Some((ModelCheckLimit::MaxAutomatonStates, value)),
        HyperProductHalt::Expansion { stop, .. } => stop.limit.map(|limit| match limit {
            ExpansionLimit::MaxCandidates => (ModelCheckLimit::MaxCandidates, max_candidates),
            ExpansionLimit::EvaluationMeter(counter) => (
                ModelCheckLimit::EvaluationMeter { counter },
                accounting_value(accounting, counter),
            ),
        }),
        HyperProductHalt::Meter(counter) => Some((
            ModelCheckLimit::EvaluationMeter { counter },
            accounting_value(accounting, counter),
        )),
        HyperProductHalt::Work(limit) => Some((
            ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::WorkUnits,
            },
            limit,
        )),
        HyperProductHalt::Retained(limit) => Some((ModelCheckLimit::AnalysisRetainedBytes, limit)),
        HyperProductHalt::Cancelled(cause) => return Err(ReplayRefusal::Cancelled(cause)),
        HyperProductHalt::RuntimeInvariant(cause) => {
            return Err(ReplayRefusal::RuntimeInvariant(cause));
        }
        HyperProductHalt::Atom(AtomStop::FamilyIncomplete(cause))
        | HyperProductHalt::ConstraintFamilyIncomplete(cause) => {
            return Err(ReplayRefusal::FamilyIncomplete(cause));
        }
        HyperProductHalt::AutomatonKey(error) => {
            return Err(refused(ModelTraceRefusal::Automaton(error)));
        }
        HyperProductHalt::Encoding(error) => {
            return Err(refused(ModelTraceRefusal::Identity(error)));
        }
        HyperProductHalt::Fault(_)
        | HyperProductHalt::Atom(_)
        | HyperProductHalt::WitnessSet(_)
        | HyperProductHalt::ConstraintUndefined(_) => {
            return Err(fault("the-HP-5-product-stop-is-recoverable"));
        }
    };
    match reached {
        Some((limit, value)) => Ok(stopped_result(limit, value)),
        None => Ok(result(
            inconclusive(Category::Violation, Category::Success),
            Vec::new(),
            None,
            None,
        )),
    }
}

fn accounting_value(limits: ScalarLimits, counter: LimitKind) -> u64 {
    match counter {
        LimitKind::IntegerBits => limits.integer_bits,
        LimitKind::DecimalDigits => limits.decimal_digits,
        LimitKind::ScaleExpansion => limits.scale_expansion,
        LimitKind::TextInputBytes => limits.text_input_bytes,
        LimitKind::TextScalars => limits.text_scalars,
        LimitKind::NormalizedScalars => limits.normalized_scalars,
        LimitKind::UnitEdges => limits.unit_edges,
        LimitKind::ValueOccurrences => limits.value_occurrences,
        LimitKind::WorkUnits => limits.work_units,
        LimitKind::ResultUnits => limits.result_units,
        LimitKind::ProjectionBytes => limits.projection_bytes,
        // The live-occurrence cap is session-level and is not in ScalarLimits.
        LimitKind::LiveOccurrences => 1_048_576,
    }
}

fn stopped_result(limit: ModelCheckLimit, value: u64) -> GraphReplayResult {
    result(
        GraphReplaySettlement::Stopped(ReachedLimit { limit, value }),
        Vec::new(),
        None,
        None,
    )
}

#[cfg(test)]
mod identity_halt_tests {
    use super::*;
    use fsl_eval::hyper::HyperProductHalt;
    use fsl_foundation::diagnostic::{EncodingRefusal, LimitExceeded};
    use fsl_foundation::{Code, Setting};
    use ix_trace_rs::trace;

    fn unlimited_output() -> OutputAdmission {
        OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
            work_units: u64::MAX,
            output_bytes: u64::MAX,
        })
    }

    /// The configured snapshot admits exactly the path 0 → 1 → 2.
    fn with_closed_subject(
        target: u8,
        check: impl FnOnce(&ExistentialCheckSubject<'_>, fsl_eval::model_subject::ModelInstance),
    ) {
        use crate::certificate::subject::{checked_subject, CheckedProductSubject};
        use crate::{reference_fixture, spine};
        use fsl_eval::simulation::model::{
            ExpansionLimits, ModelCheckInput, ModelSimulationRequest, PopulationUniverse,
            SubjectRunLimits,
        };
        use fsl_semantics::model::observation::{DocumentProvision, DocumentRef};
        use serde_json::json;

        let package = reference_fixture::PACKAGE_IDENTITY;
        let mut document: serde_json::Value =
            serde_json::from_str(reference_fixture::DOMAIN_PACKAGE).unwrap();
        let version = document["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|ty| ty["identity"] == "ix://example/config-version/VersionNumber")
            .unwrap();
        version["constraints"][1]["operands"]["value"] = json!("3");
        let packages =
            fsl_model_intake::package_input([serde_json::to_vec(&document).unwrap().as_slice()])
                .unwrap();
        let source = format!(
            r#"language "ix:native" edition "1-draft";
            profile v = "filament.model.complete/v1";
            profile t = "filament.temporal.event-position.false-extension/v1";
            model Config = "example/config-version";
            post Advance using v on Config::ConfigVersion::attemptUpdate {{
                result and convert<Integer>(self.versionNumber) = pre(self.versionNumber) + 1
            }}
            hyper ClosedTrap using t over behaviours (c: Config::ConfigVersion)
            exists trace a of Config {{ eventually [0, 2] holds(c.versionNumber @ a = {target}) }}
        "#
        );
        use fsl_replay_spine::spine::source_fixture::{
            fixture_check, fixture_package, fixture_selections,
        };
        let cancel = Cancel::new();
        let limits = spine::SpineLimits::default();
        let parsed = spine::parse(
            &spine::ParseRequest {
                source: &crate::SourceIdentity::new("checker", "closed-trap"),
                path: "closed-trap.native",
                bytes: source.as_bytes(),
            },
            limits.source,
            &cancel,
        )
        .unwrap()
        .into_value();
        let models = spine::select(&parsed, &packages, limits.model, &cancel)
            .unwrap()
            .into_value();
        let checked = fixture_check(
            (&parsed).into(),
            spine::UnitCheckOptions::new(
                "fixture".into(),
                &models,
                &spine::DependencyInput::default(),
                limits,
                &cancel,
            ),
        )
        .unwrap()
        .into_value();
        // Model-derived clocks are selected per quantified trace (FR-640).
        let selections = fixture_selections(&spine::RequestClocks::default(), &checked, &[&parsed])
            .expect("select trace a's event-position clock");
        fixture_package(&checked, &selections, limits.package, &cancel)
            .expect("the event-position clause emits with its clock");
        let checked_package = checked.package();
        let selected = DocumentRef {
            authority: "test".into(),
            identity: "initial".into(),
        };
        let population = filament_checked::key::DeclarationKey {
            package: package.to_owned(),
            node: format!("ix://{package}/config_history"),
        };
        let snapshot = json!({
            "format":"filament.state.snapshot/v1",
            "identity":{"authority":selected.authority,"identity":selected.identity},
            "observation":"current","anchor":{"kind":"initialization","name":"start"},
            "model":{"identity":package},
            "populations":[{"population":population.node, "complete":true, "objects":[{
                "key":"a", "type": format!("ix://{package}/ConfigVersion"),
                "fields":{"versionNumber":{"integer":"0"},"parent":{"absent":{}}}
            }]}],
        });
        let snapshots =
            DocumentProvision::from([(selected.clone(), serde_json::to_vec(&snapshot).unwrap())]);
        let meter = spine::default_accounting(1_000_000);
        let simulation = ModelSimulationRequest {
            input: ModelCheckInput::source(checked_package),
            packages: &packages,
            snapshots: &snapshots,
            initial: vec![selected],
            universes: vec![PopulationUniverse {
                population: population.clone(),
                keys: vec!["a".into()],
            }],
            limits: SubjectRunLimits {
                normalization: Default::default(),
                observation: Default::default(),
                expansion: ExpansionLimits {
                    max_candidates: 10_000,
                },
                meter,
                emit: fsl_package_base::EmitLimits::new(16_777_216),
            },
        };
        let request = ProductClosureRequest {
            subject: CheckedProductSubject {
                subjects: vec![checked_subject(&simulation, Vec::new()).unwrap()],
                claim: checked_package.checked().hyper_clauses()[0]
                    .occurrence()
                    .unwrap()
                    .clone(),
                position_limit: u64::MAX,
            },
            meter,
        };
        let subject = ExistentialCheckSubject::from_request(&request)
            .expect("the initial ConfigVersion admits");
        check(
            &subject,
            fsl_eval::model_subject::ModelInstance {
                population,
                key: "a".into(),
            },
        );
    }

    #[test]
    #[trace("FR-170-AC-12")]
    fn typed_closed_witness_requires_explored_provenance() {
        use crate::model_check::counterexample::ModelStep;
        use filament_semantic_value::selection::DefinitionRef;
        use fsl_eval::simulation::{SampleProvenance, StopReason};

        with_closed_subject(2, |subject, instance| {
            let cancel = Cancel::new();
            let [execution]: [ClosedExecution; 1] = fsl_eval::hyper::closed_executions(
                &subject.system,
                2,
                3,
                &BTreeSet::new(),
                &cancel,
            )
            .unwrap()
            .try_into()
            .expect("one closed execution");
            let path = WitnessPath::Path(ModelPath {
                initial: 0,
                steps: execution
                    .steps
                    .into_iter()
                    .map(|step| ModelStep {
                        transition: step.transition,
                        post_state: step.post_state,
                        delay: None,
                    })
                    .collect(),
            });
            let run = |source| {
                let mut output = unlimited_output();
                subject.replay(
                    None,
                    &GraphEvidence::Witness {
                        paths: vec![(path.clone(), source)],
                        over: vec![instance.clone()],
                    },
                    &ModelCheckLimits::default(),
                    &cancel,
                    &mut output,
                )
            };
            assert!(matches!(
                run(WitnessSource::Explored).unwrap().settlement,
                GraphReplaySettlement::Reproduced
            ));
            for source in [
                WitnessSource::Unrolled { depth: 2 },
                WitnessSource::Sampled(SampleProvenance {
                    seed: 1,
                    trace: 0,
                    sampler: DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")
                        .unwrap(),
                    stopped: StopReason::StepLimit,
                }),
            ] {
                let refusal = run(source).expect_err("only explored paths are closed evidence");
                assert!(
                    matches!(&refusal, ReplayRefusal::ModelTrace(reason)
                    if matches!(reason.as_ref(), ModelTraceRefusal::HyperShape { .. })),
                    "{refusal:?}"
                );
            }
        });
    }

    /// Target 3 is unreachable at the horizon.
    #[test]
    #[trace("FR-170-AC-12")]
    fn closed_trap_charges_prefixes_and_preserves_the_callers_cancel() {
        with_closed_subject(3, |subject, instance| {
            let cancel = Cancel::new();
            let evidence: GraphEvidence = GraphEvidence::Trap {
                stem: ModelPath {
                    initial: 0,
                    steps: Vec::new(),
                },
                closure: TrapClosure::Product,
                over: vec![instance],
            };
            let run = |states, edges, cancel: &Cancel| {
                let mut output = unlimited_output();
                let limits = ModelCheckLimits {
                    limits: fsl_eval::simulation::ExplorationLimits {
                        max_states: states,
                        max_transitions: edges,
                    },
                    max_automaton_states: 0,
                    ..Default::default()
                };
                subject.replay(None, &evidence, &limits, cancel, &mut output, None)
            };
            let replayed = run(3, 2, &cancel).unwrap();
            assert!(
                matches!(replayed.settlement, GraphReplaySettlement::Reproduced),
                "{replayed:?}"
            );
            assert_eq!(replayed.closure_nodes, Some(3));
            let mut denied_output =
                OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
                    work_units: 0,
                    output_bytes: u64::MAX,
                });
            let denied = subject
                .replay(
                    None,
                    &evidence,
                    &ModelCheckLimits::default(),
                    &cancel,
                    &mut denied_output,
                    None,
                )
                .expect("work exhaustion is a stopped replay");
            assert!(matches!(
                denied.settlement,
                GraphReplaySettlement::Stopped(ReachedLimit {
                    limit: ModelCheckLimit::EvaluationMeter {
                        counter: filament_exact::LimitKind::WorkUnits,
                    },
                    value: 0,
                })
            ));
            for (states, edges, expected) in [
                (1, 2, ModelCheckLimit::MaxStates),
                (3, 1, ModelCheckLimit::MaxTransitions),
            ] {
                let replayed = run(states, edges, &cancel).unwrap();
                assert!(
                    matches!(replayed.settlement, GraphReplaySettlement::Stopped(ReachedLimit {limit, value:1}) if limit == expected),
                    "{replayed:?}"
                );
            }
            cancel.cancel(filament_exact::CancelCause::Requested);
            assert!(matches!(
                run(3, 2, &cancel),
                Err(ReplayRefusal::Cancelled(
                    filament_exact::CancelCause::Requested
                ))
            ));
            assert_eq!(
                cancel.tripped(),
                Some(filament_exact::CancelCause::Requested)
            );
        });
    }

    #[test]
    #[trace("FR-255-AC-1", "FR-259-AC-7")]
    fn a_graph_encoding_halt_reaches_the_typed_replay_projection() {
        let limit = LimitExceeded::new(Setting::IdentityInputBytes, 7, 9);
        let Err(ReplayRefusal::ModelTrace(refusal)) = graph_halt_result(
            HyperProductHalt::Encoding(EncodingRefusal::Limit(limit.clone())),
            1,
            fsl_replay_base::test_support::scalar_limits(),
        ) else {
            panic!("the graph halt must refuse with the typed identity limit");
        };
        assert_eq!(refusal.code(), Code::StageLimitExceeded);
        assert_eq!(refusal.cause(), "input-bytes-exceeded");
        let ModelTraceRefusal::Identity(EncodingRefusal::Limit(carried)) = refusal.as_ref() else {
            panic!("the graph halt must retain its original limit");
        };
        assert_eq!(carried, &limit);
        let replay = ReplayRefusal::ModelTrace(refusal);
        let crate::InconclusiveCause::ReplayRefusedAtLimit { limit: carried, .. } =
            crate::InconclusiveCause::from(&replay)
        else {
            panic!("the graph limit must reach the shared reporting projection");
        };
        assert_eq!(*carried, limit);
    }
}
