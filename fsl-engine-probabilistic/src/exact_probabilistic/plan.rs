// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a claim adds to a model state, and how a step advances it: FR-126's
//! monitor for a bounded event, the accumulator of a bounded measure, and no
//! control at all for an unbounded form (FR-196 "Behavior").

use filament_checked::model::probabilistic::Bound;
use filament_checked::model::probabilistic::BoundedMeasure;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ReachTarget;
use filament_checked::model::probabilistic::Weighting;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Identifier, Rational, Stop, StorageBox, Value};
use fsl_eval::probabilistic::MeasureError;
use fsl_eval::automaton::{translate_body, Monitor, PropertyAutomaton, StateId};
use fsl_foundation::Span;

use crate::model_check::false_extension::false_extension_rejects;

use super::item::ItemExec;
use super::{
    Accumulator, FormulaState, MonitorState, MonitorVerdict, PredicateRole, UndefinedRead,
};
use crate::engine_kernel::formula_monitor::{read_letter, PlanFault};

/// The state predicates a claim reads at each model state, in the order
/// their truths are kept.
pub type Reads<'c> = Vec<(UndefinedRead, &'c CheckedPredicate)>;

fn reward_weight(
    weighting: Option<&Weighting>,
    span: Span,
) -> Result<Option<&Identifier>, PlanFault> {
    match weighting {
        None => Ok(None),
        Some(Weighting::Reward(name)) => Ok(Some(name)),
        Some(Weighting::Delay) => Err(PlanFault::TimedFormShape { span }),
    }
}

/// A kernel stop of a measure's exact values as the plan's fault.
fn measure_stop(stop: Stop) -> PlanFault {
    PlanFault::Measure(MeasureError::from(stop))
}

/// `threshold` as one leased allocation of the item's storage.
fn share(threshold: &Rational, item: &ItemExec<'_>) -> Result<StorageBox<Rational>, PlanFault> {
    let copy = threshold
        .checked_copy(item.bounds(), item.storage())
        .map_err(measure_stop)?;
    StorageBox::admitted(copy, item.bounds(), item.storage()).map_err(measure_stop)
}

/// How the claim's control advances.
pub enum Plan<'c> {
    /// A bounded event: FR-126's deterministic monitor, reading one letter
    /// per position.
    Formula(Box<Monitor<PropertyAutomaton>>),
    /// Shared measure/fraction control owned by the evaluator.
    Bounded(fsl_eval::probabilistic::MeasurePlan<'c>),
    /// An unbounded form: no control, the predicates label the states.
    Labels,
}

impl<'c> Plan<'c> {
    /// The plan of `claim` and the predicates it reads, in order.
    ///
    /// # Errors
    ///
    /// The automaton's refusal when a bounded event does not translate.
    pub fn of(
        claim: fsl_semantics::source::ClaimRef<'c>,
        max_automaton_states: u64,
        item: &ItemExec<'_>,
    ) -> Result<(Self, Reads<'c>), PlanFault> {
        let claim_ref = claim;
        let claim = claim.claim();
        let role =
            |role, predicate: &'c CheckedPredicate| (UndefinedRead::Predicate(role), predicate);
        Ok(match &claim.form() {
            ProbForm::Probability {
                event: Event::Formula { formula, .. },
                ..
            } => {
                let profile = fsl_semantics::check::temporal_profile_from_identity(
                    claim.profile().identity(),
                )
                .ok_or(PlanFault::Broken("claim-profile-is-temporal"))?;
                let evaluator_formula = formula.formula();
                let evaluator_profile = profile;
                let automaton = translate_body(
                    evaluator_formula,
                    evaluator_profile,
                    max_automaton_states,
                    item.cancel().clone(),
                )?;
                let reads = automaton
                    .atoms()
                    .iter()
                    .map(|atom| {
                        formula
                            .condition(atom.index())
                            .map(|predicate| {
                                (
                                    UndefinedRead::Atom(FormulaNodeId::from_arena_index(
                                        atom.index(),
                                    )),
                                    predicate,
                                )
                            })
                            .ok_or(PlanFault::Broken("every-atom-has-a-predicate"))
                    })
                    .collect::<Result<_, _>>()?;
                (
                    Self::Formula(Box::new(Monitor::bad_prefix(
                        automaton,
                        max_automaton_states,
                    )?)),
                    reads,
                )
            }
            ProbForm::Probability {
                event: Event::Compare { measure, bound },
                ..
            } => Self::of_measure(
                measure,
                threshold(bound),
                claim_ref.facts().span(),
                elapsed_span(claim_ref),
                item,
            )?,
            ProbForm::Quantile {
                measure,
                threshold: bound,
                ..
            } => Self::of_measure(
                measure,
                threshold(bound),
                claim_ref.facts().span(),
                elapsed_span(claim_ref),
                item,
            )?,
            ProbForm::MeanOfFraction { fraction, .. } => (
                Self::Bounded(fsl_eval::probabilistic::MeasurePlan::Fraction {
                    window: fraction.window(),
                    weight: reward_weight(fraction.weight(), claim_ref.facts().span())?,
                }),
                vec![role(PredicateRole::Target, fraction.predicate())],
            ),
            ProbForm::LongRunFraction { predicate, .. } => {
                (Self::Labels, vec![role(PredicateRole::Target, predicate)])
            }
            ProbForm::Reach { target, .. } => (
                Self::Labels,
                match target {
                    ReachTarget::Eventually(target) | ReachTarget::Always(target) => {
                        vec![role(PredicateRole::Target, target)]
                    }
                    ReachTarget::Until(from, until) => vec![
                        role(PredicateRole::From, from),
                        role(PredicateRole::Until, until),
                    ],
                },
            ),
            ProbForm::ExpectedReward { until, .. } => {
                (Self::Labels, vec![role(PredicateRole::Until, until)])
            }
            ProbForm::MeanTime { until, .. } => {
                (Self::Labels, vec![role(PredicateRole::Until, until)])
            }
        })
    }

    fn of_measure(
        measure: &'c BoundedMeasure,
        threshold: &Rational,
        span: Span,
        elapsed: Span,
        item: &ItemExec<'_>,
    ) -> Result<(Self, Reads<'c>), PlanFault> {
        let role =
            |role, predicate: &'c CheckedPredicate| (UndefinedRead::Predicate(role), predicate);
        Ok(match measure {
            BoundedMeasure::Accumulate {
                reward,
                from,
                until,
                within,
                ..
            } => (
                Self::Bounded(fsl_eval::probabilistic::MeasurePlan::Measure {
                    reward: Some(reward),
                    threshold: share(threshold, item)?,
                    within: *within,
                }),
                vec![
                    role(PredicateRole::From, from),
                    role(PredicateRole::Until, until),
                ],
            ),
            BoundedMeasure::Steps {
                from,
                until,
                within,
                ..
            } => (
                Self::Bounded(fsl_eval::probabilistic::MeasurePlan::Measure {
                    reward: None,
                    threshold: share(threshold, item)?,
                    within: *within,
                }),
                vec![
                    role(PredicateRole::From, from),
                    role(PredicateRole::Until, until),
                ],
            ),
            BoundedMeasure::Elapsed { .. } => {
                return Err(PlanFault::TimedFormShape { span: elapsed });
            }
            BoundedMeasure::Fraction(fraction) => (
                Self::Bounded(fsl_eval::probabilistic::MeasurePlan::Fraction {
                    window: fraction.window(),
                    weight: reward_weight(fraction.weight(), span)?,
                }),
                vec![role(PredicateRole::Target, fraction.predicate())],
            ),
        })
    }

    /// The control and amounts at an initial model state, whose predicates
    /// read `truths`.
    pub fn start(
        &mut self,
        truths: &[bool],
        item: &ItemExec<'_>,
    ) -> Result<(Option<MonitorState>, Option<Accumulator>), PlanFault> {
        match self {
            Self::Formula(monitor) => {
                let initial = monitor.initial()?;
                let state = read_letter(monitor, initial, truths)?;
                Ok((Some(MonitorState::Formula(state)), None))
            }
            Self::Bounded(plan) => plan
                .start(truths, item.bounds(), item.storage())
                .map_err(PlanFault::Measure),
            Self::Labels => Ok((None, None)),
        }
    }

    /// The claim-initialized control before position zero is read. An
    /// undefined position-zero predicate reports this state without applying
    /// a letter or activating a measure.
    pub(super) fn initial_control(
        &mut self,
        item: &ItemExec<'_>,
    ) -> Result<(Option<MonitorState>, Option<Accumulator>), PlanFault> {
        match self {
            Self::Formula(monitor) => Ok((
                Some(MonitorState::Formula(FormulaState::Running(
                    monitor.initial()?,
                ))),
                None,
            )),
            Self::Bounded(plan) => plan
                .initial_control(item.bounds(), item.storage())
                .map_err(PlanFault::Measure),
            Self::Labels => Ok((None, None)),
        }
    }

    pub(super) fn reads_post(&self, control: Option<MonitorState>) -> bool {
        match self {
            Self::Bounded(plan) => plan.reads_post(control),
            Self::Formula(_) | Self::Labels => true,
        }
    }

    /// The control and amounts after a model step that leaves a state whose
    /// predicates read `source` and reaches one whose predicates read `post`,
    /// with the step's `rewards`.
    pub(super) fn step(
        &mut self,
        monitor: Option<MonitorState>,
        accumulator: Option<&Accumulator>,
        source: &[bool],
        post: &[bool],
        rewards: &[(Identifier, Value)],
        item: &ItemExec<'_>,
    ) -> Result<(Option<MonitorState>, Option<Accumulator>), PlanFault> {
        match (self, monitor, accumulator) {
            (Self::Formula(monitor), Some(MonitorState::Formula(state)), None) => {
                let FormulaState::Running(running) = state else {
                    return Err(PlanFault::Broken("a-decided-state-is-not-stepped"));
                };
                let state = read_letter(monitor, running, post)?;
                Ok((Some(MonitorState::Formula(state)), None))
            }
            (Self::Bounded(plan), monitor, accumulator) => plan
                .step(
                    monitor,
                    accumulator,
                    source,
                    post,
                    rewards,
                    item.bounds(),
                    item.storage(),
                )
                .map_err(PlanFault::Measure),
            (Self::Labels, None, None) => Ok((None, None)),
            _ => Err(PlanFault::Broken("control-matches-plan")),
        }
    }

    /// The verdict of a bounded event at a terminal model state, under the
    /// profile's false extension (FR-126's closure). The owner closes a
    /// single bounded eventuality directly; other forms read the all-false
    /// letter until rejection or repetition.
    pub(super) fn close(&mut self, running: StateId) -> Result<MonitorVerdict, PlanFault> {
        let Self::Formula(monitor) = self else {
            return Err(PlanFault::Broken("only-an-event-closes"));
        };
        if let Some(closed) = monitor.bounded_eventually_terminal(running)? {
            return Ok(match closed {
                fsl_eval::automaton::BoundedState::Accept => MonitorVerdict::Accept,
                fsl_eval::automaton::BoundedState::Reject => MonitorVerdict::Reject,
                fsl_eval::automaton::BoundedState::Open { .. }
                | fsl_eval::automaton::BoundedState::Idle => {
                    return Err(PlanFault::Broken("terminal-has-no-open-debt"));
                }
            });
        }
        Ok(if false_extension_rejects(monitor, running)? {
            MonitorVerdict::Reject
        } else {
            MonitorVerdict::Accept
        })
    }

    /// Whether a terminal model state closes the event instead of
    /// stuttering: a bounded event's monitor does, a measure reads the
    /// zero-reward stutter steps through its window.
    pub(super) fn closes_at_terminal(&self) -> bool {
        matches!(self, Self::Formula(_))
    }
}

fn threshold(bound: &Bound) -> &Rational {
    match bound {
        Bound::AtLeast(value) | Bound::AtMost(value) => value,
    }
}

/// The span of the claim's `elapsed` measure, or the claim's span.
fn elapsed_span(claim: fsl_semantics::source::ClaimRef<'_>) -> Span {
    claim
        .facts()
        .elapsed_span(0)
        .unwrap_or_else(|| claim.facts().span())
}
