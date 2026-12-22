// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204 "Evidence" (QSL-3495 design 6a): the checker's replay of a timed
//! witness path as one concrete run.
//!
//! The run starts at the subject's initial state and takes each step's stated
//! exact delay, then the operations the step's choice takes at that instant,
//! on [`TimedSystem`] itself. The state each step records must be the one the
//! run reaches, and the clocks must lie where the post-key says they do: the
//! checker writes the key of its own exact state with its own key writer and
//! compares the members the clocks decide. Written separately from the
//! producer's realiser, none of which is read here.

use super::*;
use fsl_eval::simulation::model::{same_values, ScheduledIdentity};
use ix_trace_rs::implements;

/// The members of a digital or region product key that name its state: the
/// route tag, discrete state, unit, scale, model clocks and claim clock.
const STATE_MEMBERS: usize = 6;

/// What a run is replayed against.
pub(super) struct RunSubject<'a, 'm, 's> {
    pub(super) system: &'a ModelSystem<'m>,
    pub(super) timed: &'a TimedSystem<'s, 'm>,
    pub(super) claim: &'a CheckedProbabilisticClaim,
    pub(super) binding: Option<&'a filament_exact::ObjectReference>,
    /// The admitted `on each` instance, when this is a per-instance claim.
    pub(super) activation_binding: Option<&'a filament_exact::ObjectReference>,
    pub(super) route: TimedProbabilityRoute,
    /// The checker graph's key scale, and its claim clock's bound there.
    pub(super) grid: u64,
    pub(super) bound: u64,
    /// A time-window clock, when this path is priced by a window product.
    pub(super) window_horizon: Option<u64>,
    /// A discrete-step measure, when this route checks one directly.
    pub(super) steps: Option<StepsWatch<'a>>,
}

/// The checked Steps measure and its value comparison.
pub(super) struct StepsWatch<'a> {
    from: &'a filament_checked::model::probabilistic::CheckedPredicate,
    until: &'a filament_checked::model::probabilistic::CheckedPredicate,
    threshold: &'a Rational,
    at_least: bool,
}

/// The independently replayed state of an interval measure under its
/// per-instance activation guard. `started` is the guard's first true
/// position and anchors the measure's bounded clock.
#[derive(Debug, Eq, PartialEq)]
enum StepsPhase {
    NotActivated,
    Waiting { started: Rational },
    Active { count: u64, started: Rational },
    Complete { count: u64, started: Rational },
    Censored { count: u64, started: Rational },
    FinishedUnactivated { started: Rational },
}

impl StepsPhase {
    /// A bounded copy of the phase.
    fn copy(&self, meter: &ProbabilityCheck<'_>) -> Result<Self, ProbabilityDocumentError> {
        Ok(match self {
            Self::NotActivated => Self::NotActivated,
            Self::Waiting { started } => Self::Waiting {
                started: meter.copy(started)?,
            },
            Self::Active { count, started } => Self::Active {
                count: *count,
                started: meter.copy(started)?,
            },
            Self::Complete { count, started } => Self::Complete {
                count: *count,
                started: meter.copy(started)?,
            },
            Self::Censored { count, started } => Self::Censored {
                count: *count,
                started: meter.copy(started)?,
            },
            Self::FinishedUnactivated { started } => Self::FinishedUnactivated {
                started: meter.copy(started)?,
            },
        })
    }

    fn key_phase(&self) -> Phase {
        match self {
            Self::NotActivated | Self::Waiting { .. } | Self::FinishedUnactivated { .. } => {
                Phase::StepsInactive
            }
            Self::Active { count, .. } => Phase::StepsActive(*count),
            Self::Complete { count, .. } => Phase::StepsComplete(*count),
            Self::Censored { count, .. } => Phase::StepsCensored(*count),
        }
    }

    fn started(&self) -> Option<&Rational> {
        match self {
            Self::NotActivated => None,
            Self::Waiting { started }
            | Self::Active { started, .. }
            | Self::Complete { started, .. }
            | Self::Censored { started, .. }
            | Self::FinishedUnactivated { started } => Some(started),
        }
    }
}

impl StepsWatch<'_> {
    /// Whether the count `count` meets the bound.
    ///
    /// # Errors
    ///
    /// The check's stop record when the comparison reaches a bound.
    fn meets(
        &self,
        count: u64,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<bool, ProbabilityDocumentError> {
        let value = meter.from_integer(&Integer::from(count))?;
        if self.at_least {
            meter.ge(&value, self.threshold)
        } else {
            meter.le(&value, self.threshold)
        }
    }

    /// # Errors
    ///
    /// The check's stop record when the comparison reaches a bound.
    #[implements("FR-204-AC-30", "FR-204-AC-38")]
    fn outcome(
        &self,
        phase: &StepsPhase,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Option<bool>, ProbabilityDocumentError> {
        Ok(match phase {
            StepsPhase::Complete { count, .. } => Some(self.meets(*count, meter)?),
            // A run that ends open ends at a time-lock, which pays the censored
            // value; the graph prices only the keys that are locked.
            StepsPhase::Censored { .. }
            | StepsPhase::FinishedUnactivated { .. }
            | StepsPhase::Active { .. }
            | StepsPhase::Waiting { .. } => Some(false),
            StepsPhase::NotActivated => None,
        })
    }

    /// # Errors
    ///
    /// The check's stop record when the comparison reaches a bound.
    #[implements("FR-204-AC-52", "FR-204-AC-53", "FR-875-AC-11")]
    fn outcome_key(
        &self,
        key: &Keyed,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Option<bool>, ProbabilityDocumentError> {
        let Some(monitor) = key.monitor.as_ref().and_then(JsonValue::as_array) else {
            return Ok(None);
        };
        if monitor.first().and_then(JsonValue::as_str) != Some("measure") {
            return Ok(None);
        }
        match monitor.get(2).and_then(JsonValue::as_str) {
            Some("censored" | "unactivated" | "active" | "inactive") => Ok(Some(false)),
            Some("complete") => {
                let Some([kind, _, amount]) = key
                    .accumulator
                    .as_ref()
                    .and_then(JsonValue::as_array)
                    .map(Vec::as_slice)
                else {
                    return Ok(None);
                };
                if kind.as_str() != Some("steps") {
                    return Ok(None);
                }
                if amount == &json!(["above-bound"]) {
                    return Ok(Some(self.at_least));
                }
                let Some(count) = amount.as_str().and_then(|text| text.parse::<u64>().ok()) else {
                    return Ok(None);
                };
                Ok(Some(self.meets(count, meter)?))
            }
            _ => Ok(None),
        }
    }
}

#[implements("FR-204-AC-30", "FR-204-AC-38")]
pub(super) fn steps_watch(claim: &CheckedProbabilisticClaim) -> Option<StepsWatch<'_>> {
    use filament_checked::model::probabilistic::BoundedMeasure;
    use filament_checked::model::probabilistic::Event;
    use filament_checked::model::probabilistic::ProbForm;
    let ProbForm::Probability {
        event: Event::Compare { measure, bound },
        ..
    } = &claim.form()
    else {
        return None;
    };
    let BoundedMeasure::Steps {
        from,
        until,
        timed_within: Some(_),
        ..
    } = measure
    else {
        return None;
    };
    let (threshold, at_least) = match bound {
        Bound::AtLeast(threshold) => (threshold, true),
        Bound::AtMost(threshold) => (threshold, false),
    };
    Some(StepsWatch {
        from,
        until,
        threshold,
        at_least,
    })
}

/// One concrete state of a run.
struct Reached {
    timed: TimedState,
    /// The state key of the discrete state.
    discrete: JsonValue,
    /// The claim clock: the time since the start for a deadline claim, the
    /// time since activation for an elapsed measure; `None` while inactive.
    claim: Option<Rational>,
    /// Elapsed time from the initial position, used by timed Steps bounds.
    elapsed: Rational,
    /// The Steps monitor phase independently rebuilt from concrete positions.
    steps: Option<StepsPhase>,
}

/// A bounded copy of an optional exact value.
///
/// # Errors
///
/// The check's stop record when the copy reaches a bound.
fn copy_option(
    value: Option<&Rational>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<Rational>, ProbabilityDocumentError> {
    value.map(|value| meter.copy(value)).transpose()
}

/// A bounded copy of an optional Steps phase.
///
/// # Errors
///
/// The check's stop record when the copy reaches a bound.
fn copy_steps(
    phase: Option<&StepsPhase>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<StepsPhase>, ProbabilityDocumentError> {
    phase.map(|phase| phase.copy(meter)).transpose()
}

impl Reached {
    /// A bounded copy of the reached state.
    ///
    /// # Errors
    ///
    /// The check's stop record when a copy reaches a bound.
    fn copy(&self, meter: &ProbabilityCheck<'_>) -> Result<Self, ProbabilityDocumentError> {
        Ok(Self {
            timed: self.timed.clone(),
            discrete: self.discrete.clone(),
            claim: copy_option(self.claim.as_ref(), meter)?,
            elapsed: meter.copy(&self.elapsed)?,
            steps: copy_steps(self.steps.as_ref(), meter)?,
        })
    }

    #[implements("FR-204-AC-30", "FR-204-AC-38")]
    fn same(&self, other: &Self) -> bool {
        self.discrete == other.discrete
            && self.timed.clocks() == other.timed.clocks()
            && self.claim == other.claim
            && (self.steps.is_none() || self.elapsed == other.elapsed)
            && self.steps == other.steps
    }
}

/// The members of one digital or region product key.
#[derive(Clone)]
struct Keyed {
    members: Vec<JsonValue>,
    /// Whether the monitor member is FR-196's `["window",residual]`, whose
    /// obligation clocks rank their fractions together with the model clocks.
    window: bool,
    monitor: Option<JsonValue>,
    accumulator: Option<JsonValue>,
    pending: Option<JsonValue>,
}

impl Keyed {
    #[implements("FR-204-AC-30")]
    fn read(key: &ProbabilityProductKey) -> Option<Self> {
        let root: JsonValue = serde_json::from_slice(key.as_bytes()).ok()?;
        let members = root.get(4)?.get(1)?.as_array()?.clone();
        let window = root
            .get(5)
            .and_then(|monitor| monitor.get(0))
            .and_then(JsonValue::as_str)
            == Some("window");
        (members.len() > STATE_MEMBERS
            && matches!(members.first()?.as_str()?, "digital" | "region"))
        .then_some(Self {
            members,
            window,
            monitor: root.get(5).cloned(),
            accumulator: root.get(6).cloned(),
            pending: root.get(7).cloned(),
        })
    }

    /// The state members up to the model clocks, with every model clock's
    /// fraction position ranked among the model clocks alone. A window key
    /// ranks them together with its obligation clocks and holds no claim
    /// clock; the run's state key holds neither obligation clocks nor a
    /// window, and the order of the model clocks' fractions is the same in
    /// both.
    fn model_ranked(&self) -> Vec<JsonValue> {
        let mut members = self.members[..STATE_MEMBERS - 1].to_vec();
        let Some(clocks) = members.get_mut(4).and_then(JsonValue::as_array_mut) else {
            return members;
        };
        let rank = |clock: &JsonValue| {
            clock
                .get(3)
                .and_then(JsonValue::as_str)
                .and_then(|text| text.parse::<u64>().ok())
                .unwrap_or(0)
        };
        let held: std::collections::BTreeSet<u64> =
            clocks.iter().map(rank).filter(|class| *class > 0).collect();
        for clock in clocks.iter_mut() {
            let class = rank(clock);
            if class > 0 {
                let compact = held.range(..=class).count();
                if let Some(slot) = clock.get_mut(3) {
                    *slot = JsonValue::String(compact.to_string());
                }
            }
        }
        members
    }

    fn tail(&self) -> Option<&str> {
        self.members.get(6)?.as_str()
    }

    fn claim(&self) -> Option<&[JsonValue]> {
        self.members.get(5)?.as_array().map(std::vec::Vec::as_slice)
    }

    fn claim_kind(&self) -> Option<&str> {
        self.claim()?.first()?.as_str()
    }

    fn claim_active(&self) -> bool {
        self.claim()
            .and_then(|claim| claim.get(2))
            .is_some_and(|place| !place.is_null())
    }

    /// The claim clock after `elapsed`, from `before`, as this key's claim
    /// member says it runs: a deadline clock never resets, an elapsed
    /// measure's starts at zero where the key first holds it. `None` for an
    /// elapsed clock the key has stopped holding.
    ///
    /// # Errors
    ///
    /// The check's stop record when the clock reaches a bound.
    #[implements("FR-204-AC-38")]
    fn claim_after(
        &self,
        before: Option<&Rational>,
        elapsed: &Rational,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Option<ClaimClockAt>, ProbabilityDocumentError> {
        if self.claim().is_none() {
            return Ok(Some(ClaimClockAt(None)));
        }
        let advanced = before.map(|clock| meter.add(clock, elapsed)).transpose()?;
        let started = |advanced: Option<Rational>| match advanced {
            Some(clock) => Ok(clock),
            None => meter.integer(0),
        };
        Ok(match (self.claim_kind(), self.claim_active()) {
            (Some("deadline"), _) => Some(ClaimClockAt(advanced)),
            (Some("elapsed" | "window"), true) => Some(ClaimClockAt(Some(started(advanced)?))),
            (Some("elapsed"), false) if before.is_none() => Some(ClaimClockAt(None)),
            _ => None,
        })
    }
}

#[implements("FR-204-AC-30", "FR-204-AC-38")]
fn activation_holds(
    subject: &RunSubject<'_, '_, '_>,
    state: &ModelSimState,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    let Some(instance) = subject.activation_binding else {
        return Ok(true);
    };
    let Some(guard) = subject.claim.activation().guard() else {
        return Ok(true);
    };
    let readings = subject
        .system
        .state_predicates_bound(
            state,
            &[(
                guard,
                subject.binding,
                vec![filament_exact::Value::Reference(instance.clone())],
            )],
            &mut meter.ctx_mut(),
        )
        .map_err(|stop| expansion_stop(meter, stop))?;
    match readings.as_slice() {
        [fsl_eval::simulation::model::PredicateReading::True] => Ok(true),
        [fsl_eval::simulation::model::PredicateReading::False] => Ok(false),
        _ => Err(ProbabilityDocumentError::Unsupported),
    }
}

#[implements("FR-204-AC-30", "FR-204-AC-38", "FR-875-AC-11")]
fn steps_phase(
    subject: &RunSubject<'_, '_, '_>,
    previous: &StepsPhase,
    state: &ModelSimState,
    elapsed: &Rational,
    stepped: bool,
    meter: &ProbabilityCheck<'_>,
) -> Result<StepsPhase, ProbabilityDocumentError> {
    let Some(watch) = &subject.steps else {
        return previous.copy(meter);
    };
    let holds = |predicate| -> Result<bool, ProbabilityDocumentError> {
        let readings = subject
            .system
            .state_predicates(state, &[(predicate, subject.binding)], &mut meter.ctx_mut())
            .map_err(|stop| expansion_stop(meter, stop))?;
        match readings.as_slice() {
            [fsl_eval::simulation::model::PredicateReading::True] => Ok(true),
            [fsl_eval::simulation::model::PredicateReading::False] => Ok(false),
            _ => Err(ProbabilityDocumentError::Unsupported),
        }
    };
    let (waiting, started, count) = match previous {
        StepsPhase::NotActivated => {
            if !activation_holds(subject, state, meter)? {
                return Ok(StepsPhase::NotActivated);
            }
            (true, meter.copy(elapsed)?, None)
        }
        StepsPhase::Waiting { started } => (true, meter.copy(started)?, None),
        StepsPhase::Active { count, started } => (false, meter.copy(started)?, Some(*count)),
        StepsPhase::Complete { .. }
        | StepsPhase::Censored { .. }
        | StepsPhase::FinishedUnactivated { .. } => return previous.copy(meter),
    };
    if waiting {
        if !holds(watch.from)? {
            return Ok(StepsPhase::Waiting { started });
        }
        if holds(watch.until)? {
            return Ok(StepsPhase::Complete { count: 0, started });
        }
        return Ok(StepsPhase::Active { count: 0, started });
    }
    let count = count
        .ok_or(ProbabilityDocumentError::Malformed)?
        .saturating_add(u64::from(stepped));
    if holds(watch.until)? {
        Ok(StepsPhase::Complete { count, started })
    } else {
        Ok(StepsPhase::Active { count, started })
    }
}

#[implements("FR-204-AC-30", "FR-204-AC-38")]
fn steps_after_delay(
    subject: &RunSubject<'_, '_, '_>,
    phase: &StepsPhase,
    elapsed: &Rational,
    meter: &ProbabilityCheck<'_>,
) -> Result<StepsPhase, ProbabilityDocumentError> {
    let past = |started: &Rational| -> Result<bool, ProbabilityDocumentError> {
        let since = meter.sub(elapsed, started)?;
        let scaled = meter.mul(&since, &whole(meter, subject.grid)?)?;
        meter.gt(&scaled, &whole(meter, subject.bound)?)
    };
    Ok(match phase {
        StepsPhase::Waiting { started } if past(started)? => StepsPhase::FinishedUnactivated {
            started: meter.copy(started)?,
        },
        StepsPhase::Active { count, started } if past(started)? => StepsPhase::Censored {
            count: *count,
            started: meter.copy(started)?,
        },
        _ => phase.copy(meter)?,
    })
}

/// The claim clock a step leaves: `None` inside while inactive.
struct ClaimClockAt(Option<Rational>);

/// The operations a step's choice takes at its instant.
enum Operations {
    /// A delay, an observation or a stutter.
    None,
    /// The recorded operation, alone.
    Recorded,
    /// A race under a workload: the recorded operation first, then the other
    /// given-delay identities that drew this delay, each at most once.
    Race,
    /// A free-delays row: the identities it names with the least delay, each
    /// at most once and none recorded.
    Tied(Vec<crate::Schedule>),
}

fn whole(meter: &ProbabilityCheck<'_>, value: u64) -> Result<Rational, ProbabilityDocumentError> {
    meter.from_integer(&Integer::from(value))
}

/// Whether `operation` has a `discrete` delay distribution that holds
/// `elapsed`.
fn drew(system: &ModelSystem<'_>, operation: &str, elapsed: &Rational) -> bool {
    discrete_delay(system, operation)
        .is_some_and(|support| support.iter().any(|(delay, _)| delay == elapsed))
}

/// Whether `schedule` is the schedule of `identity`.
fn schedules(
    system: &ModelSystem<'_>,
    schedule: &crate::Schedule,
    identity: &ScheduledIdentity,
) -> bool {
    crate::Schedule::of(system, identity).is_ok_and(|own| own == *schedule)
}

/// What `step` states it does, when its choice, action, transition, draw,
/// delay and post-key tail agree with each other as one product edge does.
#[implements("FR-202-AC-3", "FR-204-AC-5")]
#[ix_trace_rs::string_edge]
#[implements("FR-202-AC-8")]
fn operations(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    grid: Option<(TimedProbabilityRoute, u64)>,
    step: &super::super::super::ProbabilityWitnessStep,
    tail: &str,
) -> Option<Operations> {
    use crate::ProductAction;
    let positive = is_positive(&step.elapsed);
    let instant = step.elapsed.is_zero();
    let silent = step.action.is_none() && step.transition.is_none() && step.draw.is_none();
    if step.action.is_some() != step.transition.is_some()
        || (step.action.is_none() && step.draw.is_some())
    {
        return None;
    }
    let running = tail == "running";
    let workload = matches!(
        claim.scheduler(),
        filament_checked::model::probabilistic::ProbScheduler::Workload(_)
    );
    let quiet = |holds: bool| (holds && silent).then_some(Operations::None);
    match &step.choice {
        ProductAction::UnitDelay => quiet(positive && running),
        ProductAction::PostState(target) => {
            quiet(positive && (running || tail == "idle-delayed") && *target == step.post_key)
        }
        ProductAction::EnterIdleDelay | ProductAction::IdleDelay => {
            quiet(positive && tail == "idle-delayed")
        }
        ProductAction::IdleObserve => quiet(instant && tail == "idle-ready"),
        ProductAction::EnterIdleTail => quiet(instant && tail == "idle-entry"),
        ProductAction::TerminalStutter => quiet(instant),
        ProductAction::Reset => None,
        ProductAction::Identity(schedule) => {
            let Some(action) = &step.action else {
                // A race's delay alone, to a decided or a tie decision state.
                return quiet(running && !system.input().probabilistic.delays().is_empty());
            };
            if !running {
                return None;
            }
            // A free identity fires at the instant; only a drawn given delay
            // is taken with its operation.
            let given = discrete_delay(system, &action.operation).is_some();
            let raced = drew(system, &action.operation, &step.elapsed);
            let scheduled = schedules(system, schedule, action);
            if !(raced || (instant && scheduled)) || !(given || instant) {
                return None;
            }
            Some(if workload && raced {
                Operations::Race
            } else {
                Operations::Recorded
            })
        }
        ProductAction::WorkloadResolve { schedule, delay } => (workload
            && running
            && instant
            && *delay == 0
            && step
                .action
                .as_ref()
                .is_some_and(|action| schedules(system, schedule, action)))
        .then_some(Operations::Recorded),
        ProductAction::FreeDelays(rows) => {
            let (route, grid) = grid?;
            if route != TimedProbabilityRoute::Digital {
                return None;
            }
            let [row] = rows.as_slice() else {
                return None;
            };
            let free = row
                .free
                .iter()
                .map(|(schedule, delay)| match delay {
                    crate::FreeDelay::Tick(ticks) => Some((schedule.clone(), *ticks)),
                    crate::FreeDelay::Class(_) => None,
                })
                .collect::<Option<Vec<_>>>()?;
            let delays = || row.given.iter().chain(&free);
            let least = delays().map(|(_, delay)| *delay).min()?;
            // The stated delay is `least` ticks of `1/grid` exactly.
            if !(workload && running && silent && time_units(&step.elapsed, grid) == Some(least)) {
                return None;
            }
            Some(Operations::Tied(
                delays()
                    .filter(|(_, delay)| *delay == least)
                    .map(|(schedule, _)| schedule.clone())
                    .collect(),
            ))
        }
    }
}

/// Reuse the original primitive shape and duration rules without reading a
/// second key or inventing an operation for a silent timed prefix. The source
/// tail was authenticated at the preceding concrete position; the caller
/// checks this returned tail against the complete reached key.
#[implements("FR-202-AC-3", "FR-202-AC-24", "FR-202-AC-26")]
pub(in crate::probability_certificate) fn timed_prefix_without_operation(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    source: crate::DigitalTail,
    step: &super::super::super::ProbabilityWitnessStep,
) -> Option<crate::DigitalTail> {
    use crate::{DigitalTail, ProductAction};
    let tail = match (&step.choice, source) {
        (ProductAction::UnitDelay | ProductAction::PostState(_), DigitalTail::Running) => {
            DigitalTail::Running
        }
        (ProductAction::EnterIdleDelay, DigitalTail::Running)
        | (
            ProductAction::IdleDelay | ProductAction::PostState(_),
            DigitalTail::IdleReady | DigitalTail::IdleDelayed,
        ) => DigitalTail::IdleDelayed,
        (ProductAction::EnterIdleTail, DigitalTail::Running) => DigitalTail::IdleEntry,
        (ProductAction::IdleObserve, DigitalTail::IdleDelayed) => DigitalTail::IdleReady,
        (
            ProductAction::TerminalStutter
            | ProductAction::Reset
            | ProductAction::Identity(_)
            | ProductAction::WorkloadResolve { .. }
            | ProductAction::FreeDelays(_),
            _,
        ) => return None,
        (
            ProductAction::UnitDelay
            | ProductAction::PostState(_)
            | ProductAction::EnterIdleDelay
            | ProductAction::EnterIdleTail
            | ProductAction::IdleDelay
            | ProductAction::IdleObserve,
            _,
        ) => return None,
    };
    (step.resolved.is_none()
        && matches!(
            operations(system, claim, None, step, tail.tag()),
            Some(Operations::None)
        ))
    .then_some(tail)
}

/// Advance the original augmented class-row region chain. The timer bound is
/// the maximum of ALL unconditioned supports of the original available
/// operations; the caller retains that provenance and native geometry.
///
/// Callbacks preserve the caller's work, successor and append admission before
/// allocation. The ordinary reader keeps its existing legacy callbacks; an
/// admitted caller supplies its original budgeted region/vector operations.
#[allow(
    clippy::too_many_arguments,
    reason = "The original successor loop keeps geometry, stopping conditions and caller-owned admission together."
)]
#[implements("FR-202-AC-8", "FR-204-AC-9", "FR-204-AC-11", "FR-204-AC-45")]
pub(super) fn class_row_successors(
    mut region: region::CheckerRegion,
    timer: u64,
    maximum: u32,
    given_max: u64,
    chain: &mut Vec<region::CheckerRegion>,
    mut work: impl FnMut() -> Result<(), ProbabilityDocumentError>,
    mut successor: impl FnMut(
        &region::CheckerRegion,
    ) -> Result<region::CheckerRegion, ProbabilityDocumentError>,
    mut append: impl FnMut(
        &mut Vec<region::CheckerRegion>,
        region::CheckerRegion,
    ) -> Result<(), ProbabilityDocumentError>,
) -> Result<bool, ProbabilityDocumentError> {
    if !chain.is_empty() || region.caps().last().copied() != timer.checked_add(1) {
        return Ok(false);
    }
    loop {
        work()?;
        let done = chain.len()
            >= usize::try_from(maximum).map_err(|_| ProbabilityDocumentError::Malformed)?
            && region.race_integer().is_some_and(|time| time >= given_max);
        let next = successor(&region)?;
        let saturated = next == region;
        append(chain, region)?;
        if done || saturated {
            break;
        }
        region = next;
    }
    Ok(true)
}

/// The original Class timer inventory: every available action operation,
/// every unconditioned support point, independent of the offered Given row.
#[allow(
    clippy::too_many_arguments,
    reason = "Original native source and admission callbacks stay with their caller."
)]
#[implements("FR-202-AC-8", "FR-204-AC-9", "FR-204-AC-11")]
pub(super) fn class_timer_cap_with<C, E>(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    base: u64,
    context: &mut C,
    mut actions: impl FnMut(
        &mut C,
        &ModelSimState,
    ) -> Result<Vec<fsl_eval::simulation::model::Action>, E>,
    mut matches: impl FnMut(&mut C, &filament_exact::EffectiveId, &str, &str) -> Result<bool, E>,
    mut ticks: impl FnMut(&mut C, &Rational, u64) -> Result<u64, E>,
    mut work: impl FnMut(&mut C, usize) -> Result<(), E>,
) -> Result<u64, E> {
    let actions = actions(context, state)?;
    let mut timer = 0;
    for action in actions {
        work(context, 1)?;
        if let Some(support) = super::discrete_delay_ref_with(
            system,
            &action.identity.operation,
            context,
            &mut matches,
            &mut work,
        )? {
            for (delay, _) in support {
                work(context, 1)?;
                timer = timer.max(ticks(context, delay, base)?);
            }
        }
    }
    Ok(timer)
}

/// Independently read a class row at the predecessor region, then require its
/// concrete delay to land in the selected clock cell before firing anything.
#[implements("FR-202-AC-8", "FR-204-AC-9", "FR-204-AC-11", "FR-923-AC-3")]
fn class_row_operations(
    subject: &RunSubject<'_, '_, '_>,
    predecessor: (&Keyed, &Reached),
    step: &super::super::super::ProbabilityWitnessStep,
    row: &crate::FreeDelayActionRow,
    post: &Keyed,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<Operations>, ProbabilityDocumentError> {
    let (before, from) = predecessor;
    if subject.route != TimedProbabilityRoute::Region
        || row.free.is_empty()
        || step.action.is_some() != step.transition.is_some()
        || (step.action.is_none() && step.draw.is_some())
        || post.tail() != Some("running")
    {
        return Ok(None);
    }
    let classes = row
        .free
        .iter()
        .map(|(_, delay)| match delay {
            crate::FreeDelay::Class(class) => Some(*class),
            crate::FreeDelay::Tick(_) => None,
        })
        .collect::<Option<Vec<_>>>();
    let Some(classes) = classes else {
        return Ok(None);
    };
    let (base, _) = region_scale_parts(subject.timed, subject.claim, subject.grid)?;
    let number = |value: &JsonValue| value.as_str()?.parse::<u64>().ok();
    let place = |integer: u64, rank: u64, cap: u64| -> Option<crate::ClockPlace> {
        Some(if integer >= cap {
            crate::ClockPlace::Saturated
        } else if rank == 0 {
            crate::ClockPlace::Integer(integer)
        } else {
            crate::ClockPlace::Open {
                integer,
                class: u32::try_from(rank).ok()?,
            }
        })
    };
    let mut caps = Vec::new();
    let mut places = Vec::new();
    let Some(model) = before.members.get(4).and_then(JsonValue::as_array) else {
        return Ok(None);
    };
    for clock in model {
        let Some(cap) = clock.get(2).and_then(number) else {
            return Ok(None);
        };
        let Some(integer) = clock.get(1).and_then(number) else {
            return Ok(None);
        };
        let Some(rank) = clock.get(3).and_then(number) else {
            return Ok(None);
        };
        let Some(cell) = place(integer, rank, cap) else {
            return Ok(None);
        };
        caps.push(cap);
        places.push(cell);
    }
    if before.window {
        let Some((_, Watch::Residual { clause, .. })) = window_event(subject.claim, subject.grid)
        else {
            return Ok(None);
        };
        let Some(member) = before.monitor.as_ref().and_then(|member| member.get(1)) else {
            return Ok(None);
        };
        let ranks = places
            .iter()
            .map(|place| match place {
                crate::ClockPlace::Open { class, .. } => *class,
                _ => 0,
            })
            .collect::<Vec<_>>();
        let Ok(owed) = residual::read_window_member(&clause, member, &ranks) else {
            return Ok(None);
        };
        let Some(extra) = residual::race_places(&clause, &owed) else {
            return Ok(None);
        };
        for (place, cap) in extra {
            places.push(place);
            caps.push(cap);
        }
    } else if let Some(claim) = before.claim() {
        let Some(cap) = claim
            .get(1)
            .and_then(number)
            .and_then(|bound| bound.checked_add(1))
        else {
            return Ok(None);
        };
        if let Some(integer) = claim.get(2).and_then(number) {
            let Some(rank) = claim.get(3).and_then(number) else {
                return Ok(None);
            };
            let Some(cell) = place(integer, rank, cap) else {
                return Ok(None);
            };
            caps.push(cap);
            places.push(cell);
        }
    }
    let timer = class_timer_cap_with(
        subject.system,
        from.timed.discrete(),
        base,
        &mut (),
        |_, state| {
            subject
                .system
                .actions(state, &mut meter.ctx_mut())
                .map_err(|stop| expansion_stop(meter, stop))?
                .map_err(|_| ProbabilityDocumentError::Unsupported)
        },
        |_, declaring, name, expected| {
            Ok(subject.system.operation_text(declaring.clone(), name) == Some(expected))
        },
        |_, delay, base| time_units(delay, base).ok_or(ProbabilityDocumentError::Unsupported),
        |_, _| Ok(()),
    )?;
    let Some(region) = region::CheckerRegion::from_places(&caps, &places)
        .and_then(|region| region.with_race_clock(timer.checked_add(1)?))
    else {
        return Ok(None);
    };
    let Some(maximum) = classes.iter().map(|class| class.steps).max() else {
        return Ok(None);
    };
    let mut chain = Vec::new();
    let given_max = row.given.iter().map(|(_, delay)| *delay).max().unwrap_or(0);
    // Continue until every stated given draw has its own timer boundary too.
    if !class_row_successors(
        region,
        timer,
        maximum,
        given_max,
        &mut chain,
        || charge_work(meter, cancel, 1),
        |region| Ok(region.successor()),
        |chain, region| {
            chain.push(region);
            Ok(())
        },
    )? {
        return Ok(None);
    }
    let mut least = classes
        .iter()
        .copied()
        .min()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let mut draws = Vec::new();
    for (schedule, delay) in &row.given {
        let Some(at) = chain
            .iter()
            .position(|region| region.race_integer() == Some(*delay))
        else {
            return Ok(None);
        };
        let Ok(steps) = u32::try_from(at) else {
            return Ok(None);
        };
        let class = crate::ClassDelta { steps, rank: 0 };
        least = least.min(class);
        draws.push((schedule, class));
    }
    let Some(selected) =
        chain.get(usize::try_from(least.steps).map_err(|_| ProbabilityDocumentError::Malformed)?)
    else {
        return Ok(None);
    };
    let Some(timer_place) = selected.places().last().copied() else {
        return Ok(None);
    };
    let elapsed = meter.mul(&step.elapsed, &whole(meter, base)?)?;
    let timer_matches = match timer_place {
        crate::ClockPlace::Integer(value) => elapsed == whole(meter, value)?,
        crate::ClockPlace::Open { integer, .. } => {
            meter.gt(&elapsed, &whole(meter, integer)?)?
                && meter.lt(&elapsed, &whole(meter, integer.saturating_add(1))?)?
        }
        crate::ClockPlace::Saturated => meter.gt(&elapsed, &whole(meter, timer)?)?,
    };
    if !timer_matches {
        return Ok(None);
    }
    let Some(delayed) = subject
        .timed
        .delay(&from.timed, &step.elapsed, &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?
    else {
        return Ok(None);
    };
    let reached = Reached {
        timed: delayed,
        discrete: from.discrete.clone(),
        claim: from
            .claim
            .as_ref()
            .map(|claim| meter.add(claim, &step.elapsed))
            .transpose()?,
        elapsed: meter.add(&from.elapsed, &step.elapsed)?,
        steps: copy_steps(from.steps.as_ref(), meter)?,
    };
    let phase = if before.claim_kind() == Some("deadline") {
        Phase::Pending
    } else if before.claim_active() {
        Phase::Active
    } else {
        Phase::Unmeasured
    };
    let actual = region_state_key(subject, &reached, phase, meter)?;
    let Some(actual) = Keyed::read(&actual) else {
        return Ok(None);
    };
    let mut expected = before.clone();
    let target = selected.places();
    let Some(model) = expected
        .members
        .get_mut(4)
        .and_then(JsonValue::as_array_mut)
    else {
        return Ok(None);
    };
    for ((clock, place), cap) in model.iter_mut().zip(&target).zip(&caps) {
        let (integer, rank) = match place {
            crate::ClockPlace::Integer(integer) => (*integer, 0),
            crate::ClockPlace::Open { integer, class } => (*integer, u64::from(*class)),
            crate::ClockPlace::Saturated => (*cap, 0),
        };
        let Some(integer_member) = clock.get_mut(1) else {
            return Ok(None);
        };
        *integer_member = json!(integer.to_string());
        let Some(rank_member) = clock.get_mut(3) else {
            return Ok(None);
        };
        *rank_member = json!(rank.to_string());
    }
    if actual.model_ranked() != expected.model_ranked() {
        return Ok(None);
    }
    let monitor = post.monitor.as_ref();
    let phase = monitor
        .and_then(|monitor| monitor.get(2))
        .and_then(JsonValue::as_str);
    let claimed = from
        .claim
        .as_ref()
        .map(|elapsed| meter.add(elapsed, &step.elapsed))
        .transpose()?;
    let within = rational_units(subject.bound, subject.grid, meter)?;
    let deadline_expired = before.claim_kind() == Some("deadline")
        && !matches!(
            subject.claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        )
        && matches!(phase, Some("accept" | "reject"))
        && match &claimed {
            Some(elapsed) => meter.gt(elapsed, &within)?,
            None => false,
        };
    if phase == Some("censored") || deadline_expired {
        let Some(elapsed) = claimed else {
            return Ok(None);
        };
        return Ok((meter.gt(&elapsed, &within)?
            && step.action.is_none()
            && step.transition.is_none()
            && step.draw.is_none())
        .then_some(Operations::None));
    }
    let tied = draws
        .into_iter()
        .filter(|(_, class)| *class == least)
        .map(|(schedule, _)| schedule.clone())
        .chain(
            row.free
                .iter()
                .zip(&classes)
                .filter(|(_, class)| **class == least)
                .map(|((schedule, _), _)| schedule.clone()),
        )
        .collect::<Vec<_>>();
    // Every-scheduler ties retain a separate decision state. A single winner
    // and workload-resolved ties apply their operations on this edge.
    let pending_tie = post
        .pending
        .as_ref()
        .and_then(|pending| pending.get(0))
        .and_then(JsonValue::as_str)
        == Some("tied");
    if pending_tie && (step.action.is_some() || step.transition.is_some() || step.draw.is_some()) {
        return Ok(None);
    }
    Ok(Some(if pending_tie {
        Operations::None
    } else {
        Operations::Tied(tied)
    }))
}

fn discrete_of(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<JsonValue, ProbabilityDocumentError> {
    charge_work(meter, cancel, 1)?;
    let bytes = discrete_key(system, state, meter)?;
    serde_json::from_slice(&bytes).map_err(|_| ProbabilityDocumentError::Malformed)
}

/// Whether `state`, whose state key is `discrete`, is the post-state `step`
/// records.
fn records(
    subject: &RunSubject<'_, '_, '_>,
    step: &super::super::super::ProbabilityWitnessStep,
    state: &ModelSimState,
    discrete: &JsonValue,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    Ok(state.anchor() == step.post.anchor()
        && state.reached_by() == step.post.reached_by()
        && discrete_of(subject.system, &step.post, cancel, meter)? == *discrete)
}

/// The digital key of `reached`, `None` when a clock it holds unsaturated is
/// not a whole number of ticks.
fn digital_state_key(
    subject: &RunSubject<'_, '_, '_>,
    reached: &Reached,
    phase: Phase,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<ProbabilityProductKey>, ProbabilityDocumentError> {
    // A value above `limit` ticks saturates one tick above it.
    let ticks = |value: &Rational, limit: u64| -> Result<Option<u64>, ProbabilityDocumentError> {
        if meter.gt(value, &rational_units(limit, subject.grid, meter)?)? {
            return Ok(limit.checked_add(1));
        }
        Ok(time_units(value, subject.grid))
    };
    let caps = place_caps(subject.timed, subject.grid)?;
    let mut clocks = Vec::new();
    clocks
        .try_reserve_exact(caps.len())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for (value, cap) in reached.timed.clocks().values().iter().zip(&caps) {
        let Some(units) = ticks(value, cap.saturating_sub(1))? else {
            return Ok(None);
        };
        clocks.push(rational_units(units, subject.grid, meter)?);
    }
    let elapsed = match &reached.claim {
        Some(claim) => match ticks(claim, subject.bound)? {
            Some(units) => units,
            None => return Ok(None),
        },
        None => 0,
    };
    let state = RegionState {
        timed: TimedState::new(
            reached.timed.discrete().clone(),
            ClockValuation::new(clocks, meter.bounds(), meter.storage())
                .map_err(|stop| meter.stop_error(stop))?,
        ),
        elapsed,
        phase: phase.clone(),
        tail: DigitalTail::Running,
        tied: Vec::new(),
    };
    let key = digital_key(
        subject.system,
        subject.timed,
        subject.binding,
        &state,
        &caps,
        subject.grid,
        subject.bound,
        // Concrete run matching derives only non-window phases.
        None,
        meter,
    )?;
    if let Some(watch) = &subject.steps {
        return timed_steps_key(subject, reached, watch, key, meter).map(Some);
    }
    Ok(Some(key))
}

#[implements("FR-204-AC-52", "FR-204-AC-53", "FR-875-AC-11")]
fn timed_steps_key(
    subject: &RunSubject<'_, '_, '_>,
    reached: &Reached,
    watch: &StepsWatch<'_>,
    key: ProbabilityProductKey,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let phase = reached
        .steps
        .as_ref()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let mut root: JsonValue = serde_json::from_slice(key.as_bytes())
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    let members = root
        .get_mut(4)
        .and_then(JsonValue::as_array_mut)
        .and_then(|model| model.get_mut(1))
        .and_then(JsonValue::as_array_mut)
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    // Before a per-instance guard holds, the producer has not started a
    // window product at all: it carries no claim clock, monitor or
    // accumulator. Preserve that unactivated key shape until activation.
    if matches!(phase, StepsPhase::NotActivated) {
        *members
            .get_mut(5)
            .ok_or(ProbabilityDocumentError::Unsupported)? = JsonValue::Null;
        *root
            .get_mut(5)
            .ok_or(ProbabilityDocumentError::Unsupported)? = JsonValue::Null;
        *root
            .get_mut(6)
            .ok_or(ProbabilityDocumentError::Unsupported)? = JsonValue::Null;
        let bytes = fsl_foundation::canonical_json::encode(&root)
            .map_err(|_| ProbabilityDocumentError::Unsupported)?;
        return Ok(ProbabilityProductKey::from_canonical_bytes(bytes));
    }
    let elapsed = match phase.started() {
        Some(started) => time_units(&meter.sub(&reached.elapsed, started)?, subject.grid)
            .ok_or(ProbabilityDocumentError::Unsupported)?,
        None => 0,
    };
    let window = match phase {
        StepsPhase::NotActivated => 0,
        StepsPhase::Waiting { .. } => elapsed,
        StepsPhase::Active { .. }
        | StepsPhase::Complete { .. }
        | StepsPhase::Censored { .. }
        | StepsPhase::FinishedUnactivated { .. } => elapsed,
    }
    .min(subject.bound.saturating_add(1));
    let status = match phase {
        StepsPhase::NotActivated => "unactivated",
        StepsPhase::Waiting { .. } => "inactive",
        StepsPhase::Active { .. } => "active",
        StepsPhase::Complete { .. } => "complete",
        StepsPhase::Censored { .. } => "censored",
        StepsPhase::FinishedUnactivated { .. } => "unactivated",
    };
    let (activated, count) = match phase {
        StepsPhase::NotActivated
        | StepsPhase::Waiting { .. }
        | StepsPhase::FinishedUnactivated { .. } => (false, "0".to_owned()),
        StepsPhase::Active { count, .. }
        | StepsPhase::Complete { count, .. }
        | StepsPhase::Censored { count, .. } => {
            let above = meter.gt(
                &meter.from_integer(&Integer::from(*count))?,
                watch.threshold,
            )?;
            (
                true,
                if above {
                    "above-bound".to_owned()
                } else {
                    count.to_string()
                },
            )
        }
    };
    let model_clock = members
        .get_mut(5)
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    *model_clock = json!(["window", subject.bound.to_string(), window.to_string()]);
    *root
        .get_mut(5)
        .ok_or(ProbabilityDocumentError::Unsupported)? = json!(["measure", null, status]);
    *root
        .get_mut(6)
        .ok_or(ProbabilityDocumentError::Unsupported)? = if count == "above-bound" {
        json!(["steps", activated, ["above-bound"]])
    } else {
        json!(["steps", activated, count])
    };
    let bytes = fsl_foundation::canonical_json::encode(&root)
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}

/// The region key of `reached`, written on the coarsest grid of the key's
/// scale that holds each of its clocks exactly.
fn region_state_key(
    subject: &RunSubject<'_, '_, '_>,
    reached: &Reached,
    phase: Phase,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let (base, subdivisions) = region_scale_parts(subject.timed, subject.claim, subject.grid)?;
    // The parts of a unit of `1/base` that hold every clock exactly: the
    // least common multiple of each clock's denominator once scaled by
    // `base`. Each of them divides the result, so each fits `u64`.
    let mut parts = 1_u64;
    for value in reached.timed.clocks().values().iter().chain(&reached.claim) {
        let denominator = value
            .denominator()
            .to_u64()
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        let scaled = denominator / num_integer::gcd(denominator, base);
        parts = (parts / num_integer::gcd(parts, scaled))
            .checked_mul(scaled)
            .ok_or(ProbabilityDocumentError::Unsupported)?;
    }
    let scale = base
        .checked_mul(parts)
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    let bound = (subject.bound / subdivisions)
        .checked_mul(parts)
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    let elapsed = match &reached.claim {
        Some(claim) => time_units(claim, scale).ok_or(ProbabilityDocumentError::Unsupported)?,
        None => 0,
    };
    let state = RegionState {
        timed: reached.timed.clone(),
        elapsed,
        phase,
        tail: DigitalTail::Running,
        tied: Vec::new(),
    };
    region_key(
        subject.system,
        subject.timed,
        None,
        subject.binding,
        &state,
        &place_caps(subject.timed, scale)?,
        base,
        parts,
        scale,
        bound,
        meter,
    )
}

/// Whether `reached` lies where `post` says: the same discrete state, and
/// every clock at the key's digital value or in its clock region.
#[implements(
    "FR-204-AC-30",
    "FR-204-AC-38",
    "FR-196-AC-32",
    "FR-921-AC-38",
    "FSpec-FR-725-AC-24"
)]
fn holds(
    subject: &RunSubject<'_, '_, '_>,
    post: &Keyed,
    reached: &Reached,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    use filament_checked::model::probabilistic::BoundedMeasure;
    use filament_checked::model::probabilistic::Event;
    use filament_checked::model::probabilistic::ProbForm;
    use filament_checked::model::probabilistic::Weighting;

    charge_work(meter, cancel, 1)?;
    // The claim clock's kind and whether it runs are all the key writer takes
    // from a phase for these members.
    let phase = match (&subject.steps, &reached.steps) {
        (Some(_), Some(phase)) => phase.key_phase(),
        (Some(_), None) => return Ok(false),
        (None, _) => match (post.claim_kind(), post.claim_active()) {
            (Some("deadline"), _) => Phase::Pending,
            (Some("elapsed"), true) => Phase::Active,
            (Some("elapsed"), false) => Phase::Inactive,
            _ => Phase::Unmeasured,
        },
    };
    if reached.claim.is_none() && post.claim_active() {
        return Ok(false);
    }
    if reached.claim.is_some() && post.claim_kind() == Some("elapsed") && !post.claim_active() {
        return Ok(false);
    }
    let key = match subject.route {
        TimedProbabilityRoute::Digital => digital_state_key(subject, reached, phase, meter)?,
        TimedProbabilityRoute::Region => Some(region_state_key(subject, reached, phase, meter)?),
    };
    let Some(reached_key) = key.as_ref().and_then(Keyed::read) else {
        return Ok(false);
    };
    // A time-window measure with no Steps watch (a fraction, an accumulation)
    // keys its window clock in the claim member the same way.
    let window_clock =
        post.window || (subject.steps.is_none() && post.claim_kind() == Some("window"));
    if let (Some(horizon), true) = (subject.window_horizon, window_clock) {
        let Some(elapsed) = reached
            .claim
            .as_ref()
            .and_then(|clock| time_units(clock, subject.grid))
        else {
            return Ok(false);
        };
        let fraction = match &subject.claim.form() {
            ProbForm::Probability {
                event:
                    Event::Compare {
                        measure: BoundedMeasure::Fraction(fraction),
                        ..
                    },
                ..
            }
            | ProbForm::MeanOfFraction { fraction, .. } => Some(fraction),
            _ => None,
        };
        // Delay weights finish at H even when the actual operation lands
        // later. Keep that physical delay and its model clocks intact;
        // only the independently derived window counter is clipped.
        let cap = if fraction.is_some_and(|fraction| {
            fraction.timed_window().is_some() && matches!(fraction.weight(), Some(Weighting::Delay))
        }) {
            horizon
        } else {
            let Some(cap) = horizon.checked_add(1) else {
                return Ok(false);
            };
            cap
        };
        let window = json!(["window", horizon.to_string(), elapsed.min(cap).to_string()]);
        return Ok(reached_key.members[..5] == post.members[..5]
            && post.members.get(5) == Some(&window)
            && reached_key.members[6] == post.members[6]
            && (subject.steps.is_none()
                || (reached_key.monitor == post.monitor
                    && reached_key.accumulator == post.accumulator)));
    }
    // A window key's model clocks are compared on their own ranks: the
    // obligation clocks are the checker graph's, whose key the step reaches.
    let members_match = if post.window {
        reached_key.model_ranked() == post.model_ranked()
    } else {
        reached_key.members[..STATE_MEMBERS] == post.members[..STATE_MEMBERS]
    };
    Ok(members_match
        && (subject.steps.is_none()
            || (reached_key.monitor == post.monitor
                && reached_key.accumulator == post.accumulator)))
}

/// One state part way through a step's instant.
struct Taking {
    state: TimedState,
    discrete: JsonValue,
    /// The identities applied so far at this instant.
    taken: Vec<ScheduledIdentity>,
    elapsed: Rational,
    steps: Option<StepsPhase>,
}

/// The identities `taken` with `identity` after them, copied under the check.
///
/// # Errors
///
/// The check's stop record when a copy reaches a bound.
fn taken_with(
    taken: &[ScheduledIdentity],
    identity: &ScheduledIdentity,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<ScheduledIdentity>, ProbabilityDocumentError> {
    let mut copies = Vec::new();
    copies
        .try_reserve_exact(taken.len().saturating_add(1))
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for held in taken {
        copies.push(super::super::refutation::copy_scheduled(held, meter)?);
    }
    copies.push(super::super::refutation::copy_scheduled(identity, meter)?);
    Ok(copies)
}

/// Every state one more admitted operation reaches from `from`.
#[implements("FR-204-AC-30", "FR-204-AC-38")]
fn apply(
    subject: &RunSubject<'_, '_, '_>,
    operations: &Operations,
    step: &super::super::super::ProbabilityWitnessStep,
    from: &Taking,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<Taking>, ProbabilityDocumentError> {
    let system = subject.system;
    let first = from.taken.is_empty();
    let admitted = |identity: &ScheduledIdentity| {
        if from.taken.contains(identity) {
            return false;
        }
        match operations {
            Operations::None => false,
            Operations::Recorded => first && step.action.as_ref() == Some(identity),
            Operations::Race if first => step.action.as_ref() == Some(identity),
            Operations::Race => drew(system, &identity.operation, &step.elapsed),
            Operations::Tied(tied) => tied
                .iter()
                .any(|schedule| schedules(system, schedule, identity)),
        }
    };
    let actions = system
        .actions(from.state.discrete(), &mut meter.ctx_mut())
        .map_err(|stop| expansion_stop(meter, stop))?
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    let mut clocked = Vec::new();
    let clocked_steps = subject
        .timed
        .steps(&from.state, &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?;
    for (operation, target) in clocked_steps {
        let discrete = discrete_of(system, target.discrete(), cancel, meter)?;
        clocked.push((operation, target, discrete));
    }
    let mut reached = Vec::new();
    for action in &actions {
        charge_work(meter, cancel, 1)?;
        if !admitted(&action.identity) {
            continue;
        }
        for draw in &action.draws {
            // The recorded transition and draw are the first operation's.
            if first
                && step
                    .draw
                    .as_ref()
                    .is_some_and(|stated| !same_values(stated, &draw.random))
            {
                continue;
            }
            for (transition, post) in &draw.successors {
                if first
                    && step
                        .transition
                        .as_ref()
                        .is_some_and(|stated| stated != transition)
                {
                    continue;
                }
                let wanted = discrete_of(system, post, cancel, meter)?;
                for (operation, target, discrete) in &clocked {
                    charge_work(meter, cancel, 1)?;
                    if operation.transition() != transition || *discrete != wanted {
                        continue;
                    }
                    let taken = taken_with(&from.taken, &action.identity, meter)?;
                    let steps = from
                        .steps
                        .as_ref()
                        .map(|phase| {
                            steps_phase(
                                subject,
                                phase,
                                target.discrete(),
                                &from.elapsed,
                                true,
                                meter,
                            )
                        })
                        .transpose()?;
                    reached.push(Taking {
                        state: target.clone(),
                        discrete: discrete.clone(),
                        taken,
                        elapsed: meter.copy(&from.elapsed)?,
                        steps,
                    });
                }
            }
        }
    }
    // A clocked guard can make a transition absent from the discrete action
    // listing while it remains enabled at this exact valuation. The timed
    // system independently supplies the selected transition and post-state.
    if reached.is_empty() && first {
        if let (Some(action), Some(transition)) = (&step.action, &step.transition) {
            let allowed = match operations {
                Operations::None => false,
                Operations::Recorded | Operations::Race => match &step.choice {
                    crate::ProductAction::Identity(schedule)
                    | crate::ProductAction::WorkloadResolve { schedule, .. } => {
                        schedules(system, schedule, action)
                    }
                    _ => false,
                },
                Operations::Tied(tied) => tied
                    .iter()
                    .any(|schedule| schedules(system, schedule, action)),
            };
            let draw_selects_transition = actions.iter().any(|candidate| {
                candidate.identity == *action
                    && candidate.draws.iter().any(|draw| {
                        let recorded_matches = match step.draw.as_deref() {
                            Some(recorded) => same_values(recorded, &draw.random),
                            None => draw.random.is_empty(),
                        };
                        recorded_matches
                            && draw
                                .successors
                                .iter()
                                .any(|(candidate, _)| candidate == transition)
                    })
            });
            if allowed && draw_selects_transition {
                for (operation, target, discrete) in &clocked {
                    if operation.operation() != action.operation
                        || operation.receiver() != &action.receiver
                        || operation.transition() != transition
                    {
                        continue;
                    }
                    let taken = taken_with(&from.taken, action, meter)?;
                    let steps = from
                        .steps
                        .as_ref()
                        .map(|phase| {
                            steps_phase(
                                subject,
                                phase,
                                target.discrete(),
                                &from.elapsed,
                                true,
                                meter,
                            )
                        })
                        .transpose()?;
                    reached.push(Taking {
                        state: target.clone(),
                        discrete: discrete.clone(),
                        taken,
                        elapsed: meter.copy(&from.elapsed)?,
                        steps,
                    });
                }
            }
        }
    }
    Ok(reached)
}

/// Every state `step` can reach from `from` that its post-key holds: the
/// stated delay, then the operations its choice takes at that instant.
#[implements("FR-204-AC-30", "FR-204-AC-38")]
#[implements("FR-202-AC-8", "FR-204-AC-9", "FR-204-AC-11")]
fn follow(
    subject: &RunSubject<'_, '_, '_>,
    before: &Keyed,
    from: &Reached,
    step: &super::super::super::ProbabilityWitnessStep,
    post: &Keyed,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<Reached>, ProbabilityDocumentError> {
    if let crate::ProductAction::FreeDelays(rows) = &step.choice {
        if rows.iter().any(|row| {
            row.free
                .iter()
                .any(|(_, delay)| matches!(delay, crate::FreeDelay::Class(_)))
        }) {
            let mut reached: Vec<Reached> = Vec::new();
            for row in rows {
                charge_work(meter, cancel, 1)?;
                let Some(operations) =
                    class_row_operations(subject, (before, from), step, row, post, cancel, meter)?
                else {
                    continue;
                };
                for candidate in
                    follow_operations(subject, from, step, post, operations, cancel, meter)?
                {
                    if !reached.iter().any(|known| known.same(&candidate)) {
                        reached.push(candidate);
                    }
                }
            }
            return Ok(reached);
        }
    }
    let Some(tail) = post.tail() else {
        return Ok(Vec::new());
    };
    let Some(operations) = operations(
        subject.system,
        subject.claim,
        Some((subject.route, subject.grid)),
        step,
        tail,
    ) else {
        return Ok(Vec::new());
    };
    follow_operations(subject, from, step, post, operations, cancel, meter)
}

#[implements("FR-202-AC-8", "FR-204-AC-38")]
fn follow_operations(
    subject: &RunSubject<'_, '_, '_>,
    from: &Reached,
    step: &super::super::super::ProbabilityWitnessStep,
    post: &Keyed,
    operations: Operations,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<Reached>, ProbabilityDocumentError> {
    let elapsed = meter.add(&from.elapsed, &step.elapsed)?;
    let steps = match (&subject.steps, &from.steps) {
        (Some(_), Some(phase)) => Some(steps_after_delay(subject, phase, &elapsed, meter)?),
        (Some(_), None) => return Ok(Vec::new()),
        (None, _) => None,
    };
    let Some(ClaimClockAt(claim)) = post.claim_after(from.claim.as_ref(), &step.elapsed, meter)?
    else {
        return Ok(Vec::new());
    };
    let Some(delayed) = subject
        .timed
        .delay(&from.timed, &step.elapsed, &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?
    else {
        return Ok(Vec::new());
    };
    let mut matching: Vec<Reached> = Vec::new();
    let mut keep = |state: &TimedState,
                    discrete: &JsonValue,
                    steps: Option<StepsPhase>,
                    meter: &ProbabilityCheck<'_>|
     -> Result<(), ProbabilityDocumentError> {
        let reached = Reached {
            discrete: discrete.clone(),
            timed: state.clone(),
            claim: copy_option(claim.as_ref(), meter)?,
            elapsed: meter.copy(&elapsed)?,
            steps,
        };
        if !holds(subject, post, &reached, cancel, meter)? {
            return Ok(());
        }
        for known in &matching {
            charge_work(meter, cancel, 1)?;
            if reached.same(known) {
                return Ok(());
            }
        }
        matching.push(reached);
        Ok(())
    };
    let discrete = discrete_of(subject.system, delayed.discrete(), cancel, meter)?;
    let start = Taking {
        state: delayed,
        discrete,
        taken: Vec::new(),
        elapsed: meter.copy(&elapsed)?,
        steps,
    };
    // A step records an operation, or states a row of tied ones, only when
    // its edge runs one; otherwise its post-state is the delayed state.
    if matches!(operations, Operations::None) {
        let steps = match (&subject.steps, &start.steps) {
            (Some(_), Some(phase)) => Some(steps_phase(
                subject,
                phase,
                start.state.discrete(),
                &elapsed,
                false,
                meter,
            )?),
            (Some(_), None) => return Ok(Vec::new()),
            (None, _) => None,
        };
        if records(
            subject,
            step,
            start.state.discrete(),
            &start.discrete,
            cancel,
            meter,
        )? {
            keep(&start.state, &start.discrete, steps, meter)?;
        }
        return Ok(matching);
    }
    // Each level applies one more identity, so the levels end with the
    // identities the choice admits; the meter bounds the states between.
    let mut frontier = vec![start];
    while !frontier.is_empty() {
        poll(cancel)?;
        let mut next: Vec<Taking> = Vec::new();
        for from in &frontier {
            for taking in apply(subject, &operations, step, from, cancel, meter)? {
                // The post-state a step records is the first operation's.
                if from.taken.is_empty()
                    && !records(
                        subject,
                        step,
                        taking.state.discrete(),
                        &taking.discrete,
                        cancel,
                        meter,
                    )?
                {
                    continue;
                }
                let mut known = false;
                for other in &next {
                    charge_work(meter, cancel, 1)?;
                    if other.discrete == taking.discrete
                        && other.state.clocks() == taking.state.clocks()
                        && other.taken.len() == taking.taken.len()
                        && other.taken.iter().all(|one| taking.taken.contains(one))
                    {
                        known = true;
                        break;
                    }
                }
                if !known {
                    next.push(taking);
                }
            }
        }
        for taking in &next {
            let steps = copy_steps(taking.steps.as_ref(), meter)?;
            keep(&taking.state, &taking.discrete, steps, meter)?;
        }
        frontier = next;
    }
    Ok(matching)
}

/// Whether no execution is a run of both `left` and `right`: at some step both
/// state an operation, transition or draw and the two differ. [`paths_run`]
/// holds each stated one to the run's first operation at the step, so a path
/// that tells itself apart by a value its run does not take is not a run. A
/// value one path leaves out tells nothing apart, and the delay, the choice's
/// spelling and the post-state do not.
#[implements("FR-204-AC-38")]
pub(super) fn apart(
    left: &super::super::super::ProbabilityWitnessPath,
    right: &super::super::super::ProbabilityWitnessPath,
) -> bool {
    fn differ<T>(left: &Option<T>, right: &Option<T>, same: impl Fn(&T, &T) -> bool) -> bool {
        matches!((left, right), (Some(left), Some(right)) if !same(left, right))
    }
    left.steps.iter().zip(&right.steps).any(|(left, right)| {
        differ(&left.action, &right.action, PartialEq::eq)
            || differ(&left.transition, &right.transition, PartialEq::eq)
            || differ(&left.draw, &right.draw, |left, right| {
                same_values(left, right)
            })
    })
}

/// Whether every path of `witness` named by `kept` is a run of the subject
/// with the delays it states, taking the operations and reaching the
/// post-states its steps record. A delay the invariants or an operation's
/// guard do not admit, one that leaves the clocks outside what a post-key
/// holds, or a step that records something else, is not.
#[implements("FR-204-AC-30", "FR-204-AC-38")]
pub(super) fn paths_run(
    subject: &RunSubject<'_, '_, '_>,
    witness: &super::super::super::ProbabilisticCounterexample,
    kept: &[usize],
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    paths_run_clocks(subject, witness, kept, cancel, meter, None)
}

/// [`paths_run`], also recording into `finals` each live clock valuation the
/// run's own replay reaches at the last position of each kept path (the
/// checker's own clocks, never the witness's).
#[implements("FR-203-AC-27", "FR-202-AC-8", "FR-204-AC-38")]
pub(super) fn paths_run_clocks(
    subject: &RunSubject<'_, '_, '_>,
    witness: &super::super::super::ProbabilisticCounterexample,
    kept: &[usize],
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    mut finals: Option<&mut Vec<Vec<Rational>>>,
) -> Result<bool, ProbabilityDocumentError> {
    let initial = subject
        .timed
        .initial(&meter.ctx())
        .map_err(|stop| expansion_stop(meter, stop))?;
    if initial.is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let Some(key) = Keyed::read(&witness.initial_key) else {
        return Ok(false);
    };
    // A deadline clock starts at zero; an elapsed one only where the key
    // holds it.
    let claim_starts = key.claim_kind() == Some("deadline")
        || key.claim_kind() == Some("window")
        || key.claim_active();
    let stated = &witness.initial;
    let stated_discrete = discrete_of(subject.system, stated, cancel, meter)?;
    let mut selected = None;
    for initial in initial {
        charge_work(meter, cancel, 1)?;
        if stated.anchor() != initial.discrete().anchor()
            || stated.reached_by() != initial.discrete().reached_by()
        {
            continue;
        }
        let discrete = discrete_of(subject.system, initial.discrete(), cancel, meter)?;
        if discrete != stated_discrete {
            continue;
        }
        let steps = match &subject.steps {
            Some(_) => Some(steps_phase(
                subject,
                &StepsPhase::NotActivated,
                initial.discrete(),
                &meter.integer(0)?,
                false,
                meter,
            )?),
            None => None,
        };
        let reached = Reached {
            discrete,
            timed: initial,
            claim: if claim_starts {
                Some(meter.integer(0)?)
            } else {
                None
            },
            elapsed: meter.integer(0)?,
            steps,
        };
        if holds(subject, &key, &reached, cancel, meter)? {
            selected = Some(reached);
            break;
        }
    }
    let Some(first) = selected else {
        return Ok(false);
    };
    for index in kept {
        let Some(path) = witness.paths.get(*index) else {
            return Ok(false);
        };
        // More than one state can match a step's key; the path runs when one
        // of them takes every later step.
        let mut frontier = vec![first.copy(meter)?];
        let mut predecessor = key.clone();
        for step in &path.steps {
            poll(cancel)?;
            let Some(post) = Keyed::read(&step.post_key) else {
                return Ok(false);
            };
            let mut next: Vec<Reached> = Vec::new();
            for from in &frontier {
                for reached in follow(subject, &predecessor, from, step, &post, cancel, meter)? {
                    let mut known = false;
                    for other in &next {
                        charge_work(meter, cancel, 1)?;
                        if reached.same(other) {
                            known = true;
                            break;
                        }
                    }
                    if !known {
                        next.push(reached);
                    }
                }
            }
            if next.is_empty() {
                return Ok(false);
            }
            frontier = next;
            predecessor = post;
        }
        if let Some(finals) = finals.as_deref_mut() {
            finals
                .try_reserve(frontier.len())
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            for reached in &frontier {
                let mut live = Vec::new();
                for (place, clock) in subject
                    .timed
                    .places()
                    .iter()
                    .zip(reached.timed.clocks().values())
                {
                    let held = subject
                        .timed
                        .live(place, reached.timed.discrete(), &meter.ctx())
                        .map_err(|stop| expansion_stop(meter, stop))?;
                    if held {
                        live.try_reserve(1)
                            .map_err(|_| ProbabilityDocumentError::Malformed)?;
                        live.push(meter.copy(clock)?);
                    }
                }
                finals.push(live);
            }
        }
        if let Some(watch) = &subject.steps {
            let terminal = match path.steps.last() {
                Some(step) => Keyed::read(&step.post_key),
                None => Keyed::read(&witness.initial_key),
            };
            let Some(terminal) = terminal else {
                return Ok(false);
            };
            let Some(expected) = watch.outcome_key(&terminal, meter)? else {
                return Ok(false);
            };
            for reached in &frontier {
                let outcome = match &reached.steps {
                    Some(phase) => watch.outcome(phase, meter)?,
                    None => None,
                };
                if outcome != Some(expected) {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

#[cfg(test)]
mod class_row_successor_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-202-AC-8", "FR-204-AC-9", "FR-204-AC-11")]
    #[test]
    fn original_support_timer_cap_preserves_later_classes_and_every_given_boundary() {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let source =
            region::CheckerRegion::from_places(&[1], &[crate::ClockPlace::Integer(0)]).unwrap();
        // Original available supports reach 9 even when this row's drawn G is 1.
        let mut chain = Vec::new();
        assert!(class_row_successors(
            source.with_race_clock(10).unwrap(),
            9,
            4,
            1,
            &mut chain,
            || charge_work(meter, &cancel, 1),
            |region| Ok(region.successor()),
            |chain, region| {
                chain.push(region);
                Ok(())
            }
        )
        .unwrap());
        assert_eq!(chain.len(), 5);
        assert_eq!(chain[2].race_integer(), Some(1));
        assert_eq!(
            chain[4].race_integer(),
            Some(2),
            "ClassDelta steps=4 still names the 2 boundary"
        );
        assert!(chain.iter().all(|region| region.caps().last() == Some(&10)));
        let mut conditioned_cap = Vec::new();
        assert!(class_row_successors(
            source.with_race_clock(2).unwrap(),
            1,
            4,
            1,
            &mut conditioned_cap,
            || charge_work(meter, &cancel, 1),
            |region| Ok(region.successor()),
            |chain, region| {
                chain.push(region);
                Ok(())
            }
        )
        .unwrap());
        assert!(
            conditioned_cap.get(4).is_none(),
            "using conditioned Gmax as the cap destroys the later native class"
        );
        let mut given = Vec::new();
        assert!(class_row_successors(
            source.with_race_clock(10).unwrap(),
            9,
            0,
            9,
            &mut given,
            || charge_work(meter, &cancel, 1),
            |region| Ok(region.successor()),
            |chain, region| {
                chain.push(region);
                Ok(())
            }
        )
        .unwrap());
        assert_eq!(given.len(), 19);
        assert_eq!(
            given.last().unwrap().race_integer(),
            Some(9),
            "maximum free steps cannot truncate a stated Given boundary"
        );
    }

    #[trace("FR-204-AC-9", "FR-204-AC-11")]
    #[test]
    fn original_class_successor_keeps_joint_model_and_proposal_timer_fraction_ranks() {
        let source = region::CheckerRegion::from_places(
            &[3],
            &[crate::ClockPlace::Open {
                integer: 0,
                class: 1,
            }],
        )
        .unwrap();
        let mut chain = Vec::new();
        assert!(class_row_successors(
            source.with_race_clock(3).unwrap(),
            2,
            1,
            0,
            &mut chain,
            || Ok(()),
            |region| Ok(region.successor()),
            |chain, region| {
                chain.push(region);
                Ok(())
            }
        )
        .unwrap());
        assert_eq!(
            chain[1].places(),
            [
                crate::ClockPlace::Open {
                    integer: 0,
                    class: 2
                },
                crate::ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
            ],
            "the original model fraction precedes the next integer before the fresh timer does"
        );
        assert_eq!(chain.last().unwrap().race_integer(), Some(1));
    }

    #[trace("FR-204-AC-45", "FR-202-AC-8")]
    #[test]
    fn original_class_loop_checks_cap_and_original_cancellation_before_successor_or_append() {
        let source = region::CheckerRegion::from_places(&[], &[]).unwrap();
        let mut chain = Vec::new();
        assert!(!class_row_successors(
            source.with_race_clock(10).unwrap(),
            1,
            0,
            0,
            &mut chain,
            || panic!("mismatched native timer cap cannot start work"),
            |_| panic!("mismatched cap cannot allocate a successor"),
            |_, _| panic!("mismatched cap cannot append")
        )
        .unwrap());
        assert!(chain.is_empty() && chain.capacity() == 0);
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        cancel.cancel(filament_exact::CancelCause::Deadline);
        assert!(matches!(
            class_row_successors(
                source.with_race_clock(2).unwrap(),
                1,
                0,
                0,
                &mut chain,
                || charge_work(meter, &cancel, 1),
                |_| panic!("original cancellation precedes successor allocation"),
                |_, _| panic!("original cancellation precedes chain allocation")
            ),
            Err(ProbabilityDocumentError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        ));
        assert!(chain.is_empty() && chain.capacity() == 0);
    }
}
