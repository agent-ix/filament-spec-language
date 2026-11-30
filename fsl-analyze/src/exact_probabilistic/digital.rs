// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204 (ADR-028 TA-1 to TA-7): the digital MDP of a closed timed subject.
//!
//! A digital timed state is the discrete model state with an integer value
//! per clock, capped at one plus the clock's largest compared constant after
//! every constant is scaled to an integer, the optional deadline clock of a
//! `[0, D]` event, and TS-5's tail mode. Its moves are the unit delay, the
//! discrete steps with integer clocks, and, in a quiescent state, the idle
//! tail's enter-delay, delay and observation.
//!
//! Over every scheduler the scheduler chooses each delay and each scheduled
//! identity. Under a workload, a `discrete` delay distribution turns the race
//! of ADR-026 SD-3 into one probabilistic edge per outcome. An identity
//! without a distribution has a scheduler-chosen delay in its enabled window;
//! when given and free delays race together, the scheduler chooses the free
//! delays after the given draws (FR-204).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use filament_exact::{
    Cancel, Identifier, Integer, ObjectReference, Quantity, Rational, Value, ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{
    same_rewards, Action, ClockValuation, GuardedStep, ModelSimState, ModelSystem, NotMarkov,
    PlaceConstraint, PredicateReading, ScheduledIdentity, TimedStop, TimedSystem,
    UndecidedSuccessor, LOCKED_RUN_TERMINAL,
};
use fsl_eval::simulation::StateKey;
use fsl_replay::{
    digital_probability_product_key, ClaimClock, ClockPlace, Corner, DigitalClockKey,
    DigitalDeadlineKey, DigitalProductKeyInput, DigitalTail, ModelCheckLimit,
    ProbabilityProductKey, RegionClock, RegionKey,
};
use fsl_semantics::check::{
    BinaryTemporal, BoundedMeasure, CheckedInterval, CheckedPredicate, CheckedProbabilisticClaim,
    ClockOp, ConvexPart, DelayDistribution, Event, FormulaNode, ProbForm, ProbScheduler,
    UnaryTemporal, Workload,
};
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{json, Value as JsonValue};

use super::region::Region;
use super::residual::{self, Residual};
use super::unbounded::{maximal_end_components_from, same_action, Choice, Graph};
use super::{
    DeadlineKind, DeadlinePhase, ExactProbLimits, FreeDelayRow, MeasurePhase, MonitorState,
    MonitorVerdict, PathStep, Pending, ProbBuild, ProbEdge, ProbKey, ProbProduct, ProbStateId,
    ProductAction, ProductKind, ProductRefusal, ProductStop, UndefinedPath, UndefinedRead,
};

pub(crate) const ELAPSED_REWARD: &str = "qsl_elapsed_time";

/// Build the digital product of a claim over a timed subject (FR-204).
///
/// # Errors
///
/// [`ProductRefusal`]: the admission causes of FR-204, a model that is not a
/// Markov decision process or chain at some digital state, a budget or the
/// cancellation.
#[implements("FR-204-AC-1")]
#[implements("FR-125-AC-9")]
#[implements("FR-940-AC-39")]
pub(super) fn build<'s, 'a>(
    system: &'s ModelSystem<'a>,
    timed: TimedSystem<'s, 'a>,
    claim: &CheckedProbabilisticClaim,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    decided: Option<bool>,
) -> Result<ProbBuild, ProductRefusal> {
    let probabilistic = system.input().probabilistic;
    let workload = match &claim.scheduler {
        ProbScheduler::Workload(name) => Some(
            probabilistic
                .workload(name)
                .ok_or_else(|| fault("claim-workload-is-declared"))?,
        ),
        ProbScheduler::Every => None,
    };
    let form = Form::of(claim)?;
    admit(system, claim)?;
    // The route the caller read once, with its one time-lock search (a stop of
    // which is the caller's stop); a build with no such reading takes the
    // strict reading and runs no search.
    let region = decided.unwrap_or_else(|| region_route(&timed, claim));
    let (base_scale, subdivisions) = scale_of(system, &timed, &form, region)?;
    // A window form is read over clock regions only (FR-204 "Form shapes").
    // Its grid holds a rank for every fraction a state can have: at most
    // `exact_prob.max_clocks` model and obligation clocks, each state checked.
    let (subdivisions, window) = match &form {
        Form::WindowFormula { shape, .. } => {
            let parts = limits
                .max_clocks
                .checked_add(1)
                .ok_or_else(|| fault("window-grid-fits-u64"))?;
            let source = shape
                .source(base_scale)
                .ok_or_else(|| fault("window-constants-scale"))?;
            (parts, Some(residual::Formula::of(&source)))
        }
        _ => (subdivisions, None),
    };
    let scale = base_scale
        .checked_mul(subdivisions)
        .ok_or_else(|| fault("region-scale-fits-u64"))?;
    let caps = caps_of(&timed, &scale)?;
    if subdivisions > 1 || window.is_some() {
        region_preflight(limits, &timed, &form, base_scale, subdivisions, &caps)?;
    }
    let bindings = match &claim.over {
        None => vec![(None, None)],
        Some(over) => {
            let ValueType::Reference(object) = &over.value_type else {
                return Err(fault("over-is-an-object-type"));
            };
            // FR-125-AC-13: the empty claim (no initial state, no instance)
            // is settled by the caller before this build reads a product,
            // so only the instances of a non-empty claim are read here.
            system
                .claim_bindings(&over.value_type)
                .map_err(ProductRefusal::NotSimulated)?
                .into_instances()
                .into_iter()
                .map(|instance| {
                    let reference = system
                        .written_reference(object.clone(), &instance)
                        .map_err(ProductRefusal::Internal)?;
                    Ok((Some(instance), Some(reference)))
                })
                .collect::<Result<Vec<_>, ProductRefusal>>()?
        }
    };
    // A plain deadline form on the region route takes the symbolic tail
    // (FR-196 item 1): one `EnterIdleTail` move to a decided entry state.
    let plain_tail = subdivisions > 1 && plain_form(&form);
    let maximise = matches!(
        &claim.form,
        ProbForm::Probability { bound, .. } if super::tail::maximises(bound)
    );
    let builder = Builder {
        system,
        timed,
        workload,
        form,
        scale,
        base_scale,
        subdivisions,
        caps,
        bindings,
        plain_tail,
        maximise,
        window_formula: window,
        max_clocks: limits.max_clocks,
        max_states: limits.model.limits.max_states,
        max_transitions: limits.model.limits.max_transitions,
        cancel,
        locals: BTreeMap::new(),
        nodes: Vec::new(),
        index: BTreeMap::new(),
        pending_keys: BTreeSet::new(),
        readings: BTreeMap::new(),
        edges: Vec::new(),
        zero_delay: Vec::new(),
        queue: VecDeque::new(),
        decisions: false,
        time_locked: Vec::new(),
    };
    builder.run()
}

/// A free identity resolved immediately under the existing workload rule.
fn resolve_choice(
    representative: Option<&ScheduledIdentity>,
    taken: &Enabled<'_>,
    delay: u64,
) -> ProductAction {
    ProductAction::WorkloadResolve {
        identity: representative.unwrap_or(&taken.identity).clone(),
        delay,
    }
}

fn fault(invariant: &'static str) -> ProductRefusal {
    ProductRefusal::Internal(InternalFault::new("exact-probabilistic-digital", invariant))
}

fn one() -> Rational {
    Rational::from_integer(Integer::one())
}

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

/// A timed interval of a window formula in the model's time unit.
#[derive(Clone)]
struct Bounds {
    lower: Rational,
    lower_closed: bool,
    upper: Rational,
    upper_closed: bool,
}

/// A bounded-window formula as its checked nodes give it, its intervals in
/// the model's time unit and its atoms indexed into the form's reads. It is
/// read once the scale is known ([`WindowShape::source`]).
enum WindowShape {
    Constant(bool),
    Atom(usize),
    Not(Box<WindowShape>),
    And(Box<WindowShape>, Box<WindowShape>),
    Or(Box<WindowShape>, Box<WindowShape>),
    Implies(Box<WindowShape>, Box<WindowShape>),
    Eventually(Bounds, Box<WindowShape>),
    Always(Bounds, Box<WindowShape>),
    Until(Bounds, Box<WindowShape>, Box<WindowShape>),
    /// `p release q`, read as `not ((not p) until (not q))` (FR-196
    /// "Formula"): one operator node, so one occurrence.
    Release(Bounds, Box<WindowShape>, Box<WindowShape>),
}

impl WindowShape {
    /// Every interval end, for the scale.
    fn constants<'s>(&'s self, found: &mut Vec<&'s Rational>) {
        match self {
            Self::Constant(_) | Self::Atom(_) => {}
            Self::Not(operand) => operand.constants(found),
            Self::And(left, right) | Self::Or(left, right) | Self::Implies(left, right) => {
                left.constants(found);
                right.constants(found);
            }
            Self::Eventually(bounds, operand) | Self::Always(bounds, operand) => {
                found.push(&bounds.lower);
                found.push(&bounds.upper);
                operand.constants(found);
            }
            Self::Until(bounds, left, right) | Self::Release(bounds, left, right) => {
                found.push(&bounds.lower);
                found.push(&bounds.upper);
                left.constants(found);
                right.constants(found);
            }
        }
    }

    /// The window monitor's source formula, each interval end in units of
    /// `scale` (FR-196 "Timed window monitor key": scaled units).
    fn source(&self, scale: u64) -> Option<residual::Source> {
        let window = |bounds: &Bounds| {
            Some(residual::Window {
                lower: units(&bounds.lower, scale)?,
                lower_closed: bounds.lower_closed,
                upper: units(&bounds.upper, scale)?,
                upper_closed: bounds.upper_closed,
            })
        };
        let boxed = |shape: &Self| shape.source(scale).map(Box::new);
        Some(match self {
            Self::Constant(value) => residual::Source::Constant(*value),
            // The predicates EN-5 reads at a position read no clock.
            Self::Atom(atom) => residual::Source::Atom {
                atom: *atom,
                clocked: false,
            },
            Self::Not(operand) => residual::Source::Not(boxed(operand)?),
            Self::And(left, right) => residual::Source::And(boxed(left)?, boxed(right)?),
            Self::Or(left, right) => residual::Source::Or(boxed(left)?, boxed(right)?),
            Self::Implies(left, right) => residual::Source::Implies(boxed(left)?, boxed(right)?),
            Self::Eventually(bounds, operand) => {
                residual::Source::Eventually(window(bounds)?, boxed(operand)?)
            }
            Self::Always(bounds, operand) => {
                residual::Source::Always(window(bounds)?, boxed(operand)?)
            }
            Self::Until(bounds, left, right) => {
                residual::Source::Until(window(bounds)?, boxed(left)?, boxed(right)?)
            }
            Self::Release(bounds, left, right) => {
                residual::Source::Not(Box::new(residual::Source::Until(
                    window(bounds)?,
                    Box::new(residual::Source::Not(boxed(left)?)),
                    Box::new(residual::Source::Not(boxed(right)?)),
                )))
            }
        })
    }
}

/// The claim forms the digital route admits (ADR-028 TA-4).
enum Form<'c> {
    /// `eventually[0, D] holds(P)` or `holds(A) until[0, D] holds(B)`.
    Deadline {
        kind: DeadlineKind,
        /// The closed lower end of the time window.
        lower: Rational,
        /// `D` in the model's time unit.
        bound: Rational,
        reads: Vec<(UndefinedRead, &'c CheckedPredicate)>,
    },
    /// Every other bounded-window formula rooted at an interval operator,
    /// read by FR-196's `["window",residual]` monitor (FR-204 "Form
    /// shapes"): a single window not opening at zero or with an open end,
    /// and an interval operator nested under another.
    WindowFormula {
        shape: WindowShape,
        reads: Vec<(UndefinedRead, &'c CheckedPredicate)>,
    },
    /// Expected elapsed time until a checked state predicate holds.
    MeanTime {
        /// The expected-time comparison threshold in the model's time unit.
        bound: Rational,
        /// The target predicate used to label product states.
        reads: Vec<(UndefinedRead, &'c CheckedPredicate)>,
    },
    /// FR-877: `quantile q of (elapsed from A until B within W) op c`; its
    /// reads are `A` then `B`.
    Elapsed {
        /// The comparison threshold `c` in the model's time unit.
        threshold: Rational,
        /// Whether the transform compares `M < c` (a `>=` claim).
        strict: bool,
        /// The window `W` in the model's time unit.
        window: Rational,
        reads: Vec<(UndefinedRead, &'c CheckedPredicate)>,
    },
    /// An unbounded reachability form: its predicates label the states.
    Labels(Vec<(UndefinedRead, &'c CheckedPredicate)>),
}

impl<'c> Form<'c> {
    #[implements("FR-204-AC-21")]
    #[implements("FR-498-AC-3")]
    fn of(claim: &'c CheckedProbabilisticClaim) -> Result<Self, ProductRefusal> {
        let shape = || ProductRefusal::TimedFormShape {
            span: claim.span,
            claim: claim.occurrence().cloned(),
            member: claim.timed_form_member_path(),
        };
        let shape_at = |chain: &[usize]| ProductRefusal::TimedFormShape {
            span: claim.span,
            claim: claim.occurrence().cloned(),
            member: claim.formula_member_path(chain),
        };
        match &claim.form {
            ProbForm::MeanTime { bound, until } => Ok(Self::MeanTime {
                bound: match bound {
                    fsl_semantics::check::Bound::AtLeast(value)
                    | fsl_semantics::check::Bound::AtMost(value) => value.clone(),
                },
                reads: vec![(UndefinedRead::Predicate(super::PredicateRole::Until), until)],
            }),
            ProbForm::Probability {
                event: Event::Formula { formula, .. },
                ..
            } => {
                let checked = formula.formula();
                let nodes = checked.nodes();
                let root_at = checked.root().index();
                let root = nodes.get(root_at).ok_or_else(|| shape_at(&[root_at]))?;
                let holds = |id: super::FormulaNodeId| {
                    matches!(nodes.get(id.index()), Some(FormulaNode::Holds { .. }))
                        .then(|| formula.condition(id.index()).map(|p| (id, p)))
                        .flatten()
                };
                // A plain deadline: one closed `[0, D]` operator over `holds`
                // operands (FR-196 "Idle tail of a plain deadline monitor").
                let plain = |interval: &fsl_foundation::bound::TimedInterval| {
                    interval.lower().numerator().as_big().is_zero()
                        && interval.lower_closed()
                        && interval.upper_closed()
                        && interval.upper().is_some()
                };
                let deadline = match root {
                    FormulaNode::Unary {
                        operator: operator @ (UnaryTemporal::Eventually | UnaryTemporal::Always),
                        interval: Some(CheckedInterval::Timed(interval)),
                        operand,
                    } if plain(interval) => holds(*operand).map(|atom| {
                        let kind = if *operator == UnaryTemporal::Eventually {
                            DeadlineKind::Eventually
                        } else {
                            DeadlineKind::Always
                        };
                        (kind, interval, vec![atom])
                    }),
                    FormulaNode::Binary {
                        operator: BinaryTemporal::Until,
                        interval: Some(CheckedInterval::Timed(interval)),
                        left,
                        right,
                    } if plain(interval) => holds(*left)
                        .zip(holds(*right))
                        .map(|(left, right)| (DeadlineKind::Until, interval, vec![left, right])),
                    _ => None,
                };
                if let Some((kind, interval, atoms)) = deadline {
                    let bound = interval.upper().ok_or_else(|| shape_at(&[root_at]))?;
                    return Ok(Self::Deadline {
                        kind,
                        lower: interval.lower().clone(),
                        bound: bound.clone(),
                        reads: atoms
                            .into_iter()
                            .map(|(id, predicate)| (UndefinedRead::Atom(id), predicate))
                            .collect(),
                    });
                }
                // Every other form rooted at an interval operator is a window
                // formula; a root that is not one has no timed reading here.
                if !matches!(
                    root,
                    FormulaNode::Unary {
                        operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
                        interval: Some(CheckedInterval::Timed(_)),
                        ..
                    } | FormulaNode::Binary {
                        operator: BinaryTemporal::Until | BinaryTemporal::Release,
                        interval: Some(CheckedInterval::Timed(_)),
                        ..
                    }
                ) {
                    return Err(shape_at(&[root_at]));
                }
                let mut reads = Vec::new();
                let mut chain = vec![root_at];
                let shape = window_shape(formula, &mut chain, &mut reads)
                    .map_err(|chain| shape_at(&chain))?;
                Ok(Self::WindowFormula { shape, reads })
            }
            ProbForm::Quantile {
                measure:
                    BoundedMeasure::Elapsed {
                        from,
                        until,
                        within,
                        ..
                    },
                threshold,
                ..
            } => Ok(Self::Elapsed {
                threshold: match threshold {
                    fsl_semantics::check::Bound::AtLeast(value)
                    | fsl_semantics::check::Bound::AtMost(value) => value.clone(),
                },
                strict: matches!(threshold, fsl_semantics::check::Bound::AtLeast(_)),
                window: within.clone(),
                reads: vec![
                    (UndefinedRead::Predicate(super::PredicateRole::From), from),
                    (UndefinedRead::Predicate(super::PredicateRole::Until), until),
                ],
            }),
            ProbForm::Reach { .. } | ProbForm::ExpectedReward { .. } => {
                let (plan, reads) = super::plan::Plan::of(claim, 1).map_err(|_| shape())?;
                drop(plan);
                Ok(Self::Labels(reads))
            }
            _ => Err(shape()),
        }
    }

    #[implements("FR-204-AC-21")]
    fn reads(&self) -> &[(UndefinedRead, &'c CheckedPredicate)] {
        match self {
            Self::Deadline { reads, .. }
            | Self::MeanTime { reads, .. }
            | Self::Elapsed { reads, .. }
            | Self::WindowFormula { reads, .. }
            | Self::Labels(reads) => reads,
        }
    }
}

/// The window shape of the node at the end of `chain`, its atoms appended to
/// `reads`; the chain of the node refused as the error. An operator needs a
/// timed interval with an upper end; a past operator, an aggregate, an
/// untimed interval and an unbounded one have no window reading.
#[implements("FR-204-AC-21")]
fn window_shape<'c>(
    formula: &'c fsl_semantics::check::CheckedTemporalFormula,
    chain: &mut Vec<usize>,
    reads: &mut Vec<(UndefinedRead, &'c CheckedPredicate)>,
) -> Result<WindowShape, Vec<usize>> {
    let at = *chain.last().ok_or_else(Vec::new)?;
    let nodes = formula.formula().nodes();
    let operand = |id: super::FormulaNodeId,
                       chain: &mut Vec<usize>,
                       reads: &mut Vec<(UndefinedRead, &'c CheckedPredicate)>| {
        chain.push(id.index());
        let shape = window_shape(formula, chain, reads)?;
        chain.pop();
        Ok::<_, Vec<usize>>(Box::new(shape))
    };
    let bounds = |interval: &Option<CheckedInterval>| match interval {
        Some(CheckedInterval::Timed(interval)) => interval.upper().map(|upper| Bounds {
            lower: interval.lower().clone(),
            lower_closed: interval.lower_closed(),
            upper: upper.clone(),
            upper_closed: interval.upper_closed(),
        }),
        _ => None,
    };
    let here = chain.clone();
    let refused = move || here.clone();
    Ok(match nodes.get(at).ok_or_else(&refused)? {
        FormulaNode::Constant(value) => WindowShape::Constant(*value),
        FormulaNode::Holds { .. } => {
            let predicate = formula.condition(at).ok_or_else(&refused)?;
            reads.push((
                UndefinedRead::Atom(super::FormulaNodeId::from_arena_index(at)),
                predicate,
            ));
            WindowShape::Atom(reads.len() - 1)
        }
        FormulaNode::Aggregate { .. } => return Err(refused()),
        FormulaNode::Not(inner) => WindowShape::Not(operand(*inner, chain, reads)?),
        FormulaNode::And(left, right) => {
            WindowShape::And(operand(*left, chain, reads)?, operand(*right, chain, reads)?)
        }
        FormulaNode::Or(left, right) => {
            WindowShape::Or(operand(*left, chain, reads)?, operand(*right, chain, reads)?)
        }
        FormulaNode::Implies(left, right) => {
            WindowShape::Implies(operand(*left, chain, reads)?, operand(*right, chain, reads)?)
        }
        FormulaNode::Unary {
            operator,
            interval,
            operand: inner,
        } => {
            let bounds = bounds(interval).ok_or_else(&refused)?;
            match operator {
                UnaryTemporal::Eventually => {
                    WindowShape::Eventually(bounds, operand(*inner, chain, reads)?)
                }
                UnaryTemporal::Always => {
                    WindowShape::Always(bounds, operand(*inner, chain, reads)?)
                }
                UnaryTemporal::Once | UnaryTemporal::Historically => return Err(refused()),
            }
        }
        FormulaNode::Binary {
            operator,
            interval,
            left,
            right,
        } => {
            let bounds = bounds(interval).ok_or_else(&refused)?;
            match operator {
                BinaryTemporal::Until => WindowShape::Until(
                    bounds,
                    operand(*left, chain, reads)?,
                    operand(*right, chain, reads)?,
                ),
                BinaryTemporal::Release => WindowShape::Release(
                    bounds,
                    operand(*left, chain, reads)?,
                    operand(*right, chain, reads)?,
                ),
                BinaryTemporal::Since | BinaryTemporal::Triggered => return Err(refused()),
            }
        }
    })
}

/// Every atomic clock constraint of a convex part, families included.
fn constraints_of<'m>(
    part: &'m ConvexPart,
    found: &mut Vec<&'m fsl_semantics::check::ClockConstraint>,
) {
    found.extend(part.clocks());
    for family in part.families() {
        for inner in family.parts() {
            constraints_of(inner, found);
        }
    }
}

/// The model's clock constraints in guard-then-invariant declaration order.
pub(crate) fn model_constraints<'m>(
    timed: &'m TimedSystem<'_, '_>,
) -> Vec<&'m fsl_semantics::check::ClockConstraint> {
    let mut found = Vec::new();
    for guard in timed.model().guards() {
        for part in guard.parts() {
            constraints_of(part, &mut found);
        }
    }
    for invariant in timed.model().invariants() {
        found.extend(invariant.bounds());
    }
    found
}

/// FR-204 "Admission": the delay distributions and the form shape.
#[implements("FR-940-AC-39")]
fn admit(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
) -> Result<(), ProductRefusal> {
    let delays = system.input().probabilistic.delays();
    for delay in delays
        .iter()
        .filter(|delay| delay.operation().model() == claim.subject.alias.as_str())
    {
        let admitted = matches!(delay.distribution(), DelayDistribution::Discrete(_));
        if !admitted {
            let operation = delay.operation();
            return Err(ProductRefusal::DelayDistribution {
                operation: system
                    .operation_text(operation.declaring(), operation.name())
                    .unwrap_or_else(|| operation.name())
                    .to_owned(),
            });
        }
    }
    Ok(())
}

/// Where a race outcome's edges go: `planned`, merging an edge into an
/// existing one only from index `scope` on, so that edges of different
/// scheduler choices stay apart.
struct Edges<'p> {
    planned: &'p mut Vec<Planned>,
    scope: usize,
}

/// Two reward lists, added value by value: the rewards of consecutive steps
/// of one chain. A reward is an integer or a quantity of one unit.
fn add_rewards(
    left: &[(Identifier, Value)],
    right: &[(Identifier, Value)],
) -> Step<Vec<(Identifier, Value)>> {
    if left.len() != right.len() {
        return Err(fault("rewards-have-one-name-each").into());
    }
    left.iter()
        .zip(right)
        .map(|((name, first), (other, second))| {
            let sum = match (first, second) {
                (Value::Integer(first), Value::Integer(second)) if name == other => {
                    Value::Integer(first.add(second))
                }
                (Value::Quantity(first), Value::Quantity(second))
                    if name == other && first.unit() == second.unit() =>
                {
                    Value::Quantity(Quantity::new(
                        first.magnitude().add(second.magnitude()),
                        first.unit().clone(),
                    ))
                }
                _ => return Err(fault("a-reward-is-an-integer-or-a-quantity").into()),
            };
            Ok((name.clone(), sum))
        })
        .collect()
}

/// Refuse a region subject over one of the three region limits before any
/// state is built (FR-922, FR-255): the clock count (the model clocks plus the
/// claim clock), the plain LCD scale and the largest constraint constant, each
/// a stop naming its setting and bound, never a verdict.
#[implements("FR-922-AC-8")]
fn region_preflight(
    limits: &ExactProbLimits,
    timed: &TimedSystem<'_, '_>,
    form: &Form<'_>,
    base_scale: u64,
    subdivisions: u64,
    caps: &[u64],
) -> Result<(), ProductRefusal> {
    // A window form adds no static claim clock: its obligation clocks are
    // counted at every product state it admits (FR-922).
    let claim_clock = usize::from(matches!(form, Form::Deadline { .. } | Form::Elapsed { .. }));
    let clocks = u64::try_from(timed.places().len() + claim_clock).unwrap_or(u64::MAX);
    // A cap is the largest compared constant, in refined ticks, plus one.
    let largest = caps
        .iter()
        .map(|cap| cap.saturating_sub(1) / subdivisions)
        .max()
        .unwrap_or(0);
    for (limit, value, bound) in [
        (
            ModelCheckLimit::ExactProbMaxClocks,
            clocks,
            limits.max_clocks,
        ),
        (
            ModelCheckLimit::ExactProbMaxClockScale,
            base_scale,
            limits.max_clock_scale,
        ),
        (
            ModelCheckLimit::ExactProbMaxClockCap,
            largest,
            limits.max_clock_cap,
        ),
    ] {
        if value > bound {
            return Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit,
                value: bound,
            }));
        }
    }
    Ok(())
}

/// The least common denominator of every time constant of the model and the
/// claim (ADR-028 TA-3), as one positive integer.
#[implements("FR-204-AC-1")]
fn scale_of(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    form: &Form<'_>,
    region: bool,
) -> Result<(u64, u64), ProductRefusal> {
    let mut denominators: Vec<BigInt> = Vec::new();
    let mut note = |value: &Rational| denominators.push(value.denominator().as_big().clone());
    for constraint in model_constraints(timed) {
        note(constraint.bound());
    }
    for resets in timed.model().resets() {
        for reset in resets.resets() {
            note(reset.value());
        }
    }
    match form {
        Form::Deadline { lower, bound, .. } => {
            note(lower);
            note(bound);
        }
        Form::WindowFormula { shape, .. } => {
            let mut constants = Vec::new();
            shape.constants(&mut constants);
            for constant in constants {
                note(constant);
            }
        }
        Form::MeanTime { bound, .. } => note(bound),
        Form::Elapsed {
            threshold, window, ..
        } => {
            note(threshold);
            note(window);
        }
        Form::Labels(_) => {}
    }
    for delay in system.input().probabilistic.delays() {
        if let DelayDistribution::Discrete(values) = delay.distribution() {
            for (delay, _) in values {
                note(delay);
            }
        }
    }
    let scale = denominators
        .iter()
        .fold(BigInt::one(), |factor, denominator| factor.lcm(denominator));
    let scale = scale
        .to_u64()
        .filter(|scale| *scale > 0)
        .ok_or_else(|| fault("digital-scale-fits-u64"))?;
    if region {
        // For n model clocks plus the optional deadline clock, the standard
        // region partition has at most n+1 distinct fractional ranks. This
        // refinement gives each rank a representative on the integer grid,
        // while preserving every integral boundary exactly.
        let clocks = timed
            .places()
            .len()
            .checked_add(usize::from(matches!(
                form,
                Form::Deadline { .. } | Form::Elapsed { .. }
            )))
            .and_then(|count| count.checked_add(1))
            .and_then(|count| u64::try_from(count).ok())
            .ok_or_else(|| fault("region-clock-rank-count-fits-u64"))?;
        return Ok((scale, clocks));
    }
    Ok((scale, 1))
}

/// Whether FR-922 requires a region graph for this subject and claim.
pub(super) fn region_route(timed: &TimedSystem<'_, '_>, claim: &CheckedProbabilisticClaim) -> bool {
    model_constraints(timed)
        .into_iter()
        .any(|constraint| matches!(constraint.op(), ClockOp::Less | ClockOp::Greater))
        // FR-877: `M < c` is strict, so a `>=` quantile takes the region route.
        || matches!(
            &claim.form,
            ProbForm::Quantile {
                measure: BoundedMeasure::Elapsed { .. },
                threshold: fsl_semantics::check::Bound::AtLeast(_),
                ..
            }
        )
        || matches!(
            &claim.form,
            ProbForm::Probability {
                event: Event::Formula { formula, .. },
                ..
            } if formula.formula().nodes().iter().any(|node| match node {
                FormulaNode::Unary {
                    interval: Some(CheckedInterval::Timed(interval)),
                    ..
                }
                | FormulaNode::Binary {
                    interval: Some(CheckedInterval::Timed(interval)),
                    ..
                } => !interval.upper_closed() || !interval.lower_closed(),
                _ => false,
            })
        )
        || matches!(
            &claim.form,
            ProbForm::Probability {
                event: Event::Formula { formula, .. },
                ..
            } if super::route::requires_region(formula)
        )
}

/// The lattice denominator written in an FR-920 product certificate.
pub(super) fn certificate_scale(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    region: bool,
) -> Result<u64, ProductRefusal> {
    let form = Form::of(claim)?;
    let (base, subdivisions) = scale_of(system, timed, &form, region)?;
    // A plain deadline form and a window form state the plain LCD (FR-920
    // "Keys"); the grid a window walk refines is the producer's own (`build`).
    if plain_form(&form) || matches!(form, Form::WindowFormula { .. }) {
        return Ok(base);
    }
    base.checked_mul(subdivisions)
        .ok_or_else(|| fault("region-scale-fits-u64"))
}

/// The window monitor's formula of a window-form claim, its interval ends in
/// units of the plain LCD scale its keys state (FR-920 "Keys"); `None` for any
/// other claim.
pub(super) fn residual_formula(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
) -> Option<residual::Formula> {
    let form = Form::of(claim).ok()?;
    let Form::WindowFormula { shape, .. } = &form else {
        return None;
    };
    let (base, _) = scale_of(system, timed, &form, true).ok()?;
    Some(residual::Formula::of(&shape.source(base)?))
}

/// Whether the claim is a window form, read by FR-196's window monitor.
pub(super) fn bounded_window_form(claim: &CheckedProbabilisticClaim) -> bool {
    matches!(Form::of(claim), Ok(Form::WindowFormula { .. }))
}

/// Whether the form is a plain deadline monitor: one `eventually`, `until` or
/// `always` over a window opening at zero (FR-196 "Idle tail of a plain
/// deadline monitor"). A window not opening at zero keeps the grid walk.
fn plain_form(form: &Form<'_>) -> bool {
    matches!(form, Form::Deadline { lower, .. } if lower.numerator().as_big().is_zero())
}

/// A rational time constant as a count of digital units.
fn units(value: &Rational, scale: u64) -> Option<u64> {
    let scaled = value.numerator().as_big() * BigInt::from(scale);
    let (quotient, remainder) = scaled.div_rem(value.denominator().as_big());
    remainder.is_zero().then(|| quotient.to_u64()).flatten()
}

/// Each clock place's cap: one plus the largest scaled constant its value is
/// compared with, in its clock field or in one a collection write carries it
/// into (FR-196 "Canonical probability product key").
fn caps_of(timed: &TimedSystem<'_, '_>, scale: &u64) -> Result<Vec<u64>, ProductRefusal> {
    let mut largest = vec![0_u64; timed.model().clocks().len()];
    for constraint in model_constraints(timed) {
        let constant = units(constraint.bound(), *scale).ok_or_else(|| fault("constant-scales"))?;
        let entry = largest
            .get_mut(constraint.clock().index())
            .ok_or_else(|| fault("clock-field-exists"))?;
        *entry = (*entry).max(constant);
    }
    timed.raise_by_carries(&mut largest);
    timed
        .places()
        .iter()
        .map(|place| {
            largest
                .get(place.clock().index())
                .copied()
                .unwrap_or(0)
                .checked_add(1)
                .ok_or_else(|| fault("cap-fits-u64"))
        })
        .collect()
}

/// TS-5's tail mode (FR-196 canonical key).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Tail {
    Running,
    IdleReady,
    IdleDelayed,
    /// A region product's decided tail-entry state (FR-196 item 1).
    IdleEntry,
}

/// Whether `monitor` has decided its claim, so that its state is terminal.
fn monitor_decided(monitor: Option<&MonitorState>) -> bool {
    match monitor {
        Some(MonitorState::Deadline { phase, .. }) => *phase != DeadlinePhase::Pending,
        Some(MonitorState::Measure { phase, .. }) => matches!(
            phase,
            MeasurePhase::Complete | MeasurePhase::Censored | MeasurePhase::Unactivated
        ),
        _ => false,
    }
}

/// A digital timed state.
#[derive(Clone)]
struct DState {
    model: ModelSimState,
    clocks: Vec<u64>,
    /// A boundary-region corner for expected-elapsed claims. The model reads
    /// `clocks` at its region representative; this vector records the closure
    /// vertex carried by the boundary-region product key.
    corner: Option<Vec<u64>>,
    deadline: Option<u64>,
    tail: Tail,
    /// At a tie decision state (FR-204 "Ties under every scheduler"), the
    /// tied identities not yet applied that are still enabled; empty
    /// elsewhere.
    tied: Vec<ScheduledIdentity>,
    /// A window form's residual (FR-196 "Timed window monitor key"); `None`
    /// for every other form. In a product state its obligation clocks and
    /// the model clocks are packed together: an open clock's grid value is
    /// its integer part times the grid plus its fraction class, the rank of
    /// its fraction among the model and obligation clocks.
    residual: Option<Residual<()>>,
}

/// What a discrete model state offers, computed once per state.
struct Local {
    actions: Vec<Action>,
    steps: Vec<GuardedStep>,
    invariants: Vec<PlaceConstraint>,
    urgent: bool,
    quiescent: bool,
}

/// A draw of an enabled identity: its enabled post-states.
struct EnabledDraw<'local> {
    transition: &'local filament_semantic_value::model_transition::ModelTransition,
    random: Vec<Value>,
    probability: Rational,
    rewards: Vec<(Identifier, Value)>,
    posts: Vec<EnabledPost>,
}

/// One timed post-state and the checked clock effects that produced it.
struct EnabledPost {
    model: ModelSimState,
    clocks: Vec<u64>,
    resets: Vec<usize>,
    carries: Vec<(usize, usize)>,
}

/// A scheduled identity enabled at a digital state.
struct Enabled<'local> {
    identity: ScheduledIdentity,
    draws: Vec<EnabledDraw<'local>>,
}

struct Resolution {
    successors: Vec<DState>,
}

struct Node {
    key: ProbKey,
    state: DState,
    truths: Vec<bool>,
    parent: Option<(usize, Option<TraceStep>)>,
    initial: u32,
    resolution: Option<Resolution>,
}

struct Target {
    key: ProbKey,
    state: DState,
    truths: Vec<bool>,
    resolution: Option<Resolution>,
}

#[derive(Clone)]
struct TraceStep {
    action: Option<ScheduledIdentity>,
    draw: Option<Vec<Value>>,
    probability: Rational,
}

struct Planned {
    choice: ProductAction,
    action: Option<ScheduledIdentity>,
    draw: Option<Vec<Value>>,
    target: Target,
    probability: Rational,
    rewards: Vec<(Identifier, Value)>,
    elapsed_ticks: u64,
    step: Option<TraceStep>,
    zero_delay: bool,
}

struct DelayMove<'a> {
    at: usize,
    state: &'a DState,
    choice: ProductAction,
    delayed: (Vec<u64>, Option<u64>),
    corner: Option<Vec<u64>>,
    tail: Tail,
    elapsed_ticks: u64,
    planned: &'a [Planned],
    omit_unchanged: bool,
}

/// The size of [`Halt`], which the build's size test reads.
#[cfg(test)]
pub(super) const HALT_BYTES: usize = std::mem::size_of::<Halt>();

enum Halt {
    Refusal(ProductRefusal),
    Undefined(Box<UndefinedPath>),
}

impl From<ProductRefusal> for Halt {
    fn from(refusal: ProductRefusal) -> Self {
        Self::Refusal(refusal)
    }
}

type Step<T> = Result<T, Halt>;

struct Hit {
    read: UndefinedRead,
    cause: fsl_eval::temporal::UndefinedCause,
    state_key: StateKey,
}

/// The window of one scheduled identity: the delays, in digital units, after
/// which it is enabled, and whether the window continues forever.
struct Window {
    identity: ScheduledIdentity,
    delays: BTreeSet<u64>,
    forever: bool,
    given: Option<Vec<(u64, Rational)>>,
}

impl Window {
    fn contains(&self, delay: u64, reached: u64) -> bool {
        self.delays.contains(&delay.min(reached)) && (delay <= reached || self.forever)
    }
}

/// Every index vector below `radices`, in ascending lexicographic order (the
/// last index fastest): one empty vector for no radix, none when a radix is
/// zero.
struct Odometer {
    radices: Vec<usize>,
    next: Option<Vec<usize>>,
}

impl Odometer {
    fn new(radices: impl IntoIterator<Item = usize>) -> Self {
        let radices: Vec<usize> = radices.into_iter().collect();
        let next = (!radices.contains(&0)).then(|| vec![0; radices.len()]);
        Self { radices, next }
    }
}

impl Iterator for Odometer {
    type Item = Vec<usize>;

    fn next(&mut self) -> Option<Vec<usize>> {
        let current = self.next.take()?;
        let mut following = current.clone();
        let mut advanced = false;
        for (digit, radix) in following.iter_mut().zip(&self.radices).rev() {
            *digit += 1;
            if *digit < *radix {
                advanced = true;
                break;
            }
            *digit = 0;
        }
        if advanced {
            self.next = Some(following);
        }
        Some(current)
    }
}

/// Visit every ordering of the tied identities (each with its operation's
/// workload weight) with its probability times `probability`: drawing without
/// replacement by the operations' weights, and uniformly within an operation
/// (ADR-026 SD-3). One ordering is held at a time, so a visitor that checks
/// the transition budget bounds the work done before it stops.
fn each_ordering(
    tied: &[(ScheduledIdentity, Rational)],
    probability: Rational,
    prefix: &mut Vec<ScheduledIdentity>,
    visit: &mut dyn FnMut(Rational, &[ScheduledIdentity]) -> Step<()>,
) -> Step<()> {
    if tied.is_empty() {
        return visit(probability, prefix);
    }
    let mut operations: Vec<(&str, &Rational, u64)> = Vec::new();
    for (identity, weight) in tied {
        match operations
            .iter_mut()
            .find(|(name, _, _)| *name == identity.operation)
        {
            Some((_, _, count)) => *count += 1,
            None => operations.push((identity.operation.as_str(), weight, 1)),
        }
    }
    // FR-187: the draw weights are fsl-eval's, shared with `weighted_steps`.
    let effective =
        fsl_eval::simulation::model::draw_weights(operations.iter().map(|(_, weight, _)| *weight));
    let total = effective
        .iter()
        .flatten()
        .fold(zero(), |sum, weight| sum.add(weight));
    for ((name, _, count), weight) in operations.iter().zip(effective) {
        let Some(weight) = weight else {
            continue;
        };
        let each = weight
            .div(&total)
            .and_then(|share| {
                share.div(&Rational::from_integer(Integer::from_big(BigInt::from(
                    *count,
                ))))
            })
            .ok_or_else(|| fault("workload-weights-sum"))?;
        for (index, (identity, _)) in tied.iter().enumerate() {
            if identity.operation != *name {
                continue;
            }
            let rest: Vec<(ScheduledIdentity, Rational)> = tied
                .iter()
                .enumerate()
                .filter(|(position, _)| *position != index)
                .map(|(_, entry)| entry.clone())
                .collect();
            prefix.push(identity.clone());
            each_ordering(&rest, probability.mul(&each), prefix, visit)?;
            prefix.pop();
        }
    }
    Ok(())
}

/// The digital states reached by successive unit delays from a state: index
/// `k` is the state after `k` units, and `forever` holds when the last one
/// repeats under another unit.
struct Trajectory {
    states: Vec<DState>,
    forever: bool,
}

struct Builder<'r, 'a, 'c> {
    system: &'r ModelSystem<'a>,
    timed: TimedSystem<'r, 'a>,
    workload: Option<&'r Workload>,
    form: Form<'c>,
    scale: u64,
    base_scale: u64,
    subdivisions: u64,
    caps: Vec<u64>,
    bindings: Vec<(Option<ModelInstance>, Option<ObjectReference>)>,
    /// Whether quiescent states take `EnterIdleTail` (plain deadline, region).
    plain_tail: bool,
    /// Whether the claim's bound makes the scheduler maximise acceptance.
    maximise: bool,
    /// A window form's formula in negation normal form, its interval ends
    /// in units of the plain LCD scale.
    window_formula: Option<residual::Formula>,
    /// `exact_prob.max_clocks`, checked at every state of a window form.
    max_clocks: u64,
    max_states: usize,
    max_transitions: usize,
    cancel: &'r Cancel,
    locals: BTreeMap<Vec<u8>, Rc<Local>>,
    nodes: Vec<Node>,
    index: BTreeMap<ProbKey, usize>,
    pending_keys: BTreeSet<ProbKey>,
    readings: BTreeMap<(usize, Vec<u8>), Vec<bool>>,
    edges: Vec<ProbEdge>,
    zero_delay: Vec<bool>,
    queue: VecDeque<usize>,
    decisions: bool,
    time_locked: Vec<usize>,
}

fn timed_refusal(stop: TimedStop) -> Halt {
    match stop {
        TimedStop::Expansion(stop) => Halt::Refusal(ProductRefusal::Expansion(stop)),
        _ => Halt::Refusal(fault("timed-moves-decide")),
    }
}

impl<'c> Builder<'_, '_, 'c> {
    fn run(mut self) -> Result<ProbBuild, ProductRefusal> {
        match self.explore() {
            Ok(initial) => self.finish(initial).map(ProbBuild::Built),
            Err(Halt::Refusal(refusal)) => Err(refusal),
            Err(Halt::Undefined(path)) => Ok(ProbBuild::Undefined(*path)),
        }
    }

    fn poll(&self) -> Step<()> {
        if self.cancel.poll() {
            if let Some(cause) = self.cancel.cause() {
                return Err(ProductRefusal::Stopped(ProductStop::Cancelled(cause)).into());
            }
        }
        Ok(())
    }

    fn stopped(limit: ModelCheckLimit, value: usize) -> Halt {
        Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
            limit,
            value: u64::try_from(value).unwrap_or(u64::MAX),
        }))
    }

    // -- digital arithmetic ------------------------------------------------

    fn valuation(&self, clocks: &[u64]) -> Step<ClockValuation> {
        let denominator = Integer::from_big(BigInt::from(self.scale));
        let values = clocks
            .iter()
            .map(|value| {
                Rational::new(Integer::from_big(BigInt::from(*value)), denominator.clone())
                    .map_err(|_| fault("scale-is-positive").into())
            })
            .collect::<Step<Vec<_>>>()?;
        Ok(ClockValuation::new(values))
    }

    fn digital(&self, valuation: &ClockValuation) -> Step<Vec<u64>> {
        valuation
            .values()
            .iter()
            .zip(&self.caps)
            .map(|(value, cap)| {
                let units = units(value, self.scale).ok_or_else(|| fault("clock-on-grid"))?;
                Ok(units.min(*cap))
            })
            .collect()
    }

    fn bound_units(&self, bound: &Rational) -> Step<u64> {
        units(bound, self.scale).ok_or_else(|| fault("constant-scales").into())
    }

    #[implements("FR-204-AC-21")]
    fn deadline_bound(&self) -> Step<Option<u64>> {
        match &self.form {
            Form::Deadline { bound, .. } => self.bound_units(bound).map(Some),
            Form::Elapsed { window, .. } => self.bound_units(window).map(Some),
            Form::WindowFormula { .. } | Form::MeanTime { .. } | Form::Labels(_) => Ok(None),
        }
    }

    #[implements("FR-204-AC-21")]
    fn deadline_lower(&self) -> Step<Option<u64>> {
        match &self.form {
            Form::Deadline { lower, .. } => self.bound_units(lower).map(Some),
            _ => Ok(None),
        }
    }

    // -- the window monitor (FR-196 "Timed window monitor key") --------------

    fn formula(&self) -> Step<&residual::Formula> {
        self.window_formula
            .as_ref()
            .ok_or_else(|| fault("a-window-form-has-its-formula").into())
    }

    /// The model clocks at grid values `clocks` as region places whose open
    /// class is the grid fraction, saturated from the cap on. The window
    /// monitor's normal form ranks these fractions together with the
    /// obligation clocks'.
    fn tick_places(&self, clocks: &[u64]) -> Vec<ClockPlace> {
        let parts = self.subdivisions;
        clocks
            .iter()
            .zip(&self.caps)
            .map(|(value, cap)| {
                if value >= cap {
                    ClockPlace::Saturated
                } else if value % parts == 0 {
                    ClockPlace::Integer(value / parts)
                } else {
                    ClockPlace::Open {
                        integer: value / parts,
                        class: u32::try_from(value % parts).unwrap_or(u32::MAX),
                    }
                }
            })
            .collect()
    }

    /// The grid values of `places`: an open clock at its integer part times
    /// the grid plus its class; a saturated clock keeps its value in `clocks`.
    fn place_ticks(&self, places: &[ClockPlace], clocks: &[u64]) -> Vec<u64> {
        let parts = self.subdivisions;
        places
            .iter()
            .zip(clocks)
            .map(|(place, value)| match place {
                ClockPlace::Integer(integer) => integer.saturating_mul(parts),
                ClockPlace::Open { integer, class } => integer
                    .saturating_mul(parts)
                    .saturating_add(u64::from(*class)),
                ClockPlace::Saturated => *value,
            })
            .collect()
    }

    /// FR-196 "Delay" then "Read a position": the residual `source` of the
    /// state a move leaves, its obligation clocks moved by `elapsed` grid
    /// ticks with expiry, then read at each position of `letters`, in normal
    /// form. `reached` takes the residual, and its model clocks are packed
    /// with the obligation clocks: each fraction moved to its rank among
    /// them, so that grid and key agree on every class.
    #[implements("FR-204-AC-21", "FR-196-AC-19")]
    fn residual_after(
        &self,
        source: &Residual<()>,
        reached: &mut DState,
        letters: &[Vec<bool>],
        elapsed: u64,
    ) -> Step<()> {
        let formula = self.formula()?;
        let parts = self.subdivisions;
        let mut places = self.tick_places(&reached.clocks);
        let mut residual = residual::advance(formula, &mut places, source.clone(), &mut |obligation| {
            let ticks = obligation
                .place
                .integer
                .saturating_mul(parts)
                .saturating_add(u64::from(obligation.place.class))
                .saturating_add(elapsed);
            residual::Place {
                integer: ticks / parts,
                class: u32::try_from(ticks % parts).unwrap_or(u32::MAX),
            }
        });
        for truths in letters {
            let letter = |atom: usize| truths.get(atom).copied().unwrap_or(false);
            residual = residual::read(formula, &mut places, residual, &letter, &());
        }
        reached.clocks = self.place_ticks(&places, &reached.clocks);
        self.admit_clocks(&residual)?;
        reached.residual = Some(residual);
        Ok(())
    }

    /// FR-922: a window form's state holds its model clocks and its
    /// obligation clocks; more than `exact_prob.max_clocks` stops the build.
    #[implements("FR-922-AC-8")]
    fn admit_clocks(&self, residual: &Residual<()>) -> Step<()> {
        let clocks = residual::clock_count(self.timed.places().len(), residual);
        if u64::try_from(clocks).unwrap_or(u64::MAX) > self.max_clocks {
            return Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxClocks,
                value: self.max_clocks,
            })
            .into());
        }
        Ok(())
    }

    /// The fraction classes of `state`'s obligation clocks.
    fn obligation_fractions(&self, state: &DState) -> Vec<u64> {
        let mut found = Vec::new();
        if let Some(residual) = &state.residual {
            residual.obligations(&mut found);
        }
        found
            .into_iter()
            .map(|obligation| u64::from(obligation.place.class))
            .collect()
    }

    /// Read back the window member of a key the producer writes (FR-196
    /// "Timed window monitor key"): the residual is in normal form, and the
    /// fraction classes of the model clocks `clocks` and the obligation
    /// clocks together are `1..=K` with no gap.
    #[implements("FR-196-AC-19")]
    fn check_window_key(&self, state: &DState, clocks: &[RegionClock]) -> Step<()> {
        let Some(residual) = &state.residual else {
            return Ok(());
        };
        let classes: Vec<u32> = clocks
            .iter()
            .map(|clock| match clock.place {
                ClockPlace::Open { class, .. } => class,
                ClockPlace::Integer(_) | ClockPlace::Saturated => 0,
            })
            .collect();
        residual::read_key(self.formula()?, &residual::encode(residual), &classes)
            .map(|_| ())
            .map_err(|_| fault("a-window-key-reads-back-in-normal-form").into())
    }

    fn local(&mut self, model: &ModelSimState) -> Step<Rc<Local>> {
        let (key, _) = self
            .system
            .state_key(model, fsl_foundation::IdentityLimits::default())
            .map_err(|_| fault("state-key-encodes"))?;
        if let Some(known) = self.locals.get(&key) {
            return Ok(Rc::clone(known));
        }
        super::observe_relation_construction();
        let actions = match self.system.actions(model) {
            Ok(Ok(actions)) => actions,
            Ok(Err(undecided)) => {
                return Err(ProductRefusal::UndecidedSuccessor(Box::new(undecided)).into());
            }
            Err(stop) => return Err(ProductRefusal::Expansion(stop).into()),
        };
        let steps = self.timed.guarded_steps(model).map_err(|stop| match stop {
            // An undefined step guard leaves the state's successors not
            // exactly known (ADR-018 UE-6); the exact route's refutation of
            // it is its own ticket's.
            TimedStop::Undefined(_) => {
                ProductRefusal::UndecidedSuccessor(Box::new(UndecidedSuccessor {
                    state: StateKey::from_canonical_bytes(key.clone()),
                    undefined: None,
                }))
                .into()
            }
            TimedStop::Undecided(reading)
                if reading.cause.is_some()
                    && matches!(
                        reading.site,
                        fsl_eval::simulation::model::TimedSite::Guard { .. }
                    ) =>
            {
                ProductRefusal::UndecidedSuccessor(Box::new(UndecidedSuccessor {
                    state: StateKey::from_canonical_bytes(key.clone()),
                    undefined: None,
                }))
                .into()
            }
            stop => timed_refusal(stop),
        })?;
        let invariants = self.timed.invariants(model).map_err(timed_refusal)?;
        let urgent = self.timed.is_urgent(model).map_err(timed_refusal)?;
        let local = Rc::new(Local {
            actions,
            steps,
            quiescent: invariants.is_empty() && !urgent,
            invariants,
            urgent,
        });
        self.locals.insert(key, Rc::clone(&local));
        Ok(local)
    }

    /// The state after one more digital unit, or `None` when the delay is
    /// not admissible (urgent, or a time invariant fails after it).
    fn unit_delay(&self, local: &Local, state: &DState) -> Step<Option<(Vec<u64>, Option<u64>)>> {
        if local.urgent {
            return Ok(None);
        }
        let clocks: Vec<u64> = state
            .clocks
            .iter()
            .zip(&self.caps)
            .map(|(value, cap)| if value < cap { value + 1 } else { *value })
            .collect();
        let valuation = self.valuation(&clocks)?;
        if !local.invariants.iter().all(|bound| bound.holds(&valuation)) {
            return Ok(None);
        }
        let deadline = match (state.deadline, self.deadline_bound()?) {
            (Some(t), Some(bound)) => Some((t + 1).min(bound + 1)),
            _ => None,
        };
        Ok(Some((clocks, deadline)))
    }

    /// The scheduled identities enabled at `clocks` with their enabled
    /// post-states (ADR-026 TS-2 with integer clocks).
    fn enabled<'local>(
        &mut self,
        local: &'local Local,
        model: &ModelSimState,
        clocks: &[u64],
    ) -> Step<Vec<Enabled<'local>>> {
        let valuation = self.valuation(clocks)?;
        let mut found = Vec::new();
        for action in &local.actions {
            let mut draws = Vec::with_capacity(action.draws.len());
            for draw in &action.draws {
                let mut posts = Vec::new();
                for (transition, post) in &draw.successors {
                    let Some(step) = local
                        .steps
                        .iter()
                        .find(|step| step.transition() == transition)
                    else {
                        continue;
                    };
                    if !step
                        .parts()
                        .iter()
                        .any(|part| part.iter().all(|constraint| constraint.holds(&valuation)))
                    {
                        continue;
                    }
                    let reset = step.reset(&valuation);
                    let after = self.local(post)?;
                    if !after.invariants.iter().all(|bound| bound.holds(&reset)) {
                        continue;
                    }
                    posts.push(EnabledPost {
                        model: post.clone(),
                        clocks: self.digital(&reset)?,
                        resets: step.resets().iter().map(|(place, _)| *place).collect(),
                        carries: step.carries().to_vec(),
                    });
                }
                draws.push(EnabledDraw {
                    transition: &draw.transition,
                    random: draw.random.clone(),
                    probability: draw.probability.clone(),
                    rewards: draw.rewards.clone(),
                    posts,
                });
            }
            if draws.iter().all(|draw| draw.posts.is_empty()) {
                continue;
            }
            if let Some(blocked) = draws.iter().find(|draw| draw.posts.is_empty()) {
                let (_, state) = self
                    .system
                    .state_key(model, fsl_foundation::IdentityLimits::default())
                    .map_err(|_| fault("state-key-encodes"))?;
                return Err(ProductRefusal::NotMarkov(Box::new(NotMarkov {
                    state,
                    transition: action.identity.clone(),
                    drawn_transition: blocked.transition.clone(),
                    random: blocked.random.clone(),
                    post_states: 0,
                    post_state_examples: Vec::new(),
                }))
                .into());
            }
            found.push(Enabled {
                identity: action.identity.clone(),
                draws,
            });
        }
        Ok(found)
    }

    /// Retain model-state evidence from the actual filtered draw. Filtering
    /// preserves the source draw's distinct canonical model-state order.
    fn not_markov_post_keys(&self, posts: &[EnabledPost]) -> Step<Vec<StateKey>> {
        let mut keys: Vec<StateKey> = Vec::with_capacity(posts.len().min(2));
        for post in posts.iter().take(2) {
            self.poll()?;
            let (_, key) = self
                .system
                .state_key(&post.model, fsl_foundation::IdentityLimits::default())
                .map_err(|_| fault("state-key-encodes"))?;
            if keys.last().is_some_and(|previous| previous >= &key) {
                return Err(fault("filtered-post-model-keys-are-distinct-and-ordered").into());
            }
            keys.push(key);
        }
        Ok(keys)
    }

    // -- keys and truths ---------------------------------------------------

    #[implements("FR-196-AC-6", "FR-196-AC-10")]
    fn key_of(
        &self,
        state: &DState,
        binding: usize,
        monitor: Option<MonitorState>,
        pending: Option<Pending>,
    ) -> Step<ProbKey> {
        let certificate_state = self.certificate_key(state, binding, monitor, pending.as_ref())?;
        Ok(ProbKey {
            binding: self.bindings[binding].0.clone(),
            model: certificate_state.as_bytes().to_vec(),
            monitor,
            accumulator: None,
            pending,
            certificate_state: Some(certificate_state),
        })
    }

    /// FR-920's `pending` member of a tie decision state,
    /// `["tied",remaining]`: each identity of `tied` as FR-196's `schedule`,
    /// in FR-187's canonical order; `None` for any other state.
    fn tied_pending(&self, tied: &[ScheduledIdentity]) -> Step<Option<JsonValue>> {
        if tied.is_empty() {
            return Ok(None);
        }
        let mut ordered = Vec::with_capacity(tied.len());
        for identity in tied {
            let schedule = self
                .system
                .schedule_value(identity)
                .map_err(|_| fault("tied-schedule-encodes"))?;
            ordered.push((self.schedule_key(identity)?, schedule));
        }
        ordered.sort_by(|left, right| left.0.cmp(&right.0));
        if ordered.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(fault("tied-identities-are-distinct").into());
        }
        let remaining: Vec<JsonValue> = ordered.into_iter().map(|(_, schedule)| schedule).collect();
        Ok(Some(json!(["tied", remaining])))
    }

    #[implements("FR-196-AC-6", "FR-196-AC-10", "FR-922-AC-5")]
    fn certificate_key(
        &self,
        state: &DState,
        binding: usize,
        monitor: Option<MonitorState>,
        pending: Option<&Pending>,
    ) -> Step<ProbabilityProductKey> {
        if pending.is_some() {
            return Err(fault("pending-draw-certificate-key-is-not-admitted").into());
        }
        let (discrete, _) = self
            .system
            .state_key(&state.model, fsl_foundation::IdentityLimits::default())
            .map_err(|_| fault("certificate-discrete-state-key-encodes"))?;
        let discrete: JsonValue = serde_json::from_slice(&discrete)
            .map_err(|_| fault("certificate-discrete-state-key-is-json"))?;
        let binding = self.bindings[binding]
            .1
            .as_ref()
            .map(|reference| {
                let text = fsl_eval::simulation::model::reference_canonical_text(reference)
                    .map_err(|_| fault("certificate-binding-encodes"))?;
                serde_json::from_str(&text).map_err(|_| fault("certificate-binding-is-json"))
            })
            .transpose()?;
        let unit = json!([
            "declared",
            fsl_foundation::node_wire::node_key_to_json(&self.timed.source().unit_node)
                .map_err(|_| fault("certificate-time-unit-encodes"))?
        ]);
        let clocks = self
            .timed
            .places()
            .iter()
            .zip(&state.clocks)
            .zip(&self.caps)
            .map(|((place, value), cap)| {
                let field = self
                    .timed
                    .model()
                    .clock(place.clock())
                    .ok_or_else(|| fault("certificate-clock-field-exists"))?;
                let owner = field.owner();
                let owner = owner.original();
                let declaring = fsl_semantics::model::key::model_node_key(
                    owner.package(),
                    "model",
                    "object_type",
                    owner.node(),
                )
                .map_err(|_| fault("certificate-clock-type-encodes"))?;
                let declaring = fsl_foundation::node_wire::node_key_to_json(&declaring)
                    .map_err(|_| fault("certificate-clock-type-encodes"))?;
                let receiver =
                    fsl_eval::simulation::model::reference_canonical_text(place.object())
                        .map_err(|_| fault("certificate-clock-receiver-encodes"))?;
                let receiver: JsonValue = serde_json::from_str(&receiver)
                    .map_err(|_| fault("certificate-clock-receiver-is-json"))?;
                let identity = json!([declaring, field.name(), receiver]);
                Ok((identity, *value, *cap))
            })
            .collect::<Result<Vec<_>, ProductRefusal>>()?;
        let measure = match (&self.form, self.deadline_bound()?) {
            (Form::Elapsed { .. }, Some(limit)) => Some((limit, state.deadline)),
            _ => None,
        };
        let deadline = match state.deadline.filter(|_| measure.is_none()) {
            Some(elapsed) => {
                let limit = self
                    .deadline_bound()?
                    .ok_or_else(|| fault("certificate-deadline-bound-exists"))?;
                Some((limit, elapsed))
            }
            None => None,
        };
        let monitor = monitor.map(|monitor| match monitor {
            MonitorState::Deadline { kind, phase } => json!([
                "deadline",
                match kind {
                    DeadlineKind::Eventually => "eventually",
                    DeadlineKind::Always => "always",
                    DeadlineKind::Until => "until",
                },
                match phase {
                    DeadlinePhase::Pending => "pending",
                    DeadlinePhase::Accept => "accept",
                    DeadlinePhase::Reject => "reject",
                }
            ]),
            MonitorState::Measure { phase, .. } => json!([
                "measure",
                null,
                match phase {
                    MeasurePhase::Inactive => "inactive",
                    MeasurePhase::Active => "active",
                    MeasurePhase::Complete => "complete",
                    MeasurePhase::Censored => "censored",
                    MeasurePhase::Unactivated => "unactivated",
                }
            ]),
            _ => JsonValue::Null,
        });
        let monitor = match &state.residual {
            Some(residual) => Some(residual::monitor_key(residual)),
            None => monitor,
        };
        let tail = match state.tail {
            Tail::Running => DigitalTail::Running,
            Tail::IdleReady => DigitalTail::IdleReady,
            Tail::IdleDelayed => DigitalTail::IdleDelayed,
            Tail::IdleEntry => DigitalTail::IdleEntry,
        };
        if self.subdivisions != 1 && !state.tied.is_empty() {
            return Err(fault("a-region-key-has-no-tie-decision-state").into());
        }
        let key = if self.subdivisions == 1 {
            digital_probability_product_key(DigitalProductKeyInput {
                binding,
                discrete,
                unit,
                scale: self.base_scale,
                clocks: clocks
                    .into_iter()
                    .map(|(identity, value, cap)| DigitalClockKey {
                        identity,
                        value,
                        cap,
                    })
                    .collect(),
                deadline: deadline.map(|(limit, elapsed)| DigitalDeadlineKey { limit, elapsed }),
                tail,
                monitor,
                accumulator: None,
                pending: self.tied_pending(&state.tied)?,
                elapsed: measure,
            })
        } else {
            let boundary_region = matches!(&self.form, Form::MeanTime { .. });
            let obligations = self.obligation_fractions(state);
            let (clocks, claim_clocks) =
                self.region_places(clocks, deadline, measure, &obligations)?;
            self.check_window_key(state, &clocks)?;
            RegionKey {
                binding,
                discrete,
                unit,
                scale: self.base_scale,
                corner: boundary_region.then(|| Corner {
                    coordinates: state.corner.clone().unwrap_or_else(|| state.clocks.clone()),
                    ticks_per_unit: self.subdivisions,
                }),
                clocks,
                claim_clocks,
                tail,
                monitor,
                accumulator: None,
                pending: None,
            }
            .encode()
        }
        .map_err(|_| fault("certificate-timed-product-key-encodes"))?;
        Ok(key)
    }

    /// The places of one refined-grid state, read by the producer's own
    /// rule (FR-920 "Keys"): a clock above its largest constant is saturated;
    /// among the others, the class of a nonzero fraction is its 1-based rank
    /// among the distinct nonzero fractions of every unsaturated clock,
    /// claim clocks included. Interim, until the symbolic region of QSL-3495
    /// replaces the grid.
    #[implements("FR-920-AC-1")]
    fn region_places(
        &self,
        clocks: Vec<(JsonValue, u64, u64)>,
        deadline: Option<(u64, u64)>,
        measure: Option<(u64, Option<u64>)>,
        obligations: &[u64],
    ) -> Result<(Vec<RegionClock>, Vec<ClaimClock>), ProductRefusal> {
        let parts = self.subdivisions;
        let inside_claim = |limit: u64, value: u64| value <= limit;
        let fractions: BTreeSet<u64> = clocks
            .iter()
            .filter(|(_, value, cap)| value < cap)
            .map(|(_, value, _)| *value)
            .chain(
                deadline
                    .filter(|(limit, value)| inside_claim(*limit, *value))
                    .map(|(_, value)| value),
            )
            .chain(
                measure
                    .and_then(|(limit, value)| value.filter(|value| inside_claim(limit, *value))),
            )
            .map(|value| value % parts)
            .chain(obligations.iter().copied())
            .filter(|fraction| *fraction > 0)
            .collect();
        let place = |value: u64, saturated: bool| {
            if saturated {
                return ClockPlace::Saturated;
            }
            match value % parts {
                0 => ClockPlace::Integer(value / parts),
                fraction => ClockPlace::Open {
                    integer: value / parts,
                    class: u32::try_from(fractions.range(..=fraction).count()).unwrap_or(u32::MAX),
                },
            }
        };
        let region_clocks = clocks
            .into_iter()
            .map(|(identity, value, cap)| RegionClock {
                identity,
                cap: cap.div_ceil(parts),
                place: place(value, value >= cap),
            })
            .collect();
        let mut claim_clocks = Vec::new();
        if let Some((limit, value)) = deadline {
            claim_clocks.push(ClaimClock::Deadline {
                limit: limit / parts,
                place: place(value, value > limit),
            });
        }
        if let Some((limit, value)) = measure {
            claim_clocks.push(ClaimClock::Elapsed {
                window: limit / parts,
                place: value.map(|value| place(value, value > limit)),
            });
        }
        Ok((region_clocks, claim_clocks))
    }

    fn truths(&mut self, state: &ModelSimState, binding: usize) -> Step<Result<Vec<bool>, Hit>> {
        let (model, state_key) = self
            .system
            .state_key(state, fsl_foundation::IdentityLimits::default())
            .map_err(|_| fault("state-key-encodes"))?;
        if let Some(known) = self.readings.get(&(binding, model.clone())) {
            return Ok(Ok(known.clone()));
        }
        let over = self.bindings[binding].1.as_ref();
        let predicates: Vec<(&CheckedPredicate, Option<&ObjectReference>)> = self
            .form
            .reads()
            .iter()
            .map(|(_, predicate)| (*predicate, over))
            .collect();
        let readings = self
            .system
            .state_predicates(state, &predicates)
            .map_err(|stop| Halt::Refusal(ProductRefusal::Expansion(stop)))?;
        let mut truths = Vec::with_capacity(readings.len());
        for ((read, _), reading) in self.form.reads().iter().zip(readings) {
            match reading {
                PredicateReading::True => truths.push(true),
                PredicateReading::False => truths.push(false),
                PredicateReading::Undefined { cause, .. } => {
                    return Ok(Err(Hit {
                        read: read.clone(),
                        cause,
                        state_key,
                    }));
                }
                PredicateReading::Refused(outcome) => {
                    return Err(ProductRefusal::PredicateRefused(outcome).into());
                }
            }
        }
        self.readings.insert((binding, model), truths.clone());
        Ok(Ok(truths))
    }

    fn binding_of(&self, at: usize) -> Step<usize> {
        self.bindings
            .iter()
            .position(|(instance, _)| *instance == self.nodes[at].key.binding)
            .ok_or_else(|| fault("node-binding-is-a-binding").into())
    }

    // -- the deadline event --------------------------------------------------

    /// The event's phase after reading one letter.
    fn read_letter(
        kind: DeadlineKind,
        phase: DeadlinePhase,
        truths: &[bool],
        elapsed: u64,
        lower: u64,
    ) -> DeadlinePhase {
        if phase != DeadlinePhase::Pending {
            return phase;
        }
        match (kind, truths) {
            (DeadlineKind::Eventually, [target]) if elapsed >= lower && *target => {
                DeadlinePhase::Accept
            }
            (DeadlineKind::Always, [target]) if elapsed >= lower && !*target => {
                DeadlinePhase::Reject
            }
            (DeadlineKind::Until, [from, until]) => {
                if elapsed >= lower && *until {
                    DeadlinePhase::Accept
                } else if !*from {
                    DeadlinePhase::Reject
                } else {
                    DeadlinePhase::Pending
                }
            }
            _ => DeadlinePhase::Pending,
        }
    }

    #[implements("FR-204-AC-21")]
    fn deadline_start(&self, truths: &[bool], state: &mut DState) -> Step<Option<MonitorState>> {
        match &self.form {
            Form::Elapsed { .. } => {
                let mut phase = MeasurePhase::Inactive;
                if truths.first().copied().unwrap_or(false) {
                    state.deadline = Some(0);
                    phase = if truths.get(1).copied().unwrap_or(false) {
                        MeasurePhase::Complete
                    } else {
                        MeasurePhase::Active
                    };
                }
                Ok(Some(MonitorState::Measure {
                    remaining: 0,
                    phase,
                }))
            }
            Form::Deadline { kind, .. } => {
                let lower = self.deadline_lower()?.unwrap_or(0);
                Ok(Some(MonitorState::Deadline {
                    kind: *kind,
                    phase: Self::read_letter(
                        *kind,
                        DeadlinePhase::Pending,
                        truths,
                        state.deadline.unwrap_or(0),
                        lower,
                    ),
                }))
            }
            Form::WindowFormula { .. } => {
                let formula = self.formula()?;
                let mut places = self.tick_places(&state.clocks);
                let letter = |atom: usize| truths.get(atom).copied().unwrap_or(false);
                let residual = residual::initial(formula, &mut places, &letter, &());
                state.clocks = self.place_ticks(&places, &state.clocks);
                self.admit_clocks(&residual)?;
                state.residual = Some(residual);
                Ok(None)
            }
            Form::MeanTime { .. } | Form::Labels(_) => Ok(None),
        }
    }

    /// The control after the source's delay and then `letters`: the
    /// predicate positions that follow the delay.
    #[implements("FR-204-AC-21")]
    fn control_after(
        &mut self,
        source: Option<MonitorState>,
        reached: &mut DState,
        letters: &[Vec<bool>],
    ) -> Step<Option<MonitorState>> {
        if matches!(self.form, Form::Elapsed { .. }) {
            let Some(MonitorState::Measure { mut phase, .. }) = source else {
                return Ok(None);
            };
            let bound = self.deadline_bound()?;
            if phase == MeasurePhase::Active {
                if let (Some(t), Some(bound)) = (reached.deadline, bound) {
                    if t > bound {
                        phase = MeasurePhase::Censored;
                    }
                }
            }
            for truths in letters {
                match phase {
                    MeasurePhase::Inactive if truths.first().copied().unwrap_or(false) => {
                        reached.deadline = Some(0);
                        phase = if truths.get(1).copied().unwrap_or(false) {
                            MeasurePhase::Complete
                        } else {
                            MeasurePhase::Active
                        };
                    }
                    MeasurePhase::Active if truths.get(1).copied().unwrap_or(false) => {
                        phase = MeasurePhase::Complete;
                    }
                    _ => {}
                }
            }
            return Ok(Some(MonitorState::Measure {
                remaining: 0,
                phase,
            }));
        }
        let Some(MonitorState::Deadline { kind, phase }) = source else {
            return Ok(None);
        };
        let bound = self.deadline_bound()?;
        let mut phase = phase;
        let lower = self.deadline_lower()?.unwrap_or(0);
        let elapsed = reached.deadline.unwrap_or(0);
        if phase == DeadlinePhase::Pending {
            if let (Some(t), Some(bound)) = (reached.deadline, bound) {
                if t > bound {
                    phase = match kind {
                        DeadlineKind::Always => DeadlinePhase::Accept,
                        DeadlineKind::Eventually | DeadlineKind::Until => DeadlinePhase::Reject,
                    };
                }
            }
        }
        for truths in letters {
            phase = Self::read_letter(kind, phase, truths, elapsed, lower);
        }
        Ok(Some(MonitorState::Deadline { kind, phase }))
    }

    // -- exploration ---------------------------------------------------------

    #[implements("FR-204-AC-1")]
    fn explore(&mut self) -> Step<Vec<(u32, Option<ModelInstance>, ProbStateId)>> {
        self.poll()?;
        let deadline = if matches!(self.form, Form::Elapsed { .. }) {
            None
        } else {
            self.deadline_bound()?.map(|_| 0)
        };
        let mut starts = Vec::new();
        for (position, initial) in self.timed.initial().into_iter().enumerate() {
            let at = u32::try_from(position).map_err(|_| fault("initial-states-count"))?;
            let mut state = DState {
                model: initial.discrete().clone(),
                clocks: self.digital(initial.clocks())?,
                corner: None,
                deadline,
                tail: Tail::Running,
                tied: Vec::new(),
                residual: None,
            };
            if matches!(self.form, Form::MeanTime { .. }) {
                state.corner = Some(state.clocks.clone());
            }
            for binding in 0..self.bindings.len() {
                let truths = match self.truths(&state.model, binding)? {
                    Ok(truths) => truths,
                    Err(hit) => {
                        let monitor = match &self.form {
                            Form::Deadline { kind, .. } => Some(MonitorState::Deadline {
                                kind: *kind,
                                phase: DeadlinePhase::Pending,
                            }),
                            // The window key of an unread position: every
                            // atom read false.
                            Form::WindowFormula { .. } => {
                                let mut unread = state.clone();
                                self.deadline_start(&[], &mut unread)?;
                                let key = self.key_of(&unread, binding, None, None)?;
                                return Err(self.undefined(None, None, None, at, key, hit));
                            }
                            Form::Elapsed { .. } => Some(MonitorState::Measure {
                                remaining: 0,
                                phase: MeasurePhase::Inactive,
                            }),
                            Form::MeanTime { .. } | Form::Labels(_) => None,
                        };
                        let key = self.key_of(&state, binding, monitor, None)?;
                        return Err(self.undefined(None, None, None, at, key, hit));
                    }
                };
                let mut state = state.clone();
                let monitor = self.deadline_start(&truths, &mut state)?;
                let key = self.key_of(&state, binding, monitor, None)?;
                self.admit_state(&key)?;
                super::observe_target_construction();
                let target = Target {
                    key,
                    state,
                    truths,
                    resolution: None,
                };
                let id = self.intern(target, None, None, at)?;
                starts.push((at, self.bindings[binding].0.clone(), ProbStateId(id)));
            }
        }
        while let Some(at) = self.queue.pop_front() {
            self.poll()?;
            self.expand(at)?;
        }
        Ok(starts)
    }

    fn intern(
        &mut self,
        target: Target,
        parent: Option<usize>,
        step: Option<TraceStep>,
        initial: u32,
    ) -> Step<usize> {
        if let Some(known) = self.index.get(&target.key) {
            return Ok(*known);
        }
        if self.nodes.len() >= self.max_states {
            return Err(Self::stopped(
                ModelCheckLimit::ExactProbMaxStates,
                self.max_states,
            ));
        }
        let id = self.nodes.len();
        let initial = parent
            .map(|parent| self.nodes[parent].initial)
            .unwrap_or(initial);
        let decided = target.key.monitor.is_some_and(MonitorState::is_decided)
            || target
                .state
                .residual
                .as_ref()
                .is_some_and(|residual| residual.decided().is_some())
            || target.state.tail == Tail::IdleEntry;
        self.pending_keys.remove(&target.key);
        self.index.insert(target.key.clone(), id);
        self.nodes.push(Node {
            key: target.key,
            state: target.state,
            truths: target.truths,
            parent: parent.map(|parent| (parent, step)),
            initial,
            resolution: target.resolution,
        });
        if !decided {
            self.queue.push_back(id);
        }
        Ok(id)
    }

    /// Reserve distinct target keys across the whole pending expansion.
    fn admit_state(&mut self, key: &ProbKey) -> Step<()> {
        if self.index.contains_key(key) || self.pending_keys.contains(key) {
            return Ok(());
        }
        if self.nodes.len().saturating_add(self.pending_keys.len()) >= self.max_states {
            return Err(Self::stopped(
                ModelCheckLimit::ExactProbMaxStates,
                self.max_states,
            ));
        }
        self.pending_keys.insert(key.clone());
        Ok(())
    }

    fn admit_edge(&self, pending: usize) -> Step<()> {
        self.poll()?;
        if self.edges.len().saturating_add(pending) >= self.max_transitions {
            return Err(Self::stopped(
                ModelCheckLimit::ExactProbMaxTransitions,
                self.max_transitions,
            ));
        }
        Ok(())
    }

    fn undefined(
        &self,
        parent: Option<usize>,
        step: Option<&TraceStep>,
        resolved: Option<ProbKey>,
        initial: u32,
        key: ProbKey,
        hit: Hit,
    ) -> Halt {
        let mut steps: Vec<PathStep> = step
            .map(|step| PathStep {
                action: step.action.clone(),
                draw: step.draw.clone(),
                probability: step.probability.clone(),
                target: Box::new(key.clone()),
                resolved: None,
            })
            .into_iter()
            .collect();
        let mut chosen = resolved;
        let mut cursor = parent;
        let mut initial = initial;
        while let Some(at) = cursor {
            initial = self.nodes[at].initial;
            let Some((before, taken)) = &self.nodes[at].parent else {
                break;
            };
            match taken {
                Some(taken) => {
                    let resolution = chosen.take();
                    steps.push(PathStep {
                        action: taken.action.clone(),
                        draw: taken.draw.clone(),
                        probability: taken.probability.clone(),
                        target: Box::new(
                            resolution
                                .clone()
                                .unwrap_or_else(|| self.nodes[at].key.clone()),
                        ),
                        resolved: resolution.map(Box::new),
                    });
                }
                None => chosen = Some(self.nodes[at].key.clone()),
            }
            cursor = Some(*before);
        }
        steps.reverse();
        let probability = steps
            .iter()
            .fold(one(), |total, step| total.mul(&step.probability));
        Halt::Undefined(Box::new(UndefinedPath {
            initial,
            binding: key.binding.clone(),
            position: u64::try_from(steps.len()).unwrap_or(u64::MAX),
            steps,
            probability,
            state_key: hit.state_key,
            key: Box::new(key),
            read: hit.read,
            cause: hit.cause,
        }))
    }

    /// The target reached from node `at` by `reached`, `elapsed` grid ticks
    /// after `at`, after the letters of the discrete steps listed in `landed`
    /// (model states, in order).
    #[implements("FR-204-AC-21")]
    #[allow(
        clippy::too_many_arguments,
        reason = "each caller states its own delay, letters and edge scope"
    )]
    fn arrive(
        &mut self,
        at: usize,
        mut reached: DState,
        elapsed: u64,
        landed: &[ModelSimState],
        taken: Option<&TraceStep>,
        planned: &[Planned],
        reuse: impl FnOnce(&ProbKey) -> bool,
    ) -> Step<Target> {
        let binding = self.binding_of(at)?;
        let mut letters = Vec::with_capacity(landed.len());
        for model in landed {
            match self.truths(model, binding)? {
                Ok(truths) => letters.push(truths),
                Err(hit) => {
                    let source = self.nodes[at].key.monitor;
                    if let Some(residual) = self.nodes[at].state.residual.clone() {
                        self.residual_after(&residual, &mut reached, &letters, elapsed)?;
                    }
                    let key = self.key_of(&reached, binding, source, None)?;
                    let resolved = taken.is_none().then(|| key.clone());
                    return Err(self.undefined(
                        Some(at),
                        taken,
                        resolved,
                        self.nodes[at].initial,
                        key,
                        hit,
                    ));
                }
            }
        }
        let truths = match letters.last() {
            Some(last) => last.clone(),
            None => match self.truths(&reached.model, binding)? {
                Ok(truths) => truths,
                Err(_) => return Err(fault("a-pure-delay-reads-what-the-parent-read").into()),
            },
        };
        let source = self.nodes[at].key.monitor;
        let monitor = match self.nodes[at].state.residual.clone() {
            // A delay is no position: only the positions `landed` are read.
            Some(residual) => {
                self.residual_after(&residual, &mut reached, &letters, elapsed)?;
                None
            }
            None => self.control_after(source, &mut reached, &letters)?,
        };
        let window_decided = reached
            .residual
            .as_ref()
            .is_some_and(|residual| residual.decided().is_some());
        if window_decided || monitor_decided(monitor.as_ref()) {
            // A decided state is terminal: no pick remains to be made there.
            reached.tied.clear();
        }
        let key = self.key_of(&reached, binding, monitor, None)?;
        if !reuse(&key) {
            self.admit_edge(planned.len())?;
        }
        self.admit_state(&key)?;
        super::observe_target_construction();
        Ok(Target {
            key,
            state: reached,
            truths,
            resolution: None,
        })
    }

    #[implements("FR-924-AC-5")]
    fn expand(&mut self, at: usize) -> Step<()> {
        // Decided states never enter the queue. A queued state needs an edge
        // allowance before querying its successor relation.
        self.admit_edge(0)?;
        self.pending_keys.clear();
        let planned = match self.nodes[at].resolution.take() {
            Some(resolution) => self.resolve(at, &resolution)?,
            None => self.moves(at)?,
        };
        if planned.is_empty()
            && matches!(
                self.nodes[at].state.tail,
                Tail::IdleReady | Tail::IdleDelayed
            )
        {
            self.time_locked.push(at);
        }
        for edge in planned {
            if self.edges.len() >= self.max_transitions {
                return Err(Self::stopped(
                    ModelCheckLimit::ExactProbMaxTransitions,
                    self.max_transitions,
                ));
            }
            let zero_delay = edge.zero_delay;
            let to = self.intern(edge.target, Some(at), edge.step, self.nodes[at].initial)?;
            let mut rewards = edge.rewards;
            if matches!(self.form, Form::MeanTime { .. }) {
                let name = Identifier::new(ELAPSED_REWARD)
                    .map_err(|_| fault("elapsed-reward-identifier-is-valid"))?;
                let magnitude =
                    Rational::new(Integer::from(edge.elapsed_ticks), Integer::from(self.scale))
                        .map_err(|_| fault("elapsed-reward-scale-is-positive"))?;
                let unit = filament_exact::UnitId::declared(self.timed.source().unit_node.clone());
                rewards.push((name, Value::Quantity(Quantity::new(magnitude, unit))));
            }
            self.edges.push(ProbEdge {
                from: ProbStateId(at),
                choice: edge.choice,
                action: edge.action,
                draw: edge.draw,
                to: ProbStateId(to),
                probability: edge.probability,
                elapsed: Rational::new(
                    Integer::from(edge.elapsed_ticks),
                    Integer::from(self.scale),
                )
                .map_err(|_| fault("elapsed-reward-scale-is-positive"))?,
                rewards,
            });
            self.zero_delay.push(zero_delay);
        }
        self.pending_keys.clear();
        Ok(())
    }

    fn resolve(&mut self, at: usize, resolution: &Resolution) -> Step<Vec<Planned>> {
        let mut planned = Vec::new();
        for post in &resolution.successors {
            self.admit_edge(planned.len())?;
            let model = post.model.clone();
            let target = self.arrive(at, post.clone(), 0, &[model], None, &planned, |_| false)?;
            super::observe_edge_construction();
            planned.push(Planned {
                choice: ProductAction::PostState(Box::new(target.key.clone())),
                action: None,
                draw: None,
                target,
                probability: one(),
                rewards: self.system.zero_rewards(),
                elapsed_ticks: 0,
                step: None,
                zero_delay: true,
            });
        }
        Ok(planned)
    }

    fn moves(&mut self, at: usize) -> Step<Vec<Planned>> {
        let state = self.nodes[at].state.clone();
        let local = self.local(&state.model)?;
        match state.tail {
            Tail::Running => match self.workload {
                None => self.scheduler_moves(at, &state, &local),
                Some(workload) => self.workload_moves(at, &state, &local, workload),
            },
            Tail::IdleReady | Tail::IdleDelayed => self.idle_moves(at, &state),
            // A tail-entry state is decided and has no move.
            Tail::IdleEntry => Ok(Vec::new()),
        }
    }

    /// A pure delay move to `clocks`/`deadline` with the tail `tail`.
    #[implements("FR-204-AC-5")]
    fn delay_move(&mut self, movement: DelayMove<'_>) -> Step<Planned> {
        let DelayMove {
            at,
            state,
            choice,
            delayed,
            corner,
            tail,
            elapsed_ticks,
            planned,
            omit_unchanged,
        } = movement;
        let reached = DState {
            model: state.model.clone(),
            clocks: delayed.0.clone(),
            corner: if matches!(self.form, Form::MeanTime { .. }) {
                Some(corner.unwrap_or_else(|| delayed.0.clone()))
            } else {
                None
            },
            deadline: delayed.1,
            tail,
            tied: Vec::new(),
            residual: state.residual.clone(),
        };
        let taken = TraceStep {
            action: None,
            draw: None,
            probability: one(),
        };
        let current = self.nodes[at].key.clone();
        let target = self.arrive(at, reached, elapsed_ticks, &[], Some(&taken), planned, |key| {
            omit_unchanged && *key == current
        })?;
        if !omit_unchanged || target.key != current {
            super::observe_edge_construction();
        }
        Ok(Planned {
            choice,
            action: None,
            draw: None,
            target,
            probability: one(),
            rewards: self.system.zero_rewards(),
            elapsed_ticks,
            step: Some(taken),
            zero_delay: elapsed_ticks == 0,
        })
    }

    /// The representative of `state`'s region that the delay walk starts from:
    /// the same integer parts and the same order of fractions, each nonzero
    /// fraction moved down to its rank among them (FR-922). A representative
    /// can leave a fraction one unit below the next integer while another
    /// clock sits on one, and a single unit step then leaves both at once,
    /// passing the region between. Packed at their ranks, the fractions leave
    /// that unit free, since there are fewer of them than subdivisions.
    ///
    /// A mean-time claim keys a separate boundary corner, so its simulation
    /// clocks can use the packed representative of the same region. A window
    /// form's state is packed already, together with its obligation clocks,
    /// by [`Self::window_after`].
    #[implements("FR-922-AC-4")]
    fn packed_representative(&self, state: &DState) -> Step<DState> {
        let parts = self.subdivisions;
        if parts == 1 || matches!(self.form, Form::WindowFormula { .. }) {
            return Ok(state.clone());
        }
        // The deadline or measure clock has a fraction while it is inside the
        // range its key ranks.
        let deadline_end = self.deadline_bound()?;
        let deadline = state
            .deadline
            .filter(|elapsed| deadline_end.is_some_and(|end| *elapsed <= end));
        let fractions: BTreeSet<u64> = state
            .clocks
            .iter()
            .zip(&self.caps)
            .filter(|(value, cap)| value < cap)
            .map(|(value, _)| *value)
            .chain(deadline)
            .map(|value| value % parts)
            .filter(|fraction| *fraction > 0)
            .collect();
        let pack = |value: u64| match value % parts {
            0 => value,
            fraction => value - fraction + fractions.range(..=fraction).count() as u64,
        };
        Ok(DState {
            clocks: state
                .clocks
                .iter()
                .zip(&self.caps)
                .map(|(value, cap)| if value < cap { pack(*value) } else { *value })
                .collect(),
            deadline: state.deadline.map(|elapsed| {
                if deadline.is_some() {
                    pack(elapsed)
                } else {
                    elapsed
                }
            }),
            ..state.clone()
        })
    }

    /// The delay and observation moves every running state offers.
    fn running_delays(
        &mut self,
        at: usize,
        state: &DState,
        local: &Local,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        if self.plain_tail {
            let state = &self.packed_representative(state)?;
            self.region_delay(at, state, local, planned)?;
            if local.quiescent {
                let entry = self.enter_idle_tail(at, state, planned)?;
                planned.push(entry);
            }
            return Ok(());
        }
        if self.window_formula.is_some() {
            // FR-196 item 1: a window form's quiescent running state takes the
            // tail-entry move in place of the idle tail's delays.
            if self.unit_delay(local, state)?.is_some() {
                self.successor_delay(
                    at,
                    state,
                    local,
                    ProductAction::UnitDelay,
                    Tail::Running,
                    planned,
                )?;
            }
            if local.quiescent {
                let entry = self.enter_idle_tail(at, state, planned)?;
                planned.push(entry);
            }
            return Ok(());
        }
        let state = &self.packed_representative(state)?;
        if let Some(first_delay) = self.unit_delay(local, state)? {
            if self.subdivisions == 1 {
                let unit = self.delay_move(DelayMove {
                    at,
                    state,
                    choice: ProductAction::UnitDelay,
                    delayed: first_delay.clone(),
                    corner: None,
                    tail: Tail::Running,
                    elapsed_ticks: 1,
                    planned,
                    omit_unchanged: true,
                })?;
                if unit.target.key != self.nodes[at].key {
                    planned.push(unit);
                }
            } else {
                self.successor_delay(
                    at,
                    state,
                    local,
                    ProductAction::UnitDelay,
                    Tail::Running,
                    planned,
                )?;
            }
            if local.quiescent {
                planned.push(self.delay_move(DelayMove {
                    at,
                    state,
                    choice: ProductAction::EnterIdleDelay,
                    delayed: first_delay,
                    corner: None,
                    tail: Tail::IdleDelayed,
                    elapsed_ticks: 1,
                    planned,
                    omit_unchanged: false,
                })?);
            }
        }
        Ok(())
    }

    /// The region of a packed grid state: the model clocks, then the deadline
    /// clock. Packing leaves the fraction classes dense, so the grid value of
    /// an open clock is its integer part times the grid plus its class.
    fn region_of(&self, state: &DState) -> Step<Region> {
        let parts = self.subdivisions;
        let mut caps: Vec<u64> = self.caps.iter().map(|cap| (cap - 1) / parts + 1).collect();
        let mut values = state.clocks.clone();
        let mut grid_caps = self.caps.clone();
        if let (Some(elapsed), Some(bound)) = (state.deadline, self.deadline_bound()?) {
            caps.push(bound / parts + 1);
            values.push(elapsed);
            grid_caps.push(bound + 1);
        }
        let places: Vec<ClockPlace> = values
            .iter()
            .zip(&grid_caps)
            .map(|(value, cap)| {
                if value >= cap {
                    ClockPlace::Saturated
                } else if value % parts == 0 {
                    ClockPlace::Integer(value / parts)
                } else {
                    ClockPlace::Open {
                        integer: value / parts,
                        class: u32::try_from(value % parts).unwrap_or(u32::MAX),
                    }
                }
            })
            .collect();
        Region::of(&caps, &places).ok_or_else(|| fault("a-packed-grid-state-is-a-region").into())
    }

    /// The packed grid state of `region`, keeping `template`'s other members.
    fn state_in(&self, region: &Region, template: &DState) -> DState {
        let parts = self.subdivisions;
        let mut grid_caps = self.caps.clone();
        if let (Some(_), Ok(Some(bound))) = (template.deadline, self.deadline_bound()) {
            grid_caps.push(bound + 1);
        }
        let mut values: Vec<u64> = region
            .places()
            .into_iter()
            .zip(&grid_caps)
            .map(|(place, cap)| match place {
                ClockPlace::Integer(integer) => integer * parts,
                ClockPlace::Open { integer, class } => integer * parts + u64::from(class),
                ClockPlace::Saturated => *cap,
            })
            .collect();
        let deadline = (template.deadline.is_some() && values.len() > self.caps.len())
            .then(|| values.pop())
            .flatten();
        DState {
            clocks: values,
            deadline,
            ..template.clone()
        }
    }

    /// The plain deadline form's region delay (FR-922 "Behavior"): from the
    /// state's region to its time successor, admissible when the state is not
    /// urgent and the invariants hold on the successor. In an unbounded region
    /// the successor is the region itself: a wait self-loop of one base unit.
    #[implements("FR-922-AC-1")]
    fn region_delay(
        &mut self,
        at: usize,
        state: &DState,
        local: &Local,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        if local.urgent {
            return Ok(());
        }
        let region = self.region_of(state)?;
        let next = region.successor();
        let unbounded = next == region;
        let reached = self.state_in(&next, state);
        let valuation = self.valuation(&reached.clocks)?;
        if !local.invariants.iter().all(|bound| bound.holds(&valuation)) {
            return Ok(());
        }
        let elapsed_ticks = if unbounded {
            self.subdivisions
        } else {
            reached
                .deadline
                .zip(state.deadline)
                .and_then(|(after, before)| after.checked_sub(before))
                .filter(|ticks| *ticks > 0)
                .unwrap_or(1)
        };
        let moved = self.delay_move(DelayMove {
            at,
            state,
            choice: ProductAction::UnitDelay,
            delayed: (reached.clocks, reached.deadline),
            corner: None,
            tail: Tail::Running,
            elapsed_ticks,
            planned,
            omit_unchanged: !unbounded,
        })?;
        if unbounded || moved.target.key != self.nodes[at].key {
            planned.push(moved);
        }
        Ok(())
    }

    /// FR-196 item 1: the quiescent state's one move to its decided
    /// tail-entry state, probability 1, elapsed 0, the key of `state` with the
    /// tail `idle-entry`.
    fn enter_idle_tail(&mut self, at: usize, state: &DState, planned: &[Planned]) -> Step<Planned> {
        let reached = DState {
            tail: Tail::IdleEntry,
            ..state.clone()
        };
        let taken = TraceStep {
            action: None,
            draw: None,
            probability: one(),
        };
        let target = self.arrive(at, reached, 0, &[], Some(&taken), planned, |_| false)?;
        super::observe_edge_construction();
        Ok(Planned {
            choice: ProductAction::EnterIdleTail,
            action: None,
            draw: None,
            target,
            probability: one(),
            rewards: self.system.zero_rewards(),
            elapsed_ticks: 0,
            step: Some(taken),
            zero_delay: true,
        })
    }

    /// The region route's delay, taken to the time successor (FR-922): the
    /// first region the walk reaches that differs from the one `state` is in,
    /// both read under the tail `tail`.
    ///
    /// Interim: a walk over a finer grid, not the symbolic region MDP of
    /// ADR-038 RL-3 (QSL-3495), and no claim of exactness.
    #[implements("FR-922-AC-4")]
    fn successor_delay(
        &mut self,
        at: usize,
        state: &DState,
        local: &Local,
        choice: ProductAction,
        tail: Tail,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        if matches!(self.form, Form::MeanTime { .. }) {
            return self.mean_time_corner_successor(at, state, local, tail, planned);
        }
        // From a state already under `tail` the region it is in is its own key.
        let stay = if state.tail == tail {
            self.nodes[at].key.clone()
        } else {
            let binding = self.binding_of(at)?;
            let monitor = self.nodes[at].key.monitor;
            let here = DState {
                tail,
                ..state.clone()
            };
            self.key_of(&here, binding, monitor, None)?
        };
        let mut cursor = self.packed_representative(state)?;
        for elapsed_ticks in 1..=self.subdivisions {
            self.poll()?;
            let Some(delayed) = self.unit_delay(local, &cursor)? else {
                break;
            };
            let moved = self.delay_move(DelayMove {
                at,
                state: &cursor,
                choice: choice.clone(),
                delayed: delayed.clone(),
                corner: None,
                tail,
                elapsed_ticks,
                planned,
                omit_unchanged: true,
            })?;
            if moved.target.key != stay {
                planned.push(moved);
                break;
            }
            // A window form's obligation clocks still move: an undecided
            // residual holds one, so a later region follows within the grid.
            if delayed.0 == cursor.clocks && delayed.1 == cursor.deadline && self.window_formula.is_none()
            {
                // No later region: waiting stays here, which is still a
                // move for a state not yet under `tail`.
                if state.tail != tail {
                    planned.push(moved);
                }
                break;
            }
            cursor.clocks = delayed.0;
            cursor.deadline = delayed.1;
        }
        Ok(())
    }

    /// Add the boundary-region delay choices for expected elapsed time. The
    /// simulation clocks stay at a representative inside the successor
    /// region; the product key and elapsed reward use each closure corner.
    #[implements("FR-922-AC-5")]
    fn mean_time_corner_successor(
        &mut self,
        at: usize,
        state: &DState,
        local: &Local,
        tail: Tail,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        if local.urgent {
            return Ok(());
        }
        // Idle-tail expansion enters this route directly, without passing
        // through `running_delays`, so canonicalize the grid here as well.
        let packed = self.packed_representative(state)?;
        let region = self.region_of(&packed)?;
        let next = region.successor();
        let unbounded = next == region;
        let representative = self.state_in(&next, &packed);
        let valuation = self.valuation(&representative.clocks)?;
        if !local.invariants.iter().all(|bound| bound.holds(&valuation)) {
            return Ok(());
        }
        let source_corner = state.corner.as_deref().unwrap_or(&state.clocks);
        if unbounded {
            let moved = self.delay_move(DelayMove {
                at,
                state,
                choice: ProductAction::UnitDelay,
                delayed: (representative.clocks, representative.deadline),
                corner: Some(source_corner.to_vec()),
                tail,
                elapsed_ticks: self.subdivisions,
                planned,
                omit_unchanged: false,
            })?;
            let mut moved = moved;
            moved.choice = ProductAction::PostState(Box::new(moved.target.key.clone()));
            planned.push(moved);
            return Ok(());
        }

        let places = region.places();
        for corner in next.corners() {
            self.poll()?;
            let corner: Vec<u64> = corner
                .into_iter()
                .map(|value| value.saturating_mul(self.subdivisions))
                .collect();
            let mut delta = None;
            let mut compatible = true;
            for (index, (from, to)) in source_corner.iter().zip(&corner).enumerate() {
                if places.get(index) == Some(&ClockPlace::Saturated) {
                    continue;
                }
                let Some(elapsed) = to.checked_sub(*from) else {
                    compatible = false;
                    break;
                };
                if delta.is_some_and(|previous| previous != elapsed) {
                    compatible = false;
                    break;
                }
                delta = Some(elapsed);
            }
            if !compatible {
                continue;
            }
            let Some(elapsed_ticks) = delta else {
                continue;
            };
            let moved = self.delay_move(DelayMove {
                at,
                state,
                choice: ProductAction::UnitDelay,
                delayed: (representative.clocks.clone(), representative.deadline),
                corner: Some(corner),
                tail,
                elapsed_ticks,
                planned,
                omit_unchanged: false,
            })?;
            let mut moved = moved;
            moved.choice = ProductAction::PostState(Box::new(moved.target.key.clone()));
            planned.push(moved);
        }
        Ok(())
    }

    fn idle_moves(&mut self, at: usize, state: &DState) -> Step<Vec<Planned>> {
        let local = self.local(&state.model)?;
        let mut planned = Vec::new();
        if self.subdivisions != 1 {
            self.successor_delay(
                at,
                state,
                &local,
                ProductAction::IdleDelay,
                Tail::IdleDelayed,
                &mut planned,
            )?;
        } else if let Some(delayed) = self.unit_delay(&local, state)? {
            let delay = self.delay_move(DelayMove {
                at,
                state,
                choice: ProductAction::IdleDelay,
                delayed,
                corner: None,
                tail: Tail::IdleDelayed,
                elapsed_ticks: 1,
                planned: &planned,
                omit_unchanged: false,
            })?;
            planned.push(delay);
        }
        if state.tail == Tail::IdleDelayed {
            let reached = DState {
                tail: Tail::IdleReady,
                ..state.clone()
            };
            let taken = TraceStep {
                action: None,
                draw: None,
                probability: one(),
            };
            let landed = [state.model.clone()];
            let target = self.arrive(at, reached, 0, &landed, Some(&taken), &planned, |_| false)?;
            super::observe_edge_construction();
            planned.push(Planned {
                choice: ProductAction::IdleObserve,
                action: None,
                draw: None,
                target,
                probability: one(),
                rewards: self.system.zero_rewards(),
                elapsed_ticks: 0,
                step: Some(taken),
                zero_delay: false,
            });
        }
        self.decisions = true;
        Ok(planned)
    }

    /// Over every scheduler: the delays and each enabled identity's draws.
    fn scheduler_moves(
        &mut self,
        at: usize,
        state: &DState,
        local: &Rc<Local>,
    ) -> Step<Vec<Planned>> {
        let mut planned = Vec::new();
        let enabled = self.enabled(local, &state.model, &state.clocks)?;
        if state.tied.is_empty() {
            self.every_discrete_moves(at, state, local, &enabled, &mut planned)?;
        } else {
            self.tie_picks(at, state, &enabled, &mut planned)?;
        }
        if planned.is_empty() {
            self.time_locked.push(at);
        }
        self.decisions = true;
        Ok(planned)
    }

    /// The scheduler's picks at the tie decision state `state` (FR-204 "Ties
    /// under every scheduler"): each tied identity still enabled is one
    /// choice, applied alone with each of its draws and rewards at the same
    /// instant; [`Self::identity_edges`] keeps the tied identities not yet
    /// applied that are still enabled at the state each draw reaches.
    #[implements("FR-204-AC-35")]
    fn tie_picks(
        &mut self,
        at: usize,
        state: &DState,
        enabled: &[Enabled<'_>],
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        let start = DState {
            tied: Vec::new(),
            ..state.clone()
        };
        for identity in &state.tied {
            let Some(action) = enabled
                .iter()
                .find(|candidate| candidate.identity == *identity)
            else {
                continue;
            };
            let rest: Vec<ScheduledIdentity> = state
                .tied
                .iter()
                .filter(|other| *other != identity)
                .cloned()
                .collect();
            self.picked_edges(at, &start, action, &rest, planned)?;
        }
        Ok(())
    }

    /// Under every scheduler, given delays are drawn independently and the
    /// scheduler chooses among identities tied at the least sampled delay.
    /// Free-delay identities remain ordinary scheduler choices and are
    /// handled by the running clock moves until a discrete race is admitted.
    #[implements("FR-204-AC-21", "FR-204-AC-29")]
    fn every_discrete_moves(
        &mut self,
        at: usize,
        state: &DState,
        local: &Rc<Local>,
        enabled: &[Enabled<'_>],
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        let trajectory = self.trajectory(state)?;
        let windows = self.windows(&trajectory)?;
        let mut racers = Vec::new();
        for window in &windows {
            let Some(support) = self.given(&window.identity.operation) else {
                continue;
            };
            let support = support
                .into_iter()
                .map(|(delay, weight)| Ok((self.bound_units(&delay)?, weight)))
                .collect::<Step<Vec<_>>>()?;
            let inside = support
                .into_iter()
                .filter(|(delay, _)| window.contains(*delay, trajectory.states.len() as u64 - 1))
                .collect::<Vec<_>>();
            let total = inside
                .iter()
                .fold(zero(), |sum, (_, weight)| sum.add(weight));
            if total.is_zero() {
                continue;
            }
            let conditioned = inside
                .into_iter()
                .map(|(delay, weight)| {
                    let probability = weight
                        .div(&total)
                        .ok_or_else(|| fault("conditioned-weights-sum"))?;
                    Ok((delay, probability))
                })
                .collect::<Step<Vec<_>>>()?;
            racers.push((window.identity.clone(), conditioned));
        }
        if racers.is_empty() {
            self.running_delays(at, state, local, planned)?;
            for action in enabled {
                if self.given(&action.identity.operation).is_none() {
                    self.identity_edges(at, state, action, one(), planned)?;
                }
            }
            return Ok(());
        }
        let representative = racers
            .first()
            .map(|(identity, _)| identity.clone())
            .ok_or_else(|| fault("a-race-has-a-racer"))?;
        for draw in Odometer::new(racers.iter().map(|(_, support)| support.len())) {
            self.poll()?;
            let mut probability = one();
            let mut delays = Vec::with_capacity(racers.len());
            for ((identity, support), index) in racers.iter().zip(&draw) {
                let (delay, weight) = support
                    .get(*index)
                    .ok_or_else(|| fault("odometer-index-in-support"))?;
                probability = probability.mul(weight);
                delays.push((identity.clone(), *delay));
            }
            let least = delays
                .iter()
                .map(|(_, delay)| *delay)
                .min()
                .ok_or_else(|| fault("a-race-has-a-racer"))?;
            let mut tied = delays
                .iter()
                .filter(|(_, delay)| *delay == least)
                .map(|(identity, _)| identity.clone())
                .collect::<Vec<_>>();
            let reached = u64::try_from(trajectory.states.len().saturating_sub(1))
                .map_err(|_| fault("delay-count"))?;
            for window in windows
                .iter()
                .filter(|window| window.given.is_none() && window.contains(least, reached))
            {
                if !tied.contains(&window.identity) {
                    tied.push(window.identity.clone());
                }
            }
            let index = usize::try_from(least).map_err(|_| fault("delay-count"))?;
            let last = trajectory.states.len().saturating_sub(1);
            let start = trajectory
                .states
                .get(index.min(last))
                .cloned()
                .ok_or_else(|| fault("race-delay-is-reachable"))?;
            let delayed = TraceStep {
                action: None,
                draw: None,
                probability: probability.clone(),
            };
            // Inspect the monitor before allocating a terminal target. A
            // nonterminal delay is only the start of the tied chain.
            // A drawn delay is no position: it reads no letter (FR-204
            // "Positions"), so only expiry inside it can decide the monitor.
            let mut probe = start.clone();
            let decided = match self.nodes[at].state.residual.clone() {
                Some(residual) => {
                    self.residual_after(&residual, &mut probe, &[], least)?;
                    probe
                        .residual
                        .as_ref()
                        .is_some_and(|residual| residual.decided().is_some())
                }
                None => matches!(
                    self.control_after(self.nodes[at].key.monitor, &mut probe, &[])?,
                    Some(MonitorState::Deadline {
                        phase: DeadlinePhase::Accept | DeadlinePhase::Reject,
                        ..
                    })
                ),
            };
            if decided {
                let terminal =
                    self.arrive(at, start.clone(), least, &[], Some(&delayed), planned, |_| false)?;
                super::observe_edge_construction();
                planned.push(Planned {
                    choice: ProductAction::Identity(representative.clone()),
                    action: None,
                    draw: None,
                    target: terminal,
                    probability,
                    rewards: self.system.zero_rewards(),
                    elapsed_ticks: least,
                    step: Some(delayed),
                    zero_delay: least == 0,
                });
                continue;
            }
            // A draw with one winner is an edge of the race's one choice
            // (FR-204 "The every-scheduler race"); only a tie gives the
            // scheduler a pick.
            if let [winner] = tied.as_slice() {
                let winner = winner.clone();
                self.chain_edges(
                    at,
                    &start,
                    std::slice::from_ref(&winner),
                    (probability.clone(), least == 0, least, &representative),
                    Edges { planned, scope: 0 },
                )?;
                continue;
            }
            // A tie: the delay is taken once, to the tie decision state where
            // the scheduler picks the tied identities one at a time (FR-204
            // "Ties under every scheduler"). The region product has no such
            // state yet.
            if self.subdivisions != 1 {
                return Err(ProductRefusal::RegionTie {
                    state: Box::new(self.nodes[at].key.clone()),
                }
                .into());
            }
            let decision = DState {
                tied: tied.clone(),
                ..start.clone()
            };
            let target = self.arrive(at, decision, least, &[], Some(&delayed), planned, |_| false)?;
            super::observe_edge_construction();
            planned.push(Planned {
                choice: ProductAction::Identity(representative.clone()),
                action: None,
                draw: None,
                target,
                probability,
                rewards: self.system.zero_rewards(),
                elapsed_ticks: least,
                step: Some(delayed),
                zero_delay: least == 0,
            });
        }
        for action in enabled {
            if self.given(&action.identity.operation).is_none() {
                self.identity_edges(at, state, action, one(), planned)?;
            }
        }
        Ok(())
    }

    /// The edges of one enabled identity at `state`, scaled by `share`.
    fn identity_edges(
        &mut self,
        at: usize,
        state: &DState,
        action: &Enabled<'_>,
        share: Rational,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        self.picked_edges_scaled(at, state, action, share, &[], planned)
    }

    /// The edges of a tie decision state's pick of `action` at `state`:
    /// [`Self::identity_edges`] that keeps `rest`, the tied identities not
    /// yet applied, where they are still enabled.
    fn picked_edges(
        &mut self,
        at: usize,
        state: &DState,
        action: &Enabled<'_>,
        rest: &[ScheduledIdentity],
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        self.picked_edges_scaled(at, state, action, one(), rest, planned)
    }

    /// The identities of `rest` enabled at `state`, in order.
    fn still_enabled(
        &mut self,
        state: &DState,
        rest: &[ScheduledIdentity],
    ) -> Step<Vec<ScheduledIdentity>> {
        if rest.is_empty() {
            return Ok(Vec::new());
        }
        let local = self.local(&state.model)?;
        let enabled = self.enabled(&local, &state.model, &state.clocks)?;
        Ok(rest
            .iter()
            .filter(|identity| {
                enabled
                    .iter()
                    .any(|candidate| candidate.identity == **identity)
            })
            .cloned()
            .collect())
    }

    #[implements("FR-922-AC-5")]
    fn mean_time_post_corner(&self, state: &DState, post: &EnabledPost) -> Step<Option<Vec<u64>>> {
        let Some(corner) = state.corner.as_ref() else {
            return Ok(None);
        };
        let mut reached = post
            .clocks
            .iter()
            .enumerate()
            .map(|(index, value)| corner.get(index).copied().unwrap_or(*value))
            .collect::<Vec<_>>();
        for (to, from) in &post.carries {
            let Some(value) = corner.get(*from).copied() else {
                return Err(fault("carried-clock-corner-exists").into());
            };
            let Some(slot) = reached.get_mut(*to) else {
                return Err(fault("carried-clock-corner-target-exists").into());
            };
            *slot = value;
        }
        for place in &post.resets {
            let Some(value) = post.clocks.get(*place).copied() else {
                return Err(fault("reset-clock-corner-target-exists").into());
            };
            let Some(slot) = reached.get_mut(*place) else {
                return Err(fault("reset-clock-corner-target-exists").into());
            };
            *slot = value;
        }
        Ok(Some(reached))
    }

    #[implements("FR-204-AC-3", "FR-204-AC-18", "FR-204-AC-19")]
    fn picked_edges_scaled(
        &mut self,
        at: usize,
        state: &DState,
        action: &Enabled<'_>,
        share: Rational,
        rest: &[ScheduledIdentity],
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        let first = planned.len();
        for draw in &action.draws {
            let taken = TraceStep {
                action: Some(action.identity.clone()),
                draw: Some(draw.random.clone()),
                probability: share.mul(&draw.probability),
            };
            let probability = share.mul(&draw.probability);
            if let [post_state] = draw.posts.as_slice() {
                let model = &post_state.model;
                let mut reached = DState {
                    model: model.clone(),
                    clocks: post_state.clocks.clone(),
                    corner: self.mean_time_post_corner(state, post_state)?,
                    deadline: state.deadline,
                    tail: Tail::Running,
                    tied: Vec::new(),
                    residual: state.residual.clone(),
                };
                reached.tied = self.still_enabled(&reached, rest)?;
                let target = self.arrive(
                    at,
                    reached,
                    0,
                    std::slice::from_ref(model),
                    Some(&taken),
                    planned,
                    |key| {
                        planned[first..].iter().any(|edge| {
                            edge.target.key == *key && same_rewards(&edge.rewards, &draw.rewards)
                        })
                    },
                )?;
                if let Some(merged) = planned[first..].iter_mut().find(|edge| {
                    edge.target.key == target.key && same_rewards(&edge.rewards, &draw.rewards)
                }) {
                    merged.probability = merged.probability.add(&probability);
                    merged.draw = None;
                    merged.step = Some(TraceStep {
                        action: taken.action,
                        draw: None,
                        probability: merged.probability.clone(),
                    });
                    continue;
                }
                super::observe_edge_construction();
                planned.push(Planned {
                    choice: ProductAction::Identity(action.identity.clone()),
                    action: Some(action.identity.clone()),
                    draw: Some(draw.random.clone()),
                    target,
                    probability,
                    rewards: draw.rewards.clone(),
                    elapsed_ticks: 0,
                    step: Some(taken),
                    zero_delay: true,
                });
                continue;
            }
            // Several post-states: the scheduler resolves them at an
            // intermediate state keyed by the draw (SCH-2). A pick inside a
            // tie has no such intermediate.
            if !rest.is_empty() {
                let (_, source) = self
                    .system
                    .state_key(&state.model, fsl_foundation::IdentityLimits::default())
                    .map_err(|_| fault("state-key-encodes"))?;
                return Err(ProductRefusal::NotMarkov(Box::new(NotMarkov {
                    state: source,
                    transition: action.identity.clone(),
                    drawn_transition: draw.transition.clone(),
                    random: draw.random.clone(),
                    post_states: u64::try_from(draw.posts.len())
                        .expect("supported targets have at most 64-bit usize"),
                    post_state_examples: self.not_markov_post_keys(&draw.posts)?,
                }))
                .into());
            }
            let identity_bytes = self
                .system
                .transition_key(
                    &self
                        .local(&state.model)?
                        .actions
                        .iter()
                        .find(|candidate| candidate.identity == action.identity)
                        .and_then(|candidate| candidate.draws.first())
                        .and_then(|draw| draw.successors.first())
                        .map(|(transition, _)| transition.clone())
                        .ok_or_else(|| fault("pending-draw-has-a-transition"))?,
                )
                .map_err(|_| fault("transition-key-encodes"))?;
            let successors = draw
                .posts
                .iter()
                .map(|post| {
                    Ok(DState {
                        model: post.model.clone(),
                        clocks: post.clocks.clone(),
                        corner: self.mean_time_post_corner(state, post)?,
                        deadline: state.deadline,
                        tail: Tail::Running,
                        tied: Vec::new(),
                        residual: state.residual.clone(),
                    })
                })
                .collect::<Step<Vec<_>>>()?;
            let binding = self.binding_of(at)?;
            let monitor = self.nodes[at].key.monitor;
            let key = self.key_of(
                state,
                binding,
                monitor,
                Some(Pending {
                    identity: action.identity.clone(),
                    random: draw.random.clone(),
                    identity_bytes,
                }),
            )?;
            self.admit_edge(planned.len())?;
            self.admit_state(&key)?;
            super::observe_target_construction();
            let target = Target {
                key,
                state: state.clone(),
                truths: self.nodes[at].truths.clone(),
                resolution: Some(Resolution { successors }),
            };
            super::observe_edge_construction();
            planned.push(Planned {
                choice: ProductAction::Identity(action.identity.clone()),
                action: Some(action.identity.clone()),
                draw: Some(draw.random.clone()),
                target,
                probability,
                rewards: draw.rewards.clone(),
                elapsed_ticks: 0,
                step: Some(taken),
                zero_delay: true,
            });
        }
        Ok(())
    }

    // -- under a workload ----------------------------------------------------

    fn weight_of(&self, workload: &Workload, operation: &str) -> Step<Rational> {
        workload
            .weights()
            .iter()
            .find(|(weighted, _)| {
                self.system
                    .operation_text(weighted.declaring(), weighted.name())
                    == Some(operation)
            })
            .map(|(_, weight)| weight.clone())
            .ok_or_else(|| fault("workload-weighs-an-operation").into())
    }

    /// The delay distribution of `operation`, when it has a `discrete` one.
    fn given(&self, operation: &str) -> Option<Vec<(Rational, Rational)>> {
        self.system
            .input()
            .probabilistic
            .delays()
            .iter()
            .find(|delay| {
                let named = delay.operation();
                self.system.operation_text(named.declaring(), named.name()) == Some(operation)
            })
            .and_then(|delay| match delay.distribution() {
                DelayDistribution::Discrete(values) => Some(values.clone()),
                _ => None,
            })
    }

    fn trajectory(&mut self, state: &DState) -> Step<Trajectory> {
        let mut states = vec![state.clone()];
        let mut forever = false;
        let bound = self.max_states.max(1);
        while states.len() <= bound {
            let last = states
                .last()
                .cloned()
                .ok_or_else(|| fault("trajectory-starts"))?;
            let local = self.local(&last.model)?;
            let Some((clocks, deadline)) = self.unit_delay(&local, &last)? else {
                break;
            };
            if clocks == last.clocks && deadline == last.deadline {
                forever = true;
                break;
            }
            states.push(DState {
                clocks,
                deadline,
                ..last
            });
        }
        Ok(Trajectory { states, forever })
    }

    fn windows(&mut self, trajectory: &Trajectory) -> Step<Vec<Window>> {
        let mut windows: Vec<Window> = Vec::new();
        for (k, state) in trajectory.states.iter().enumerate() {
            let local = self.local(&state.model)?;
            for action in self.enabled(&local, &state.model, &state.clocks)? {
                let delay = u64::try_from(k).map_err(|_| fault("delay-count"))?;
                match windows.iter_mut().find(|w| w.identity == action.identity) {
                    Some(window) => {
                        window.delays.insert(delay);
                    }
                    None => {
                        let given = self.given(&action.identity.operation);
                        let given = match given {
                            Some(values) => Some(
                                values
                                    .into_iter()
                                    .map(|(delay, weight)| Ok((self.bound_units(&delay)?, weight)))
                                    .collect::<Step<Vec<_>>>()?,
                            ),
                            None => None,
                        };
                        windows.push(Window {
                            identity: action.identity.clone(),
                            delays: BTreeSet::from([delay]),
                            forever: false,
                            given,
                        });
                    }
                }
            }
        }
        if trajectory.forever {
            if let Some(last) = trajectory.states.len().checked_sub(1) {
                let last = u64::try_from(last).map_err(|_| fault("delay-count"))?;
                for window in &mut windows {
                    window.forever = window.delays.contains(&last);
                }
            }
        }
        Ok(windows)
    }

    #[implements("FR-204-AC-24", "FR-921-AC-7")]
    fn workload_moves(
        &mut self,
        at: usize,
        state: &DState,
        local: &Rc<Local>,
        workload: &Workload,
    ) -> Step<Vec<Planned>> {
        let trajectory = self.trajectory(state)?;
        let windows = self.windows(&trajectory)?;
        let reached = u64::try_from(trajectory.states.len().saturating_sub(1))
            .map_err(|_| fault("delay-count"))?;
        let free = windows.iter().any(|window| window.given.is_none());
        // Each given delay is drawn conditioned on its window; an identity
        // with no conditioned mass in its window does not race (ADR-026
        // SD-2, SD-3).
        let mut racers: Vec<(&Window, Vec<(u64, Rational)>)> = Vec::new();
        for window in &windows {
            let Some(support) = &window.given else {
                continue;
            };
            let inside: Vec<(u64, Rational)> = support
                .iter()
                .filter(|(delay, _)| window.contains(*delay, reached))
                .cloned()
                .collect();
            let total = inside
                .iter()
                .fold(zero(), |sum, (_, weight)| sum.add(weight));
            if total.is_zero() {
                continue;
            }
            let conditioned = inside
                .into_iter()
                .map(|(delay, weight)| {
                    let share = weight
                        .div(&total)
                        .ok_or_else(|| Halt::from(fault("conditioned-weights-sum")))?;
                    Ok((delay, share))
                })
                .collect::<Step<Vec<_>>>()?;
            racers.push((window, conditioned));
        }
        if free && !matches!(self.form, Form::MeanTime { .. }) {
            self.refuse_undecided_free_delays(state, local, &windows, reached)?;
        }
        if racers.is_empty() && free {
            if !matches!(self.form, Form::MeanTime { .. }) {
                return self.free_moves(at, state, local, workload);
            }
            // Every racing delay is free: each scheduler-selected assignment
            // races through the workload resolver at its earliest delay.
            return self.free_delays_moves(at, workload, &trajectory, Vec::new(), &windows);
        }
        if racers.is_empty() {
            let mut planned = Vec::new();
            self.running_delays(at, state, local, &mut planned)?;
            if planned.is_empty() {
                self.time_locked.push(at);
            }
            self.decisions = true;
            return Ok(planned);
        }
        if free {
            return self.free_delays_moves(at, workload, &trajectory, racers, &windows);
        }
        let mut outcomes: Vec<(u64, Vec<usize>, Rational)> = Vec::new();
        let mut draw = vec![0_usize; racers.len()];
        while !racers.is_empty() {
            let mut probability = one();
            let mut least = u64::MAX;
            for (index, (_, support)) in racers.iter().enumerate() {
                let (delay, share) = &support[draw[index]];
                probability = probability.mul(share);
                least = least.min(*delay);
            }
            let tied: Vec<usize> = racers
                .iter()
                .enumerate()
                .filter(|(index, (_, support))| support[draw[*index]].0 == least)
                .map(|(index, _)| index)
                .collect();
            outcomes.push((least, tied, probability));
            let mut position = racers.len();
            loop {
                if position == 0 {
                    break;
                }
                position -= 1;
                draw[position] += 1;
                if draw[position] < racers[position].1.len() {
                    position = usize::MAX;
                    break;
                }
                draw[position] = 0;
            }
            if position != usize::MAX {
                break;
            }
        }
        let representative = windows
            .iter()
            .find(|window| window.given.is_some())
            .map(|window| window.identity.clone());
        let ids: Vec<ScheduledIdentity> = racers
            .iter()
            .map(|(window, _)| window.identity.clone())
            .collect();
        let mut planned: Vec<Planned> = Vec::new();
        let representative = representative.ok_or_else(|| fault("a-race-has-a-racer"))?;
        for (delay, tied, probability) in &outcomes {
            let identities: Vec<ScheduledIdentity> =
                tied.iter().map(|racer| ids[*racer].clone()).collect();
            self.race_edges(
                at,
                workload,
                &trajectory,
                (*delay, identities, probability.clone()),
                &representative,
                Edges {
                    planned: &mut planned,
                    scope: 0,
                },
            )?;
        }
        Ok(planned)
    }

    /// FR-203-AC-17: free-delay probability claims remain unsupported where
    /// the old and scheduler-chosen delay readings can disagree.
    #[implements("FR-203-AC-17")]
    fn refuse_undecided_free_delays(
        &mut self,
        state: &DState,
        local: &Rc<Local>,
        windows: &[Window],
        reached: u64,
    ) -> Step<()> {
        let mut enabled = self.enabled(local, &state.model, &state.clocks)?;
        enabled.retain(|action| self.given(&action.identity.operation).is_none());
        if enabled.len() >= 2 {
            return Err(ProductRefusal::WorkloadFreeDelays(
                fsl_replay::WorkloadFreeDelayRefusal::ManyFreeEnabled,
            )
            .into());
        }
        if reached >= 1 {
            for action in &enabled {
                let closes = windows
                    .iter()
                    .find(|window| window.identity == action.identity)
                    .is_some_and(|window| !window.contains(1, reached));
                if closes {
                    return Err(ProductRefusal::WorkloadFreeDelays(
                        fsl_replay::WorkloadFreeDelayRefusal::ClosesBeforeFiring,
                    )
                    .into());
                }
            }
        }
        Ok(())
    }

    /// A single unambiguous free identity retains FR-204's existing workload
    /// resolution when the claim is not a MeanTime infinity proof.
    fn free_moves(
        &mut self,
        at: usize,
        state: &DState,
        local: &Rc<Local>,
        workload: &Workload,
    ) -> Step<Vec<Planned>> {
        let mut enabled = self.enabled(local, &state.model, &state.clocks)?;
        enabled.retain(|action| self.given(&action.identity.operation).is_none());
        let mut planned = Vec::new();
        self.running_delays(at, state, local, &mut planned)?;
        let mut operations: BTreeMap<String, (Rational, u64)> = BTreeMap::new();
        for action in &enabled {
            let operation = action.identity.operation.clone();
            if !operations.contains_key(&operation) {
                let weight = self.weight_of(workload, &operation)?;
                operations.insert(operation.clone(), (weight, 0));
            }
            if let Some(entry) = operations.get_mut(&operation) {
                entry.1 += 1;
            }
        }
        let total = operations
            .values()
            .fold(zero(), |sum, (weight, _)| sum.add(weight));
        let representative = enabled.first().map(|action| action.identity.clone());
        for action in &enabled {
            let (weight, identities) = operations
                .get(action.identity.operation.as_str())
                .ok_or_else(|| fault("operation-is-counted"))?;
            let share = weight
                .div(&total)
                .and_then(|share| {
                    share.div(&Rational::from_integer(Integer::from_big(BigInt::from(
                        *identities,
                    ))))
                })
                .ok_or_else(|| fault("workload-share"))?;
            let first = planned.len();
            self.identity_edges(at, state, action, share, &mut planned)?;
            for edge in &mut planned[first..] {
                edge.choice = resolve_choice(representative.as_ref(), action, 0);
            }
        }
        if planned.is_empty() {
            self.time_locked.push(at);
        }
        self.decisions = true;
        Ok(planned)
    }

    /// FR-204: given and free delays race together. The scheduler chooses
    /// every free racing identity's delay after the given delays are drawn
    /// (ADR-026 SD-3), as the `FreeDelays` action. The product builds its row
    /// choices only (FR-196): per drawn given vector `g`, in ascending numeric
    /// order, and per assignment of a delay in its window to every free
    /// identity, in ascending numeric order, the race of `g` with that
    /// assignment, its edges carrying `P(g)` times the outcome's mass.
    #[implements("FR-204-AC-24", "FR-921-AC-7")]
    fn free_delays_moves(
        &mut self,
        at: usize,
        workload: &Workload,
        trajectory: &Trajectory,
        racers: Vec<(&Window, Vec<(u64, Rational)>)>,
        windows: &[Window],
    ) -> Step<Vec<Planned>> {
        let mut given = racers
            .into_iter()
            .map(|(window, mut support)| {
                support.sort_by_key(|(delay, _)| *delay);
                Ok((
                    self.schedule_key(&window.identity)?,
                    &window.identity,
                    support,
                ))
            })
            .collect::<Step<Vec<_>>>()?;
        given.sort_by(|left, right| left.0.cmp(&right.0));
        let mut free = windows
            .iter()
            .filter(|window| window.given.is_none())
            .map(|window| {
                let delays: Vec<u64> = window.delays.iter().copied().collect();
                Ok((
                    self.schedule_key(&window.identity)?,
                    &window.identity,
                    delays,
                ))
            })
            .collect::<Step<Vec<_>>>()?;
        free.sort_by(|left, right| left.0.cmp(&right.0));
        let representative = free
            .first()
            .map(|(_, identity, _)| (*identity).clone())
            .ok_or_else(|| fault("a-free-delay-races"))?;
        let mut planned: Vec<Planned> = Vec::new();
        for draw in Odometer::new(given.iter().map(|(_, _, support)| support.len())) {
            let mut probability = one();
            let mut drawn = Vec::with_capacity(given.len());
            for ((_, identity, support), index) in given.iter().zip(&draw) {
                let (delay, share) = support
                    .get(*index)
                    .ok_or_else(|| fault("odometer-index-in-support"))?;
                probability = probability.mul(share);
                drawn.push(((*identity).clone(), *delay));
            }
            for assignment in Odometer::new(free.iter().map(|(_, _, delays)| delays.len())) {
                let chosen: Vec<(ScheduledIdentity, u64)> = free
                    .iter()
                    .zip(&assignment)
                    .map(|((_, identity, delays), index)| {
                        let delay = delays
                            .get(*index)
                            .ok_or_else(|| fault("odometer-index-in-window"))?;
                        Ok(((*identity).clone(), *delay))
                    })
                    .collect::<Step<_>>()?;
                let least = drawn
                    .iter()
                    .chain(&chosen)
                    .map(|(_, delay)| *delay)
                    .min()
                    .ok_or_else(|| fault("a-race-has-a-racer"))?;
                let tied: Vec<ScheduledIdentity> = drawn
                    .iter()
                    .chain(&chosen)
                    .filter(|(_, delay)| *delay == least)
                    .map(|(identity, _)| identity.clone())
                    .collect();
                let first = planned.len();
                self.race_edges(
                    at,
                    workload,
                    trajectory,
                    (least, tied, probability.clone()),
                    &representative,
                    Edges {
                        planned: &mut planned,
                        scope: first,
                    },
                )?;
                let choice = ProductAction::FreeDelays(vec![FreeDelayRow {
                    given: drawn.clone(),
                    free: chosen,
                }]);
                for edge in &mut planned[first..] {
                    edge.choice = choice.clone();
                }
            }
        }
        self.decisions = true;
        if planned.is_empty() {
            self.time_locked.push(at);
        }
        Ok(planned)
    }

    /// FR-187's canonical order key of `identity`.
    fn schedule_key(&self, identity: &ScheduledIdentity) -> Step<Vec<u8>> {
        self.system
            .scheduled_identity_key(identity)
            .map_err(|_| fault("schedule-key-encodes").into())
    }

    /// The edges of one race outcome: `(delay, tied identities, probability)`.
    fn race_edges(
        &mut self,
        at: usize,
        workload: &Workload,
        trajectory: &Trajectory,
        outcome: (u64, Vec<ScheduledIdentity>, Rational),
        representative: &ScheduledIdentity,
        out: Edges<'_>,
    ) -> Step<()> {
        let (delay, identities, probability) = outcome;
        let index = usize::try_from(delay).map_err(|_| fault("delay-count"))?;
        let last = trajectory.states.len().saturating_sub(1);
        let start = trajectory
            .states
            .get(index.min(last))
            .ok_or_else(|| fault("race-delay-is-reachable"))?
            .clone();
        let weighted = identities
            .into_iter()
            .map(|identity| {
                let weight = self.weight_of(workload, &identity.operation)?;
                Ok((identity, weight))
            })
            .collect::<Step<Vec<_>>>()?;
        let Edges { planned, scope } = out;
        each_ordering(
            &weighted,
            probability,
            &mut Vec::with_capacity(weighted.len()),
            &mut |order, ordered| {
                self.poll()?;
                self.chain_edges(
                    at,
                    &start,
                    ordered,
                    (order, delay == 0, delay, representative),
                    Edges {
                        planned: &mut *planned,
                        scope,
                    },
                )?;
                Ok(())
            },
        )
    }

    /// The edges of one race outcome: the state after the winning delay, then
    /// each tied identity in order while it is still enabled.
    #[implements("FR-204-AC-20")]
    fn chain_edges(
        &mut self,
        at: usize,
        start: &DState,
        ordered: &[ScheduledIdentity],
        outcome: (Rational, bool, u64, &ScheduledIdentity),
        out: Edges<'_>,
    ) -> Step<()> {
        let Edges { planned, scope } = out;
        let (probability, zero_delay, elapsed_ticks, representative) = outcome;
        // (probability, states reached after each step, first draw, rewards
        // summed over the steps taken)
        type Chain = (
            Rational,
            Vec<DState>,
            Option<Vec<Value>>,
            Vec<(Identifier, Value)>,
        );
        let mut chains: Vec<Chain> = vec![(
            probability,
            vec![start.clone()],
            None,
            self.system.zero_rewards(),
        )];
        for identity in ordered {
            let mut next: Vec<Chain> = Vec::new();
            for (chain_probability, states, first_draw, summed) in chains {
                let current = states
                    .last()
                    .cloned()
                    .ok_or_else(|| fault("chain-has-a-state"))?;
                let local = self.local(&current.model)?;
                let available = self.enabled(&local, &current.model, &current.clocks)?;
                let Some(action) = available
                    .iter()
                    .find(|candidate| candidate.identity == *identity)
                else {
                    next.push((chain_probability, states, first_draw, summed));
                    continue;
                };
                for draw in &action.draws {
                    let [post] = draw.posts.as_slice() else {
                        let (_, state) = self
                            .system
                            .state_key(&current.model, fsl_foundation::IdentityLimits::default())
                            .map_err(|_| fault("state-key-encodes"))?;
                        return Err(ProductRefusal::NotMarkov(Box::new(NotMarkov {
                            state,
                            transition: identity.clone(),
                            drawn_transition: draw.transition.clone(),
                            random: draw.random.clone(),
                            post_states: u64::try_from(draw.posts.len())
                                .expect("supported targets have at most 64-bit usize"),
                            post_state_examples: self.not_markov_post_keys(&draw.posts)?,
                        }))
                        .into());
                    };
                    let mut reached = states.clone();
                    reached.push(DState {
                        model: post.model.clone(),
                        clocks: post.clocks.clone(),
                        corner: self.mean_time_post_corner(&current, post)?,
                        deadline: current.deadline,
                        tail: Tail::Running,
                        tied: Vec::new(),
                        residual: current.residual.clone(),
                    });
                    next.push((
                        chain_probability.mul(&draw.probability),
                        reached,
                        first_draw.clone().or_else(|| Some(draw.random.clone())),
                        add_rewards(&summed, &draw.rewards)?,
                    ));
                }
            }
            chains = next;
        }
        let first = ordered
            .first()
            .cloned()
            .ok_or_else(|| fault("race-takes-an-identity"))?;
        for (chain_probability, states, draw, rewards) in chains {
            let reached = states
                .last()
                .cloned()
                .ok_or_else(|| fault("chain-has-a-state"))?;
            let landed: Vec<ModelSimState> = states
                .iter()
                .skip(1)
                .map(|state| state.model.clone())
                .collect();
            let taken = TraceStep {
                action: Some(first.clone()),
                draw: draw.clone(),
                probability: chain_probability.clone(),
            };
            let target = self.arrive(at, reached, elapsed_ticks, &landed, Some(&taken), planned, |key| {
                planned[scope..].iter().any(|edge| {
                    edge.target.key == *key
                        && edge.action.as_ref() == Some(&first)
                        && same_rewards(&edge.rewards, &rewards)
                })
            })?;
            if let Some(merged) = planned[scope..].iter_mut().find(|edge| {
                edge.target.key == target.key
                    && edge.action.as_ref() == Some(&first)
                    && same_rewards(&edge.rewards, &rewards)
            }) {
                merged.probability = merged.probability.add(&chain_probability);
                merged.draw = None;
                merged.step = Some(TraceStep {
                    action: taken.action,
                    draw: None,
                    probability: merged.probability.clone(),
                });
                continue;
            }
            super::observe_edge_construction();
            planned.push(Planned {
                choice: ProductAction::Identity(representative.clone()),
                action: Some(first.clone()),
                draw,
                target,
                probability: chain_probability,
                rewards,
                elapsed_ticks,
                step: Some(taken),
                zero_delay,
            });
        }
        Ok(())
    }

    // -- the finished product --------------------------------------------------

    /// FR-924: find a maximal end component whose *whole scheduler action*
    /// takes zero time and whose positive-probability support remains inside
    /// the candidate. A raw edge SCC is insufficient: it mistakes a leaky
    /// cycle for a closed zero-time component.
    fn zero_delay_components(&self) -> Vec<Vec<usize>> {
        let count = self.nodes.len();
        let product = ProbProduct {
            states: self.nodes.iter().map(|node| node.key.clone()).collect(),
            kind: ProductKind::Mdp,
            edges: self.edges.clone(),
            initial: Vec::new(),
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let mut choices = Vec::with_capacity(count);
        for state in product.ids() {
            let mut groups: Vec<(ProductAction, Vec<&ProbEdge>, bool)> = Vec::new();
            for (edge_index, edge) in self.edges.iter().enumerate() {
                if edge.from != state || edge.probability.is_zero() {
                    continue;
                }
                let zero = self.zero_delay.get(edge_index).copied().unwrap_or(false);
                if let Some((_, edges, all_zero)) = groups
                    .iter_mut()
                    .find(|(action, _, _)| same_action(action, &edge.choice))
                {
                    edges.push(edge);
                    *all_zero &= zero;
                } else {
                    groups.push((edge.choice.clone(), vec![edge], zero));
                }
            }
            choices.push(
                groups
                    .into_iter()
                    .filter(|(_, _, all_zero)| *all_zero)
                    .map(|(_, edges, _)| Choice { edges })
                    .collect(),
            );
        }
        let graph = Graph {
            product: &product,
            choices,
        };
        maximal_end_components_from(&graph, (0..count).collect()).unwrap_or_default()
    }

    /// FR-196 "Idle tail of a timed window monitor", items 2 to 6: the
    /// value of every tail-entry state, by the tail search for the item's own
    /// optimization. The product's states and every search's states count
    /// towards `exact_prob.max_states`; a run over it stops.
    #[implements("FR-196-AC-19")]
    fn window_tails(&self) -> Result<Vec<(ProbStateId, MonitorVerdict)>, ProductRefusal> {
        let formula = self
            .window_formula
            .as_ref()
            .ok_or_else(|| fault("a-window-form-has-its-formula"))?;
        let parts = self.subdivisions;
        let caps: Vec<u64> = self.caps.iter().map(|cap| u64::div_ceil(*cap, parts)).collect();
        let optimization = if self.maximise {
            residual::Optimization::Maximum
        } else {
            residual::Optimization::Minimum
        };
        let limit = u64::try_from(self.max_states).unwrap_or(u64::MAX);
        let stop = || {
            ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::ExactProbMaxStates,
                value: limit,
            })
        };
        let mut count = u64::try_from(self.nodes.len()).unwrap_or(u64::MAX);
        let mut values = Vec::new();
        for (index, node) in self.nodes.iter().enumerate() {
            if node.state.tail != Tail::IdleEntry {
                continue;
            }
            let Some(residual) = &node.state.residual else {
                return Err(fault("a-window-tail-entry-has-a-residual"));
            };
            let model = self.tick_places(&node.state.clocks);
            let letter = |atom: usize, _: &[ClockPlace]| node.truths.get(atom).copied().unwrap_or(false);
            let remaining = limit.checked_sub(count).ok_or_else(stop)?;
            let outcome = residual::tail_value(
                formula,
                &caps,
                &model,
                residual,
                &letter,
                optimization,
                remaining,
            )
            .ok_or_else(|| fault("a-window-tail-state-is-a-region"))?;
            let (value, searched) = match outcome {
                residual::TailOutcome::Decided { value, count, .. } => (value, count),
                residual::TailOutcome::Limit { .. } => return Err(stop()),
            };
            count = count.saturating_add(searched);
            if count > limit {
                return Err(stop());
            }
            let verdict = if value {
                MonitorVerdict::Accept
            } else {
                MonitorVerdict::Reject
            };
            values.push((ProbStateId(index), verdict));
        }
        Ok(values)
    }

    #[implements("FR-924-AC-5")]
    fn finish(
        mut self,
        initial: Vec<(u32, Option<ModelInstance>, ProbStateId)>,
    ) -> Result<ProbProduct, ProductRefusal> {
        for component in self.zero_delay_components() {
            let members: BTreeSet<_> = component.iter().copied().collect();
            let has_exit = component.iter().any(|state| {
                let mut groups: Vec<(&ProductAction, Vec<usize>)> = Vec::new();
                for (edge_index, edge) in self.edges.iter().enumerate() {
                    if edge.from.index() != *state || edge.probability.is_zero() {
                        continue;
                    }
                    if let Some((_, indices)) = groups
                        .iter_mut()
                        .find(|(action, _)| same_action(action, &edge.choice))
                    {
                        indices.push(edge_index);
                    } else {
                        groups.push((&edge.choice, vec![edge_index]));
                    }
                }
                groups.iter().any(|(_, indices)| {
                    !indices.iter().all(|index| {
                        self.zero_delay.get(*index).copied().unwrap_or(false)
                            && members.contains(&self.edges[*index].to.index())
                    })
                })
            });
            if has_exit {
                continue;
            }
            self.time_locked.extend(component);
        }
        if !self.time_locked.is_empty() {
            let locked: BTreeSet<_> = self.time_locked.iter().copied().collect();
            let mut edges = Vec::with_capacity(self.edges.len());
            let mut zero_delay = Vec::with_capacity(self.zero_delay.len());
            for (edge, zero) in self.edges.drain(..).zip(self.zero_delay.drain(..)) {
                if !locked.contains(&edge.from.index()) {
                    edges.push(edge);
                    zero_delay.push(zero);
                }
            }
            self.edges = edges;
            self.zero_delay = zero_delay;
        }
        let measure_limit = match &self.form {
            Form::Elapsed {
                threshold, strict, ..
            } => Some((
                self.bound_units(threshold).map_err(|halt| match halt {
                    Halt::Refusal(refusal) => refusal,
                    Halt::Undefined(_) => fault("elapsed-threshold-scales"),
                })?,
                *strict,
            )),
            _ => None,
        };
        let mut decided: Vec<(ProbStateId, MonitorVerdict)> = self
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(index, node)| match node.key.monitor {
                Some(MonitorState::Deadline { phase, .. }) => match phase {
                    DeadlinePhase::Accept => Some((ProbStateId(index), MonitorVerdict::Accept)),
                    DeadlinePhase::Reject => Some((ProbStateId(index), MonitorVerdict::Reject)),
                    DeadlinePhase::Pending => None,
                },
                // FR-877: a completed or censored measure is decided; it is in
                // the transform's event when `M <= c` (`M < c`) holds.
                Some(MonitorState::Measure { phase, .. }) => {
                    let within = match (phase, node.state.deadline, measure_limit) {
                        (MeasurePhase::Complete, Some(elapsed), Some((limit, strict))) => {
                            if strict {
                                elapsed < limit
                            } else {
                                elapsed <= limit
                            }
                        }
                        (MeasurePhase::Complete | MeasurePhase::Censored, _, _) => false,
                        _ => return None,
                    };
                    Some((
                        ProbStateId(index),
                        if within {
                            MonitorVerdict::Accept
                        } else {
                            MonitorVerdict::Reject
                        },
                    ))
                }
                _ => match node.state.residual.as_ref().and_then(Residual::decided) {
                    Some(true) => Some((ProbStateId(index), MonitorVerdict::Accept)),
                    Some(false) => Some((ProbStateId(index), MonitorVerdict::Reject)),
                    None => None,
                },
            })
            .collect();
        if self.window_formula.is_some() {
            decided.extend(self.window_tails()?);
        }
        // FR-196 item 2: a tail-entry state is valued from its key alone.
        let tail_bound = self.deadline_bound().map_err(|halt| match halt {
            Halt::Refusal(refusal) => refusal,
            Halt::Undefined(_) => fault("deadline-bound-scales"),
        })?;
        for (index, node) in self.nodes.iter().enumerate() {
            let Some(MonitorState::Deadline { kind, phase }) = node.key.monitor else {
                continue;
            };
            if node.state.tail != Tail::IdleEntry {
                continue;
            }
            let reachable = node
                .state
                .deadline
                .zip(tail_bound)
                .is_some_and(|(elapsed, bound)| elapsed <= bound);
            let body = node.truths.last().copied().unwrap_or(false);
            let accepts = super::tail::plain_deadline_tail_accepts(
                kind,
                phase,
                reachable,
                body,
                self.maximise,
            );
            decided.push((
                ProbStateId(index),
                if accepts {
                    MonitorVerdict::Accept
                } else {
                    MonitorVerdict::Reject
                },
            ));
        }
        // A pending event at a state with no move at all (a time-lock) closes
        // as FSpec FR-416 "How claims read a time-lock" reads it: an `always`
        // holds, an `eventually` or `until` is refuted (ADR-026 TD-2 reports
        // the lock; ADR-038 RL-7). A nested formula keeps the rejection.
        for state in &self.time_locked {
            let verdict = match &self.nodes[*state].state.residual {
                // A pending `always` or `release` obligation holds at the
                // lock; a pending `eventually` or `until` one is never met.
                Some(residual) => {
                    if residual::time_lock_value(residual) {
                        MonitorVerdict::Accept
                    } else {
                        MonitorVerdict::Reject
                    }
                }
                None => {
                    let kind = match self.nodes[*state].key.monitor {
                        Some(MonitorState::Deadline { kind, .. }) => Some(kind),
                        _ => None,
                    };
                    LOCKED_RUN_TERMINAL
                        .iter()
                        .find(|(locked, _)| Some(*locked) == kind)
                        .map_or(MonitorVerdict::Reject, |(_, verdict)| *verdict)
                }
            };
            decided.push((ProbStateId(*state), verdict));
        }
        decided.sort_by_key(|(state, _)| state.index());
        decided.dedup_by_key(|(state, _)| state.index());
        let labels = if matches!(self.form, Form::Labels(_) | Form::MeanTime { .. }) {
            self.nodes.iter().map(|node| node.truths.clone()).collect()
        } else {
            Vec::new()
        };
        Ok(ProbProduct {
            states: self.nodes.into_iter().map(|node| node.key).collect(),
            kind: if self.decisions || self.workload.is_none() {
                ProductKind::Mdp
            } else {
                ProductKind::Dtmc
            },
            edges: self.edges,
            initial,
            decided,
            labels,
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        })
    }
}
