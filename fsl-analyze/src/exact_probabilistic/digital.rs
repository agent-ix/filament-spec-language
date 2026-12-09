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

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use crate::model_check::{ProductStateId, RetainedGraph};
use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::task::Workload;
use filament_exact::{
    Cancel, Identifier, Integer, IntegerDecimalBudget, ObjectReference, Quantity, Rational, Value,
    ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{
    same_rewards, Action, ClockValuation, GuardedStep, ModelKeyBudget, ModelKeyError,
    ModelSimState, ModelSystem, NotMarkov, PlaceConstraint, PredicateReading, ScheduledIdentity,
    TimedState, TimedStop, TimedSystem, UndecidedSuccessor, LOCKED_RUN_TERMINAL,
};
use fsl_eval::simulation::StateKey;
use fsl_foundation::walk::{drop_children, fold, Entered, Fold, Kids};
use fsl_replay::{
    ActivationPhase, ClaimClock, ClockPlace, Corner, DigitalClockKey, DigitalDeadlineKey,
    DigitalProductKeyInput, DigitalTail, ModelCheckLimit, ProbabilityProductKey, RegionClock,
    RegionKey, TimedProbabilityForm, TimedProbabilityObjective, TimedProbabilityRoute,
};
use fsl_semantics::check::{
    BinaryTemporal, Bound, BoundedMeasure, CheckedInterval, CheckedPredicate,
    CheckedProbabilisticClaim, ClaimActivation, ClockOp, ConvexPart, Event, FormulaNode, ProbForm,
    ProbScheduler, UnaryTemporal,
};
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::{ToPrimitive, Zero};
use serde_json::{json, Value as JsonValue};

use super::digital_grid;
use super::region::Region;
use super::residual::{self, Residual};
use super::unbounded::{maximal_end_components_from, same_action, Choice, Graph};
use super::window::{
    FractionPhase, FractionRead, FractionWeight, IntervalPhase, Reading, WindowControl,
    WindowMeasure, WindowPayoff, WindowState,
};
use super::{
    DeadlineKind, DeadlinePhase, ExactProbLimits, FreeDelayRow, MeasurePhase, MonitorState,
    MonitorVerdict, PathStep, Pending, ProbBuild, ProbEdge, ProbKey, ProbProduct, ProbStateId,
    ProductAction, ProductKind, ProductRefusal, ProductStop, UndefinedPath, UndefinedRead,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_replay::{ProbabilityDocumentError, ProbabilityKeyAdmission};

mod class_race;
#[path = "elapsed_region.rs"]
pub(crate) mod elapsed_region;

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
#[implements("FR-877-AC-7", "FR-877-AC-8", "FR-877-AC-14", "FR-877-AC-15")]
#[implements("FR-498-AC-3")]
pub(super) fn build<'s, 'a>(
    system: &'s ModelSystem<'a>,
    timed: TimedSystem<'s, 'a>,
    claim: &CheckedProbabilisticClaim,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    decided: Option<bool>,
) -> Result<ProbBuild, ProductRefusal> {
    let built = build_with_starts(
        system,
        timed,
        claim,
        limits,
        cancel,
        decided,
        StartSeed::default(),
    )?;
    // EN-5 does not yet decide a long-run fraction over a timed subject. Its
    // product is walked only so that an undefined read it reaches settles
    // first (FR-196-AC-21); a walk that reaches none is the form's
    // `TimedFormShape` refusal (FR-498-AC-3).
    if matches!(claim.form, ProbForm::LongRunFraction { .. })
        && matches!(built, ProbBuild::Built(_))
    {
        return Err(ProductRefusal::TimedFormShape {
            span: claim.span,
            claim: claim.occurrence().cloned(),
            member: claim.timed_form_member_path(),
        });
    }
    Ok(built)
}

/// The undefined read the lattice walk of an elapsed claim reaches, if any.
/// The probe keeps the symbolic walk's work charge and working-bytes cap, and a
/// stop it hits (cancellation or a limit) is the build's stop, not a miss.
fn lattice_undefined(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    decided: Option<bool>,
) -> Result<Option<ProbBuild>, ProductRefusal> {
    let Ok(timed) = TimedSystem::for_subject(system, &claim.subject) else {
        return Ok(None);
    };
    let Ok(mut builder) = configured(system, timed, claim, limits, cancel, decided) else {
        return Ok(None);
    };
    builder.symbolic_elapsed = false;
    builder.lattice_elapsed = false;
    builder.lattice_probe = true;
    match builder.run() {
        Ok(undefined @ ProbBuild::Undefined(_)) => Ok(Some(undefined)),
        Err(stop @ ProductRefusal::Stopped(_)) => Err(stop),
        _ => Ok(None),
    }
}

/// One `over` instance and its written reference.
type InstanceBinding = (Option<ModelInstance>, Option<ObjectReference>);

/// The caller-supplied roots of one digital product build: the timed states to
/// start from, the instance binding that names the window, and whether the
/// build stops at each first activation.
#[derive(Default)]
pub(super) struct StartSeed {
    pub(super) states: Option<Vec<TimedState>>,
    pub(super) binding: Option<(ModelInstance, ObjectReference)>,
    pub(super) activation_frontier: bool,
}

/// Build the digital product from caller-supplied timed roots. The on-each
/// route uses this only after its activation-prefix graph has identified a
/// first activating timed state; the ordinary origin route always calls
/// [`build`] and retains the source's complete initial set.
#[implements("FR-204-AC-57")]
pub(super) fn build_with_starts<'s, 'a>(
    system: &'s ModelSystem<'a>,
    timed: TimedSystem<'s, 'a>,
    claim: &CheckedProbabilisticClaim,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    decided: Option<bool>,
    seed: StartSeed,
) -> Result<ProbBuild, ProductRefusal> {
    let activation_frontier = seed.activation_frontier;
    let builder = configured_with_starts(system, timed, claim, limits, cancel, decided, seed)?;
    if activation_frontier {
        return builder.run_activation_frontier();
    }
    if builder.symbolic_elapsed {
        // The symbolic walk refuses a clock-carrying subject as a form shape,
        // but an undefined read the lattice walk reaches settles first
        // (FR-202-AC-24, FR-196-AC-13).
        return match builder.run_symbolic().map(|(built, _)| built) {
            Err(shape @ ProductRefusal::TimedFormShape { .. }) => {
                match lattice_undefined(system, claim, limits, cancel, decided)? {
                    Some(undefined) => Ok(undefined),
                    None => Err(shape),
                }
            }
            other => other,
        };
    }
    builder.run()
}

/// What [`probe_window_keys`] read: the two production key paths on one
/// window state whose residual is `depth` levels deep.
#[cfg(feature = "test-support")]
#[derive(Debug)]
pub struct WindowKeyProbe {
    /// `Builder::check_window_key` on the state.
    pub window_check: Result<(), ProductRefusal>,
    /// `Builder::certificate_key` on the state: the key bytes.
    pub key: Result<Vec<u8>, ProductRefusal>,
    /// The bytes of the residual's `["window", residual]` monitor member,
    /// written from `encode_bytes`; the key holds them when it is written.
    pub member: Vec<u8>,
}

/// Key the first initial state of a window claim with a residual `depth`
/// levels deep (`sorted`: in normal form; otherwise a refused member) through
/// the builder's own `check_window_key` and `certificate_key`, so a test can
/// run both on a small stack. The claim's formula must be
/// `always[..] eventually[..]` (occurrences 0 and 1).
#[cfg(feature = "test-support")]
pub(super) fn probe_window_keys<'s, 'a>(
    system: &'s ModelSystem<'a>,
    timed: TimedSystem<'s, 'a>,
    claim: &CheckedProbabilisticClaim,
    limits: &ExactProbLimits,
    cancel: &'s Cancel,
    depth: usize,
    sorted: bool,
) -> Result<WindowKeyProbe, ProductRefusal> {
    let builder = configured(system, timed, claim, limits, cancel, None)?;
    let into_refusal = |halt: Halt| match halt {
        Halt::Refusal(refusal) => refusal,
        Halt::Undefined(_) => fault("a-key-probe-reads-no-undefined-atom"),
    };
    let initial = builder
        .timed
        .initial()
        .map_err(ProductRefusal::Expansion)?
        .into_iter()
        .next()
        .ok_or_else(|| fault("a-key-probe-has-an-initial-state"))?;
    let residual = residual::pending_chain(depth, sorted);
    let member = residual::monitor_key_bytes(&residual);
    let state = DState {
        model: initial.discrete().clone(),
        activation: matches!(builder.claim.activation, ClaimActivation::Each { .. })
            .then_some(ActivationPhase::Waiting),
        clocks: builder.digital(initial.clocks()).map_err(into_refusal)?,
        corner: None,
        deadline: None,
        tail: Tail::Running,
        tied: Vec::new(),
        residual: Some(residual),
        window: None,
    };
    let window_check = builder.check_window_key(&state, &[]).map_err(into_refusal);
    let key = builder
        .certificate_key(&state, 0, None, None)
        .map(|key| key.as_bytes().to_vec())
        .map_err(into_refusal);
    Ok(WindowKeyProbe {
        window_check,
        key,
        member,
    })
}

#[implements(
    "FR-877-AC-7",
    "FR-877-AC-8",
    "FR-877-AC-10",
    "FR-877-AC-14",
    "FR-877-AC-15",
    "FR-877-AC-16",
    "FR-877-AC-17",
    "FR-875-AC-11"
)]
fn configured<'s, 'a, 'c>(
    system: &'s ModelSystem<'a>,
    timed: TimedSystem<'s, 'a>,
    claim: &'c CheckedProbabilisticClaim,
    limits: &ExactProbLimits,
    cancel: &'s Cancel,
    decided: Option<bool>,
) -> Result<Builder<'s, 'a, 'c>, ProductRefusal> {
    configured_with_starts(
        system,
        timed,
        claim,
        limits,
        cancel,
        decided,
        StartSeed::default(),
    )
}

#[implements(
    "FR-877-AC-7",
    "FR-877-AC-8",
    "FR-877-AC-10",
    "FR-877-AC-14",
    "FR-877-AC-15",
    "FR-877-AC-16",
    "FR-877-AC-17",
    "FR-204-AC-57"
)]
fn configured_with_starts<'s, 'a, 'c>(
    system: &'s ModelSystem<'a>,
    timed: TimedSystem<'s, 'a>,
    claim: &'c CheckedProbabilisticClaim,
    limits: &ExactProbLimits,
    cancel: &'s Cancel,
    decided: Option<bool>,
    seed: StartSeed,
) -> Result<Builder<'s, 'a, 'c>, ProductRefusal> {
    let StartSeed {
        states: start_states,
        binding: binding_override,
        activation_frontier,
    } = seed;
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
    let window_reward = window_reward(system, claim, &form)?;
    // The route the caller read once, with its one time-lock search (a stop of
    // which is the caller's stop); a build with no such reading takes the
    // strict reading and runs no search.
    let region = decided.unwrap_or_else(|| region_route(&timed, claim));
    let symbolic_elapsed = symbolic_elapsed_claim(system, claim);
    if symbolic_elapsed && timed.carries_clocks() {
        return Err(ProductRefusal::TimedFormShape {
            span: claim.span,
            claim: claim.occurrence().cloned(),
            member: claim.timed_form_member_path(),
        });
    }
    let lattice_elapsed = symbolic_elapsed && super::route::every_delay_given(system, claim);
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
    let caps = caps_of(&timed, &form, &scale)?;
    if region || symbolic_elapsed || window.is_some() {
        region_preflight(limits, &timed, &form, base_scale, subdivisions, &caps)?;
    }
    // One timed-window instance is built from a caller-supplied binding (the
    // `on each` variable names it); the activation frontier reads every
    // instance's prefix; any other claim reads its `over` instances.
    let instance_bindings =
        |value_type: &ValueType| -> Result<Vec<InstanceBinding>, ProductRefusal> {
            let ValueType::Reference(object) = value_type else {
                return Err(fault("on-each-window-instance-is-an-object-type"));
            };
            system
                .claim_bindings(value_type)
                .map_err(ProductRefusal::NotSimulated)?
                .into_instances()
                .into_iter()
                .map(|instance| {
                    let reference = system
                        .written_reference(object.clone(), &instance)
                        .map_err(ProductRefusal::Internal)?;
                    Ok((Some(instance), Some(reference)))
                })
                .collect::<Result<Vec<_>, ProductRefusal>>()
        };
    let window_instance = binding_override.is_some()
        || (activation_frontier
            && matches!(
                (&claim.activation, &claim.over),
                (ClaimActivation::Each { .. }, None)
            ));
    let over_bindings = if let Some((instance, reference)) = binding_override {
        vec![(Some(instance), Some(reference))]
    } else if let (ClaimActivation::Each { value_type, .. }, None, true) =
        (&claim.activation, &claim.over, activation_frontier)
    {
        instance_bindings(value_type)?
    } else {
        match &claim.over {
            None => vec![(None, None)],
            Some(over) => {
                // FR-125-AC-13: the empty claim (no initial state, no instance)
                // is settled by the caller before this build reads a product,
                // so only the instances of a non-empty claim are read here.
                instance_bindings(&over.value_type)?
            }
        }
    };
    let each_bindings = match &claim.activation {
        _ if window_instance => vec![None],
        fsl_semantics::check::ClaimActivation::Each { value_type, .. } => {
            let ValueType::Reference(object) = &**value_type else {
                return Err(fault("on-each-activation-is-an-object-type"));
            };
            system
                .claim_bindings(value_type)
                .map_err(ProductRefusal::NotSimulated)?
                .into_instances()
                .into_iter()
                .map(|instance| {
                    let reference = system
                        .written_reference(object.clone(), &instance)
                        .map_err(ProductRefusal::Internal)?;
                    Ok(Some((instance, reference)))
                })
                .collect::<Result<Vec<_>, ProductRefusal>>()?
        }
        fsl_semantics::check::ClaimActivation::Origin => vec![None],
    };
    let bindings = over_bindings
        .into_iter()
        .flat_map(|(instance, reference)| {
            each_bindings
                .iter()
                .cloned()
                .map(move |each| ProductBinding {
                    instance: instance.clone(),
                    reference: reference.clone(),
                    each: each.as_ref().map(|(_, reference)| reference.clone()),
                    activation_binding: each.map(|(instance, _)| instance),
                })
        })
        .collect();
    // A plain deadline form on the region route takes the symbolic tail
    // (FR-196 item 1): one `EnterIdleTail` move to a decided entry state.
    let plain_tail = subdivisions > 1 && plain_form(&form);
    let maximise = matches!(
        &claim.form,
        ProbForm::Probability { bound, .. } if super::tail::maximises(bound)
    );
    let builder = Builder {
        claim,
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
        locals: SourceMap::new(false),
        nodes: DigitalNodes::new(),
        index: SourceMap::new(false),
        pending_keys: SourceSet::new(false),
        readings: BTreeMap::new(),
        edges: Vec::new(),
        zero_delay: Vec::new(),
        queue: VecDeque::new(),
        decisions: false,
        time_locked: Vec::new(),
        window_reward,
        step_weights: None,
        race_residual: None,
        partial: false,
        omitted: Vec::new(),
        observed_goals: Vec::new(),
        start_states,
        activation_frontier,
        symbolic_elapsed,
        lattice_elapsed,
        lattice_probe: false,
        source_mode: false,
        source_graph: None,
        working_bytes: Some(Rc::new(Cell::new(0))),
        caller_admission: None,
        source_clock_identities: Vec::new(),
        max_working_bytes: limits.document.storage_bytes,
        largest_key_bytes: 0,
    };
    Ok(builder)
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

impl Drop for WindowShape {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |shape, out| {
            let mut take = |child: &mut Box<Self>| {
                out.push(std::mem::replace(&mut **child, Self::Constant(false)));
            };
            match shape {
                Self::Constant(_) | Self::Atom(_) => {}
                Self::Not(operand) | Self::Eventually(_, operand) | Self::Always(_, operand) => {
                    take(operand);
                }
                Self::And(left, right)
                | Self::Or(left, right)
                | Self::Implies(left, right)
                | Self::Until(_, left, right)
                | Self::Release(_, left, right) => {
                    take(left);
                    take(right);
                }
            }
        });
    }
}

impl WindowShape {
    /// Every interval end, for the scale, in pre-order: an operator's ends,
    /// then its left operand's, then its right one's. The operands wait on an
    /// explicit stack, so a shape of any depth is read in constant native
    /// stack.
    fn constants<'s>(&'s self, found: &mut Vec<&'s Rational>) {
        let mut pending = vec![self];
        while let Some(shape) = pending.pop() {
            match shape {
                Self::Constant(_) | Self::Atom(_) => {}
                Self::Not(operand) => pending.push(operand),
                Self::And(left, right) | Self::Or(left, right) | Self::Implies(left, right) => {
                    pending.extend([&**right, &**left]);
                }
                Self::Eventually(bounds, operand) | Self::Always(bounds, operand) => {
                    found.extend([&bounds.lower, &bounds.upper]);
                    pending.push(operand);
                }
                Self::Until(bounds, left, right) | Self::Release(bounds, left, right) => {
                    found.extend([&bounds.lower, &bounds.upper]);
                    pending.extend([&**right, &**left]);
                }
            }
        }
    }

    /// The window monitor's source formula, each interval end in units of
    /// `scale` (FR-196 "Timed window monitor key": scaled units); `None`
    /// when an end is not a whole number of units.
    #[implements("FR-204-AC-21")]
    fn source(&self, scale: u64) -> Option<residual::Source> {
        fold(
            &mut ShapeSource {
                scale,
                shapes: std::marker::PhantomData,
            },
            self,
        )
        .ok()
    }
}

/// [`WindowShape::source`] on an explicit heap stack, so a shape of any
/// depth is written in constant native stack. An end that does not scale is
/// the walk's error, as `None` was the recursive body's.
struct ShapeSource<'s> {
    scale: u64,
    shapes: std::marker::PhantomData<&'s WindowShape>,
}

/// The operator [`ShapeSource`] builds over its operands' sources.
enum SourceOp {
    Not,
    And,
    Or,
    Implies,
    Eventually(residual::Window),
    Always(residual::Window),
    Until(residual::Window),
    /// `p release q` as `not ((not p) until (not q))`.
    Release(residual::Window),
}

impl ShapeSource<'_> {
    fn window(&self, bounds: &Bounds) -> Result<residual::Window, ()> {
        Ok(residual::Window {
            lower: units(&bounds.lower, self.scale).ok_or(())?,
            lower_closed: bounds.lower_closed,
            upper: units(&bounds.upper, self.scale).ok_or(())?,
            upper_closed: bounds.upper_closed,
        })
    }
}

impl<'s> Fold for ShapeSource<'s> {
    type Node = &'s WindowShape;
    type Frame = SourceOp;
    type Out = residual::Source;
    type Err = ();

    fn enter(
        &mut self,
        shape: &'s WindowShape,
        kids: &mut Kids<'_, '_, &'s WindowShape>,
    ) -> Result<Entered<SourceOp, residual::Source>, ()> {
        let op = match shape {
            WindowShape::Constant(value) => {
                return Ok(Entered::Done(residual::Source::Constant(*value)))
            }
            // The predicates EN-5 reads at a position read no clock.
            WindowShape::Atom(atom) => {
                return Ok(Entered::Done(residual::Source::Atom {
                    atom: *atom,
                    clocked: false,
                }))
            }
            WindowShape::Not(operand) => {
                kids.push(operand);
                SourceOp::Not
            }
            WindowShape::And(left, right) => {
                kids.extend([&**left, &**right]);
                SourceOp::And
            }
            WindowShape::Or(left, right) => {
                kids.extend([&**left, &**right]);
                SourceOp::Or
            }
            WindowShape::Implies(left, right) => {
                kids.extend([&**left, &**right]);
                SourceOp::Implies
            }
            WindowShape::Eventually(bounds, operand) => {
                let window = self.window(bounds)?;
                kids.push(operand);
                SourceOp::Eventually(window)
            }
            WindowShape::Always(bounds, operand) => {
                let window = self.window(bounds)?;
                kids.push(operand);
                SourceOp::Always(window)
            }
            WindowShape::Until(bounds, left, right) => {
                let window = self.window(bounds)?;
                kids.extend([&**left, &**right]);
                SourceOp::Until(window)
            }
            WindowShape::Release(bounds, left, right) => {
                let window = self.window(bounds)?;
                kids.extend([&**left, &**right]);
                SourceOp::Release(window)
            }
        };
        Ok(Entered::Open(op))
    }

    fn exit(
        &mut self,
        op: SourceOp,
        kids: &mut [residual::Source],
    ) -> Result<residual::Source, ()> {
        let mut kids = kids
            .iter_mut()
            .map(|kid| Box::new(std::mem::replace(kid, residual::Source::Constant(false))));
        let mut next = || kids.next().ok_or(());
        Ok(match op {
            SourceOp::Not => residual::Source::Not(next()?),
            SourceOp::And => residual::Source::And(next()?, next()?),
            SourceOp::Or => residual::Source::Or(next()?, next()?),
            SourceOp::Implies => residual::Source::Implies(next()?, next()?),
            SourceOp::Eventually(window) => residual::Source::Eventually(window, next()?),
            SourceOp::Always(window) => residual::Source::Always(window, next()?),
            SourceOp::Until(window) => residual::Source::Until(window, next()?, next()?),
            SourceOp::Release(window) => {
                let left = residual::Source::Not(next()?);
                let right = residual::Source::Not(next()?);
                residual::Source::Not(Box::new(residual::Source::Until(
                    window,
                    Box::new(left),
                    Box::new(right),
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
        /// An event comparison's direction; absent for the quantile transform.
        event_at_least: Option<bool>,
        /// The window `W` in the model's time unit.
        window: Rational,
        reads: Vec<(UndefinedRead, &'c CheckedPredicate)>,
    },
    /// An unbounded reachability form: its predicates label the states.
    Labels(Vec<(UndefinedRead, &'c CheckedPredicate)>),
    /// FR-204 "Time-window measures": a `steps` or `accumulate` measure
    /// within a time horizon, or a reward-weighted fraction over `[0, h]`,
    /// read `on origin` against the window clock in the deadline slot.
    Window(Box<WindowForm<'c>>),
}

/// The measure, horizon, reads and reward of [`Form::Window`]: `A` then `B`
/// of a `steps` or `accumulate` measure, or a fraction's `P`.
struct WindowForm<'c> {
    measure: WindowMeasure,
    horizon: WindowHorizon,
    reads: Vec<(UndefinedRead, &'c CheckedPredicate)>,
    reward: Option<Identifier>,
    /// Whether this window begins at an instance activation rather than the
    /// source origin.
    on_each: bool,
    /// `mean of (fraction ...)`: terminal values, not an event.
    mean: bool,
    /// A timed measure quantile consumes the same amount and activation
    /// control as its comparison form, but the caller pays its quantile
    /// transform from the accumulator.
    quantile: bool,
}

#[derive(Clone, Debug)]
enum WindowHorizon {
    Elapsed(Rational),
    Positions(u64),
}

impl WindowHorizon {
    fn units(&self, scale: u64) -> Option<u64> {
        match self {
            Self::Elapsed(horizon) => units(horizon, scale),
            Self::Positions(horizon) => Some(*horizon),
        }
    }

    fn elapsed(&self) -> Option<&Rational> {
        match self {
            Self::Elapsed(horizon) => Some(horizon),
            Self::Positions(_) => None,
        }
    }

    fn positions(&self) -> bool {
        matches!(self, Self::Positions(_))
    }
}

impl WindowForm<'_> {
    fn remaining(&self, clock: u64) -> u64 {
        if self.horizon.positions() {
            let remaining = match &self.horizon {
                WindowHorizon::Positions(horizon) => horizon.saturating_sub(clock),
                WindowHorizon::Elapsed(_) => 0,
            };
            if matches!(self.measure, WindowMeasure::Fraction { .. })
                && matches!(&self.horizon, WindowHorizon::Positions(horizon) if clock <= *horizon)
            {
                remaining.saturating_add(1)
            } else {
                remaining
            }
        } else {
            0
        }
    }

    /// The reading at a position from the form's truths.
    fn reading(&self, truths: &[bool]) -> Reading {
        let at = |index: usize| truths.get(index).copied().unwrap_or(false);
        match self.measure {
            WindowMeasure::Fraction { .. } => Reading {
                holds: at(0),
                ..Reading::default()
            },
            WindowMeasure::Steps { .. } | WindowMeasure::Accumulate { .. } => Reading {
                from: at(0),
                until: at(1),
                holds: false,
            },
        }
    }

    /// The reward of one step for the measure; 0 for `steps` and for a
    /// reward the step does not carry.
    fn step_reward(&self, rewards: &[(Identifier, Value)]) -> Step<Rational> {
        let Some(name) = &self.reward else {
            return Ok(zero());
        };
        match rewards.iter().find(|(reward, _)| reward == name) {
            None => Ok(zero()),
            Some((_, Value::Integer(value))) => Ok(Rational::from_integer(value.clone())),
            Some((_, Value::Quantity(value))) => Ok(value.magnitude().clone()),
            Some(_) => Err(fault("a-reward-is-an-integer-or-a-quantity").into()),
        }
    }
}

/// The time-window measure `claim` states, `None` for any other claim.
#[implements("FR-875-AC-11")]
#[implements("FR-204-AC-55", "FR-204-AC-56")]
#[implements("FR-204-AC-59")]
fn window_form<'c>(claim: &'c CheckedProbabilisticClaim) -> Option<WindowForm<'c>> {
    use fsl_semantics::check::{ClaimActivation, Weighting};
    let timed_profile =
        fsl_semantics::check::TemporalProfile::from_identity(claim.profile.identity())
            == Some(fsl_semantics::check::TemporalProfile::Timed);
    // Every activation is read: an `on each` window starts per instance at
    // its first activating position (FR-875-AC-11).
    let weighted = |fraction: &'_ fsl_semantics::check::FractionMeasure| match (
        &fraction.weight,
        &fraction.timed_window,
    ) {
        (Some(Weighting::Reward(name)), Some(h)) => {
            Some((Some(name.clone()), h.clone(), FractionWeight::Reward))
        }
        (Some(Weighting::Delay), Some(h)) => Some((None, h.clone(), FractionWeight::Delay)),
        _ => None,
    };
    let interval = |from: &'c CheckedPredicate, until: &'c CheckedPredicate| {
        vec![
            (UndefinedRead::Predicate(super::PredicateRole::From), from),
            (UndefinedRead::Predicate(super::PredicateRole::Until), until),
        ]
    };
    match &claim.form {
        ProbForm::Probability {
            event: Event::Compare { measure, bound },
            ..
        } => match measure {
            BoundedMeasure::Steps {
                from,
                until,
                within,
                timed_within: None,
            } if timed_profile => Some(WindowForm {
                on_each: matches!(claim.activation, ClaimActivation::Each { .. }),
                measure: WindowMeasure::Steps {
                    bound: bound.clone(),
                },
                horizon: WindowHorizon::Positions(*within),
                reads: interval(from.as_ref(), until.as_ref()),
                reward: None,
                mean: false,
                quantile: false,
            }),
            BoundedMeasure::Accumulate {
                reward,
                from,
                until,
                within,
                timed_within: None,
            } if timed_profile => Some(WindowForm {
                on_each: matches!(claim.activation, ClaimActivation::Each { .. }),
                measure: WindowMeasure::Accumulate {
                    bound: bound.clone(),
                },
                horizon: WindowHorizon::Positions(*within),
                reads: interval(from.as_ref(), until.as_ref()),
                reward: Some(reward.clone()),
                mean: false,
                quantile: false,
            }),
            BoundedMeasure::Steps {
                from,
                until,
                timed_within: Some(h),
                ..
            } => Some(WindowForm {
                measure: WindowMeasure::Steps {
                    bound: bound.clone(),
                },
                horizon: WindowHorizon::Elapsed(h.clone()),
                reads: interval(from.as_ref(), until.as_ref()),
                reward: None,
                on_each: matches!(claim.activation, ClaimActivation::Each { .. }),
                mean: false,
                quantile: false,
            }),
            BoundedMeasure::Accumulate {
                reward,
                from,
                until,
                timed_within: Some(h),
                ..
            } => Some(WindowForm {
                measure: WindowMeasure::Accumulate {
                    bound: bound.clone(),
                },
                horizon: WindowHorizon::Elapsed(h.clone()),
                reads: interval(from.as_ref(), until.as_ref()),
                reward: Some(reward.clone()),
                on_each: matches!(claim.activation, ClaimActivation::Each { .. }),
                mean: false,
                quantile: false,
            }),
            BoundedMeasure::Fraction(fraction) => {
                let (name, horizon, weight) = match weighted(fraction) {
                    Some((name, h, weight)) => (name, WindowHorizon::Elapsed(h), weight),
                    None if timed_profile && fraction.timed_window.is_none() => (
                        Some(fraction.weight.as_ref()?.reward()?.clone()),
                        WindowHorizon::Positions(fraction.window),
                        FractionWeight::Reward,
                    ),
                    None => return None,
                };
                Some(WindowForm {
                    measure: WindowMeasure::Fraction {
                        weight,
                        read: FractionRead::Compare(bound.clone()),
                    },
                    horizon,
                    reads: vec![(
                        UndefinedRead::Predicate(super::PredicateRole::Target),
                        &fraction.predicate,
                    )],
                    reward: name,
                    on_each: matches!(claim.activation, ClaimActivation::Each { .. }),
                    mean: false,
                    quantile: false,
                })
            }
            _ => None,
        },
        ProbForm::MeanOfFraction { fraction, .. } => {
            let (name, horizon, weight) = match weighted(fraction) {
                Some((name, h, weight)) => (name, WindowHorizon::Elapsed(h), weight),
                None if timed_profile && fraction.timed_window.is_none() => (
                    Some(fraction.weight.as_ref()?.reward()?.clone()),
                    WindowHorizon::Positions(fraction.window),
                    FractionWeight::Reward,
                ),
                None => return None,
            };
            Some(WindowForm {
                measure: WindowMeasure::Fraction {
                    weight,
                    read: FractionRead::Mean,
                },
                horizon,
                reads: vec![(
                    UndefinedRead::Predicate(super::PredicateRole::Target),
                    &fraction.predicate,
                )],
                reward: name,
                on_each: matches!(claim.activation, ClaimActivation::Each { .. }),
                mean: true,
                quantile: false,
            })
        }
        ProbForm::Quantile {
            measure:
                BoundedMeasure::Steps {
                    from,
                    until,
                    within,
                    timed_within: None,
                },
            threshold,
            ..
        } if timed_profile => Some(WindowForm {
            on_each: matches!(claim.activation, ClaimActivation::Each { .. }),
            measure: WindowMeasure::Steps {
                bound: threshold.clone(),
            },
            horizon: WindowHorizon::Positions(*within),
            reads: interval(from.as_ref(), until.as_ref()),
            reward: None,
            mean: false,
            quantile: true,
        }),
        ProbForm::Quantile {
            measure:
                BoundedMeasure::Steps {
                    from,
                    until,
                    timed_within: Some(h),
                    ..
                },
            threshold: threshold @ (Bound::AtMost(_) | Bound::AtLeast(_)),
            ..
        } => Some(WindowForm {
            on_each: matches!(claim.activation, ClaimActivation::Each { .. }),
            measure: WindowMeasure::Steps {
                bound: threshold.clone(),
            },
            horizon: WindowHorizon::Elapsed(h.clone()),
            reads: interval(from.as_ref(), until.as_ref()),
            reward: None,
            mean: false,
            quantile: true,
        }),
        ProbForm::Quantile {
            measure:
                BoundedMeasure::Accumulate {
                    reward,
                    from,
                    until,
                    within,
                    timed_within: None,
                },
            threshold,
            ..
        } if timed_profile => Some(WindowForm {
            on_each: matches!(claim.activation, ClaimActivation::Each { .. }),
            measure: WindowMeasure::Accumulate {
                bound: threshold.clone(),
            },
            horizon: WindowHorizon::Positions(*within),
            reads: interval(from.as_ref(), until.as_ref()),
            reward: Some(reward.clone()),
            mean: false,
            quantile: true,
        }),
        ProbForm::Quantile {
            measure:
                BoundedMeasure::Accumulate {
                    reward,
                    from,
                    until,
                    timed_within: Some(h),
                    ..
                },
            threshold,
            ..
        } => Some(WindowForm {
            on_each: matches!(claim.activation, ClaimActivation::Each { .. }),
            measure: WindowMeasure::Accumulate {
                bound: threshold.clone(),
            },
            horizon: WindowHorizon::Elapsed(h.clone()),
            reads: interval(from.as_ref(), until.as_ref()),
            reward: Some(reward.clone()),
            mean: false,
            quantile: true,
        }),
        _ => None,
    }
}

/// Whether `claim` is a time-window measure this route decides.
pub(crate) fn is_window_claim(claim: &CheckedProbabilisticClaim) -> bool {
    window_form(claim).is_some_and(|form| !form.quantile)
}

/// Whether `claim` is a `mean of (fraction ...)` time-window measure.
pub(crate) fn is_window_mean(claim: &CheckedProbabilisticClaim) -> bool {
    window_form(claim).is_some_and(|form| form.mean)
}

/// Whether `claim` is an activation-conditioned quantile over a timed window.
pub(crate) fn is_window_quantile(claim: &CheckedProbabilisticClaim) -> bool {
    window_form(claim).is_some_and(|form| form.quantile)
}

/// The FR-196 monitor control of a window state.
fn window_monitor(control: &WindowControl, remaining: u64) -> MonitorState {
    match control {
        WindowControl::Interval { phase, .. } => MonitorState::Measure {
            remaining,
            phase: match phase {
                IntervalPhase::Inactive => MeasurePhase::Inactive,
                IntervalPhase::Active => MeasurePhase::Active,
                IntervalPhase::Complete => MeasurePhase::Complete,
                IntervalPhase::Censored => MeasurePhase::Censored,
                IntervalPhase::Unactivated => MeasurePhase::Unactivated,
            },
        },
        WindowControl::Fraction { phase, .. } => MonitorState::Fraction {
            remaining: remaining.max(u64::from(*phase == FractionPhase::Collecting)),
        },
    }
}

fn decimal(value: &Integer) -> String {
    value.as_big().to_string()
}

fn rational_json(value: &Rational) -> JsonValue {
    json!([decimal(value.numerator()), decimal(value.denominator())])
}

/// FR-920's monitor and accumulator members of a window state, `reward`
/// being FR-196's `[model, name]` and unit of the measure's reward.
#[implements("FR-196-AC-32", "FR-920-AC-15")]
fn window_members(
    control: &WindowControl,
    measure: &WindowMeasure,
    reward: Option<&(JsonValue, JsonValue)>,
    remaining: Option<u64>,
) -> Result<(JsonValue, JsonValue), ProductRefusal> {
    let above = || json!(["above-bound"]);
    match control {
        WindowControl::Fraction {
            phase,
            weighted,
            total,
            ..
        } => {
            let monitor = json!([
                "fraction",
                remaining.map_or(JsonValue::Null, JsonValue::from),
                match phase {
                    FractionPhase::Collecting => "collecting",
                    FractionPhase::Complete => "complete",
                }
            ]);
            if matches!(
                measure,
                WindowMeasure::Fraction {
                    weight: FractionWeight::Delay,
                    ..
                }
            ) {
                // The native C1 overload streams the borrowed duration sums.
                return Ok((monitor, JsonValue::Null));
            }
            let (reward, unit) = reward.ok_or_else(|| fault("window-fraction-has-a-reward"))?;
            Ok((
                monitor,
                json!([
                    "weighted-fraction",
                    reward,
                    unit,
                    rational_json(weighted),
                    rational_json(total)
                ]),
            ))
        }
        WindowControl::Interval { phase, amount } => {
            let name = match phase {
                IntervalPhase::Inactive => "inactive",
                IntervalPhase::Active => "active",
                IntervalPhase::Complete => "complete",
                IntervalPhase::Censored => "censored",
                IntervalPhase::Unactivated => "unactivated",
            };
            let activated = !matches!(phase, IntervalPhase::Inactive | IntervalPhase::Unactivated);
            let accumulator = match measure {
                WindowMeasure::Steps { .. } => json!([
                    "steps",
                    activated,
                    match amount {
                        super::window::Amount::Exact(value) => json!(decimal(value.numerator())),
                        super::window::Amount::AboveBound => above(),
                    }
                ]),
                WindowMeasure::Accumulate { .. } => {
                    let (reward, unit) =
                        reward.ok_or_else(|| fault("window-accumulate-has-a-reward"))?;
                    json!([
                        "reward",
                        activated,
                        reward,
                        unit,
                        match amount {
                            super::window::Amount::Exact(value) => rational_json(value),
                            super::window::Amount::AboveBound => above(),
                        }
                    ])
                }
                WindowMeasure::Fraction { .. } => {
                    return Err(fault("window-interval-control-is-no-fraction"));
                }
            };
            Ok((json!(["measure", null, name]), accumulator))
        }
    }
}

/// FR-196's reward descriptor of the window measure's reward, derived here
/// from the checked subject: `[model, name]` and its unit.
fn window_reward(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    form: &Form<'_>,
) -> Result<Option<(JsonValue, JsonValue)>, ProductRefusal> {
    let Form::Window(window) = form else {
        return Ok(None);
    };
    let Some(name) = &window.reward else {
        return Ok(None);
    };
    let declared = system
        .input()
        .probabilistic
        .rewards()
        .iter()
        .find(|reward| {
            reward.name() == name.as_str()
                && claim
                    .subject
                    .owns_operation(reward.operation().model(), reward.operation().key())
        })
        .ok_or_else(|| fault("window-reward-is-declared"))?;
    let unit = match declared.value_type() {
        ValueType::Integer | ValueType::Int(_) => JsonValue::Null,
        ValueType::Quantity(unit) => {
            let node = unit
                .declared_key()
                .ok_or_else(|| ProductRefusal::TimedFormShape {
                    span: claim.span,
                    claim: claim.occurrence().cloned(),
                    member: claim.timed_form_member_path(),
                })?;
            json!([
                "declared",
                fsl_foundation::node_wire::node_key_to_json(node)
                    .map_err(|_| fault("window-reward-unit-encodes"))?
            ])
        }
        _ => return Err(fault("a-reward-is-an-integer-or-a-quantity")),
    };
    let model = system
        .source_package()
        .ok_or_else(|| fault("window-subject-has-a-package"))?
        .graph()
        .model_roots()
        .find(|(selection, _)| **selection == claim.subject.package)
        .map(|(_, node)| node)
        .ok_or_else(|| fault("window-model-is-a-root"))?;
    let model = fsl_foundation::node_wire::node_key_to_json(&model)
        .map_err(|_| fault("window-model-encodes"))?;
    Ok(Some((json!([model, name.as_str()]), unit)))
}

impl<'c> Form<'c> {
    #[implements("FR-204-AC-21")]
    #[implements("FR-498-AC-3")]
    #[implements("FR-204-AC-58")]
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
        if let Some(window) = window_form(claim) {
            return Ok(Self::Window(Box::new(window)));
        }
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
                let plain = |interval: &filament_semantic_value::bound::TimedInterval| {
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
                        bound: bound.clone(),
                        reads: atoms
                            .into_iter()
                            .map(|(id, predicate)| (UndefinedRead::Atom(id), predicate))
                            .collect(),
                    });
                }
                // Every other form rooted at an interval operator, or at an
                // `and`, `or`, `not` or `implies` that the route admitted as a
                // combination of windows, is a window formula; a root that is not one has no
                // timed reading here.
                if !matches!(
                    root,
                    FormulaNode::And(..)
                        | FormulaNode::Or(..)
                        | FormulaNode::Not(..)
                        | FormulaNode::Implies(..)
                        | FormulaNode::Unary {
                            operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
                            interval: Some(CheckedInterval::Timed(_)),
                            ..
                        }
                        | FormulaNode::Binary {
                            operator: BinaryTemporal::Until | BinaryTemporal::Release,
                            interval: Some(CheckedInterval::Timed(_)),
                            ..
                        }
                ) {
                    return Err(shape_at(&[root_at]));
                }
                let mut reads = Vec::new();
                let condition = |at: usize| formula.condition(at);
                let shape = window_shape(nodes, condition, root_at, &mut reads)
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
                event_at_least: None,
                window: within.clone(),
                reads: vec![
                    (UndefinedRead::Predicate(super::PredicateRole::From), from),
                    (UndefinedRead::Predicate(super::PredicateRole::Until), until),
                ],
            }),
            ProbForm::Probability {
                event:
                    Event::Compare {
                        measure:
                            BoundedMeasure::Elapsed {
                                from,
                                until,
                                within,
                                ..
                            },
                        bound,
                    },
                ..
            } => Ok(Self::Elapsed {
                threshold: match bound {
                    fsl_semantics::check::Bound::AtLeast(value)
                    | fsl_semantics::check::Bound::AtMost(value) => value.clone(),
                },
                strict: false,
                event_at_least: Some(matches!(bound, fsl_semantics::check::Bound::AtLeast(_))),
                window: within.clone(),
                reads: vec![
                    (UndefinedRead::Predicate(super::PredicateRole::From), from),
                    (UndefinedRead::Predicate(super::PredicateRole::Until), until),
                ],
            }),
            ProbForm::Reach { .. } | ProbForm::ExpectedReward { .. } => {
                let (plan, reads) = super::plan::Plan::of(
                    claim,
                    1,
                    filament_exact::Meter::new(fsl_replay::spine::default_accounting(u64::MAX)),
                )
                .map_err(|_| shape())?;
                drop(plan);
                Ok(Self::Labels(reads))
            }
            ProbForm::LongRunFraction { predicate, .. } => Ok(Self::Labels(vec![(
                UndefinedRead::Predicate(super::PredicateRole::Target),
                predicate,
            )])),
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
            Self::Window(window) => &window.reads,
        }
    }
}

/// The window shape of formula node `root` of the arena `nodes`, its atoms
/// appended to `reads` (each `holds` atom's predicate from `condition`);
/// the chain of node indices from `root` to the node refused as the error.
/// An operator needs a timed interval with an upper end; a past operator,
/// an aggregate, an untimed interval and an unbounded one have no window
/// reading. Operands are read left before right on an explicit heap stack,
/// so a formula of any depth is read in constant native stack.
#[implements("FR-204-AC-21")]
fn window_shape<'c, P>(
    nodes: &[FormulaNode],
    condition: impl Fn(usize) -> Option<&'c P>,
    root: usize,
    reads: &mut Vec<(UndefinedRead, &'c P)>,
) -> Result<WindowShape, Vec<usize>> {
    fold(
        &mut ShapeOf {
            nodes,
            condition,
            reads,
            chain: Vec::new(),
        },
        root,
    )
}

/// The walk of [`window_shape`]: `chain` holds the indices from the root to
/// the node being read.
struct ShapeOf<'n, 'r, 'c, P, C> {
    nodes: &'n [FormulaNode],
    condition: C,
    reads: &'r mut Vec<(UndefinedRead, &'c P)>,
    chain: Vec<usize>,
}

/// The operator [`ShapeOf`] builds over its operands' shapes.
enum ShapeOp {
    Not,
    And,
    Or,
    Implies,
    Eventually(Bounds),
    Always(Bounds),
    Until(Bounds),
    Release(Bounds),
}

/// A timed interval with an upper end as [`Bounds`]; `None` for any other.
fn window_bounds(interval: &Option<CheckedInterval>) -> Option<Bounds> {
    match interval {
        Some(CheckedInterval::Timed(interval)) => interval.upper().map(|upper| Bounds {
            lower: interval.lower().clone(),
            lower_closed: interval.lower_closed(),
            upper: upper.clone(),
            upper_closed: interval.upper_closed(),
        }),
        _ => None,
    }
}

impl<'c, P, C: Fn(usize) -> Option<&'c P>> Fold for ShapeOf<'_, '_, 'c, P, C> {
    type Node = usize;
    type Frame = ShapeOp;
    type Out = WindowShape;
    type Err = Vec<usize>;

    fn enter(
        &mut self,
        at: usize,
        kids: &mut Kids<'_, '_, usize>,
    ) -> Result<Entered<ShapeOp, WindowShape>, Vec<usize>> {
        self.chain.push(at);
        let Some(node) = self.nodes.get(at) else {
            return Err(self.chain.clone());
        };
        let op = match node {
            FormulaNode::Constant(value) => {
                self.chain.pop();
                return Ok(Entered::Done(WindowShape::Constant(*value)));
            }
            FormulaNode::Holds { .. } => {
                let Some(predicate) = (self.condition)(at) else {
                    return Err(self.chain.clone());
                };
                self.reads.push((
                    UndefinedRead::Atom(super::FormulaNodeId::from_arena_index(at)),
                    predicate,
                ));
                self.chain.pop();
                return Ok(Entered::Done(WindowShape::Atom(self.reads.len() - 1)));
            }
            FormulaNode::Aggregate { .. } => return Err(self.chain.clone()),
            FormulaNode::Not(inner) => {
                kids.push(inner.index());
                ShapeOp::Not
            }
            FormulaNode::And(left, right) => {
                kids.extend([left.index(), right.index()]);
                ShapeOp::And
            }
            FormulaNode::Or(left, right) => {
                kids.extend([left.index(), right.index()]);
                ShapeOp::Or
            }
            FormulaNode::Implies(left, right) => {
                kids.extend([left.index(), right.index()]);
                ShapeOp::Implies
            }
            FormulaNode::Unary {
                operator,
                interval,
                operand,
            } => {
                let Some(bounds) = window_bounds(interval) else {
                    return Err(self.chain.clone());
                };
                let op = match operator {
                    UnaryTemporal::Eventually => ShapeOp::Eventually(bounds),
                    UnaryTemporal::Always => ShapeOp::Always(bounds),
                    UnaryTemporal::Once | UnaryTemporal::Historically => {
                        return Err(self.chain.clone())
                    }
                };
                kids.push(operand.index());
                op
            }
            FormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => {
                let Some(bounds) = window_bounds(interval) else {
                    return Err(self.chain.clone());
                };
                let op = match operator {
                    BinaryTemporal::Until => ShapeOp::Until(bounds),
                    BinaryTemporal::Release => ShapeOp::Release(bounds),
                    BinaryTemporal::Since | BinaryTemporal::Triggered => {
                        return Err(self.chain.clone())
                    }
                };
                kids.extend([left.index(), right.index()]);
                op
            }
        };
        Ok(Entered::Open(op))
    }

    fn exit(&mut self, op: ShapeOp, kids: &mut [WindowShape]) -> Result<WindowShape, Vec<usize>> {
        let chain = &self.chain;
        let mut kids = kids
            .iter_mut()
            .map(|kid| Box::new(std::mem::replace(kid, WindowShape::Constant(false))));
        let mut next = || kids.next().ok_or_else(|| chain.clone());
        let shape = match op {
            ShapeOp::Not => WindowShape::Not(next()?),
            ShapeOp::And => WindowShape::And(next()?, next()?),
            ShapeOp::Or => WindowShape::Or(next()?, next()?),
            ShapeOp::Implies => WindowShape::Implies(next()?, next()?),
            ShapeOp::Eventually(bounds) => WindowShape::Eventually(bounds, next()?),
            ShapeOp::Always(bounds) => WindowShape::Always(bounds, next()?),
            ShapeOp::Until(bounds) => WindowShape::Until(bounds, next()?, next()?),
            ShapeOp::Release(bounds) => WindowShape::Release(bounds, next()?, next()?),
        };
        self.chain.pop();
        Ok(shape)
    }
}

/// Every atomic clock constraint of a convex part, families included, in
/// pre-order: a part's own constraints, then each family's parts in turn.
/// The nested parts wait on an explicit stack, so a part nested to any depth
/// walks in constant native stack.
#[implements("FR-356-AC-11")]
fn constraints_of<'m>(
    part: &'m ConvexPart,
    found: &mut Vec<&'m fsl_semantics::check::ClockConstraint>,
) {
    let mut pending = vec![part];
    while let Some(part) = pending.pop() {
        found.extend(part.clocks());
        let first = pending.len();
        pending.extend(part.families().iter().flat_map(|family| family.parts()));
        pending[first..].reverse();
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
    for delay in delays.iter().filter(|delay| {
        claim
            .subject
            .owns_operation(delay.operation().model(), delay.operation().key())
    }) {
        let admitted = matches!(delay.distribution(), DelayDistribution::Discrete(_));
        if !admitted {
            let operation = delay.operation();
            return Err(ProductRefusal::DelayDistribution {
                operation: system
                    .operation_text(operation.declaring().clone(), operation.name())
                    .unwrap_or_else(|| operation.name())
                    .to_owned(),
            });
        }
    }
    Ok(())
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
#[implements("FR-877-AC-10")]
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
    let claim_clock = usize::from(matches!(
        form,
        Form::Deadline { .. } | Form::Elapsed { .. } | Form::Window(_)
    ));
    let clocks = u64::try_from(timed.places().len() + claim_clock).unwrap_or(u64::MAX);
    // A cap is the largest compared constant, in refined ticks, plus one.
    let mut largest = caps
        .iter()
        .map(|cap| cap.saturating_sub(1) / subdivisions)
        .max()
        .unwrap_or(0);
    if let Form::Elapsed { window, .. } = form {
        largest =
            largest.max(units(window, base_scale).ok_or_else(|| fault("elapsed-window-scales"))?);
    }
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
#[implements("FR-1042-AC-11", "FR-201-AC-81")]
fn scale_of(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    form: &Form<'_>,
    region: bool,
) -> Result<(u64, u64), ProductRefusal> {
    scale_of_in(system, timed, form, region, None)
}

#[implements("FR-204-AC-1", "FR-204-AC-45")]
fn scale_of_in(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    form: &Form<'_>,
    region: bool,
    mut admission: Option<&mut ProbabilityKeyAdmission<'_>>,
) -> Result<(u64, u64), ProductRefusal> {
    let constraints = match admission.as_deref_mut() {
        Some(budget) => {
            let cancel = budget.cancel();
            timed
                .compared_constraints_with_budget(budget, cancel)
                .map_err(|error| source_admission_refusal(budget.refusal(error)))?
        }
        None => model_constraints(timed),
    };
    let mut denominators: Vec<BigInt> = Vec::new();
    let mut note = |value: &Rational| -> Result<(), ProductRefusal> {
        if let Some(budget) = admission.as_deref_mut() {
            use fsl_eval::simulation::model::ModelKeyBudget;
            budget
                .integer(value.denominator())
                .map_err(|_| source_admission_refusal(budget.refusal(ModelKeyError::Denied)))?;
            let bytes = u64::try_from(std::mem::size_of::<BigInt>())
                .unwrap_or(u64::MAX)
                .saturating_add(value.denominator().magnitude_bits().div_ceil(8));
            budget
                .work(value.denominator().magnitude_bits().max(1))
                .map_err(|_| source_admission_refusal(budget.refusal(ModelKeyError::Denied)))?;
            budget
                .reserve_storage(bytes)
                .map_err(|_| source_admission_refusal(budget.refusal(ModelKeyError::Denied)))?;
            denominators.reserve_exact(1);
        }
        denominators.push(value.denominator().as_big().clone());
        Ok(())
    };
    for constraint in constraints {
        note(constraint.bound())?;
    }
    for (_, predicate) in form.reads() {
        for part in predicate.clock_parts().into_iter().flatten() {
            for constraint in part.clocks() {
                note(constraint.bound())?;
            }
        }
    }
    for resets in timed.model().resets() {
        for reset in resets.resets() {
            note(reset.value())?;
        }
    }
    match form {
        Form::Deadline { bound, .. } => {
            note(bound)?;
        }
        Form::WindowFormula { shape, .. } => {
            let mut constants = Vec::new();
            shape.constants(&mut constants);
            for constant in constants {
                note(constant)?;
            }
        }
        // The threshold is compared with the solved value as a rational; on the
        // region route it is no clock constant and adds no region unit (FR-922).
        Form::MeanTime { bound, .. } if !region => note(bound)?,
        Form::MeanTime { .. } => {}
        Form::Elapsed {
            threshold, window, ..
        } => {
            note(threshold)?;
            note(window)?;
        }
        Form::Window(window) => {
            if let Some(horizon) = window.horizon.elapsed() {
                note(horizon)?;
            }
        }
        Form::Labels(_) => {}
    }
    for delay in system.input().probabilistic.delays() {
        if let DelayDistribution::Discrete(values) = delay.distribution() {
            for (delay, _) in values {
                note(delay)?;
            }
        }
    }
    drop(note);
    let scale = digital_grid::common_scale(denominators, |scale, denominator| {
        if let Some(budget) = admission.as_deref_mut() {
            let bits = scale.bits().saturating_add(denominator.bits()).max(1);
            budget
                .work(bits.saturating_mul(bits))
                .and_then(|()| budget.reserve_storage(bits.saturating_mul(8).div_ceil(8)))
                .map_err(|_| source_admission_refusal(budget.refusal(ModelKeyError::Denied)))?;
        }
        Ok::<(), ProductRefusal>(())
    })?;
    let scale = scale
        .to_u64()
        .filter(|scale| *scale > 0)
        .ok_or_else(|| fault("digital-scale-fits-u64"))?;
    if region {
        // For n model clocks plus the optional deadline clock, the standard
        // region partition has at most n+1 distinct fractional ranks. This
        // refinement gives each rank a representative on the integer grid,
        // while preserving every integral boundary exactly.
        let has_claim_clock = matches!(form, Form::Deadline { .. } | Form::Elapsed { .. })
            || matches!(form, Form::Window(window) if window.horizon.elapsed().is_some());
        let clocks = timed
            .places()
            .len()
            .checked_add(usize::from(has_claim_clock))
            .and_then(|count| count.checked_add(1))
            .and_then(|count| u64::try_from(count).ok())
            .ok_or_else(|| fault("region-clock-rank-count-fits-u64"))?;
        return Ok((scale, clocks));
    }
    Ok((scale, 1))
}

/// The producer's timed context for finite measure evidence, derived by the
/// same closed subject and digital scale admission as the product builder.
pub(super) fn timed_measure_objective(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
) -> Result<(TimedProbabilityObjective, u64), ProductRefusal> {
    let timed = TimedSystem::for_subject(system, &claim.subject)
        .map_err(|_| fault("timed-subject-admitted"))?;
    let form = Form::of(claim)?;
    let Form::Window(window) = &form else {
        return Err(fault("timed-measure-window-form"));
    };
    let region = region_route(&timed, claim);
    let (base_scale, subdivisions) = scale_of(system, &timed, &form, region)?;
    let scale = base_scale
        .checked_mul(subdivisions)
        .ok_or_else(|| fault("region-scale-fits-u64"))?;
    let horizon = window
        .horizon
        .units(scale)
        .ok_or_else(|| fault("timed-measure-horizon-scales"))?;
    Ok((
        TimedProbabilityObjective {
            route: if region {
                TimedProbabilityRoute::Region
            } else {
                TimedProbabilityRoute::Digital
            },
            unit: timed.source().unit_node.clone(),
            scale,
            form: TimedProbabilityForm::TimeWindowMeasure,
            chain: None,
        },
        horizon,
    ))
}

/// Whether a product built with no route already read takes the region
/// successor: a strict reading, or a formula that is not a deadline event.
pub(super) fn region_route(timed: &TimedSystem<'_, '_>, claim: &CheckedProbabilisticClaim) -> bool {
    strict_reading(timed, claim)
        || matches!(
            &claim.form,
            ProbForm::Probability {
                event: Event::Formula { formula, .. },
                ..
            } if super::route::requires_region(formula)
        )
}

/// Whether a clock constraint or timed interval of the claim is strict, `M < c`
/// included: the route admission table's `closed`, which no claim form changes.
#[implements("FR-921-AC-5")]
#[implements("FR-1042-AC-11")]
pub(super) fn strict_reading(
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
) -> bool {
    model_constraints(timed)
        .into_iter()
        .any(|constraint| matches!(constraint.op(), ClockOp::Less | ClockOp::Greater))
        || matches!(&claim.form, ProbForm::MeanTime { until, .. } if until.clock_parts().into_iter().flatten().any(|part| part.clocks().iter().any(|constraint| matches!(constraint.op(), ClockOp::Less | ClockOp::Greater))))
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
}

/// The lattice denominator written in an FR-920 product certificate.
#[implements("FR-877-AC-7", "FR-877-AC-9")]
pub(super) fn certificate_scale(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    region: bool,
) -> Result<u64, ProductRefusal> {
    let form = Form::of(claim)?;
    let (base, subdivisions) = scale_of(system, timed, &form, region)?;
    // A plain deadline form and a window form state the plain LCD (FR-920
    // "Keys"); the grid the walk of the other forms refines is the producer's
    // own representative.
    if plain_form(&form)
        || matches!(form, Form::WindowFormula { .. })
        || region && symbolic_elapsed_claim(system, claim)
    {
        return Ok(base);
    }
    base.checked_mul(subdivisions)
        .ok_or_else(|| fault("region-scale-fits-u64"))
}

/// The window monitor's formula of a window-form claim, its interval ends in
/// units of the plain LCD scale its keys state (FR-920 "Keys"); `None` for any
/// other claim.
#[implements("FR-204-AC-21")]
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

#[implements("FR-877-AC-7", "FR-877-AC-14", "FR-877-AC-15")]
pub(crate) fn symbolic_elapsed_claim(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
) -> bool {
    matches!(
        claim.form,
        ProbForm::Quantile {
            measure: BoundedMeasure::Elapsed { .. },
            ..
        }
    ) && super::route::delay_class(system, claim).is_some()
}

#[implements("FR-877-AC-8", "FR-877-AC-15")]
fn free_elapsed_claim(system: &ModelSystem<'_>, claim: &CheckedProbabilisticClaim) -> bool {
    matches!(
        claim.form,
        ProbForm::Quantile {
            measure: BoundedMeasure::Elapsed { .. },
            ..
        }
    ) && system.input().probabilistic.delays().iter().all(|delay| {
        !claim
            .subject
            .owns_operation(delay.operation().model(), delay.operation().key())
    })
}

/// Whether the form is a plain deadline monitor: one `eventually`, `until` or
/// `always` over a closed window opening at zero (FR-196 "Idle tail of a plain
/// deadline monitor"); `Form::of` builds no other deadline.
fn plain_form(form: &Form<'_>) -> bool {
    matches!(form, Form::Deadline { .. })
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
#[implements("FR-1042-AC-11", "FR-201-AC-81")]
fn caps_of(
    timed: &TimedSystem<'_, '_>,
    form: &Form<'_>,
    scale: &u64,
) -> Result<Vec<u64>, ProductRefusal> {
    caps_of_in(timed, form, scale, None)
}

#[implements("FR-204-AC-1", "FR-196-AC-20", "FR-204-AC-45")]
fn caps_of_in(
    timed: &TimedSystem<'_, '_>,
    form: &Form<'_>,
    scale: &u64,
    mut admission: Option<&mut ProbabilityKeyAdmission<'_>>,
) -> Result<Vec<u64>, ProductRefusal> {
    if let Some(budget) = admission.as_deref_mut() {
        budget
            .reserve_storage(
                u64::try_from(timed.model().clocks().len())
                    .unwrap_or(u64::MAX)
                    .saturating_mul(u64::try_from(std::mem::size_of::<u64>()).unwrap_or(u64::MAX)),
            )
            .map_err(|_| source_admission_refusal(budget.refusal(ModelKeyError::Denied)))?;
    }
    let mut largest = vec![0_u64; timed.model().clocks().len()];
    let constraints = match admission.as_deref_mut() {
        Some(budget) => {
            let cancel = budget.cancel();
            timed
                .compared_constraints_with_budget(budget, cancel)
                .map_err(|error| source_admission_refusal(budget.refusal(error)))?
        }
        None => model_constraints(timed),
    };
    for constraint in constraints {
        if let Some(budget) = admission.as_deref_mut() {
            let bits = constraint.bound().max_part_bits().saturating_add(64);
            budget
                .work(bits.saturating_mul(bits))
                .and_then(|()| budget.reserve_storage(bits.saturating_mul(4).div_ceil(8)))
                .map_err(|_| source_admission_refusal(budget.refusal(ModelKeyError::Denied)))?;
        }
        let constant = units(constraint.bound(), *scale).ok_or_else(|| fault("constant-scales"))?;
        let entry = largest
            .get_mut(constraint.clock().index())
            .ok_or_else(|| fault("clock-field-exists"))?;
        *entry = (*entry).max(constant);
    }
    for (_, predicate) in form.reads() {
        for part in predicate.clock_parts().into_iter().flatten() {
            for constraint in part.clocks() {
                let constant =
                    units(constraint.bound(), *scale).ok_or_else(|| fault("constant-scales"))?;
                let entry = largest
                    .get_mut(constraint.clock().index())
                    .ok_or_else(|| fault("clock-field-exists"))?;
                *entry = (*entry).max(constant);
            }
        }
    }
    if let Some(budget) = admission.as_deref_mut() {
        let cancel = budget.cancel();
        timed
            .raise_clock_caps_with_budget(&mut largest, budget, cancel)
            .map_err(|error| source_admission_refusal(budget.refusal(error)))?;
        budget
            .reserve_storage(
                u64::try_from(timed.places().len())
                    .unwrap_or(u64::MAX)
                    .saturating_mul(u64::try_from(std::mem::size_of::<u64>()).unwrap_or(u64::MAX)),
            )
            .map_err(|_| source_admission_refusal(budget.refusal(ModelKeyError::Denied)))?;
    } else {
        timed.raise_by_carries(&mut largest);
    }
    timed
        .places()
        .iter()
        .map(|place| {
            digital_grid::integer_cap(largest.get(place.clock().index()).copied().unwrap_or(0))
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
        Some(MonitorState::Fraction { remaining }) => *remaining == 0,
        _ => false,
    }
}

/// A digital timed state.
#[derive(Clone)]
struct DState {
    model: ModelSimState,
    clocks: Vec<u64>,
    /// This binding waits for its first activation or remains active thereafter.
    activation: Option<ActivationPhase>,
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
    /// A time-window measure's phase and amount or sums; its window clock is
    /// `deadline`. `None` for every other form.
    window: Option<WindowControl>,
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
    /// A window measure's weight of the resolved step, from the draw's
    /// rewards.
    step_weight: Option<Rational>,
}

struct Node {
    key: ProbKey,
    state: DState,
    truths: Vec<bool>,
    parent: Option<(usize, Option<TraceStep>)>,
    initial: u32,
    resolution: Option<Resolution>,
}

/// The digital producer stores states in the shared retained graph. Its own
/// key and traversal metadata remain in each node payload.
struct DigitalNodes(RetainedGraph<Node, (), (), ()>);

impl DigitalNodes {
    fn new() -> Self {
        Self(RetainedGraph::store())
    }
    fn len(&self) -> usize {
        self.0.state_count()
    }

    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn capacity(&self) -> usize {
        self.0.state_capacity()
    }
    fn get(&self, at: usize) -> Option<&Node> {
        (at < self.len()).then(|| self.0.payload(ProductStateId::from_index(at)))
    }
    fn iter(&self) -> impl Iterator<Item = &Node> {
        (0..self.len()).map(|at| self.0.payload(ProductStateId::from_index(at)))
    }
    fn push(&mut self, node: Node) {
        self.0.push_state(node, ());
    }
    fn reserve_exact(
        &mut self,
        additional: usize,
    ) -> Result<(), std::collections::TryReserveError> {
        self.0.reserve_store_states(additional)
    }
    fn into_iter(self) -> std::vec::IntoIter<Node> {
        self.0.into_store().0.into_iter()
    }
}

impl Default for DigitalNodes {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a> IntoIterator for &'a DigitalNodes {
    type Item = &'a Node;
    type IntoIter = Box<dyn Iterator<Item = &'a Node> + 'a>;

    fn into_iter(self) -> Self::IntoIter {
        Box::new(self.iter())
    }
}

impl std::ops::Index<usize> for DigitalNodes {
    type Output = Node;
    fn index(&self, at: usize) -> &Node {
        self.0.payload(ProductStateId::from_index(at))
    }
}

impl std::ops::IndexMut<usize> for DigitalNodes {
    fn index_mut(&mut self, at: usize) -> &mut Node {
        self.0.payload_mut(ProductStateId::from_index(at))
    }
}

struct Target {
    key: ProbKey,
    state: DState,
    truths: Vec<bool>,
    resolution: Option<Resolution>,
    trace_step: Option<TraceStep>,
}

// The original observation result and its one native history stay together.
type ObservedChain = (
    Result<Target, (DState, ProbKey, Hit)>,
    Vec<TraceHop>,
    Vec<Value>,
    Vec<(Identifier, Value)>,
    ScheduledIdentity,
);

#[derive(Clone)]
struct TraceStep {
    choice_source: Option<Box<ProbKey>>,
    choice: Option<ProductAction>,
    action: Option<ScheduledIdentity>,
    draw: Option<Vec<Value>>,
    probability: Rational,
    elapsed_ticks: u64,
    chain: Vec<TraceHop>,
}

#[derive(Clone)]
struct TraceHop {
    choice_source: Option<Box<ProbKey>>,
    choice: Option<ProductAction>,
    action: ScheduledIdentity,
    draw: Vec<Value>,
    probability: Rational,
    elapsed_ticks: u64,
    reached: DState,
    target: Option<ProbKey>,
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

/// One ordering of tied identities with each choice's factor.
struct TieOrder<'o> {
    identities: &'o [ScheduledIdentity],
    factors: &'o [Rational],
}

/// The digital states reached by successive unit delays from a state: index
/// `k` is the state after `k` units, and `forever` holds when the last one
/// repeats under another unit.
struct Trajectory {
    states: Vec<DState>,
    forever: bool,
}

/// Existing requested-layout and failure callbacks shared by heterogeneous
/// source vectors. This is a borrowed view of the original owner callbacks.
type SourceCapacity<'a, E> = Option<(
    &'a mut dyn FnMut(Option<usize>) -> Result<(), E>,
    &'a mut dyn FnMut(ModelKeyError) -> E,
)>;

pub(super) mod source_collections;
use source_collections::{state_admission, SourceMap, SourceSet, StateAdmission};

struct Builder<'r, 'a, 'c> {
    claim: &'c CheckedProbabilisticClaim,
    system: &'r ModelSystem<'a>,
    timed: TimedSystem<'r, 'a>,
    workload: Option<&'r Workload>,
    form: Form<'c>,
    scale: u64,
    base_scale: u64,
    subdivisions: u64,
    caps: Vec<u64>,
    bindings: Vec<ProductBinding>,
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
    locals: SourceMap<Vec<u8>, Rc<Local>>,
    nodes: DigitalNodes,
    index: SourceMap<ProbKey, usize>,
    pending_keys: SourceSet<ProbKey>,
    readings: BTreeMap<(usize, Vec<u8>), Vec<fsl_eval::simulation::model::TimedReading>>,
    edges: Vec<ProbEdge>,
    zero_delay: Vec<bool>,
    queue: VecDeque<usize>,
    decisions: bool,
    time_locked: Vec<usize>,
    /// FR-196's reward descriptor of a window measure's reward.
    window_reward: Option<(JsonValue, JsonValue)>,
    /// The window reward of each step of the chain the next `arrive` reads,
    /// one per landed model state (FR-204: each tied identity's own step).
    step_weights: Option<Vec<Rational>>,
    /// A mixed race's monitor after its symbolic delay and before any
    /// discrete position is read. Present only during that row's expansion.
    race_residual: Option<Residual<()>>,
    partial: bool,
    omitted: Vec<(usize, super::build::OmittedEdge)>,
    /// Kept observation edges that hit the MeanTime goal, including no-ops.
    observed_goals: Vec<usize>,
    /// Optional roots supplied by the on-each timed-window adapter.
    start_states: Option<Vec<TimedState>>,
    /// Stop at each first activation and return the reachable frontier.
    activation_frontier: bool,
    symbolic_elapsed: bool,
    lattice_elapsed: bool,
    /// The lattice walk probing for an undefined read after the symbolic walk
    /// refused: it keeps the symbolic walk's work charge and byte cap.
    lattice_probe: bool,
    source_mode: bool,
    source_graph: Option<Rc<elapsed_region::SourceGraph>>,
    working_bytes: Option<Rc<Cell<u64>>>,
    caller_admission: Option<Rc<RefCell<ProbabilityKeyAdmission<'r>>>>,
    source_clock_identities: Vec<Vec<u8>>,
    max_working_bytes: u64,
    largest_key_bytes: u64,
}

/// One `over` binding and, for an `on each` claim, its activation object.
#[derive(Clone)]
pub(super) struct ProductBinding {
    pub(super) instance: Option<ModelInstance>,
    pub(super) reference: Option<ObjectReference>,
    pub(super) each: Option<ObjectReference>,
    pub(super) activation_binding: Option<ModelInstance>,
}

fn timed_refusal(stop: TimedStop) -> Halt {
    match stop {
        TimedStop::Expansion(stop) => Halt::Refusal(ProductRefusal::Expansion(stop)),
        _ => Halt::Refusal(fault("timed-moves-decide")),
    }
}

#[implements("FR-204-AC-45")]
pub(super) fn source_admission_refusal(error: ProbabilityDocumentError) -> ProductRefusal {
    match error {
        ProbabilityDocumentError::Accounting(error) => ProductRefusal::predicate_refused(
            fsl_eval::simulation::model::ClauseOutcome::Incomplete(*error),
        ),
        ProbabilityDocumentError::Cancelled(cause) => {
            ProductRefusal::Stopped(ProductStop::Cancelled(cause))
        }
        ProbabilityDocumentError::Limit { bound, .. } => {
            ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: bound,
            })
        }
        ProbabilityDocumentError::Build(error) => match *error {
            fsl_replay::ExactProbBuildIssue::Expansion(stop) => ProductRefusal::Expansion(stop),
            _ => fault("admitted-source-expansion-has-an-original-stop"),
        },
        _ => fault("admitted-source-identity-encodes"),
    }
}

impl<'c> Builder<'_, '_, 'c> {
    #[implements("FR-1042-AC-11", "FR-201-AC-88")]
    fn run(mut self) -> Result<ProbBuild, ProductRefusal> {
        match self.explore() {
            Ok(initial) => {
                if self.partial {
                    let omitted = std::mem::take(&mut self.omitted);
                    let observed_goals = std::mem::take(&mut self.observed_goals);
                    let product = match self.finish(initial) {
                        Err(ProductRefusal::ZeroWeightWindow { path }) => {
                            return Ok(ProbBuild::Undefined(*path));
                        }
                        other => other?,
                    };
                    let lower_product =
                        super::build::lower_completion(&product, omitted, &observed_goals);
                    Ok(ProbBuild::Partial {
                        product,
                        lower_product,
                    })
                } else {
                    match self.finish(initial) {
                        Ok(product) => Ok(ProbBuild::Built(product)),
                        Err(ProductRefusal::ZeroWeightWindow { path }) => {
                            Ok(ProbBuild::Undefined(*path))
                        }
                        Err(refusal) => Err(refusal),
                    }
                }
            }
            Err(Halt::Refusal(refusal)) => Err(refusal),
            Err(Halt::Undefined(path)) => Ok(ProbBuild::Undefined(*path)),
        }
    }

    #[implements("FR-204-AC-57")]
    fn run_activation_frontier(mut self) -> Result<ProbBuild, ProductRefusal> {
        let initial = match self.explore() {
            Ok(initial) => initial,
            Err(Halt::Refusal(refusal)) => return Err(refusal),
            Err(Halt::Undefined(path)) => {
                return Ok(ProbBuild::Undefined(*path));
            }
        };
        let roots = self
            .nodes
            .iter()
            .enumerate()
            .filter(|(_, node)| node.state.window.is_some())
            .map(|(index, node)| {
                let binding = self.binding_of(index).map_err(|halt| match halt {
                    Halt::Refusal(refusal) => refusal,
                    Halt::Undefined(_) => fault("activation-root-binding-exists"),
                })?;
                let mut prefix_state = node.state.clone();
                prefix_state.deadline = None;
                prefix_state.window = None;
                let key = self
                    .certificate_key(&prefix_state, binding, None, None)
                    .map_err(|halt| match halt {
                        Halt::Refusal(refusal) => refusal,
                        Halt::Undefined(_) => fault("activation-root-certificate-key-exists"),
                    })?;
                Ok(crate::exact_probabilistic::TimedActivationRoot {
                    initial: node.initial,
                    state: TimedState::new(
                        node.state.model.clone(),
                        self.valuation(&node.state.clocks)
                            .map_err(|halt| match halt {
                                Halt::Refusal(refusal) => refusal,
                                Halt::Undefined(_) => {
                                    fault("activation-root-clock-valuation-exists")
                                }
                            })?,
                    ),
                    key,
                    id: ProbStateId(index),
                })
            })
            .collect::<Result<Vec<_>, ProductRefusal>>()?;
        let mut product = self.finish(initial)?;
        for root in &roots {
            product
                .states
                .get_mut(root.id.index())
                .ok_or_else(|| fault("activation-root-state-exists"))?
                .certificate_state = Some(root.key.clone());
        }
        Ok(ProbBuild::ActivationFrontier { product, roots })
    }

    #[implements("FR-877-AC-10")]
    fn poll(&self) -> Step<()> {
        if let Some(admission) = &self.caller_admission {
            let mut admission = admission.borrow_mut();
            return admission
                .work(1)
                .map_err(|_| Self::admission_denied(&mut admission));
        }
        if self.cancel.poll() {
            if let Some(cause) = self.cancel.cause() {
                return Err(ProductRefusal::Stopped(ProductStop::Cancelled(cause)).into());
            }
        }
        if self.symbolic_elapsed || self.lattice_probe {
            self.system
                .fresh_meter()
                .charge(
                    filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                        .work(Integer::one()),
                )
                .map_err(|error| {
                    Halt::from(ProductRefusal::predicate_refused(
                        fsl_eval::simulation::model::ClauseOutcome::Incomplete(error),
                    ))
                })?;
        }
        Ok(())
    }

    fn stopped(limit: ModelCheckLimit, value: usize) -> Halt {
        Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
            limit,
            value: u64::try_from(value).unwrap_or(u64::MAX),
        }))
    }

    #[implements("FR-877-AC-10")]
    fn check_working_bytes(&self, extra: u64) -> Step<()> {
        if let Some(admission) = &self.caller_admission {
            let mut admission = admission.borrow_mut();
            return admission
                .check_storage(extra)
                .map_err(|_| Self::admission_denied(&mut admission));
        }
        if (self.symbolic_elapsed || self.lattice_probe)
            && self
                .working_bytes
                .as_ref()
                .ok_or_else(|| fault("legacy-working-storage-exists"))?
                .get()
                .checked_add(extra)
                .is_none_or(|bytes| bytes > self.max_working_bytes)
        {
            return Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: self.max_working_bytes,
            })
            .into());
        }
        Ok(())
    }

    #[implements("FR-877-AC-10", "FR-204-AC-45")]
    fn reserve_working_bytes(&self, bytes: u64) -> Step<()> {
        if let Some(admission) = &self.caller_admission {
            let mut admission = admission.borrow_mut();
            return admission
                .reserve_storage(bytes)
                .map_err(|_| Self::admission_denied(&mut admission));
        }
        self.check_working_bytes(bytes)?;
        let working_bytes = self
            .working_bytes
            .as_ref()
            .ok_or_else(|| fault("legacy-working-storage-exists"))?;
        working_bytes.set(working_bytes.get().saturating_add(bytes));
        Ok(())
    }

    fn admission_denied(admission: &mut ProbabilityKeyAdmission<'_>) -> Halt {
        Self::admission_error(admission.refusal(ModelKeyError::Denied))
    }

    fn admission_error(error: ProbabilityDocumentError) -> Halt {
        source_admission_refusal(error).into()
    }

    #[implements("FR-196-AC-6", "FR-204-AC-45")]
    fn model_key(&self, model: &ModelSimState) -> Step<Vec<u8>> {
        match &self.caller_admission {
            Some(admission) => {
                let mut admission = admission.borrow_mut();
                self.system
                    .state_key_bytes_with_budget(
                        model,
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.refusal(error)))
            }
            None => self
                .system
                .state_key(model, IdentityLimits::default())
                .map(|(bytes, _)| bytes)
                .map_err(|_| fault("state-key-encodes").into()),
        }
    }

    /// The source walk's existing data-action path and the authenticated timed
    /// path must have the same complete kernel at every cached source state.
    /// An omitted clock-selector or post-presence alternative is a failed
    /// source premise, never evidence of the absence of a continuation.
    #[implements("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-12", "FR-877-AC-17")]
    fn qualify_source_action_context(&self, model: &ModelSimState, bare: &[Action]) -> Step<()> {
        let Some(admission) = &self.caller_admission else {
            return Ok(());
        };
        let mut admission = admission.borrow_mut();
        let (timed, findings) = self
            .timed
            .actions_with_budget_and_findings(
                model,
                IdentityLimits::default(),
                &mut *admission,
                self.cancel,
            )
            .map_err(|error| Self::admission_error(admission.expansion_refusal(error)))?;
        self.source_findings(&findings)?;
        let timed = timed.ok_or_else(|| self.source_premise_refusal())?;
        let mut equal = bare.len() == timed.len();
        for (left, right) in bare.iter().zip(&timed) {
            admission
                .work(1)
                .map_err(|_| Self::admission_denied(&mut admission))?;
            let left_id = self
                .system
                .pending_key_bytes_with_budget(
                    &left.identity,
                    &[],
                    IdentityLimits::default(),
                    &mut *admission,
                    self.cancel,
                )
                .map_err(|error| Self::admission_error(admission.refusal(error)))?;
            let right_id = self
                .system
                .pending_key_bytes_with_budget(
                    &right.identity,
                    &[],
                    IdentityLimits::default(),
                    &mut *admission,
                    self.cancel,
                )
                .map_err(|error| Self::admission_error(admission.refusal(error)))?;
            equal &= Self::same_source_bytes(&left_id, &right_id, &mut admission)?;
            equal &= left.draws.len() == right.draws.len();
            for (left_draw, right_draw) in left.draws.iter().zip(&right.draws) {
                let bits = left_draw
                    .probability
                    .max_part_bits()
                    .saturating_add(right_draw.probability.max_part_bits());
                let mut reward_bytes = 0_u64;
                for (name, value) in left_draw.rewards.iter().chain(&right_draw.rewards) {
                    admission
                        .work(
                            u64::try_from(name.as_str().len())
                                .unwrap_or(u64::MAX)
                                .saturating_add(1),
                        )
                        .map_err(|_| Self::admission_denied(&mut admission))?;
                    let magnitude_bits = match value {
                        Value::Integer(value) => {
                            admission
                                .integer(value)
                                .map_err(|_| Self::admission_denied(&mut admission))?;
                            value.magnitude_bits()
                        }
                        Value::Quantity(value) => {
                            admission
                                .integer(value.magnitude().numerator())
                                .and_then(|()| admission.integer(value.magnitude().denominator()))
                                .map_err(|_| Self::admission_denied(&mut admission))?;
                            value.magnitude().max_part_bits().saturating_mul(2)
                        }
                        _ => return Err(self.source_premise_refusal()),
                    };
                    reward_bytes = reward_bytes.saturating_add(magnitude_bits);
                }
                admission
                    .work(bits.saturating_add(reward_bytes).saturating_add(1))
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                equal &= left_draw.probability == right_draw.probability
                    && Self::same_source_rewards(&left_draw.rewards, &right_draw.rewards)
                    && left_draw.successors.len() == right_draw.successors.len();
                let left_pending = self
                    .system
                    .pending_key_bytes_with_budget(
                        &left.identity,
                        &left_draw.random,
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                let right_pending = self
                    .system
                    .pending_key_bytes_with_budget(
                        &right.identity,
                        &right_draw.random,
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                equal &= Self::same_source_bytes(&left_pending, &right_pending, &mut admission)?;
                let left_transition = admission
                    .encode_identity(&left_draw.transition, IdentityLimits::default())
                    .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                let right_transition = admission
                    .encode_identity(&right_draw.transition, IdentityLimits::default())
                    .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                equal &=
                    Self::same_source_bytes(&left_transition, &right_transition, &mut admission)?;
                for ((left_transition, left_post), (right_transition, right_post)) in
                    left_draw.successors.iter().zip(&right_draw.successors)
                {
                    let left_transition = admission
                        .encode_identity(left_transition, IdentityLimits::default())
                        .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                    let right_transition = admission
                        .encode_identity(right_transition, IdentityLimits::default())
                        .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                    equal &= Self::same_source_bytes(
                        &left_transition,
                        &right_transition,
                        &mut admission,
                    )?;
                    let left_key = self
                        .system
                        .state_key_bytes_with_budget(
                            left_post,
                            IdentityLimits::default(),
                            &mut *admission,
                            self.cancel,
                        )
                        .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                    let right_key = self
                        .system
                        .state_key_bytes_with_budget(
                            right_post,
                            IdentityLimits::default(),
                            &mut *admission,
                            self.cancel,
                        )
                        .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                    equal &= Self::same_source_bytes(&left_key, &right_key, &mut admission)?;
                }
            }
        }
        if !equal {
            return Err(ProductRefusal::TimedFormShape {
                span: self.claim.span,
                claim: self.claim.occurrence().cloned(),
                member: self.claim.timed_form_member_path(),
            }
            .into());
        }
        Ok(())
    }

    fn same_source_bytes(
        left: &[u8],
        right: &[u8],
        admission: &mut ProbabilityKeyAdmission<'_>,
    ) -> Step<bool> {
        admission
            .work(
                u64::try_from(left.len().min(right.len()))
                    .unwrap_or(u64::MAX)
                    .saturating_add(1),
            )
            .map_err(|_| Self::admission_denied(admission))?;
        Ok(left == right)
    }

    /// Model reward admission permits integers and quantities only. Compare
    /// those borrowed exact scalars directly after the caller's copy work was
    /// charged, without the general value equality walk's allocation stack.
    fn same_source_rewards(left: &[(Identifier, Value)], right: &[(Identifier, Value)]) -> bool {
        left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|((left_name, left), (right_name, right))| {
                    left_name == right_name
                        && match (left, right) {
                            (Value::Integer(left), Value::Integer(right)) => left == right,
                            (Value::Quantity(left), Value::Quantity(right)) => {
                                left.unit() == right.unit() && left.magnitude() == right.magnitude()
                            }
                            _ => false,
                        }
                })
    }

    fn source_premise_refusal(&self) -> Halt {
        ProductRefusal::TimedFormShape {
            span: self.claim.span,
            claim: self.claim.occurrence().cloned(),
            member: self.claim.timed_form_member_path(),
        }
        .into()
    }

    #[implements("FR-204-AC-45")]
    fn source_findings(&self, findings: &[fsl_eval::simulation::model::ModelFinding]) -> Step<()> {
        if let Some(cause) = self.cancel.tripped() {
            return Err(ProductRefusal::Stopped(ProductStop::Cancelled(cause)).into());
        }
        for finding in findings {
            if let Some(outcome) = finding.retained_refused_evaluation() {
                if matches!(
                    outcome.as_ref(),
                    fsl_eval::simulation::model::ClauseOutcome::Incomplete(_)
                ) {
                    return Err(ProductRefusal::PredicateShared(outcome).into());
                }
            }
        }
        Ok(())
    }

    #[implements("FR-204-AC-45")]
    fn source_timed_refusal(&self, stop: TimedStop) -> Halt {
        if let Some(cause) = self.cancel.tripped() {
            return ProductRefusal::Stopped(ProductStop::Cancelled(cause)).into();
        }
        match stop {
            TimedStop::Expansion(stop) => ProductRefusal::Expansion(stop).into(),
            TimedStop::MaxClocks { max_clocks } => ProductRefusal::Stopped(ProductStop::Limit {
                limit: ModelCheckLimit::MaxClocks,
                value: max_clocks,
            })
            .into(),
            TimedStop::Undefined(_)
            | TimedStop::Undecided(_)
            | TimedStop::UnplacedElement { .. } => self.source_premise_refusal(),
        }
    }

    /// A refused shadow expansion supplies no missing action. Retain actual
    /// accounting/cancellation causes, and leave semantic source premises
    /// unestablished rather than treating the partial step set as complete.
    #[implements("FR-204-AC-44", "FR-204-AC-45")]
    fn admitted_source_steps(&self, model: &ModelSimState) -> Step<Vec<GuardedStep>> {
        let admission = self
            .caller_admission
            .as_ref()
            .ok_or_else(|| fault("source-caller-admission-exists"))?;
        let mut admission = admission.borrow_mut();
        let expansion = self
            .timed
            .guarded_expansion_with_budget(
                model,
                IdentityLimits::default(),
                &mut *admission,
                self.cancel,
            )
            .map_err(|error| Self::admission_error(admission.refusal(error)))?
            .map_err(|stop| self.source_timed_refusal(stop))?;
        if let Some(cause) = self.cancel.tripped() {
            return Err(ProductRefusal::Stopped(ProductStop::Cancelled(cause)).into());
        }
        if let Some(finding) = &expansion.refused {
            self.source_findings(std::slice::from_ref(finding))?;
            return Err(self.source_premise_refusal());
        }
        if expansion.undefined.is_some() {
            return Err(self.source_premise_refusal());
        }
        Ok(expansion.steps)
    }

    /// The legacy source chooses the first guarded step for a complete
    /// transition. Qualify that selection against every physical alternative:
    /// no native step may be missing, and equal transitions must have equal
    /// guard/reset/carry effects. Otherwise this source owner is unavailable.
    #[implements("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
    fn qualify_source_step_support(&self, steps: &[GuardedStep], actions: &[Action]) -> Step<()> {
        let Some(admission) = &self.caller_admission else {
            return Ok(());
        };
        let mut admission = admission.borrow_mut();
        for (at, step) in steps.iter().enumerate() {
            let scalar_work = step
                .parts()
                .iter()
                .flatten()
                .fold(0_u64, |work, bound| {
                    work.saturating_add(bound.bound().max_part_bits())
                        .saturating_add(1)
                })
                .saturating_add(step.resets().iter().fold(0_u64, |work, (_, value)| {
                    work.saturating_add(value.max_part_bits()).saturating_add(1)
                }))
                .saturating_add(u64::try_from(step.carries().len()).unwrap_or(u64::MAX));
            admission
                .work(scalar_work.saturating_add(1))
                .map_err(|_| Self::admission_denied(&mut admission))?;
            if !step.task_releases().is_empty() {
                return Err(self.source_premise_refusal());
            }
            for old in &steps[..at] {
                admission
                    .work(
                        scalar_work
                            .saturating_add(
                                u64::try_from(
                                    step.transition()
                                        .retained_bytes()
                                        .saturating_add(old.transition().retained_bytes()),
                                )
                                .unwrap_or(u64::MAX),
                            )
                            .saturating_add(1),
                    )
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                if step.transition() == old.transition()
                    && (step.parts() != old.parts()
                        || step.resets() != old.resets()
                        || step.carries() != old.carries())
                {
                    return Err(self.source_premise_refusal());
                }
            }
            if step.parts().is_empty() {
                continue;
            }
            let expected = self
                .system
                .state_key_bytes_with_budget(
                    step.post(),
                    IdentityLimits::default(),
                    &mut *admission,
                    self.cancel,
                )
                .map_err(|error| Self::admission_error(admission.refusal(error)))?;
            let mut present = false;
            for action in actions {
                for draw in &action.draws {
                    admission
                        .work(1)
                        .map_err(|_| Self::admission_denied(&mut admission))?;
                    if draw.probability.is_zero() {
                        continue;
                    }
                    for (transition, post) in &draw.successors {
                        admission
                            .work(
                                u64::try_from(
                                    transition
                                        .retained_bytes()
                                        .saturating_add(step.transition().retained_bytes()),
                                )
                                .unwrap_or(u64::MAX)
                                .saturating_add(1),
                            )
                            .map_err(|_| Self::admission_denied(&mut admission))?;
                        if transition != step.transition() {
                            continue;
                        }
                        let actual = self
                            .system
                            .state_key_bytes_with_budget(
                                post,
                                IdentityLimits::default(),
                                &mut *admission,
                                self.cancel,
                            )
                            .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                        present |= Self::same_source_bytes(&expected, &actual, &mut admission)?;
                    }
                }
            }
            if !present {
                return Err(self.source_premise_refusal());
            }
        }
        Ok(())
    }

    #[implements("FR-877-AC-10")]
    fn edge_working_bytes(&self) -> u64 {
        u64::try_from(std::mem::size_of::<ProbEdge>() + std::mem::size_of::<Planned>())
            .unwrap_or(u64::MAX)
            .saturating_add(self.largest_key_bytes.saturating_mul(2))
    }

    // -- digital arithmetic ------------------------------------------------

    /// Admit a constructor buffer's complete capacity on the original
    /// caller before a collect, clone or explicit vector allocation.
    #[implements("FR-204-AC-45")]
    fn admit_source_buffer<T>(&self, count: usize) -> Step<()> {
        let Some(admission) = &self.caller_admission else {
            return Ok(());
        };
        let mut admission = admission.borrow_mut();
        let bytes = count
            .checked_mul(std::mem::size_of::<T>())
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or_else(|| Self::admission_error(admission.refusal(ModelKeyError::SizeOverflow)))?;
        admission
            .work(u64::try_from(count).unwrap_or(u64::MAX))
            .map_err(|_| Self::admission_denied(&mut admission))?;
        admission
            .reserve_storage(bytes)
            .map_err(|_| Self::admission_denied(&mut admission))
    }

    /// Extend the existing source buffer owner to requested-layout growth.
    /// Old allocations remain consumed in the original prefix. Geometric
    /// requests follow the existing bounded model-key writer's policy;
    /// allocator-provided excess is not an exact physical-storage guarantee.
    #[implements("FR-204-AC-45")]
    fn reserve_source_capacity<T>(
        admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
        values: &mut Vec<T>,
        additional: usize,
    ) -> Step<()> {
        let Some(admission) = admission else {
            return Ok(());
        };
        {
            let mut admission = admission.borrow_mut();
            admission
                .work(1)
                .map_err(|_| Self::admission_denied(&mut admission))?;
        }
        let mut reserve = |bytes: Option<usize>| -> Step<()> {
            let mut admission = admission.borrow_mut();
            let bytes = bytes
                .and_then(|bytes| u64::try_from(bytes).ok())
                .ok_or_else(|| {
                    Self::admission_error(admission.refusal(ModelKeyError::SizeOverflow))
                })?;
            admission
                .work(bytes)
                .map_err(|_| Self::admission_denied(&mut admission))?;
            admission
                .reserve_storage(bytes)
                .map_err(|_| Self::admission_denied(&mut admission))
        };
        Self::reserve_source_capacity_with(
            values,
            additional,
            &mut Some((&mut reserve, &mut |error| {
                Self::admission_error(admission.borrow_mut().refusal(error))
            })),
        )
    }

    #[implements("FR-204-AC-45")]
    fn reserve_node_capacity(
        admission: Option<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
        nodes: &mut DigitalNodes,
        additional: usize,
    ) -> Step<()> {
        let Some(admission) = admission else {
            return Ok(());
        };
        {
            let mut admission = admission.borrow_mut();
            admission
                .work(1)
                .map_err(|_| Self::admission_denied(&mut admission))?;
        }
        let needed = nodes.len().checked_add(additional);
        let Some(needed) = needed else {
            let mut admission = admission.borrow_mut();
            return Err(Self::admission_error(
                admission.refusal(ModelKeyError::SizeOverflow),
            ));
        };
        if needed > nodes.capacity() {
            let target = nodes
                .capacity()
                .checked_mul(2)
                .map_or(needed, |doubled| needed.max(doubled));
            let bytes = target.checked_mul(std::mem::size_of::<Node>());
            let Some(bytes_u64) = bytes.and_then(|bytes| u64::try_from(bytes).ok()) else {
                let mut admission = admission.borrow_mut();
                return Err(Self::admission_error(
                    admission.refusal(ModelKeyError::SizeOverflow),
                ));
            };
            {
                let mut admission = admission.borrow_mut();
                admission
                    .work(bytes_u64)
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                admission
                    .reserve_storage(bytes_u64)
                    .map_err(|_| Self::admission_denied(&mut admission))?;
            }
            nodes.reserve_exact(target - nodes.len()).map_err(|_| {
                let mut admission = admission.borrow_mut();
                Self::admission_error(admission.refusal(ModelKeyError::Encoding(
                    fsl_eval::simulation::EncodingRefusal::Allocation {
                        requested: bytes.unwrap_or(usize::MAX),
                    },
                )))
            })?;
        }
        Ok(())
    }

    /// The same requested-layout operation for the existing heterogeneous
    /// choices callback owner. `None` retains its unqualified Vec operations.
    #[implements("FR-204-AC-45")]
    fn reserve_source_capacity_with<T, E>(
        values: &mut Vec<T>,
        additional: usize,
        capacity: &mut SourceCapacity<'_, E>,
    ) -> Result<(), E> {
        let Some((reserve, failure)) = capacity.as_mut() else {
            return Ok(());
        };
        let Some(needed) = values.len().checked_add(additional) else {
            reserve(None)?;
            return Err(failure(ModelKeyError::SizeOverflow));
        };
        if needed > values.capacity() {
            let target = values
                .capacity()
                .checked_mul(2)
                .map_or(needed, |doubled| needed.max(doubled));
            let bytes = target.checked_mul(std::mem::size_of::<T>());
            reserve(bytes)?;
            let bytes = bytes.ok_or_else(|| failure(ModelKeyError::SizeOverflow))?;
            values
                .try_reserve_exact(target - values.len())
                .map_err(|_| {
                    failure(ModelKeyError::Encoding(
                        fsl_eval::simulation::EncodingRefusal::Allocation { requested: bytes },
                    ))
                })?;
        }
        Ok(())
    }

    #[implements("FR-204-AC-45")]
    fn source_buffer<T>(&self, count: usize) -> Step<Vec<T>> {
        self.admit_source_buffer::<T>(count)?;
        if self.caller_admission.is_none() {
            return Ok(Vec::with_capacity(count));
        }
        let mut values = Vec::new();
        values.try_reserve_exact(count).map_err(|_| {
            let bytes = count.saturating_mul(std::mem::size_of::<T>());
            let mut admission = self
                .caller_admission
                .as_ref()
                .expect("the constructor caller admission is present")
                .borrow_mut();
            Self::admission_error(admission.refusal(ModelKeyError::Encoding(
                fsl_eval::simulation::EncodingRefusal::Allocation { requested: bytes },
            )))
        })?;
        Ok(values)
    }

    #[implements("FR-204-AC-45")]
    fn copy_model(&self, model: &ModelSimState) -> Step<ModelSimState> {
        match &self.caller_admission {
            Some(admission) => {
                let mut admission = admission.borrow_mut();
                self.system
                    .clone_state_with_budget(
                        model,
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.refusal(error)))
            }
            None => Ok(model.clone()),
        }
    }

    #[implements("FR-204-AC-45")]
    fn copy_schedule(&self, scheduled: &ScheduledIdentity) -> Step<ScheduledIdentity> {
        match &self.caller_admission {
            Some(admission) => {
                let mut admission = admission.borrow_mut();
                self.system
                    .clone_scheduled_identity_with_budget(
                        scheduled,
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.refusal(error)))
            }
            None => Ok(scheduled.clone()),
        }
    }

    #[implements("FR-204-AC-45")]
    fn copy_values(&self, values: &[Value]) -> Step<Vec<Value>> {
        if self.caller_admission.is_none() {
            return Ok(values.to_vec());
        }
        let mut output = self.source_buffer(values.len())?;
        for value in values {
            let mut admission = self
                .caller_admission
                .as_ref()
                .expect("the source caller admission is present")
                .borrow_mut();
            output.push(
                self.system
                    .clone_value_with_budget(
                        value,
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.refusal(error)))?,
            );
        }
        Ok(output)
    }

    #[implements("FR-204-AC-45")]
    fn copy_rewards(&self, rewards: &[(Identifier, Value)]) -> Step<Vec<(Identifier, Value)>> {
        if self.caller_admission.is_none() {
            return Ok(rewards.to_vec());
        }
        let mut output = self.source_buffer(rewards.len())?;
        for (name, value) in rewards {
            let mut admission = self
                .caller_admission
                .as_ref()
                .expect("the source caller admission is present")
                .borrow_mut();
            admission
                .work(
                    u64::try_from(name.as_str().len())
                        .unwrap_or(u64::MAX)
                        .saturating_add(1),
                )
                .map_err(|_| Self::admission_denied(&mut admission))?;
            admission
                .reserve_storage(u64::try_from(name.as_str().len()).unwrap_or(u64::MAX))
                .map_err(|_| Self::admission_denied(&mut admission))?;
            let value = self
                .system
                .clone_value_with_budget(
                    value,
                    IdentityLimits::default(),
                    &mut *admission,
                    self.cancel,
                )
                .map_err(|error| Self::admission_error(admission.refusal(error)))?;
            output.push((name.clone(), value));
        }
        Ok(output)
    }

    #[implements("FR-204-AC-45")]
    fn copy_rational(&self, value: &Rational) -> Step<Rational> {
        match &self.caller_admission {
            Some(admission) => {
                let mut admission = admission.borrow_mut();
                self.system
                    .clone_rational_with_budget(
                        value,
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.refusal(error)))
            }
            None => Ok(value.clone()),
        }
    }

    /// The original scalar evaluator owns operand/intermediate/result
    /// admission. Its meter is borrowed directly from this caller's view.
    #[implements("FR-204-AC-45")]
    fn source_arithmetic(
        &self,
        operation: filament_exact::RationalArithmetic<'_>,
    ) -> Step<Rational> {
        use filament_exact::RationalArithmetic;
        use fsl_eval::simulation::model::ModelRestoreBudget;
        let Some(admission) = &self.caller_admission else {
            return match operation {
                RationalArithmetic::Add(left, right) => Ok(left.add(right)),
                RationalArithmetic::Multiply(left, right) => Ok(left.mul(right)),
                RationalArithmetic::Divide(left, right) => left
                    .div(right)
                    .ok_or_else(|| fault("source-probability-arithmetic-is-defined").into()),
                RationalArithmetic::Subtract(_, _) | RationalArithmetic::Negate(_) => {
                    Err(fault("source-edge-arithmetic-is-add-or-multiply").into())
                }
            };
        };
        let mut admission = admission.borrow_mut();
        admission
            .work(1)
            .map_err(|_| Self::admission_denied(&mut admission))?;
        let bits = filament_exact::rational_arithmetic_bits(operation)
            .to_u64()
            .ok_or_else(|| Self::admission_error(admission.refusal(ModelKeyError::SizeOverflow)))?;
        // The scalar owner uses at most four arithmetic blocks, two gcd
        // copies, and three quotient-work blocks for each exact division.
        // Each block fits the unreduced bound plus one 64-bit division pad.
        let bytes = bits
            .div_ceil(64)
            .saturating_add(1)
            .saturating_mul(8)
            .saturating_mul(12);
        admission
            .reserve_storage(bytes)
            .map_err(|_| Self::admission_denied(&mut admission))?;
        match filament_exact::evaluate_rational_arithmetic(operation, None, admission.meter()) {
            filament_exact::Outcome::Completed(value) => Ok(value),
            filament_exact::Outcome::Incomplete(error) => {
                admission
                    .work(0)
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                Err(Self::admission_error(ProbabilityDocumentError::Accounting(
                    Box::new(error),
                )))
            }
            filament_exact::Outcome::Undefined(_) | filament_exact::Outcome::Refused(_) => {
                Err(fault("source-probability-arithmetic-is-defined").into())
            }
        }
    }

    #[implements("FR-204-AC-45")]
    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_source_trace(&self, trace: &TraceStep) -> Step<TraceStep> {
        Ok(TraceStep {
            choice_source: self.copy_choice_source(trace.choice_source.as_deref())?,
            choice: trace
                .choice
                .as_ref()
                .map(|choice| self.copy_source_action(choice))
                .transpose()?,
            action: trace
                .action
                .as_ref()
                .map(|action| self.copy_schedule(action))
                .transpose()?,
            draw: trace
                .draw
                .as_ref()
                .map(|draw| self.copy_values(draw))
                .transpose()?,
            probability: self.copy_rational(&trace.probability)?,
            elapsed_ticks: trace.elapsed_ticks,
            chain: self.copy_source_hops(&trace.chain)?,
        })
    }

    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_source_hops(&self, hops: &[TraceHop]) -> Step<Vec<TraceHop>> {
        let mut chain = self.source_buffer(hops.len())?;
        for hop in hops {
            chain.push(TraceHop {
                choice_source: self.copy_choice_source(hop.choice_source.as_deref())?,
                choice: hop
                    .choice
                    .as_ref()
                    .map(|choice| self.copy_source_action(choice))
                    .transpose()?,
                action: self.copy_schedule(&hop.action)?,
                draw: self.copy_values(&hop.draw)?,
                probability: self.copy_rational(&hop.probability)?,
                elapsed_ticks: hop.elapsed_ticks,
                reached: self.copy_state(&hop.reached)?,
                target: hop
                    .target
                    .as_ref()
                    .map(|key| self.copy_source_key(key))
                    .transpose()?,
            });
        }
        Ok(chain)
    }

    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_source_bytes(&self, bytes: &[u8]) -> Step<Vec<u8>> {
        let mut copied = self.source_buffer(bytes.len())?;
        copied.extend_from_slice(bytes);
        Ok(copied)
    }

    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_source_schedules(
        &self,
        identities: &[ScheduledIdentity],
    ) -> Step<Vec<ScheduledIdentity>> {
        let mut copied = self.source_buffer(identities.len())?;
        for identity in identities {
            copied.push(self.copy_schedule(identity)?);
        }
        Ok(copied)
    }

    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_source_text(&self, text: &str) -> Step<String> {
        String::from_utf8(self.copy_source_bytes(text.as_bytes())?)
            .map_err(|_| fault("copied-native-text-is-utf8").into())
    }

    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_source_instance(&self, instance: &ModelInstance) -> Step<ModelInstance> {
        Self::copy_source_instance_with(instance, |text| self.copy_source_text(text))
    }

    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_source_instance_with<E>(
        instance: &ModelInstance,
        mut copy_text: impl FnMut(&str) -> Result<String, E>,
    ) -> Result<ModelInstance, E> {
        Ok(ModelInstance {
            population: filament_checked::key::DeclarationKey {
                package: copy_text(&instance.population.package)?,
                node: copy_text(&instance.population.node)?,
            },
            key: copy_text(&instance.key)?,
        })
    }

    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_source_key(&self, key: &ProbKey) -> Step<ProbKey> {
        use super::{Accumulator, Amount};
        let amount = |amount: &Amount| -> Step<Amount> {
            Ok(match amount {
                Amount::Exact(value) => Amount::Exact(self.copy_rational(value)?),
                Amount::AboveBound => Amount::AboveBound,
                Amount::Censored => Amount::Censored,
            })
        };
        let accumulator = key
            .accumulator
            .as_ref()
            .map(|accumulator| -> Step<Accumulator> {
                Ok(match accumulator {
                    Accumulator::Steps {
                        activated,
                        amount: value,
                    } => Accumulator::Steps {
                        activated: *activated,
                        amount: amount(value)?,
                    },
                    Accumulator::Reward {
                        activated,
                        amount: value,
                    } => Accumulator::Reward {
                        activated: *activated,
                        amount: amount(value)?,
                    },
                    Accumulator::CountFraction {
                        true_count,
                        position_count,
                    } => Accumulator::CountFraction {
                        true_count: *true_count,
                        position_count: *position_count,
                    },
                    Accumulator::WeightedFraction {
                        true_sum,
                        total_sum,
                    } => Accumulator::WeightedFraction {
                        true_sum: self.copy_rational(true_sum)?,
                        total_sum: self.copy_rational(total_sum)?,
                    },
                })
            })
            .transpose()?;
        Ok(ProbKey {
            binding: key
                .binding
                .as_ref()
                .map(|binding| self.copy_source_instance(binding))
                .transpose()?,
            activation_binding: key
                .activation_binding
                .as_ref()
                .map(|binding| self.copy_source_instance(binding))
                .transpose()?,
            model: self.copy_source_bytes(&key.model)?,
            monitor: key.monitor,
            accumulator,
            pending: key
                .pending
                .as_ref()
                .map(|pending| -> Step<Pending> {
                    Ok(Pending {
                        identity: self.copy_schedule(&pending.identity)?,
                        random: self.copy_values(&pending.random)?,
                        identity_bytes: self.copy_source_bytes(&pending.identity_bytes)?,
                    })
                })
                .transpose()?,
            certificate_state: key
                .certificate_state
                .as_ref()
                .map(|key| {
                    self.copy_source_bytes(key.as_bytes())
                        .map(ProbabilityProductKey::from_canonical_bytes)
                })
                .transpose()?,
        })
    }

    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_choice_source(&self, source: Option<&ProbKey>) -> Step<Option<Box<ProbKey>>> {
        source
            .map(|key| self.copy_boxed_source_key(key))
            .transpose()
    }

    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_boxed_source_key(&self, key: &ProbKey) -> Step<Box<ProbKey>> {
        self.admit_source_buffer::<ProbKey>(1)?;
        self.copy_source_key(key).map(Box::new)
    }

    #[implements("FR-196-AC-13", "FR-202-AC-25")]
    fn scheduler_choice_source(&self, at: usize) -> Step<Option<Box<ProbKey>>> {
        self.copy_choice_source(Some(&self.nodes[at].key))
    }

    #[implements("FR-204-AC-45")]
    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_source_action(&self, action: &ProductAction) -> Step<ProductAction> {
        match action {
            ProductAction::Identity(identity) => {
                Ok(ProductAction::Identity(self.copy_schedule(identity)?))
            }
            ProductAction::PostState(key) => {
                self.admit_source_buffer::<ProbKey>(1)?;
                Ok(ProductAction::PostState(Box::new(
                    self.copy_source_key(key)?,
                )))
            }
            ProductAction::TerminalStutter
            | ProductAction::UnitDelay
            | ProductAction::EnterIdleDelay
            | ProductAction::EnterIdleTail
            | ProductAction::IdleDelay
            | ProductAction::IdleObserve => Ok(action.clone()),
            ProductAction::Reset => Ok(ProductAction::Reset),
            ProductAction::WorkloadResolve { identity, delay } => {
                Ok(ProductAction::WorkloadResolve {
                    identity: self.copy_schedule(identity)?,
                    delay: *delay,
                })
            }
            ProductAction::FreeDelays(rows) => {
                let mut copied = self.source_buffer(rows.len())?;
                for row in rows {
                    let mut given = self.source_buffer(row.given.len())?;
                    for (identity, delay) in &row.given {
                        given.push((self.copy_schedule(identity)?, *delay));
                    }
                    let mut free = self.source_buffer(row.free.len())?;
                    for (identity, delay) in &row.free {
                        free.push((self.copy_schedule(identity)?, *delay));
                    }
                    copied.push(FreeDelayRow { given, free });
                }
                Ok(ProductAction::FreeDelays(copied))
            }
        }
    }

    #[implements("FR-204-AC-45")]
    fn same_source_action(&self, left: &ProductAction, right: &ProductAction) -> Step<bool> {
        let Some(admission) = &self.caller_admission else {
            return Ok(same_action(left, right));
        };
        let mut admission = admission.borrow_mut();
        match (left, right) {
            (ProductAction::Identity(left), ProductAction::Identity(right)) => {
                let left = self
                    .system
                    .pending_key_bytes_with_budget(
                        left,
                        &[],
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                let right = self
                    .system
                    .pending_key_bytes_with_budget(
                        right,
                        &[],
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                Self::same_source_bytes(&left, &right, &mut admission)
            }
            (ProductAction::PostState(left), ProductAction::PostState(right)) => {
                if left.binding.is_some()
                    || left.activation_binding.is_some()
                    || left.monitor.is_some()
                    || left.accumulator.is_some()
                    || left.pending.is_some()
                    || right.binding.is_some()
                    || right.activation_binding.is_some()
                    || right.monitor.is_some()
                    || right.accumulator.is_some()
                    || right.pending.is_some()
                {
                    return Err(self.source_premise_refusal());
                }
                admission
                    .work(
                        u64::try_from(left.model.len().min(right.model.len()))
                            .unwrap_or(u64::MAX)
                            .saturating_mul(2)
                            .saturating_add(1),
                    )
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                Ok(left == right)
            }
            _ => {
                admission
                    .work(1)
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                Ok(same_action(left, right))
            }
        }
    }

    /// Admit each ordinary clock comparison before its existing concrete
    /// `holds` call. The constraint interpretation and short-circuit order
    /// remain owned by PlaceConstraint.
    #[implements("FR-204-AC-45")]
    fn constraints_hold(
        &self,
        constraints: &[PlaceConstraint],
        clocks: &ClockValuation,
    ) -> Step<bool> {
        use fsl_eval::simulation::model::ModelRestoreBudget;
        for constraint in constraints {
            if let Some(admission) = &self.caller_admission {
                let mut admission = admission.borrow_mut();
                admission
                    .work(1)
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                let Some(value) = clocks.get(constraint.place()) else {
                    return Ok(false);
                };
                let bound = constraint.bound();
                for integer in [
                    value.numerator(),
                    value.denominator(),
                    bound.numerator(),
                    bound.denominator(),
                ] {
                    admission
                        .integer(integer)
                        .map_err(|_| Self::admission_denied(&mut admission))?;
                    admission
                        .work(integer.magnitude_bits().saturating_add(1))
                        .map_err(|_| Self::admission_denied(&mut admission))?;
                }
                if constraint.op() != filament_checked::model::task::ClockOp::Equal {
                    let left = i128::from(value.numerator().magnitude_bits())
                        + i128::from(bound.denominator().magnitude_bits());
                    let right = i128::from(bound.numerator().magnitude_bits())
                        + i128::from(value.denominator().magnitude_bits());
                    let bits = left.max(right);
                    if let Err(error) = admission.meter().charge(
                        filament_exact::Charge::new(
                            filament_exact::ChargePoint::OrderingArithmetic,
                        )
                        .exact_size(filament_exact::LimitKind::IntegerBits, Integer::from(bits)),
                    ) {
                        admission
                            .work(0)
                            .map_err(|_| Self::admission_denied(&mut admission))?;
                        return Err(Self::admission_error(ProbabilityDocumentError::Accounting(
                            Box::new(error),
                        )));
                    }
                    // Rational::cmp constructs two Integer::mul outputs. The
                    // integer owner rounds each output to an even u32 count.
                    let limbs = u64::try_from(bits).unwrap_or(u64::MAX).div_ceil(64);
                    admission
                        .reserve_storage(limbs.saturating_mul(16))
                        .map_err(|_| Self::admission_denied(&mut admission))?;
                }
            }
            if !constraint.holds(clocks) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[implements("FR-204-AC-45")]
    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    fn copy_state(&self, state: &DState) -> Step<DState> {
        if self.caller_admission.is_none() {
            return Ok(state.clone());
        }
        if state.residual.is_some() || state.window.is_some() {
            return Err(self.source_premise_refusal());
        }
        self.admit_source_buffer::<u64>(state.clocks.len())?;
        let corner = state
            .corner
            .as_ref()
            .map(|corner| -> Step<Vec<u64>> {
                let mut copied = self.source_buffer(corner.len())?;
                copied.extend_from_slice(corner);
                Ok(copied)
            })
            .transpose()?;
        let mut tied = self.source_buffer(state.tied.len())?;
        for identity in &state.tied {
            tied.push(self.copy_schedule(identity)?);
        }
        Ok(DState {
            model: self.copy_model(&state.model)?,
            activation: state.activation,
            clocks: state.clocks.clone(),
            corner,
            deadline: state.deadline,
            tail: state.tail,
            tied,
            residual: None,
            window: None,
        })
    }

    #[implements("FR-204-AC-45")]
    fn admit_source_region(&self, dimensions: usize) -> Step<()> {
        if let Some(admission) = &self.caller_admission {
            let mut admission = admission.borrow_mut();
            let count = u64::try_from(dimensions).unwrap_or(u64::MAX);
            admission
                .work(count.saturating_mul(count).saturating_add(count))
                .map_err(|_| Self::admission_denied(&mut admission))?;
            admission
                .reserve_storage(
                    u64::try_from(Region::construction_storage_bound(dimensions))
                        .unwrap_or(u64::MAX),
                )
                .map_err(|_| Self::admission_denied(&mut admission))?;
        }
        Ok(())
    }

    #[implements("FR-204-AC-45")]
    fn admit_source_rational_copy(&self, value: &Rational) -> Step<()> {
        if let Some(admission) = &self.caller_admission {
            let mut admission = admission.borrow_mut();
            for integer in [value.numerator(), value.denominator()] {
                admission
                    .integer(integer)
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                admission
                    .work(integer.magnitude_bits().saturating_add(1))
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                admission
                    .reserve_storage(
                        u64::try_from(integer.copy_footprint().bytes).unwrap_or(u64::MAX),
                    )
                    .map_err(|_| Self::admission_denied(&mut admission))?;
            }
        }
        Ok(())
    }

    #[implements("FR-204-AC-45")]
    fn valuation(&self, clocks: &[u64]) -> Step<ClockValuation> {
        if let Some(admission) = &self.caller_admission {
            // u64 inputs use Integer's inline representation. Admit both
            // operands before Rational::new's native gcd/division; no eager
            // BigInt or per-clock cached denominator is constructed.
            let denominator = Integer::from(self.scale);
            {
                let mut admission = admission.borrow_mut();
                admission
                    .integer(&denominator)
                    .map_err(|_| Self::admission_denied(&mut admission))?;
            }
            let mut values = self.source_buffer(clocks.len())?;
            for value in clocks {
                let numerator = Integer::from(*value);
                let mut admission = admission.borrow_mut();
                admission
                    .integer(&numerator)
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                admission
                    .work(
                        numerator
                            .magnitude_bits()
                            .saturating_add(denominator.magnitude_bits())
                            .saturating_add(1),
                    )
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                values.push(
                    Rational::new(numerator, denominator.clone())
                        .map_err(|_| fault("scale-is-positive"))?,
                );
            }
            return Ok(ClockValuation::new(values));
        }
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

    #[implements("FR-204-AC-45")]
    fn digital(&self, valuation: &ClockValuation) -> Step<Vec<u64>> {
        if let Some(admission) = &self.caller_admission {
            let count = valuation.values().len().min(self.caps.len());
            let mut clocks = self.source_buffer(count)?;
            for (value, cap) in valuation.values().iter().zip(&self.caps) {
                let mut admission = admission.borrow_mut();
                admission
                    .integer(value.numerator())
                    .and_then(|()| admission.integer(value.denominator()))
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                admission
                    .work(
                        value
                            .numerator()
                            .magnitude_bits()
                            .saturating_add(value.denominator().magnitude_bits())
                            .saturating_add(1),
                    )
                    .map_err(|_| Self::admission_denied(&mut admission))?;
                // For reduced n/d and an exact nonnegative u64 result of
                // n*scale/d, d divides scale and n and d both fit u64.
                // The u128 product is exact and needs no BigInt buffer.
                if value.numerator().magnitude_bits() > 64
                    || value.denominator().magnitude_bits() > 64
                {
                    return Err(fault("clock-on-grid").into());
                }
                let units = value
                    .numerator()
                    .to_u64()
                    .zip(value.denominator().to_u64())
                    .and_then(|(numerator, denominator)| {
                        let scaled = u128::from(numerator) * u128::from(self.scale);
                        let denominator = u128::from(denominator);
                        (denominator != 0 && scaled % denominator == 0)
                            .then(|| u64::try_from(scaled / denominator).ok())
                            .flatten()
                    })
                    .ok_or_else(|| fault("clock-on-grid"))?;
                clocks.push(units.min(*cap));
            }
            return Ok(clocks);
        }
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

    /// Whether a predicate the claim reads compares a clock, so that a later
    /// region of an idle wait can change its letter.
    fn reads_clock(&self) -> bool {
        self.form.reads().iter().any(|(_, predicate)| {
            predicate
                .clock_parts()
                .into_iter()
                .flatten()
                .next()
                .is_some()
        })
    }

    #[implements("FR-204-AC-21")]
    #[implements("FR-877-AC-12", "FR-877-AC-17")]
    fn deadline_bound(&self) -> Step<Option<u64>> {
        if self.source_mode {
            return Ok((!self.lattice_elapsed).then_some(self.subdivisions));
        }
        match &self.form {
            Form::Deadline { bound, .. } => self.bound_units(bound).map(Some),
            Form::Elapsed { window, .. } => self.bound_units(window).map(Some),
            Form::Window(window) => window
                .horizon
                .elapsed()
                .map(|horizon| self.bound_units(horizon).map(Some))
                .unwrap_or(Ok(None)),
            Form::WindowFormula { .. } | Form::MeanTime { .. } | Form::Labels(_) => Ok(None),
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
    /// state a move leaves, aged by the drawn delay `elapsed` (grid ticks, a
    /// whole number of base units) with expiry, then read at each position of
    /// `letters`, in normal form. A region delay arrives in `race_residual`
    /// from `residual::successor`. `reached` takes the residual, and its model
    /// clocks are packed with the obligation clocks: each fraction moved to
    /// its rank among them, so that grid and key agree on every class.
    #[implements("FR-204-AC-21", "FR-196-AC-19")]
    fn residual_after(
        &self,
        source: &Residual<()>,
        reached: &mut DState,
        letters: &[Vec<bool>],
        elapsed: u64,
    ) -> Step<()> {
        let formula = self.formula()?;
        let mut places = self.tick_places(&reached.clocks);
        let mut residual = match &self.race_residual {
            Some(delayed) => residual::normalize(&mut places, delayed.clone()),
            None => {
                let units = self.drawn_units(elapsed)?;
                residual::advance(formula, &mut places, source.clone(), &mut |obligation| {
                    residual::Place {
                        integer: obligation.place.integer.saturating_add(units),
                        class: obligation.place.class,
                    }
                })
            }
        };
        for truths in letters {
            let letter = |atom: usize| truths.get(atom).copied().unwrap_or(false);
            residual = residual::read(formula, &mut places, residual, &letter, &());
        }
        reached.clocks = self.place_ticks(&places, &reached.clocks);
        self.admit_clocks(&residual)?;
        reached.residual = Some(residual);
        Ok(())
    }

    /// The whole base units of a drawn delay of `elapsed` grid ticks. A drawn
    /// delay is a whole number of base units, so it keeps every fraction class
    /// and every tie among the clocks.
    fn drawn_units(&self, elapsed: u64) -> Step<u64> {
        if elapsed % self.subdivisions != 0 {
            return Err(fault("a-drawn-window-delay-is-whole-base-units").into());
        }
        Ok(elapsed / self.subdivisions)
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
        let formula = self.formula()?;
        let member = residual::encode(residual);
        let read = residual::read_key(formula, &member, &classes);
        filament_canonical::drop_value(member);
        read.map(|_| ())
            .map_err(|_| fault("a-window-key-reads-back-in-normal-form").into())
    }

    #[implements("FR-204-AC-45", "FR-196-AC-21")]
    fn local(&mut self, model: &ModelSimState) -> Step<Rc<Local>> {
        let key = self.model_key(model)?;
        if let Some(known) = self.locals.get_by(&key, &mut |left, right| {
            Self::source_bytes_compare(self.caller_admission.as_ref(), left, right)
        })? {
            return Ok(Rc::clone(known));
        }
        super::observe_relation_construction();
        let actions = match &self.caller_admission {
            Some(admission) => {
                let mut admission = admission.borrow_mut();
                let (actions, findings) = self
                    .system
                    .actions_with_budget_and_findings(
                        model,
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.expansion_refusal(error)))?;
                self.source_findings(&findings)?;
                actions.ok_or_else(|| self.source_premise_refusal())?
            }
            None => self
                .system
                .actions(model)
                .map_err(ProductRefusal::Expansion)?
                .map_err(|undecided| {
                    Halt::from(ProductRefusal::UndecidedSuccessor(Box::new(undecided)))
                })?,
        };
        self.qualify_source_action_context(model, &actions)?;
        let steps = if self.caller_admission.is_some() {
            self.admitted_source_steps(model)?
        } else {
            self.timed.guarded_steps(model).map_err(|stop| match stop {
                // An undefined or refused guard leaves the successor relation
                // unknown (ADR-018 UE-6 / V-6).
                TimedStop::Undefined(_) => {
                    ProductRefusal::UndecidedSuccessor(Box::new(UndecidedSuccessor {
                        state: StateKey::from_canonical_bytes(key.clone()),
                        undefined: None,
                    }))
                    .into()
                }
                TimedStop::Undecided(reading)
                    if matches!(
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
            })?
        };
        self.qualify_source_step_support(&steps, &actions)?;
        let invariants = self.invariants(model)?;
        let urgent = match &self.caller_admission {
            Some(admission) => {
                let mut admission = admission.borrow_mut();
                let result = self
                    .timed
                    .is_urgent_with_steps_and_budget(
                        model,
                        &steps,
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                drop(admission);
                result.map_err(|stop| self.source_timed_refusal(stop))?
            }
            None => self.timed.is_urgent(model).map_err(timed_refusal)?,
        };
        if self.caller_admission.is_some() {
            self.reserve_working_bytes(
                u64::try_from(std::mem::size_of::<Local>())
                    .unwrap_or(u64::MAX)
                    .saturating_add(u64::try_from(key.len()).unwrap_or(u64::MAX)),
            )?;
        }
        let local = Rc::new(Local {
            actions,
            steps,
            quiescent: invariants.is_empty() && !urgent,
            invariants,
            urgent,
        });
        let admission = self.caller_admission.as_ref();
        self.locals
            .insert_by(key, Rc::clone(&local), admission, &mut |left, right| {
                Self::source_bytes_compare(admission, left, right)
            })?;
        Ok(local)
    }

    /// Query physical post invariants without expanding its later kernels.
    #[implements("FR-204-AC-45", "FR-196-AC-21")]
    fn invariants(&self, model: &ModelSimState) -> Step<Vec<PlaceConstraint>> {
        match &self.caller_admission {
            Some(admission) => {
                let mut admission = admission.borrow_mut();
                let result = self
                    .timed
                    .invariants_with_budget(
                        model,
                        IdentityLimits::default(),
                        &mut *admission,
                        self.cancel,
                    )
                    .map_err(|error| Self::admission_error(admission.refusal(error)))?;
                drop(admission);
                result.map_err(|stop| self.source_timed_refusal(stop))
            }
            None => self.timed.invariants(model).map_err(timed_refusal),
        }
    }

    /// The state after one more digital unit, or `None` when the delay is
    /// not admissible (urgent, or a time invariant fails after it).
    #[implements("FR-204-AC-45")]
    fn unit_delay(&self, local: &Local, state: &DState) -> Step<Option<(Vec<u64>, Option<u64>)>> {
        if local.urgent {
            return Ok(None);
        }
        let clocks: Vec<u64> = if self.caller_admission.is_some() {
            let mut clocks = self.source_buffer(state.clocks.len().min(self.caps.len()))?;
            clocks.extend(
                state
                    .clocks
                    .iter()
                    .zip(&self.caps)
                    .map(|(value, cap)| digital_grid::tick(*value, *cap)),
            );
            clocks
        } else {
            state
                .clocks
                .iter()
                .zip(&self.caps)
                .map(|(value, cap)| digital_grid::tick(*value, *cap))
                .collect()
        };
        let valuation = self.valuation(&clocks)?;
        if !self.constraints_hold(&local.invariants, &valuation)? {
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
    #[implements("FR-877-AC-12", "FR-877-AC-17")]
    #[implements("FR-204-AC-45")]
    #[implements("FR-187-AC-3")]
    fn enabled<'local>(
        &mut self,
        local: &'local Local,
        model: &ModelSimState,
        clocks: &[u64],
    ) -> Step<Vec<Enabled<'local>>> {
        self.enabled_with(local, model, clocks, false)
    }

    /// Discover possible identities without selecting or discharging any draw.
    #[implements("FR-187-AC-3", "FR-204-AC-43", "FR-204-AC-45")]
    fn potential_enabled<'local>(
        &mut self,
        local: &'local Local,
        model: &ModelSimState,
        clocks: &[u64],
    ) -> Step<Vec<Enabled<'local>>> {
        self.enabled_with(local, model, clocks, true)
    }

    #[implements(
        "FR-187-AC-3",
        "FR-877-AC-12",
        "FR-877-AC-17",
        "FR-204-AC-43",
        "FR-204-AC-45"
    )]
    fn enabled_with<'local>(
        &mut self,
        local: &'local Local,
        model: &ModelSimState,
        clocks: &[u64],
        potential: bool,
    ) -> Step<Vec<Enabled<'local>>> {
        let valuation = self.valuation(clocks)?;
        let mut found = self.source_buffer(local.actions.len())?;
        for action in &local.actions {
            let mut draws = self.source_buffer(action.draws.len())?;
            for draw in &action.draws {
                let mut posts = self.source_buffer(draw.successors.len())?;
                for (transition, post) in &draw.successors {
                    let Some(step) = local
                        .steps
                        .iter()
                        .find(|step| step.transition() == transition)
                    else {
                        continue;
                    };
                    let mut enabled = false;
                    for part in step.parts() {
                        if self.constraints_hold(part, &valuation)? {
                            enabled = true;
                            break;
                        }
                    }
                    if !enabled {
                        continue;
                    }
                    if self.symbolic_elapsed && !step.carries().is_empty() {
                        return Err(ProductRefusal::TimedFormShape {
                            span: self.claim.span,
                            claim: self.claim.occurrence().cloned(),
                            member: self.claim.timed_form_member_path(),
                        }
                        .into());
                    }
                    self.admit_source_buffer::<Rational>(valuation.values().len())?;
                    for value in valuation.values() {
                        self.admit_source_rational_copy(value)?;
                    }
                    for (_, value) in step.resets() {
                        self.admit_source_rational_copy(value)?;
                    }
                    let reset = step.reset(&valuation);
                    let invariants = self.invariants(post)?;
                    if !self.constraints_hold(&invariants, &reset)? {
                        continue;
                    }
                    self.admit_source_buffer::<usize>(step.resets().len())?;
                    self.admit_source_buffer::<(usize, usize)>(step.carries().len())?;
                    posts.push(EnabledPost {
                        model: self.copy_model(post)?,
                        clocks: self.digital(&reset)?,
                        resets: step.resets().iter().map(|(place, _)| *place).collect(),
                        carries: step.carries().to_vec(),
                    });
                }
                draws.push(EnabledDraw {
                    transition: &draw.transition,
                    random: self.copy_values(&draw.random)?,
                    probability: self.copy_rational(&draw.probability)?,
                    rewards: self.copy_rewards(&draw.rewards)?,
                    posts,
                });
            }
            if draws.iter().all(|draw| draw.posts.is_empty()) {
                continue;
            }
            if !potential {
                if let Some(blocked) = draws.iter().find(|draw| draw.posts.is_empty()) {
                    self.refuse_enabled_draw_posts(model, &action.identity, blocked)?;
                }
            }
            found.push(Enabled {
                identity: self.copy_schedule(&action.identity)?,
                draws,
            });
        }
        Ok(found)
    }

    /// Validate only a selected workload identity, after its positive PM2 choice.
    #[implements("FR-187-AC-3", "FR-204-AC-20", "FR-204-AC-45")]
    fn validate_current_posts(&self, model: &ModelSimState, action: &Enabled<'_>) -> Step<()> {
        if let Some(draw) = self.nonunique_current_draw(action)? {
            return self.refuse_enabled_draw_posts(model, &action.identity, draw);
        }
        Ok(())
    }

    #[implements("FR-187-AC-3", "FR-204-AC-20", "FR-204-AC-45")]
    fn nonunique_current_draw<'draw, 'local>(
        &self,
        action: &'draw Enabled<'local>,
    ) -> Step<Option<&'draw EnabledDraw<'local>>> {
        for draw in &action.draws {
            self.poll()?;
            if draw.probability.is_zero() {
                continue;
            }
            if draw.posts.len() != 1 {
                return Ok(Some(draw));
            }
        }
        Ok(None)
    }

    #[implements("FR-187-AC-3", "FR-204-AC-45")]
    fn refuse_enabled_draw_posts(
        &self,
        model: &ModelSimState,
        identity: &ScheduledIdentity,
        draw: &EnabledDraw<'_>,
    ) -> Step<()> {
        let (_, state) = self
            .system
            .state_key(
                model,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| fault("state-key-encodes"))?;
        Err(crate::analyze::reference_output::not_markov(
            self.system,
            Box::new(NotMarkov {
                state,
                transition: self.copy_schedule(identity)?,
                drawn_transition: draw.transition.clone(),
                random: draw.random.clone(),
                post_states: u64::try_from(draw.posts.len())
                    .expect("supported targets have at most 64-bit usize"),
                post_state_examples: if draw.posts.is_empty() {
                    Vec::new()
                } else {
                    self.not_markov_post_keys(&draw.posts)?
                },
            }),
            self.cancel,
        )
        .into())
    }

    /// Retain model-state evidence from the actual filtered draw. Filtering
    /// preserves the source draw's distinct canonical model-state order.
    #[implements("FR-204-AC-45")]
    fn not_markov_post_keys(&self, posts: &[EnabledPost]) -> Step<Vec<StateKey>> {
        let mut keys: Vec<StateKey> = Vec::with_capacity(posts.len().min(2));
        for post in posts.iter().take(2) {
            self.poll()?;
            let key = StateKey::from_canonical_bytes(self.model_key(&post.model)?);
            if keys.last().is_some_and(|previous| previous >= &key) {
                return Err(fault("filtered-post-model-keys-are-distinct-and-ordered").into());
            }
            keys.push(key);
        }
        Ok(keys)
    }

    // -- keys and truths ---------------------------------------------------

    /// The source walk has no objective binding, monitor or tied lattice
    /// control. Only its private progress clock extends the ordinary region.
    #[implements("FR-196-AC-6", "FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
    fn admitted_source_key(&self, state: &DState) -> Step<ProbabilityProductKey> {
        if !self.source_mode
            || self.lattice_elapsed
            || !state.tied.is_empty()
            || !matches!(self.form, Form::Labels(_))
            || self.subdivisions == 1
        {
            return Err(fault("admitted-source-is-an-ordinary-dense-source").into());
        }
        let admission = self
            .caller_admission
            .as_ref()
            .ok_or_else(|| fault("source-caller-admission-exists"))?;
        let dimensions = self.caps.len().saturating_add(1);
        self.reserve_working_bytes(
            u64::try_from(dimensions)
                .unwrap_or(u64::MAX)
                .saturating_mul(
                    u64::try_from(
                        std::mem::size_of::<RegionClock>()
                            + std::mem::size_of::<ClaimClock>()
                            + 4 * std::mem::size_of::<u64>()
                            + std::mem::size_of::<(JsonValue, u64, u64)>(),
                    )
                    .unwrap_or(u64::MAX),
                ),
        )?;
        let clocks = state
            .clocks
            .iter()
            .zip(&self.caps)
            .map(|(value, cap)| (JsonValue::Null, *value, *cap))
            .collect();
        let deadline = state.deadline.map(|elapsed| (self.subdivisions, elapsed));
        let (clocks, claim_clocks) = self.region_places(clocks, deadline, None, &[])?;
        let model = self.model_key(&state.model)?;
        let key = RegionKey {
            binding: None,
            discrete: JsonValue::Null,
            unit: JsonValue::Null,
            scale: self.base_scale,
            clocks,
            claim_clocks,
            tail: match state.tail {
                Tail::Running => DigitalTail::Running,
                Tail::IdleReady => DigitalTail::IdleReady,
                Tail::IdleDelayed => DigitalTail::IdleDelayed,
                Tail::IdleEntry => DigitalTail::IdleEntry,
            },
            monitor: None,
            accumulator: None,
            pending: None,
            corner: None,
        };
        let mut admission = admission.borrow_mut();
        key.encode_from_canonical_with_budget(
            &model,
            &self.source_clock_identities,
            None,
            &self.timed.source().unit_node,
            IdentityLimits::default(),
            &mut *admission,
            self.cancel,
        )
        .map_err(|error| Self::admission_error(admission.refusal(error)))
    }

    #[implements("FR-196-AC-6", "FR-196-AC-10")]
    #[implements("FR-201-AC-81")]
    #[implements("FR-877-AC-9", "FR-877-AC-10")]
    #[implements("FR-204-AC-55", "FR-204-AC-56")]
    #[implements("FR-196-AC-32", "FR-920-AC-15")]
    fn key_of(
        &self,
        state: &DState,
        binding: usize,
        monitor: Option<MonitorState>,
        pending: Option<Pending>,
    ) -> Step<ProbKey> {
        if self.symbolic_elapsed
            && (self.timed.live_clocks(&state.model)
                != u64::try_from(self.caps.len()).unwrap_or(u64::MAX)
                || self
                    .timed
                    .places()
                    .iter()
                    .any(|place| !self.timed.live(place, &state.model)))
        {
            return Err(ProductRefusal::TimedFormShape {
                span: self.claim.span,
                claim: self.claim.occurrence().cloned(),
                member: self.claim.timed_form_member_path(),
            }
            .into());
        }
        let certificate_state = self.certificate_key(state, binding, monitor, pending.as_ref())?;
        if self.caller_admission.is_some() {
            self.reserve_working_bytes(
                u64::try_from(certificate_state.as_bytes().len()).unwrap_or(u64::MAX),
            )?;
        }
        // A window fraction keeps its exact sums in the product key, read as
        // its terminal value `t/T` (FR-920).
        let accumulator = match (&self.form, &state.window) {
            (Form::Window(window), Some(WindowControl::Interval { phase, amount })) => {
                let activated =
                    !matches!(phase, IntervalPhase::Inactive | IntervalPhase::Unactivated);
                let amount = if *phase == IntervalPhase::Censored {
                    fsl_eval::probabilistic::Amount::Censored
                } else {
                    match amount {
                        super::window::Amount::Exact(value) => {
                            fsl_eval::probabilistic::Amount::Exact(value.clone())
                        }
                        super::window::Amount::AboveBound => {
                            fsl_eval::probabilistic::Amount::AboveBound
                        }
                    }
                };
                Some(match &window.measure {
                    WindowMeasure::Steps { .. } => super::Accumulator::Steps { activated, amount },
                    WindowMeasure::Accumulate { .. } => {
                        super::Accumulator::Reward { activated, amount }
                    }
                    WindowMeasure::Fraction { .. } => {
                        return Err(fault("window-interval-control-is-no-fraction").into());
                    }
                })
            }
            (
                Form::Window(_),
                Some(WindowControl::Fraction {
                    weighted, total, ..
                }),
            ) => Some(super::Accumulator::WeightedFraction {
                true_sum: weighted.clone(),
                total_sum: total.clone(),
            }),
            _ => None,
        };
        Ok(ProbKey {
            binding: self.bindings[binding].instance.clone(),
            activation_binding: self.bindings[binding].activation_binding.clone(),
            model: certificate_state.as_bytes().to_vec(),
            monitor,
            accumulator,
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
    #[implements("FR-920-AC-1", "FR-920-AC-2")]
    #[implements("FR-201-AC-81")]
    #[implements("FR-877-AC-9", "FR-877-AC-10")]
    #[implements("FR-204-AC-35")]
    #[implements("FR-196-AC-32", "FR-920-AC-15", "FR-204-AC-59")]
    #[implements("FR-196-AC-25", "FR-196-AC-28")]
    fn certificate_key(
        &self,
        state: &DState,
        binding_index: usize,
        monitor: Option<MonitorState>,
        pending: Option<&Pending>,
    ) -> Step<ProbabilityProductKey> {
        if self.caller_admission.is_some() {
            return self.certificate_metadata(
                self.admitted_source_key(state)?,
                state,
                binding_index,
                pending,
            );
        }
        let (discrete, _) = self
            .system
            .state_key(
                &state.model,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| fault("certificate-discrete-state-key-encodes"))?;
        let discrete: JsonValue = serde_json::from_slice(&discrete)
            .map_err(|_| fault("certificate-discrete-state-key-is-json"))?;
        let binding = self.bindings[binding_index]
            .reference
            .as_ref()
            .map(|reference| {
                let text = fsl_eval::simulation::model::reference_canonical_text(reference)
                    .map_err(|_| fault("certificate-binding-encodes"))?;
                serde_json::from_str(&text).map_err(|_| fault("certificate-binding-is-json"))
            })
            .transpose()?;
        let binding = if self.bindings[binding_index].each.is_none()
            && matches!(&self.form, Form::Window(window) if window.on_each)
        {
            None
        } else {
            binding
        };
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
        // FR-920: a time-window measure keys its window clock in the claim
        // clock slot, with its own monitor and accumulator members.
        let window_key = match (&self.form, &state.window) {
            (Form::Window(window), Some(control)) => {
                if self.subdivisions != 1 {
                    return Err(fault("a-window-key-is-digital").into());
                }
                let elapsed = window
                    .horizon
                    .elapsed()
                    .map(|horizon| {
                        self.bound_units(horizon)
                            .map(|limit| (limit, state.deadline.unwrap_or(0)))
                    })
                    .transpose()?;
                let remaining = window
                    .horizon
                    .positions()
                    .then(|| window.remaining(state.deadline.unwrap_or(0)));
                let (monitor, accumulator) = window_members(
                    control,
                    &window.measure,
                    self.window_reward.as_ref(),
                    remaining,
                )?;
                Some((monitor, accumulator, elapsed))
            }
            _ => None,
        };
        let deadline = match state
            .deadline
            .filter(|_| measure.is_none() && window_key.is_none())
        {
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
        // The residual's monitor member is built last, after every step that can
        // refuse, and handed to a consumer that drops it from a heap stack: a
        // deep member is not stack-safe to drop (QSL-3996).
        let with_residual = |monitor: Option<JsonValue>| match &state.residual {
            Some(residual) => Some(residual::monitor_key(residual)),
            None => monitor,
        };
        let tail = match state.tail {
            Tail::Running => DigitalTail::Running,
            Tail::IdleReady => DigitalTail::IdleReady,
            Tail::IdleDelayed => DigitalTail::IdleDelayed,
            Tail::IdleEntry => DigitalTail::IdleEntry,
        };
        let key = if self.subdivisions == 1 {
            let tied_pending = self.tied_pending(&state.tied)?;
            let input = DigitalProductKeyInput {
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
                deadline: deadline
                    .filter(|_| window_key.is_none())
                    .map(|(limit, elapsed)| DigitalDeadlineKey { limit, elapsed }),
                tail,
                monitor: match &window_key {
                    Some((monitor, _, _)) => Some(monitor.clone().into()),
                    None => with_residual(monitor).map(Into::into),
                },
                accumulator: window_key.as_ref().and_then(|(_, accumulator, _)| {
                    (!accumulator.is_null()).then(|| accumulator.clone())
                }),
                pending: tied_pending,
                elapsed: measure,
                window: window_key.as_ref().and_then(|(_, _, clock)| *clock),
            };
            if let (
                true,
                Some(WindowControl::Fraction {
                    weighted, total, ..
                }),
            ) = (
                matches!(&self.form, Form::Window(window) if matches!(window.measure, WindowMeasure::Fraction { weight: FractionWeight::Delay, .. })),
                &state.window,
            )
            {
                self.poll()?;
                let mut meter = self.system.fresh_meter();
                let scale = Rational::from_integer(Integer::from(self.base_scale));
                let true_sum = super::window::duration_arithmetic(
                    filament_exact::RationalArithmetic::Divide(weighted, &scale),
                    &mut meter,
                )?;
                let total_sum = super::window::duration_arithmetic(
                    filament_exact::RationalArithmetic::Divide(total, &scale),
                    &mut meter,
                )?;
                let working_bytes = self
                    .working_bytes
                    .as_ref()
                    .ok_or_else(|| fault("legacy-working-storage-exists"))?;
                let mut used = working_bytes.get();
                let mut admission = fsl_replay::ProbabilityKeyAdmission::new(
                    &mut meter,
                    &mut used,
                    self.max_working_bytes,
                    self.cancel,
                );
                let result = fsl_replay::digital_probability_product_key_with_delay(
                    input,
                    &self.timed.source().unit_node,
                    &true_sum,
                    &total_sum,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    self.cancel,
                )
                .and_then(|key| self.certificate_metadata_with_budget(key, state, binding_index, pending, &mut admission))
                .map_err(|error| ProductRefusal::Document(Box::new(admission.refusal(error))));
                working_bytes.set(used);
                return result.map_err(Halt::from);
            }
            super::product_key::digital(input)
        } else {
            let boundary_region = matches!(&self.form, Form::MeanTime { .. });
            let obligations = self.obligation_fractions(state);
            let (clocks, claim_clocks) =
                self.region_places(clocks, deadline, measure, &obligations)?;
            self.check_window_key(state, &clocks)?;
            let pending = self.tied_pending(&state.tied)?;
            super::product_key::region(RegionKey {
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
                monitor: with_residual(monitor).map(Into::into),
                accumulator: None,
                pending,
            })
        }
        .map_err(|_| fault("certificate-timed-product-key-encodes"))?;
        self.certificate_metadata(key, state, binding_index, pending)
    }

    /// Set native instance/phase and public draw slots using the same caller.
    #[implements("FR-196-AC-25", "FR-196-AC-28")]
    fn certificate_metadata(
        &self,
        key: ProbabilityProductKey,
        state: &DState,
        binding: usize,
        pending: Option<&Pending>,
    ) -> Step<ProbabilityProductKey> {
        if pending.is_none() && state.activation.is_none() {
            return Ok(key);
        }
        self.with_key_budget(|budget| {
            self.certificate_metadata_with_budget(key, state, binding, pending, budget)
        })
    }

    /// Borrow the original key caller and retain its spent storage on failure.
    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    fn with_key_budget<T>(
        &self,
        apply: impl FnOnce(&mut dyn ModelKeyBudget) -> Result<T, ModelKeyError>,
    ) -> Step<T> {
        if let Some(admission) = &self.caller_admission {
            let mut admission = admission.borrow_mut();
            return apply(&mut *admission)
                .map_err(|error| Self::admission_error(admission.refusal(error)));
        }
        let mut meter = self.system.fresh_meter();
        let working_bytes = self
            .working_bytes
            .as_ref()
            .ok_or_else(|| fault("legacy-working-storage-exists"))?;
        let mut used = working_bytes.get();
        let mut admission = ProbabilityKeyAdmission::new(
            &mut meter,
            &mut used,
            self.max_working_bytes,
            self.cancel,
        );
        let result = apply(&mut admission)
            .map_err(|error| ProductRefusal::Document(Box::new(admission.refusal(error))));
        working_bytes.set(used);
        result.map_err(Halt::from)
    }

    /// The metadata operations share their caller with the native base-key encoder.
    #[implements("FR-196-AC-25", "FR-196-AC-28")]
    fn certificate_metadata_with_budget(
        &self,
        key: ProbabilityProductKey,
        state: &DState,
        binding: usize,
        pending: Option<&Pending>,
        budget: &mut dyn ModelKeyBudget,
    ) -> Result<ProbabilityProductKey, ModelKeyError> {
        let key = match pending {
            Some(pending) => key.with_pending_with_budget(
                &pending.identity_bytes,
                IdentityLimits::default(),
                budget,
                self.cancel,
            )?,
            None => key,
        };
        match state.activation {
            Some(phase) => {
                let instance = self.bindings[binding]
                    .each
                    .as_ref()
                    .or_else(|| {
                        matches!(&self.form, Form::Window(window) if window.on_each)
                            .then_some(self.bindings[binding].reference.as_ref())
                            .flatten()
                    })
                    .ok_or(ModelKeyError::Unsupported("original activation instance"))?;
                key.with_activation_with_budget(
                    instance,
                    phase,
                    IdentityLimits::default(),
                    budget,
                    self.cancel,
                )
            }
            None => Ok(key),
        }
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

    #[implements("FR-1042-AC-11", "FR-201-AC-81")]
    #[implements("FR-204-AC-45")]
    #[implements("FR-196-AC-30", "FR-921-AC-33")]
    #[implements("FR-875-AC-10")]
    fn truths(
        &mut self,
        state: &ModelSimState,
        clocks: &[u64],
        binding: usize,
    ) -> Step<Result<Vec<bool>, Hit>> {
        if self.caller_admission.is_some() && self.source_mode && self.form.reads().is_empty() {
            return Ok(Ok(Vec::new()));
        }
        let model = self.model_key(state)?;
        let state_key = StateKey::from_canonical_bytes(model.clone());
        let valuation = self.valuation(clocks)?;
        let each = self.bindings[binding].each.as_ref().or_else(|| {
            matches!(&self.form, Form::Window(window) if window.on_each)
                .then_some(self.bindings[binding].reference.as_ref())
                .flatten()
        });
        let over = if self.bindings[binding].each.is_some() || each.is_none() {
            self.bindings[binding].reference.as_ref()
        } else {
            None
        };
        let arguments: Vec<Value> = each
            .map(|instance| vec![Value::Reference(instance.clone())])
            .unwrap_or_default();
        let predicates = self
            .form
            .reads()
            .iter()
            .map(|(_, predicate)| (*predicate, over, arguments.clone()))
            .collect::<Vec<_>>();
        let readings = match self.readings.get(&(binding, model.clone())) {
            Some(readings) => readings.clone(),
            None => {
                let readings = if matches!(self.form, Form::MeanTime { .. })
                    || predicates
                        .iter()
                        .any(|(predicate, _, _)| predicate.clock_parts().is_some())
                {
                    self.timed.claim_readings_bound_with_cancel(
                        &fsl_eval::simulation::model::TimedState::new(
                            state.clone(),
                            valuation.clone(),
                        ),
                        &predicates,
                        self.cancel,
                    )
                } else {
                    self.system
                        .state_predicates_bound_with_cancel(state, &predicates, self.cancel)
                        .map(|readings| {
                            readings
                                .into_iter()
                                .map(fsl_eval::simulation::model::TimedReading::Discrete)
                                .collect()
                        })
                }
                .map_err(|stop| Halt::Refusal(ProductRefusal::Expansion(stop)))?;
                self.readings.insert((binding, model), readings.clone());
                readings
            }
        };
        let mut truths = Vec::with_capacity(readings.len());
        for ((read, _), reading) in self.form.reads().iter().zip(readings) {
            match reading.at(&valuation) {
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
                    return Err(ProductRefusal::PredicateShared(outcome).into());
                }
            }
        }
        Ok(Ok(truths))
    }

    /// Read claim predicates only after this instance has activated. Before
    /// activation their undefined values are outside the claim's reading
    /// scope (FR-875).
    #[implements("FR-875-AC-11")]
    #[implements("FR-875-AC-9", "FR-875-AC-10")]
    fn truths_at(
        &mut self,
        state: &mut DState,
        binding: usize,
        held: &[bool],
    ) -> Step<Result<Vec<bool>, Hit>> {
        if state.activation == Some(ActivationPhase::Waiting) {
            match self.activation_holds(&state.model, binding)? {
                Err(hit) => return Ok(Err(hit)),
                Ok(false) => return Ok(Ok(held.to_vec())),
                Ok(true) => {
                    state.activation = Some(ActivationPhase::Active);
                    state.deadline = if matches!(self.form, Form::Elapsed { .. }) {
                        None
                    } else if matches!(&self.form, Form::Window(window) if window.horizon.positions())
                    {
                        Some(0)
                    } else {
                        self.deadline_bound()?.map(|_| 0)
                    };
                }
            }
        }
        self.truths(&state.model, &state.clocks, binding)
    }

    /// Whether the activation object has triggered at this timed position.
    #[implements("FR-875-AC-11")]
    #[implements("FR-875-AC-9")]
    fn activation_holds(&self, state: &ModelSimState, binding: usize) -> Step<Result<bool, Hit>> {
        // The activating instance is the binding's `each` object, or the
        // instance a per-instance window build is bound to.
        let (over, instance) = match (&self.bindings[binding].each, &self.form) {
            (Some(each), _) => (self.bindings[binding].reference.as_ref(), each),
            (None, Form::Window(window)) if window.on_each => {
                let Some(reference) = self.bindings[binding].reference.as_ref() else {
                    return Err(fault("on-each-activation-has-an-instance-binding").into());
                };
                (None, reference)
            }
            _ => return Ok(Ok(true)),
        };
        let Some(guard) = self.claim.activation.guard() else {
            return Ok(Ok(true));
        };
        let readings = self
            .system
            .state_predicates_bound_with_cancel(
                state,
                &[(&guard, over, vec![Value::Reference(instance.clone())])],
                self.cancel,
            )
            .map_err(|stop| Halt::Refusal(ProductRefusal::Expansion(stop)))?;
        match readings.as_slice() {
            [PredicateReading::True] => Ok(Ok(true)),
            [PredicateReading::False] => Ok(Ok(false)),
            [PredicateReading::Refused(outcome)] => {
                Err(ProductRefusal::PredicateShared(outcome.clone()).into())
            }
            [PredicateReading::Undefined { cause, .. }] => Ok(Err(Hit {
                read: UndefinedRead::Predicate(super::PredicateRole::Activation),
                cause: cause.clone(),
                state_key: StateKey::from_canonical_bytes(self.model_key(state)?),
            })),
            _ => Err(fault("on-each-activation-guard-has-one-reading").into()),
        }
    }

    #[implements("FR-875-AC-11")]
    fn binding_of(&self, at: usize) -> Step<usize> {
        self.bindings
            .iter()
            .position(|binding| {
                binding.instance == self.nodes[at].key.binding
                    && binding.activation_binding == self.nodes[at].key.activation_binding
            })
            .ok_or_else(|| fault("node-binding-is-a-binding").into())
    }

    // -- the deadline event --------------------------------------------------

    /// The event's phase after reading one letter.
    fn read_letter(kind: DeadlineKind, phase: DeadlinePhase, truths: &[bool]) -> DeadlinePhase {
        if phase != DeadlinePhase::Pending {
            return phase;
        }
        match (kind, truths) {
            (DeadlineKind::Eventually, [target]) if *target => DeadlinePhase::Accept,
            (DeadlineKind::Always, [target]) if !*target => DeadlinePhase::Reject,
            (DeadlineKind::Until, [from, until]) => {
                if *until {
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

    #[implements("FR-204-AC-21", "FR-204-AC-39")]
    fn deadline_start(
        &self,
        truths: &[bool],
        state: &mut DState,
        _binding: usize,
    ) -> Step<Option<MonitorState>> {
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
            Form::Deadline { kind, .. } => Ok(Some(MonitorState::Deadline {
                kind: *kind,
                phase: Self::read_letter(*kind, DeadlinePhase::Pending, truths),
            })),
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
            Form::Window(window) => {
                if state.activation == Some(ActivationPhase::Waiting) {
                    state.deadline = None;
                    state.window = None;
                    return Ok(None);
                }
                let horizon = window
                    .horizon
                    .units(self.scale)
                    .ok_or_else(|| fault("window-horizon-scales"))?;
                let state_window = window.measure.start(
                    horizon,
                    window.horizon.positions(),
                    window.reading(truths),
                );
                state.deadline = Some(0);
                let monitor =
                    window_monitor(&state_window.control, window.remaining(state_window.clock));
                state.window = Some(state_window.control);
                Ok(Some(monitor))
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
            phase = Self::read_letter(kind, phase, truths);
        }
        Ok(Some(MonitorState::Deadline { kind, phase }))
    }

    /// A window measure's control after the source's delay to `reached`,
    /// then the steps whose post-states read `letters`, each weighed by its
    /// own reward in `weights`, then entry into the idle tail where `reached`
    /// enters it (FR-920's monitor rules). A pure delay reads no position.
    #[implements("FR-204-AC-27", "FR-204-AC-39", "FR-204-AC-57", "FR-875-AC-11")]
    #[implements("FR-196-AC-32", "FR-204-AC-59")]
    fn window_after(
        &self,
        source: &DState,
        reached: &mut DState,
        _landed: &[ModelSimState],
        letters: &[Vec<bool>],
        weights: Option<&[Rational]>,
        _binding: usize,
    ) -> Step<Option<MonitorState>> {
        let Form::Window(window) = &self.form else {
            return Err(fault("window-after-reads-a-window-form").into());
        };
        let Some(control) = source.window.clone() else {
            if !window.on_each {
                return Err(fault("an-origin-window-state-has-a-control").into());
            }
            if reached.activation != Some(ActivationPhase::Active) || letters.is_empty() {
                reached.deadline = None;
                reached.window = None;
                return Ok(None);
            }
            let activation = 0;
            let truths = &letters[activation];
            let horizon = window
                .horizon
                .units(self.scale)
                .ok_or_else(|| fault("window-horizon-scales"))?;
            let mut state =
                window
                    .measure
                    .start(horizon, window.horizon.positions(), window.reading(truths));
            let weights = weights.unwrap_or(&[]);
            if letters.len() != weights.len() {
                return Err(fault("each-window-step-has-its-reward").into());
            }
            for (truths, weight) in letters
                .iter()
                .zip(weights)
                .skip(activation.saturating_add(1))
            {
                window
                    .measure
                    .step(&mut state, weight, window.reading(truths));
            }
            reached.deadline = Some(state.clock);
            let monitor = window_monitor(&state.control, window.remaining(state.clock));
            reached.window = Some(state.control);
            return Ok(Some(monitor));
        };
        let mut state = WindowState {
            horizon: window
                .horizon
                .units(self.scale)
                .ok_or_else(|| fault("window-horizon-scales"))?,
            clock: source.deadline.unwrap_or(0),
            positions: window.horizon.positions(),
            control,
        };
        let after = reached.deadline.unwrap_or(0);
        let units = after.saturating_sub(state.clock);
        window
            .measure
            .delay(&mut state, units, &mut self.system.fresh_meter())?;
        // A pure delay reads no position; a step reads its post-state.
        let steps = if letters.is_empty() || reached.tail != Tail::Running {
            &[][..]
        } else {
            letters
        };
        if let Some(weights) = weights {
            if steps.len() != weights.len() {
                return Err(fault("each-window-step-has-its-reward").into());
            }
            for (truths, weight) in steps.iter().zip(weights) {
                window
                    .measure
                    .step(&mut state, weight, window.reading(truths));
            }
        } else {
            let no_reward = zero();
            for truths in steps {
                window
                    .measure
                    .step(&mut state, &no_reward, window.reading(truths));
            }
        }
        if reached.tail == Tail::IdleDelayed && source.tail == Tail::Running {
            window
                .measure
                .enter_tail(&mut state, &mut self.system.fresh_meter())?;
        }
        reached.deadline = Some(state.clock);
        let monitor = window_monitor(&state.control, window.remaining(state.clock));
        reached.window = Some(state.control);
        Ok(Some(monitor))
    }

    // -- exploration ---------------------------------------------------------

    #[implements("FR-204-AC-1")]
    #[implements("FR-1042-AC-11", "FR-201-AC-81", "FR-204-AC-45")]
    #[implements("FR-875-AC-9", "FR-875-AC-10")]
    fn explore(&mut self) -> Step<Vec<(u32, Option<ModelInstance>, ProbStateId)>> {
        self.poll()?;
        let deadline = if matches!(self.form, Form::Elapsed { .. }) {
            None
        } else if matches!(
            &self.form,
            Form::Window(window) if window.horizon.positions()
        ) {
            Some(0)
        } else {
            self.deadline_bound()?.map(|_| 0)
        };
        let mut starts = Vec::new();
        let initial_states = match self.start_states.take() {
            Some(states) if self.caller_admission.is_none() => states,
            Some(_) => return Err(self.source_premise_refusal()),
            None => match &self.caller_admission {
                Some(admission) => {
                    let mut admission = admission.borrow_mut();
                    self.timed
                        .initial_with_budget(
                            IdentityLimits::default(),
                            &mut *admission,
                            self.cancel,
                        )
                        .map_err(|error| {
                            Self::admission_error(admission.expansion_refusal(error))
                        })?
                }
                None => self.timed.initial().map_err(ProductRefusal::Expansion)?,
            },
        };
        for (position, initial) in initial_states.into_iter().enumerate() {
            let at = u32::try_from(position).map_err(|_| fault("initial-states-count"))?;
            let (model, clocks) = if self.caller_admission.is_some() {
                let (model, valuation) = initial.into_parts();
                (model, self.digital(&valuation)?)
            } else {
                (initial.discrete().clone(), self.digital(initial.clocks())?)
            };
            let mut state = DState {
                model,
                clocks,
                activation: None,
                corner: None,
                deadline,
                tail: Tail::Running,
                tied: Vec::new(),
                residual: None,
                window: None,
            };
            if matches!(self.form, Form::MeanTime { .. }) {
                state.corner = Some(state.clocks.clone());
            }
            for binding in 0..self.bindings.len() {
                let mut state = self.copy_state(&state)?;
                state.activation = matches!(self.claim.activation, ClaimActivation::Each { .. })
                    .then_some(ActivationPhase::Waiting);
                if state.activation.is_some() {
                    state.deadline = None;
                }
                let truths = match self.truths_at(&mut state, binding, &[])? {
                    Ok(truths) => truths,
                    Err(hit) => {
                        let monitor = if state.activation == Some(ActivationPhase::Waiting) {
                            None
                        } else {
                            match &self.form {
                                Form::Deadline { kind, .. } => Some(MonitorState::Deadline {
                                    kind: *kind,
                                    phase: DeadlinePhase::Pending,
                                }),
                                Form::Elapsed { .. } => Some(MonitorState::Measure {
                                    remaining: 0,
                                    phase: MeasurePhase::Inactive,
                                }),
                                _ => None,
                            }
                        };
                        let key = self.key_of(&state, binding, monitor, None)?;
                        return Err(self.undefined(None, None, None, at, key, hit));
                    }
                };
                let monitor = if state.activation == Some(ActivationPhase::Waiting) {
                    None
                } else {
                    self.deadline_start(&truths, &mut state, binding)?
                };
                let key = self.key_of(&state, binding, monitor, None)?;
                self.admit_state(&key)?;
                super::observe_target_construction();
                let target = Target {
                    key,
                    state,
                    truths,
                    resolution: None,
                    trace_step: None,
                };
                let id = self.intern(target, None, None, at)?;
                Self::reserve_source_capacity(self.caller_admission.as_ref(), &mut starts, 1)?;
                starts.push((at, self.bindings[binding].instance.clone(), ProbStateId(id)));
            }
        }
        while !self.queue.is_empty() {
            self.poll()?;
            let at = self
                .queue
                .pop_front()
                .expect("a nonempty source queue has a front");
            self.expand(at)?;
        }
        Ok(starts)
    }

    #[implements("FR-204-AC-45")]
    fn intern(
        &mut self,
        target: Target,
        parent: Option<usize>,
        step: Option<TraceStep>,
        initial: u32,
    ) -> Step<usize> {
        if let Some(known) = self.index.get_by(&target.key, &mut |left, right| {
            Self::source_keys_compare(self.caller_admission.as_ref(), left, right)
        })? {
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
        Self::reserve_node_capacity(self.caller_admission.as_ref(), &mut self.nodes, 1)?;
        let admission = self.caller_admission.as_ref();
        self.pending_keys
            .remove_by(&target.key, admission, &mut |left, right| {
                Self::source_keys_compare(admission, left, right)
            })?;
        self.index
            .insert_by(target.key.clone(), id, admission, &mut |left, right| {
                Self::source_keys_compare(admission, left, right)
            })?;
        self.nodes.push(Node {
            key: target.key,
            state: target.state,
            truths: target.truths,
            parent: parent.map(|parent| (parent, step)),
            initial,
            resolution: target.resolution,
        });
        if !decided {
            Self::reserve_source_queue_capacity(
                self.caller_admission.as_ref(),
                &mut self.queue,
                1,
            )?;
            self.queue.push_back(id);
        }
        Ok(id)
    }

    /// Reserve distinct target keys across the whole pending expansion.
    #[implements("FR-1042-AC-11")]
    #[implements("FR-877-AC-10", "FR-204-AC-45")]
    fn admit_state(&mut self, key: &ProbKey) -> Step<()> {
        let admission = self.caller_admission.as_ref();
        let known = self
            .index
            .get_by(key, &mut |left, right| {
                Self::source_keys_compare(admission, left, right)
            })?
            .is_some();
        let pending = self
            .pending_keys
            .get_by(key, &mut |left, right| {
                Self::source_keys_compare(admission, left, right)
            })?
            .is_some();
        match state_admission(
            known,
            pending,
            self.nodes.len(),
            self.pending_keys.len(),
            self.max_states,
        ) {
            StateAdmission::Existing | StateAdmission::Pending => return Ok(()),
            StateAdmission::AtLimit => {
                if matches!(self.form, Form::MeanTime { .. }) && !self.nodes.is_empty() {
                    self.partial = true;
                    return Ok(());
                }
                return Err(Self::stopped(
                    ModelCheckLimit::ExactProbMaxStates,
                    self.max_states,
                ));
            }
            StateAdmission::New => {}
        }
        if self.symbolic_elapsed || self.lattice_probe {
            let bytes = u64::try_from(key.model.len())
                .unwrap_or(u64::MAX)
                .saturating_add(key.certificate_state.as_ref().map_or(0, |key| {
                    u64::try_from(key.as_bytes().len()).unwrap_or(u64::MAX)
                }));
            self.largest_key_bytes = self.largest_key_bytes.max(bytes);
            // Canonical keys occur in the node, index and pending frontier.
            let reserved = bytes
                .saturating_mul(3)
                .saturating_add(u64::try_from(std::mem::size_of::<Node>()).unwrap_or(u64::MAX));
            self.reserve_working_bytes(reserved)?;
        }
        self.pending_keys
            .insert_by(key.clone(), (), admission, &mut |left, right| {
                Self::source_keys_compare(admission, left, right)
            })?;
        Ok(())
    }

    #[implements("FR-877-AC-10")]
    fn admit_edge(&self, pending: usize) -> Step<()> {
        self.poll()?;
        self.check_working_bytes(
            self.edge_working_bytes()
                .saturating_mul(u64::try_from(pending).unwrap_or(u64::MAX).saturating_add(1)),
        )?;
        if self
            .edges
            .len()
            .saturating_add(self.omitted.len())
            .saturating_add(pending)
            >= self.max_transitions
        {
            return Err(Self::stopped(
                ModelCheckLimit::ExactProbMaxTransitions,
                self.max_transitions,
            ));
        }
        Ok(())
    }

    #[implements("FR-196-AC-13", "FR-202-AC-25")]
    fn undefined(
        &self,
        parent: Option<usize>,
        step: Option<&TraceStep>,
        resolved: Option<ProbKey>,
        initial: u32,
        key: ProbKey,
        hit: Hit,
    ) -> Halt {
        match self.undefined_path(parent, step, resolved, initial, key, hit) {
            Ok(path) => Halt::Undefined(Box::new(path)),
            Err(stop) => stop,
        }
    }

    #[implements("FR-196-AC-13", "FR-202-AC-25")]
    fn undefined_path(
        &self,
        parent: Option<usize>,
        step: Option<&TraceStep>,
        resolved: Option<ProbKey>,
        initial: u32,
        key: ProbKey,
        hit: Hit,
    ) -> Step<UndefinedPath> {
        let mut steps = step
            .map(|step| self.path_steps(step, &key))
            .transpose()?
            .unwrap_or_default();
        let mut chosen = resolved;
        let mut cursor = parent;
        let mut initial = initial;
        let mut initial_key = None;
        while let Some(at) = cursor {
            initial = self.nodes[at].initial;
            let Some((before, taken)) = &self.nodes[at].parent else {
                initial_key = Some(self.copy_source_key(&self.nodes[at].key)?);
                break;
            };
            match taken {
                Some(taken) => {
                    let resolution = chosen.take();
                    let target = resolution.as_ref().unwrap_or(&self.nodes[at].key);
                    let mut prefix = self.path_steps(taken, target)?;
                    if let Some(resolution) = resolution.as_ref() {
                        if let Some(last) = prefix.first_mut() {
                            last.resolved = Some(self.copy_boxed_source_key(resolution)?);
                        }
                    }
                    Self::reserve_source_capacity(
                        self.caller_admission.as_ref(),
                        &mut steps,
                        prefix.len(),
                    )?;
                    steps.extend(prefix);
                }
                None => chosen = Some(self.copy_source_key(&self.nodes[at].key)?),
            }
            cursor = Some(*before);
        }
        steps.reverse();
        let initial_key = match initial_key {
            Some(key) => key,
            None => self.copy_source_key(&key)?,
        };
        let mut probability = one();
        for step in &steps {
            probability = self.source_arithmetic(filament_exact::RationalArithmetic::Multiply(
                &probability,
                &step.probability,
            ))?;
        }
        self.admit_source_buffer::<ProbKey>(2)?;
        Ok(UndefinedPath {
            initial,
            initial_key: Box::new(initial_key),
            binding: key
                .binding
                .as_ref()
                .map(|binding| self.copy_source_instance(binding))
                .transpose()?,
            position: u64::try_from(steps.len()).unwrap_or(u64::MAX),
            steps,
            probability,
            state_key: hit.state_key,
            key: Box::new(key),
            read: hit.read,
            cause: hit.cause,
        })
    }

    #[implements("FR-196-AC-13", "FR-204-AC-45")]
    #[implements("FR-196-AC-13", "FR-202-AC-25")]
    fn path_steps(&self, step: &TraceStep, final_target: &ProbKey) -> Step<Vec<PathStep>> {
        self.admit_source_buffer::<PathStep>(if step.chain.is_empty() {
            1
        } else {
            step.chain.len()
        })?;
        if step.chain.is_empty() {
            return Ok(vec![PathStep {
                choice_source: self.copy_choice_source(step.choice_source.as_deref())?,
                choice: step
                    .choice
                    .as_ref()
                    .map(|choice| self.copy_source_action(choice))
                    .transpose()?,
                action: step
                    .action
                    .as_ref()
                    .map(|action| self.copy_schedule(action))
                    .transpose()?,
                draw: step
                    .draw
                    .as_ref()
                    .map(|draw| self.copy_values(draw))
                    .transpose()?,
                probability: self.copy_rational(&step.probability)?,
                elapsed: Rational::new(
                    Integer::from(step.elapsed_ticks),
                    Integer::from(self.scale),
                )
                .expect("the digital time scale is positive"),
                target: self.copy_boxed_source_key(final_target)?,
                resolved: None,
            }]);
        }
        step.chain
            .iter()
            .rev()
            .map(|hop| {
                Ok(PathStep {
                    choice_source: self.copy_choice_source(hop.choice_source.as_deref())?,
                    choice: hop
                        .choice
                        .as_ref()
                        .map(|choice| self.copy_source_action(choice))
                        .transpose()?,
                    action: Some(self.copy_schedule(&hop.action)?),
                    draw: Some(self.copy_values(&hop.draw)?),
                    probability: self.copy_rational(&hop.probability)?,
                    elapsed: Rational::new(
                        Integer::from(hop.elapsed_ticks),
                        Integer::from(self.scale),
                    )
                    .expect("the digital time scale is positive"),
                    target: self
                        .copy_boxed_source_key(hop.target.as_ref().unwrap_or(final_target))?,
                    resolved: None,
                })
            })
            .collect()
    }

    /// Observe one actual post-position without admitting a graph target.
    #[allow(
        clippy::too_many_arguments,
        reason = "Original post, control and reward belong to the same physical observation."
    )]
    #[implements("FR-875-AC-9", "FR-875-AC-10", "FR-196-AC-30", "FR-204-AC-21")]
    fn observe_post(
        &mut self,
        at: usize,
        previous: &DState,
        mut reached: DState,
        source: Option<MonitorState>,
        elapsed: u64,
        weight: Option<&Rational>,
    ) -> Step<Result<Target, (DState, ProbKey, Hit)>> {
        let binding = self.binding_of(at)?;
        reached.activation = previous.activation;
        reached.residual = previous.residual.clone();
        reached.window = previous.window.clone();
        if elapsed == 0 {
            reached.deadline = previous.deadline;
        }
        let held = self.nodes[at].truths.clone();
        let truths = match self.truths_at(&mut reached, binding, &held)? {
            Ok(truths) => truths,
            Err(hit) => {
                // Expire elapsed control, but never read a fabricated letter
                // into the monitor at the first undefined position.
                let monitor = if let Some(residual) = &previous.residual {
                    self.residual_after(residual, &mut reached, &[], elapsed)?;
                    None
                } else if source.is_some() {
                    if matches!(self.form, Form::Window(_)) {
                        self.window_after(previous, &mut reached, &[], &[], None, binding)?
                    } else {
                        self.control_after(source, &mut reached, &[])?
                    }
                } else if reached.activation != Some(ActivationPhase::Waiting) {
                    match self.form {
                        Form::Deadline { kind, .. } => Some(MonitorState::Deadline {
                            kind,
                            phase: DeadlinePhase::Pending,
                        }),
                        Form::Elapsed { .. } => Some(MonitorState::Measure {
                            remaining: 0,
                            phase: MeasurePhase::Inactive,
                        }),
                        _ => None,
                    }
                } else {
                    None
                };
                let key = self.key_of(&reached, binding, monitor, None)?;
                return Ok(Err((reached, key, hit)));
            }
        };
        let monitor = if reached.activation == Some(ActivationPhase::Waiting) {
            None
        } else if previous.activation == Some(ActivationPhase::Waiting) {
            self.deadline_start(&truths, &mut reached, binding)?
        } else if let Some(residual) = &previous.residual {
            self.residual_after(
                residual,
                &mut reached,
                std::slice::from_ref(&truths),
                elapsed,
            )?;
            None
        } else if matches!(self.form, Form::Window(_)) {
            let model = self.copy_model(&reached.model)?;
            self.window_after(
                previous,
                &mut reached,
                std::slice::from_ref(&model),
                std::slice::from_ref(&truths),
                weight.map(std::slice::from_ref),
                binding,
            )?
        } else {
            self.control_after(source, &mut reached, std::slice::from_ref(&truths))?
        };
        if reached
            .residual
            .as_ref()
            .is_some_and(|residual| residual.decided().is_some())
            || monitor_decided(monitor.as_ref())
        {
            reached.tied.clear();
        }
        let key = self.key_of(&reached, binding, monitor, None)?;
        Ok(Ok(Target {
            key,
            state: reached,
            truths,
            resolution: None,
            trace_step: None,
        }))
    }

    /// Admit the completed original target once, after its native observation.
    #[implements("FR-204-AC-45")]
    fn retain_arrival(
        &mut self,
        target: Target,
        planned: &[Planned],
        reuse: impl FnOnce(&ProbKey) -> bool,
    ) -> Step<Target> {
        if !reuse(&target.key) {
            self.admit_edge(planned.len())?;
        }
        self.admit_state(&target.key)?;
        super::observe_target_construction();
        Ok(target)
    }

    /// The target reached from node `at` by `reached`, `elapsed` grid ticks
    /// after `at`, after the letters of the discrete steps listed in `landed`
    /// (model states, in order).
    #[implements("FR-204-AC-21", "FR-204-AC-28", "FR-204-AC-31", "FR-204-AC-40")]
    #[implements("FR-877-AC-10", "FR-877-AC-12")]
    #[allow(
        clippy::too_many_arguments,
        reason = "each caller states its own delay, letters and edge scope"
    )]
    #[implements("FR-1042-AC-11", "FR-201-AC-81")]
    #[implements("FR-204-AC-57", "FR-204-AC-45")]
    #[implements("FR-196-AC-30", "FR-875-AC-9", "FR-875-AC-10")]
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
        let mut previous = self.copy_state(&self.nodes[at].state)?;
        let mut source = self.nodes[at].key.monitor;
        let weights = self.step_weights.take();
        if let Some(taken) = taken.filter(|taken| !taken.chain.is_empty()) {
            let mut taken = self.copy_source_trace(taken)?;
            if matches!(self.form, Form::Window(_))
                && weights.as_ref().map(Vec::len) != Some(taken.chain.len())
            {
                return Err(fault("each-window-chain-step-has-its-reward").into());
            }
            let mut last = None;
            for hop_index in 0..taken.chain.len() {
                let state = self.copy_state(&taken.chain[hop_index].reached)?;
                // The delayed pre-fire residual belongs only to the first
                // actual hop; native continuations use the updated residual.
                let cached = if hop_index == 0 {
                    None
                } else {
                    self.race_residual.take()
                };
                let observed = self.observe_post(
                    at,
                    &previous,
                    state,
                    source,
                    if hop_index == 0 { elapsed } else { 0 },
                    weights
                        .as_deref()
                        .and_then(|weights| weights.get(hop_index)),
                );
                if hop_index != 0 {
                    self.race_residual = cached;
                }
                let target = match observed? {
                    Ok(target) => target,
                    Err((state, key, hit)) => {
                        taken.chain[hop_index].reached = state;
                        taken.chain[hop_index].target = Some(self.copy_source_key(&key)?);
                        taken.probability = taken
                            .chain
                            .iter()
                            .take(hop_index + 1)
                            .fold(one(), |mass, hop| mass.mul(&hop.probability));
                        taken.chain.truncate(hop_index + 1);
                        return Err(self.undefined(
                            Some(at),
                            Some(&taken),
                            None,
                            self.nodes[at].initial,
                            key,
                            hit,
                        ));
                    }
                };
                source = target.key.monitor;
                previous = self.copy_state(&target.state)?;
                taken.chain[hop_index].target = Some(self.copy_source_key(&target.key)?);
                taken.chain[hop_index].reached = self.copy_state(&target.state)?;
                let stop = (self.activation_frontier && previous.window.is_some())
                    || (matches!(self.form, Form::Elapsed { .. })
                        && source.is_some_and(MonitorState::is_decided));
                last = Some(target);
                if stop {
                    taken.chain.truncate(hop_index + 1);
                    break;
                }
            }
            let mut target = last.ok_or_else(|| fault("chain-has-a-state"))?;
            target.trace_step = Some(taken);
            return self.retain_arrival(target, planned, reuse);
        }
        if !landed.is_empty() {
            let mut last = None;
            for (index, model) in landed.iter().enumerate() {
                let mut state = self.copy_state(&reached)?;
                state.model = self.copy_model(model)?;
                // The delayed pre-fire residual belongs only to the first
                // actual hop; native continuations use the updated residual.
                let cached = if index == 0 {
                    None
                } else {
                    self.race_residual.take()
                };
                let observed = self.observe_post(
                    at,
                    &previous,
                    state,
                    source,
                    if index == 0 { elapsed } else { 0 },
                    weights.as_deref().and_then(|weights| weights.get(index)),
                );
                if index != 0 {
                    self.race_residual = cached;
                }
                let target = match observed? {
                    Ok(target) => target,
                    Err((_, key, hit)) => {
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
                };
                source = target.key.monitor;
                previous = self.copy_state(&target.state)?;
                last = Some(target);
            }
            let mut target = last.ok_or_else(|| fault("a-landed-position-was-observed"))?;
            target.trace_step = taken.map(|step| self.copy_source_trace(step)).transpose()?;
            return self.retain_arrival(target, planned, reuse);
        }
        // Silent delay advances existing control while holding the last actual
        // truth and activation phase. It never creates a predicate position.
        reached.activation = previous.activation;
        let monitor = if let Some(residual) = &previous.residual {
            self.residual_after(residual, &mut reached, &[], elapsed)?;
            None
        } else if matches!(self.form, Form::Window(_)) {
            self.window_after(&previous, &mut reached, &[], &[], None, binding)?
        } else {
            self.control_after(source, &mut reached, &[])?
        };
        if reached
            .residual
            .as_ref()
            .is_some_and(|residual| residual.decided().is_some())
            || monitor_decided(monitor.as_ref())
        {
            reached.tied.clear();
        }
        let key = self.key_of(&reached, binding, monitor, None)?;
        let target = Target {
            key,
            state: reached,
            truths: self.nodes[at].truths.clone(),
            resolution: None,
            trace_step: taken.map(|step| self.copy_source_trace(step)).transpose()?,
        };
        self.retain_arrival(target, planned, reuse)
    }

    #[implements("FR-924-AC-5")]
    #[implements("FR-1042-AC-11", "FR-201-AC-88")]
    #[implements("FR-877-AC-10", "FR-877-AC-12")]
    #[implements("FR-204-AC-45")]
    #[implements("FR-196-AC-13", "FR-202-AC-25")]
    fn expand(&mut self, at: usize) -> Step<()> {
        if self.activation_frontier && self.nodes[at].state.window.is_some() {
            return Ok(());
        }
        // Decided states never enter the queue. A queued state needs an edge
        // allowance before querying its successor relation.
        self.admit_edge(0)?;
        self.pending_keys.clear(self.caller_admission.as_ref())?;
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
            Self::reserve_source_capacity(
                self.caller_admission.as_ref(),
                &mut self.time_locked,
                1,
            )?;
            self.time_locked.push(at);
        }
        for edge in planned {
            if self.edges.len().saturating_add(self.omitted.len()) >= self.max_transitions {
                return Err(Self::stopped(
                    ModelCheckLimit::ExactProbMaxTransitions,
                    self.max_transitions,
                ));
            }
            if self.symbolic_elapsed || self.lattice_probe {
                let reserved = self.edge_working_bytes();
                self.reserve_working_bytes(reserved)?;
            }
            let zero_delay = edge.zero_delay;
            let elapsed = if self.caller_admission.is_some() {
                self.valuation(&[edge.elapsed_ticks])?.values()[0].clone()
            } else {
                Rational::new(Integer::from(edge.elapsed_ticks), Integer::from(self.scale))
                    .map_err(|_| fault("elapsed-reward-scale-is-positive"))?
            };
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
            if self.nodes.len() >= self.max_states
                && self
                    .index
                    .get_by(&edge.target.key, &mut |left, right| {
                        Self::source_keys_compare(self.caller_admission.as_ref(), left, right)
                    })?
                    .is_none()
            {
                self.partial = true;
                Self::reserve_source_capacity(
                    self.caller_admission.as_ref(),
                    &mut self.omitted,
                    1,
                )?;
                self.omitted.push((
                    at,
                    super::build::OmittedEdge {
                        kept_before: self.edges.len(),
                        choice: edge.choice,
                        action: edge.action,
                        draw: edge.draw,
                        probability: edge.probability,
                        rewards,
                        elapsed,
                    },
                ));
                continue;
            }
            let mut step = edge
                .target
                .trace_step
                .as_ref()
                .map(|trace| self.copy_source_trace(trace))
                .transpose()?
                .or(edge.step);
            if let Some(trace) = step.as_mut() {
                if !matches!(trace.choice.as_ref(), Some(ProductAction::FreeDelays(_))) {
                    trace.choice = Some(self.copy_source_action(&edge.choice)?);
                    if let Some(first) = trace.chain.first_mut() {
                        first.choice = Some(self.copy_source_action(&edge.choice)?);
                    }
                }
            }
            if matches!(self.form, Form::MeanTime { .. })
                && edge.target.truths.first() == Some(&true)
                && (edge.action.is_some() || matches!(edge.choice, ProductAction::IdleObserve))
            {
                Self::reserve_source_capacity(
                    self.caller_admission.as_ref(),
                    &mut self.observed_goals,
                    1,
                )?;
                self.observed_goals.push(self.edges.len());
            }
            let to = self.intern(edge.target, Some(at), step, self.nodes[at].initial)?;
            Self::reserve_source_capacity(self.caller_admission.as_ref(), &mut self.edges, 1)?;
            self.edges.push(ProbEdge {
                from: ProbStateId(at),
                choice: edge.choice,
                action: edge.action,
                draw: edge.draw,
                to: ProbStateId(to),
                probability: edge.probability,
                elapsed,
                rewards,
            });
            Self::reserve_source_capacity(self.caller_admission.as_ref(), &mut self.zero_delay, 1)?;
            self.zero_delay.push(zero_delay);
        }
        self.pending_keys.clear(self.caller_admission.as_ref())?;
        Ok(())
    }

    #[implements("FR-204-AC-31")]
    #[implements("FR-204-AC-45")]
    fn resolve(&mut self, at: usize, resolution: &Resolution) -> Step<Vec<Planned>> {
        let mut planned = Vec::new();
        for post in &resolution.successors {
            self.admit_edge(planned.len())?;
            let model = self.copy_model(&post.model)?;
            if let Some(weight) = &resolution.step_weight {
                self.step_weights = Some(vec![weight.clone()]);
            }
            let target = self.arrive(
                at,
                self.copy_state(post)?,
                0,
                &[model],
                None,
                &planned,
                |_| false,
            )?;
            super::observe_edge_construction();
            Self::reserve_source_capacity(self.caller_admission.as_ref(), &mut planned, 1)?;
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

    #[implements("FR-204-AC-35", "FR-877-AC-12", "FR-877-AC-17")]
    #[implements("FR-877-AC-14", "FR-877-AC-16", "FR-877-AC-17")]
    #[implements("FR-204-AC-45")]
    fn moves(&mut self, at: usize) -> Step<Vec<Planned>> {
        let state = self.copy_state(&self.nodes[at].state)?;
        if self.source_mode
            && !self.lattice_elapsed
            && state
                .deadline
                .is_some_and(|elapsed| elapsed >= self.subdivisions)
        {
            return self.source_tick(at, &state);
        }
        let local = self.local(&state.model)?;
        let race = if state.tail == Tail::Running {
            self.class_race(at, &state, &local)
        } else {
            Ok(None)
        };
        self.race_residual = None;
        let mut planned = match race? {
            Some(planned) => planned,
            None => match state.tail {
                Tail::Running => match self.workload {
                    None => self.scheduler_moves(at, &state, &local),
                    Some(workload) => self.workload_moves(at, &state, &local, workload),
                },
                Tail::IdleReady | Tail::IdleDelayed => self.idle_moves(at, &state),
                // A tail-entry state is decided and has no move.
                Tail::IdleEntry => Ok(Vec::new()),
            }?,
        };
        if self.source_mode && !self.lattice_elapsed {
            self.source_restart(at, &state, &mut planned)?;
        } else if self.symbolic_elapsed && state.tail == Tail::Running && state.tied.is_empty() {
            let locked = match &self.source_graph {
                Some(source) => source
                    .is_locked(&self.nodes[at].key)?
                    .ok_or_else(|| fault("elapsed-source-lock-requires-fresh-source-member"))?,
                None => false,
            };
            if locked
                && !planned
                    .iter()
                    .any(|edge| matches!(edge.choice, ProductAction::EnterIdleTail))
            {
                let entry = self.enter_idle_tail(at, &state, &planned)?;
                Self::reserve_source_capacity(self.caller_admission.as_ref(), &mut planned, 1)?;
                planned.push(entry);
            }
            if !planned.is_empty() {
                self.time_locked.retain(|state| *state != at);
            }
        }
        Ok(planned)
    }

    /// A pure delay move to `clocks`/`deadline` with the tail `tail`.
    #[implements("FR-204-AC-5")]
    #[implements("FR-204-AC-45")]
    #[implements("FR-196-AC-13", "FR-202-AC-25")]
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
        self.admit_source_buffer::<u64>(delayed.0.len())?;
        let reached = DState {
            model: self.copy_model(&state.model)?,
            activation: state.activation,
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
            window: state.window.clone(),
        };
        let taken = TraceStep {
            choice_source: if matches!(choice, ProductAction::Identity(_)) {
                None
            } else {
                self.scheduler_choice_source(at)?
            },
            choice: Some(self.copy_source_action(&choice)?),
            action: None,
            draw: None,
            probability: one(),
            elapsed_ticks,
            chain: Vec::new(),
        };
        let current = self.nodes[at].key.clone();
        let target = self.arrive(
            at,
            reached,
            elapsed_ticks,
            &[],
            Some(&taken),
            planned,
            |key| omit_unchanged && *key == current,
        )?;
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
    #[implements("FR-204-AC-45")]
    fn packed_representative(&self, state: &DState) -> Step<DState> {
        let parts = self.subdivisions;
        if parts == 1 || matches!(self.form, Form::WindowFormula { .. }) {
            return self.copy_state(state);
        }
        // The deadline or measure clock has a fraction while it is inside the
        // range its key ranks.
        let deadline_end = self.deadline_bound()?;
        let deadline = state
            .deadline
            .filter(|elapsed| deadline_end.is_some_and(|end| *elapsed <= end));
        self.admit_source_region(state.clocks.len().saturating_add(1))?;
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
        self.admit_source_buffer::<u64>(state.clocks.len())?;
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
            ..self.copy_state(state)?
        })
    }

    /// The delay and observation moves every running state offers.
    #[implements("FR-877-AC-10", "FR-877-AC-12", "FR-877-AC-15", "FR-877-AC-17")]
    #[implements("FR-204-AC-45")]
    fn running_delays(
        &mut self,
        at: usize,
        state: &DState,
        local: &Local,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        if self.symbolic_elapsed {
            let state = &self.packed_representative(state)?;
            let unbounded = !local.urgent
                && (local.quiescent
                    || state
                        .clocks
                        .iter()
                        .zip(&self.caps)
                        .all(|(value, cap)| value >= cap));
            if self.lattice_elapsed {
                // No supported given draw races here. A bounded continuation
                // is a source lock; a legal unbounded idle is a source summary.
                if self.source_mode && unbounded && self.unit_delay(local, state)?.is_some() {
                    Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
                    planned.push(self.delay_move(DelayMove {
                        at,
                        state,
                        choice: ProductAction::UnitDelay,
                        delayed: (state.clocks.clone(), state.deadline),
                        corner: None,
                        tail: Tail::Running,
                        elapsed_ticks: self.subdivisions,
                        planned,
                        omit_unchanged: false,
                    })?);
                }
            } else if self.subdivisions == 1 {
                if let Some(delayed) = self.unit_delay(local, state)? {
                    Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
                    planned.push(self.delay_move(DelayMove {
                        at,
                        state,
                        choice: ProductAction::UnitDelay,
                        delayed,
                        corner: None,
                        tail: Tail::Running,
                        elapsed_ticks: 1,
                        planned,
                        omit_unchanged: false,
                    })?);
                }
            } else {
                self.region_delay(at, state, local, planned)?;
            }
            if unbounded && !self.source_mode {
                let entry = self.enter_idle_tail(at, state, planned)?;
                Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
                planned.push(entry);
            }
            return Ok(());
        }
        if self.plain_tail {
            let state = &self.packed_representative(state)?;
            self.region_delay(at, state, local, planned)?;
            if local.quiescent {
                let entry = self.enter_idle_tail(at, state, planned)?;
                Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
                planned.push(entry);
            }
            return Ok(());
        }
        if self.window_formula.is_some() {
            // FR-196 item 1: a window form's quiescent running state takes the
            // tail-entry move in place of the idle tail's delays.
            self.window_delay(at, state, local, planned)?;
            if local.quiescent {
                let entry = self.enter_idle_tail(at, state, planned)?;
                Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
                planned.push(entry);
            }
            return Ok(());
        }
        let state = &self.packed_representative(state)?;
        // FR-196 "Idle tails of the idempotent region monitors": a region product
        // of these forms builds no tail state, since waiting for ever is the
        // unbounded region's wait.
        if self.subdivisions > 1 && !matches!(self.form, Form::MeanTime { .. }) {
            return self.region_delay(at, state, local, planned);
        }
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
                    Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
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
            // An expected time over a target that reads no clock has no tail state
            // on the region route either (its unbounded wait is the tail).
            let tail_state = self.subdivisions == 1 || self.reads_clock();
            if local.quiescent && tail_state {
                Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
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
    #[implements("FR-204-AC-45")]
    fn region_of(&self, state: &DState) -> Step<Region> {
        let parts = self.subdivisions;
        let dimensions = self.caps.len().saturating_add(1);
        self.admit_source_buffer::<u64>(dimensions)?;
        self.admit_source_buffer::<u64>(dimensions)?;
        self.admit_source_buffer::<u64>(dimensions)?;
        self.admit_source_buffer::<ClockPlace>(dimensions)?;
        self.admit_source_region(dimensions)?;
        let mut caps = Vec::with_capacity(dimensions);
        caps.extend(self.caps.iter().map(|cap| (cap - 1) / parts + 1));
        let mut values = Vec::with_capacity(dimensions);
        values.extend_from_slice(&state.clocks);
        let mut grid_caps = Vec::with_capacity(dimensions);
        grid_caps.extend_from_slice(&self.caps);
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
    #[implements("FR-204-AC-45")]
    fn state_in(&self, region: &Region, template: &DState) -> Step<DState> {
        let parts = self.subdivisions;
        let dimensions = self.caps.len().saturating_add(1);
        self.admit_source_buffer::<u64>(dimensions)?;
        self.admit_source_buffer::<u64>(dimensions)?;
        self.admit_source_buffer::<ClockPlace>(region.caps().len())?;
        let mut grid_caps = Vec::with_capacity(dimensions);
        grid_caps.extend_from_slice(&self.caps);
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
        Ok(DState {
            clocks: values,
            deadline,
            ..self.copy_state(template)?
        })
    }

    /// The plain deadline form's region delay (FR-922 "Behavior"): from the
    /// state's region to its time successor, admissible when the state is not
    /// urgent and the invariants hold on the successor. In an unbounded region
    /// the successor is the region itself: a wait self-loop of one base unit.
    #[implements("FR-922-AC-1")]
    #[implements("FR-204-AC-45")]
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
        self.admit_source_region(region.caps().len())?;
        let next = region.successor();
        let unbounded = next == region;
        let reached = self.state_in(&next, state)?;
        let valuation = self.valuation(&reached.clocks)?;
        if !self.constraints_hold(&local.invariants, &valuation)? {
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
            Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
            planned.push(moved);
        }
        Ok(())
    }

    /// FR-196 item 1: the quiescent state's one move to its decided
    /// tail-entry state, probability 1, elapsed 0, the key of `state` with the
    /// tail `idle-entry`.
    #[implements("FR-196-AC-22")]
    #[implements("FR-196-AC-13", "FR-202-AC-25")]
    fn enter_idle_tail(&mut self, at: usize, state: &DState, planned: &[Planned]) -> Step<Planned> {
        let reached = DState {
            tail: Tail::IdleEntry,
            ..self.copy_state(state)?
        };
        let taken = TraceStep {
            choice_source: self.scheduler_choice_source(at)?,
            choice: Some(ProductAction::EnterIdleTail),
            action: None,
            draw: None,
            probability: one(),
            elapsed_ticks: 0,
            chain: Vec::new(),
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

    /// FR-922 for a window form: the delay to the time successor of the joint
    /// region of the model clocks and the residual's obligation clocks, then
    /// expiry (FR-196 "Delay"). The successor residual reaches the key through
    /// `race_residual`, which `residual_after` normalizes with the model
    /// clocks. Before any obligation exists the model region alone moves.
    #[implements("FR-922-AC-10")]
    fn window_delay(
        &mut self,
        at: usize,
        state: &DState,
        local: &Local,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        if local.urgent {
            return Ok(());
        }
        let source = state
            .residual
            .clone()
            .unwrap_or_else(|| Residual::constant(true));
        let model_caps: Vec<u64> = self
            .caps
            .iter()
            .map(|cap| u64::div_ceil(*cap, self.subdivisions))
            .collect();
        self.admit_source_buffer::<ClockPlace>(model_caps.len())?;
        self.admit_source_buffer::<u64>(model_caps.len())?;
        let places = self.tick_places(&state.clocks);
        let (next_places, next) =
            residual::successor(self.formula()?, &model_caps, &places, source.clone())
                .ok_or_else(|| fault("window-successor"))?;
        let (mut before, mut after) = (Vec::new(), Vec::new());
        source.obligations(&mut before);
        next.obligations(&mut after);
        let unbounded = next_places == places
            && before.len() == after.len()
            && before
                .iter()
                .zip(&after)
                .all(|(left, right)| left.place == right.place);
        let clocks = self.place_ticks(&next_places, &self.caps);
        let valuation = self.valuation(&clocks)?;
        if !self.constraints_hold(&local.invariants, &valuation)? {
            return Ok(());
        }
        if unbounded {
            return Ok(());
        }
        self.race_residual = state.residual.is_some().then_some(next);
        let moved = self.delay_move(DelayMove {
            at,
            state,
            choice: ProductAction::UnitDelay,
            delayed: (clocks, state.deadline),
            corner: None,
            tail: Tail::Running,
            elapsed_ticks: 1,
            planned,
            omit_unchanged: true,
        });
        self.race_residual = None;
        let moved = moved?;
        if moved.target.key != self.nodes[at].key {
            Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
            planned.push(moved);
        }
        Ok(())
    }

    /// The region route's delay, taken to the time successor (FR-922): the
    /// first region the walk reaches that differs from the one `state` is in,
    /// both read under the tail `tail`.
    ///
    /// A walk over a finer grid, not the symbolic region MDP of
    /// ADR-038 RL-3; it remains for the expected-time forms.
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
                ..self.copy_state(state)?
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
            if delayed.0 == cursor.clocks && delayed.1 == cursor.deadline {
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
    #[implements("FR-204-AC-45")]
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
        let representative = self.state_in(&next, &packed)?;
        let valuation = self.valuation(&representative.clocks)?;
        if !self.constraints_hold(&local.invariants, &valuation)? {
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
        let next_places = next.places();
        for corner in next.corners() {
            self.poll()?;
            let corner: Vec<u64> = corner
                .into_iter()
                .map(|value| value.saturating_mul(self.subdivisions))
                .collect();
            let mut delta = None;
            let mut least_delay = 0;
            let mut compatible = true;
            for (index, (from, to)) in source_corner.iter().zip(&corner).enumerate() {
                if places.get(index) == Some(&ClockPlace::Saturated) {
                    continue;
                }
                if next_places.get(index) == Some(&ClockPlace::Saturated) {
                    // This coordinate is only the closure's lower boundary;
                    // the actual clock keeps advancing beyond it.
                    least_delay = least_delay.max(to.saturating_sub(*from));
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
            let elapsed_ticks = delta.unwrap_or(least_delay);
            if elapsed_ticks < least_delay {
                continue;
            }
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

    #[implements("FR-204-AC-45")]
    #[implements("FR-196-AC-13", "FR-202-AC-25")]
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
            Self::reserve_source_capacity(self.caller_admission.as_ref(), &mut planned, 1)?;
            planned.push(delay);
        }
        if state.tail == Tail::IdleDelayed {
            let reached = DState {
                tail: Tail::IdleReady,
                ..state.clone()
            };
            let taken = TraceStep {
                choice_source: self.scheduler_choice_source(at)?,
                choice: Some(ProductAction::IdleObserve),
                action: None,
                draw: None,
                probability: one(),
                elapsed_ticks: 0,
                chain: Vec::new(),
            };
            let landed = [state.model.clone()];
            let target = self.arrive(at, reached, 0, &landed, Some(&taken), &planned, |_| false)?;
            super::observe_edge_construction();
            Self::reserve_source_capacity(self.caller_admission.as_ref(), &mut planned, 1)?;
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
    #[implements("FR-204-AC-45")]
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
            Self::reserve_source_capacity(
                self.caller_admission.as_ref(),
                &mut self.time_locked,
                1,
            )?;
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
    #[implements("FR-877-AC-14", "FR-877-AC-17")]
    #[implements("FR-204-AC-32")]
    fn every_discrete_moves(
        &mut self,
        at: usize,
        state: &DState,
        local: &Rc<Local>,
        enabled: &[Enabled<'_>],
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        if self.symbolic_elapsed
            && self
                .system
                .input()
                .probabilistic
                .delays()
                .iter()
                .all(|delay| {
                    !self
                        .claim
                        .subject
                        .owns_operation(delay.operation().model(), delay.operation().key())
                })
        {
            self.running_delays(at, state, local, planned)?;
            for action in enabled {
                self.identity_edges(at, state, action, one(), planned)?;
            }
            return Ok(());
        }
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
            if self.given_censor(at, least, &probability, &representative, planned)? {
                continue;
            }
            let index = usize::try_from(least).map_err(|_| fault("delay-count"))?;
            let last = trajectory.states.len().saturating_sub(1);
            let start = trajectory
                .states
                .get(index.min(last))
                .cloned()
                .ok_or_else(|| fault("race-delay-is-reachable"))?;
            let delayed = TraceStep {
                choice_source: None,
                choice: Some(ProductAction::Identity(
                    self.copy_schedule(&representative)?,
                )),
                action: None,
                draw: None,
                probability: probability.clone(),
                elapsed_ticks: least,
                chain: Vec::new(),
            };
            // Inspect the monitor before allocating a terminal target. A
            // nonterminal delay is only the start of the tied chain.
            // A drawn delay is no position: it reads no letter (FR-204
            // "Positions"), so only expiry inside it can decide the monitor.
            let mut probe = start.clone();
            let decided = match self.nodes[at].state.residual.clone() {
                // A window measure the delay alone decides ends there: no
                // identity fires (FR-204 "Time-window measures"). A drawn
                // delay reads no position, so no letter.
                _ if matches!(self.form, Form::Window(_)) => {
                    let source = self.nodes[at].state.clone();
                    let binding = self.binding_of(at)?;
                    monitor_decided(
                        self.window_after(&source, &mut probe, &[], &[], None, binding)?
                            .as_ref(),
                    )
                }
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
                let terminal = self.arrive(
                    at,
                    start.clone(),
                    least,
                    &[],
                    Some(&delayed),
                    planned,
                    |_| false,
                )?;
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
                let order_factors = [one()];
                self.chain_edges(
                    at,
                    &start,
                    &[],
                    TieOrder {
                        identities: std::slice::from_ref(&winner),
                        factors: &order_factors,
                    },
                    &probability,
                    (probability.clone(), least == 0, least, &representative),
                    None,
                    planned,
                )?;
                continue;
            }
            // A tie: the delay is taken once, to the tie decision state where
            // the scheduler picks the tied identities one at a time (FR-204
            // "Ties under every scheduler").
            let decision = DState {
                tied: tied.clone(),
                ..start.clone()
            };
            let target =
                self.arrive(at, decision, least, &[], Some(&delayed), planned, |_| false)?;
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
    #[implements("FR-196-AC-13", "FR-202-AC-25")]
    fn identity_edges(
        &mut self,
        at: usize,
        state: &DState,
        action: &Enabled<'_>,
        share: Rational,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        let choice = ProductAction::Identity(self.copy_schedule(&action.identity)?);
        self.picked_edges_scaled(
            at,
            state,
            action,
            share,
            &[],
            &choice,
            self.workload.is_none(),
            planned,
        )
    }

    /// The edges of a tie decision state's pick of `action` at `state`:
    /// [`Self::identity_edges`] that keeps `rest`, the tied identities not
    /// yet applied, where they are still enabled.
    #[implements("FR-196-AC-13", "FR-202-AC-25")]
    fn picked_edges(
        &mut self,
        at: usize,
        state: &DState,
        action: &Enabled<'_>,
        rest: &[ScheduledIdentity],
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        let choice = ProductAction::Identity(self.copy_schedule(&action.identity)?);
        self.picked_edges_scaled(at, state, action, one(), rest, &choice, true, planned)
    }

    /// The identities of `rest` still enabled at `state`, in order: a tie
    /// decision state keeps only the tied identities not yet applied that
    /// remain enabled there, as the checker's own tie expansion does.
    #[implements("FR-204-AC-35")]
    fn still_enabled(
        &mut self,
        state: &DState,
        rest: &[ScheduledIdentity],
    ) -> Step<Vec<ScheduledIdentity>> {
        if rest.is_empty() {
            return Ok(self.source_buffer(0)?);
        }
        let local = self.local(&state.model)?;
        let enabled = self.enabled(&local, &state.model, &state.clocks)?;
        let mut kept = self.source_buffer(rest.len())?;
        for identity in rest {
            if enabled
                .iter()
                .any(|candidate| candidate.identity == *identity)
            {
                kept.push(self.copy_schedule(identity)?);
            }
        }
        Ok(kept)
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

    /// The weight of the position a step with `rewards` leaves under a
    /// window measure; `None` for every other form.
    #[implements("FR-204-AC-31")]
    fn window_weight(&self, rewards: &[(Identifier, Value)]) -> Step<Option<Rational>> {
        match &self.form {
            Form::Window(window) => window.step_reward(rewards).map(Some),
            _ => Ok(None),
        }
    }

    #[implements("FR-204-AC-3", "FR-204-AC-18", "FR-204-AC-19")]
    #[implements("FR-204-AC-45")]
    #[implements("FR-196-AC-13", "FR-202-AC-25")]
    fn picked_edges_scaled(
        &mut self,
        at: usize,
        state: &DState,
        action: &Enabled<'_>,
        share: Rational,
        rest: &[ScheduledIdentity],
        choice: &ProductAction,
        scheduler_owned: bool,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        let compare_rewards = if self.caller_admission.is_some() {
            Self::same_source_rewards
        } else {
            same_rewards
        };
        let first = planned.len();
        for draw in &action.draws {
            let taken = TraceStep {
                choice_source: if scheduler_owned {
                    self.scheduler_choice_source(at)?
                } else {
                    None
                },
                choice: Some(self.copy_source_action(choice)?),
                action: Some(self.copy_schedule(&action.identity)?),
                draw: Some(self.copy_values(&draw.random)?),
                probability: self.source_arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&share, &draw.probability),
                )?,
                elapsed_ticks: 0,
                chain: Vec::new(),
            };
            let probability = self.source_arithmetic(
                filament_exact::RationalArithmetic::Multiply(&share, &draw.probability),
            )?;
            if let [post_state] = draw.posts.as_slice() {
                let model = &post_state.model;
                self.admit_source_buffer::<u64>(post_state.clocks.len())?;
                let mut reached = DState {
                    model: self.copy_model(model)?,
                    activation: state.activation,
                    clocks: post_state.clocks.clone(),
                    corner: self.mean_time_post_corner(state, post_state)?,
                    deadline: state.deadline,
                    tail: Tail::Running,
                    tied: Vec::new(),
                    residual: state.residual.clone(),
                    window: state.window.clone(),
                };
                reached.tied = self.still_enabled(&reached, rest)?;
                if let Some(weight) = self.window_weight(&draw.rewards)? {
                    self.step_weights = Some(vec![weight]);
                }
                let target = self.arrive(
                    at,
                    reached,
                    0,
                    std::slice::from_ref(model),
                    Some(&taken),
                    planned,
                    |key| {
                        planned[first..].iter().any(|edge| {
                            edge.target.key == *key && compare_rewards(&edge.rewards, &draw.rewards)
                        })
                    },
                )?;
                if let Some(merged) = planned[first..].iter_mut().find(|edge| {
                    edge.target.key == target.key && compare_rewards(&edge.rewards, &draw.rewards)
                }) {
                    merged.probability = self.source_arithmetic(
                        filament_exact::RationalArithmetic::Add(&merged.probability, &probability),
                    )?;
                    merged.draw = None;
                    merged.step = Some(TraceStep {
                        choice_source: self.copy_choice_source(taken.choice_source.as_deref())?,
                        choice: Some(self.copy_source_action(choice)?),
                        action: taken.action,
                        draw: None,
                        probability: self.copy_rational(&merged.probability)?,
                        elapsed_ticks: 0,
                        chain: Vec::new(),
                    });
                    continue;
                }
                super::observe_edge_construction();
                Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
                planned.push(Planned {
                    choice: ProductAction::Identity(self.copy_schedule(&action.identity)?),
                    action: Some(self.copy_schedule(&action.identity)?),
                    draw: Some(self.copy_values(&draw.random)?),
                    target,
                    probability,
                    rewards: self.copy_rewards(&draw.rewards)?,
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
                    .state_key(
                        &state.model,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                    )
                    .map_err(|_| fault("state-key-encodes"))?;
                return Err(crate::analyze::reference_output::not_markov(
                    self.system,
                    Box::new(NotMarkov {
                        state: source,
                        transition: self.copy_schedule(&action.identity)?,
                        drawn_transition: draw.transition.clone(),
                        random: self.copy_values(&draw.random)?,
                        post_states: u64::try_from(draw.posts.len())
                            .expect("supported targets have at most 64-bit usize"),
                        post_state_examples: self.not_markov_post_keys(&draw.posts)?,
                    }),
                    self.cancel,
                )
                .into());
            }
            let identity_bytes = self.with_key_budget(|budget| {
                self.system.pending_drawn_transition_key_bytes_with_budget(
                    draw.transition,
                    &draw.random,
                    IdentityLimits::default(),
                    budget,
                    self.cancel,
                )
            })?;
            let successors = draw
                .posts
                .iter()
                .map(|post| {
                    Ok(DState {
                        model: post.model.clone(),
                        activation: state.activation,
                        clocks: post.clocks.clone(),
                        corner: self.mean_time_post_corner(state, post)?,
                        deadline: state.deadline,
                        tail: Tail::Running,
                        tied: Vec::new(),
                        residual: state.residual.clone(),
                        window: state.window.clone(),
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
                    identity: self.copy_schedule(&action.identity)?,
                    random: self.copy_values(&draw.random)?,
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
                resolution: Some(Resolution {
                    successors,
                    step_weight: self.window_weight(&draw.rewards)?,
                }),
                trace_step: None,
            };
            super::observe_edge_construction();
            Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
            planned.push(Planned {
                choice: ProductAction::Identity(self.copy_schedule(&action.identity)?),
                action: Some(self.copy_schedule(&action.identity)?),
                draw: Some(self.copy_values(&draw.random)?),
                target,
                probability,
                rewards: self.copy_rewards(&draw.rewards)?,
                elapsed_ticks: 0,
                step: Some(taken),
                zero_delay: true,
            });
        }
        Ok(())
    }

    // -- under a workload ----------------------------------------------------

    /// Resolve only enabled remaining due identities using immutable Ready counts.
    #[implements("FR-204-AC-20", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
    fn current_ready_probabilities(
        &self,
        workload: &Workload,
        original_ready: &[ScheduledIdentity],
        remaining_due: &[ScheduledIdentity],
        enabled: &[Enabled<'_>],
    ) -> Step<Vec<Rational>> {
        self.poll()?;
        let mut probabilities = self.source_buffer(remaining_due.len())?;
        probabilities.resize_with(remaining_due.len(), zero);
        let mut context = self;
        super::elapsed_region::long_run::original_ready_probabilities(
            &mut context,
            &mut probabilities,
            |builder, index| {
                let identity = &remaining_due[index];
                let mut active = false;
                for candidate in enabled {
                    builder.poll()?;
                    if candidate.identity == *identity {
                        active = true;
                        break;
                    }
                }
                if !active {
                    return Ok(None);
                }
                let mut original = false;
                let mut count = 0_usize;
                for candidate in original_ready {
                    builder.poll()?;
                    original |= candidate == identity;
                    if candidate.operation == identity.operation {
                        count = count.checked_add(1).ok_or_else(|| {
                            Halt::from(source_admission_refusal(
                                ProbabilityDocumentError::KeySizeOverflow,
                            ))
                        })?;
                    }
                }
                if !original {
                    return Err(source_admission_refusal(
                        ProbabilityDocumentError::ObjectiveMismatch,
                    )
                    .into());
                }
                Ok(Some((
                    builder.weight_of(workload, &identity.operation)?,
                    count,
                )))
            },
            |builder, count| {
                if count == 0 {
                    return Err(source_admission_refusal(
                        ProbabilityDocumentError::ObjectiveMismatch,
                    )
                    .into());
                }
                let count = Integer::from(u64::try_from(count).map_err(|_| {
                    Halt::from(source_admission_refusal(
                        ProbabilityDocumentError::KeySizeOverflow,
                    ))
                })?);
                builder.with_key_budget(|budget| {
                    ModelKeyBudget::integer(budget, &count).map_err(|_| ModelKeyError::Denied)?;
                    Ok(Rational::from_integer(count))
                })
            },
            |builder, operation| builder.source_arithmetic(operation),
        )?;
        Ok(probabilities)
    }

    #[implements("FR-204-AC-20", "FR-204-AC-45")]
    fn weight_of(&self, workload: &Workload, operation: &str) -> Step<Rational> {
        if self.caller_admission.is_some() {
            return self
                .with_key_budget(|budget| {
                    for (weighted, weight) in workload.operations() {
                        budget.work(1).map_err(|_| ModelKeyError::Denied)?;
                        if self.system.operation_text_with_budget(
                            weighted.declaring(),
                            weighted.name(),
                            IdentityLimits::default(),
                            budget,
                            self.cancel,
                        )? == Some(operation)
                        {
                            return self
                                .system
                                .clone_rational_with_budget(
                                    weight,
                                    IdentityLimits::default(),
                                    budget,
                                    self.cancel,
                                )
                                .map(Some);
                        }
                    }
                    Ok(None)
                })?
                .ok_or_else(|| fault("workload-weighs-an-operation").into());
        }
        workload
            .operations()
            .iter()
            .find(|(weighted, _)| {
                self.system
                    .operation_text(weighted.declaring().clone(), weighted.name())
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
                self.system
                    .operation_text(named.declaring().clone(), named.name())
                    == Some(operation)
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

    #[implements("FR-204-AC-20", "FR-204-AC-24", "FR-204-AC-45")]
    fn windows(&mut self, trajectory: &Trajectory) -> Step<Vec<Window>> {
        let mut windows: Vec<Window> = Vec::new();
        for (k, state) in trajectory.states.iter().enumerate() {
            let local = self.local(&state.model)?;
            let available = if self.workload.is_some() {
                self.potential_enabled(&local, &state.model, &state.clocks)?
            } else {
                self.enabled(&local, &state.model, &state.clocks)?
            };
            for action in available {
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
    #[implements("FR-877-AC-5", "FR-877-AC-14", "FR-877-AC-18")]
    #[implements("FR-204-AC-20")]
    fn workload_moves(
        &mut self,
        at: usize,
        state: &DState,
        local: &Rc<Local>,
        workload: &Workload,
    ) -> Step<Vec<Planned>> {
        if free_elapsed_claim(self.system, self.claim) {
            return self.free_moves(at, state, local, workload);
        }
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
            self.refuse_undecided_free_delays(at, state, local, &windows, reached)?;
        }
        if racers.is_empty() && free {
            if !matches!(self.form, Form::MeanTime { .. }) {
                return self.free_moves(at, state, local, workload);
            }
            // Every racing delay is free: each scheduler-selected assignment
            // races through the workload resolver at its earliest delay.
            return self.free_delays_moves(at, &trajectory, Vec::new(), &windows);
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
            return self.free_delays_moves(at, &trajectory, racers, &windows);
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
        let representative = racers.first().map(|(window, _)| window.identity.clone());
        let ids: Vec<ScheduledIdentity> = racers
            .iter()
            .map(|(window, _)| window.identity.clone())
            .collect();
        let mut planned: Vec<Planned> = Vec::new();
        let representative = representative.ok_or_else(|| fault("a-race-has-a-racer"))?;
        self.race_edges(
            at,
            &trajectory,
            &ids,
            &outcomes,
            &representative,
            &mut planned,
        )?;
        Ok(planned)
    }

    /// FR-203-AC-17: free-delay probability claims remain unsupported where
    /// the old and scheduler-chosen delay readings can disagree.
    #[implements("FR-203-AC-17")]
    fn refuse_undecided_free_delays(
        &mut self,
        at: usize,
        state: &DState,
        local: &Rc<Local>,
        windows: &[Window],
        reached: u64,
    ) -> Step<()> {
        let mut enabled = self.enabled(local, &state.model, &state.clocks)?;
        enabled.retain(|action| self.given(&action.identity.operation).is_none());
        if enabled.len() >= 2 {
            let transition = enabled
                .first()
                .and_then(|action| action.draws.first())
                .ok_or_else(|| fault("a-free-delay-refusal-has-an-enabled-transition"))?
                .transition;
            return self.not_stochastic(at, transition);
        }
        if reached >= 1 {
            for action in &enabled {
                let closes = windows
                    .iter()
                    .find(|window| window.identity == action.identity)
                    .is_some_and(|window| !window.contains(1, reached));
                if closes {
                    let transition = action
                        .draws
                        .first()
                        .ok_or_else(|| fault("a-free-delay-refusal-has-an-enabled-transition"))?
                        .transition;
                    return self.not_stochastic(at, transition);
                }
            }
        }
        Ok(())
    }

    #[implements("FR-203-AC-17")]
    fn not_stochastic(
        &self,
        at: usize,
        transition: &filament_semantic_value::model_transition::ModelTransition,
    ) -> Step<()> {
        let state = self.nodes[at]
            .key
            .certificate_state
            .clone()
            .ok_or_else(|| fault("a-digital-not-stochastic-refusal-has-a-product-key"))?;
        Err(ProductRefusal::NotStochastic {
            state,
            identity: Box::new(transition.clone()),
        }
        .into())
    }

    /// A single unambiguous free identity retains FR-204's existing workload
    /// resolution when the claim is not a MeanTime infinity proof.
    #[implements("FR-196-AC-13", "FR-202-AC-25")]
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
        // A window measure under a workload: an enabled free identity fires at
        // a finite delay the scheduler picks (past the window if it likes), so
        // the run never idles forever with it enabled. Entering the idle tail
        // there would leave the position's own weight unread and misread the
        // window as total weight 0 (QSL-3683 F2, FR-204-AC-54).
        if matches!(self.form, Form::Window(_)) && !enabled.is_empty() {
            planned.retain(|edge| {
                !matches!(
                    edge.choice,
                    ProductAction::EnterIdleDelay | ProductAction::EnterIdleTail
                )
            });
        }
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
            let choice = resolve_choice(representative.as_ref(), action, 0);
            self.picked_edges_scaled(at, state, action, share, &[], &choice, true, &mut planned)?;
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
    #[implements("FR-877-AC-5", "FR-877-AC-14")]
    #[implements("FR-196-AC-14", "FR-202-AC-8")]
    #[implements("FR-204-AC-20")]
    fn free_delays_moves(
        &mut self,
        at: usize,
        trajectory: &Trajectory,
        racers: Vec<(&Window, Vec<(u64, Rational)>)>,
        windows: &[Window],
    ) -> Step<Vec<Planned>> {
        let mut given = racers
            .into_iter()
            .map(|(window, mut support)| {
                support.retain(|(_, mass)| !mass.is_zero());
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
        let capacity = given
            .len()
            .checked_add(free.len())
            .ok_or_else(|| fault("original-ready-inventory-fits"))?;
        let mut original_ready = self.source_buffer(capacity)?;
        for (_, identity, _) in &given {
            original_ready.push(self.copy_schedule(identity)?);
        }
        for (_, identity, _) in &free {
            original_ready.push(self.copy_schedule(identity)?);
        }
        let representative = free
            .first()
            .map(|(_, identity, _)| (*identity).clone())
            .ok_or_else(|| fault("a-free-delay-races"))?;
        // A scheduler action supplies a legal choice at every positive Given
        // row. Complete the unobserved rows before reading any selected post.
        let mut default_rows = self.source_buffer(0)?;
        for draw in Odometer::new(given.iter().map(|(_, _, support)| support.len())) {
            let mut drawn = self.source_buffer(given.len())?;
            for ((_, identity, support), index) in given.iter().zip(&draw) {
                let (ticks, _) = support
                    .get(*index)
                    .ok_or_else(|| fault("receipt-row-is-in-original-support"))?;
                drawn.push((self.copy_schedule(identity)?, *ticks));
            }
            let row = self.first_complete_tick_row(trajectory, &original_ready, &drawn, &free)?;
            Self::reserve_source_capacity(self.caller_admission.as_ref(), &mut default_rows, 1)?;
            default_rows.push(row);
        }
        let mut planned: Vec<Planned> = Vec::new();
        for (row_index, draw) in
            Odometer::new(given.iter().map(|(_, _, support)| support.len())).enumerate()
        {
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
                let start = trajectory
                    .states
                    .get(
                        usize::try_from(least)
                            .map_err(|_| fault("delay-count"))?
                            .min(trajectory.states.len().saturating_sub(1)),
                    )
                    .ok_or_else(|| fault("race-delay-is-reachable"))?;
                match self.complete_due_episode(start, &original_ready, &tied) {
                    Ok(true) => {}
                    Ok(false)
                    | Err(Halt::Refusal(
                        ProductRefusal::NotMarkov(_) | ProductRefusal::NotMarkovOutput(_, _),
                    )) => continue,
                    Err(stop) => return Err(stop),
                }
                let choice = ProductAction::FreeDelays(vec![FreeDelayRow {
                    given: drawn
                        .iter()
                        .map(|(identity, ticks)| {
                            self.copy_schedule(identity)
                                .map(|identity| (identity, *ticks))
                        })
                        .collect::<Step<Vec<_>>>()?,
                    free: chosen
                        .iter()
                        .map(|(identity, ticks)| {
                            self.copy_schedule(identity)
                                .map(|identity| (identity, fsl_replay::FreeDelay::Tick(*ticks)))
                        })
                        .collect::<Step<Vec<_>>>()?,
                }]);
                let mut receipt = ProductAction::FreeDelays(std::mem::take(&mut default_rows));
                let ProductAction::FreeDelays(receipt_rows) = &mut receipt else {
                    return Err(fault("tick-policy-remains-free-delays").into());
                };
                let default = receipt_rows
                    .get_mut(row_index)
                    .ok_or_else(|| fault("observed-given-row-is-covered"))?;
                let ProductAction::FreeDelays(mut observed) = self.copy_source_action(&choice)?
                else {
                    return Err(fault("tick-row-remains-free-delays").into());
                };
                let original = std::mem::replace(
                    default,
                    observed
                        .pop()
                        .ok_or_else(|| fault("observed-tick-policy-has-one-row"))?,
                );
                let first = planned.len();
                if !self.given_censor(at, least, &probability, &representative, &mut planned)? {
                    let mut histories = self.source_buffer(0)?;
                    self.collect_observed_due(
                        at,
                        start,
                        &original_ready,
                        &tied,
                        &probability,
                        least,
                        &representative,
                        Some(&receipt),
                        None,
                        &mut histories,
                    )?;
                    let selected = histories.len();
                    let histories = self.tick_policy_histories(
                        at,
                        trajectory,
                        &original_ready,
                        &given,
                        row_index,
                        &receipt,
                        &representative,
                        histories,
                    )?;
                    self.retain_merged_histories(
                        at,
                        &representative,
                        Some(&receipt),
                        selected,
                        histories,
                        &mut planned,
                    )?;
                }
                for edge in &mut planned[first..] {
                    edge.choice = choice.clone();
                }
                let ProductAction::FreeDelays(mut rows) = receipt else {
                    return Err(fault("tick-policy-remains-free-delays").into());
                };
                rows[row_index] = original;
                default_rows = rows;
            }
        }
        self.decisions = true;
        if planned.is_empty() {
            self.time_locked.push(at);
        }
        Ok(planned)
    }

    /// Search native completions in the original assignment order. Only a
    /// non-Markov candidate is skipped; a typed stop cannot choose another row.
    #[implements("FR-204-AC-20", "FR-196-AC-29", "FR-202-AC-8", "FR-204-AC-45")]
    fn first_complete_tick_row(
        &mut self,
        trajectory: &Trajectory,
        original_ready: &[ScheduledIdentity],
        drawn: &[(ScheduledIdentity, u64)],
        free: &[(Vec<u8>, &ScheduledIdentity, Vec<u64>)],
    ) -> Step<FreeDelayRow> {
        let mut first_refusal = None;
        for assignment in Odometer::new(free.iter().map(|(_, _, delays)| delays.len())) {
            self.poll()?;
            let mut least = drawn.iter().map(|(_, ticks)| *ticks).min();
            for ((_, _, delays), selected) in free.iter().zip(&assignment) {
                let ticks = *delays
                    .get(*selected)
                    .ok_or_else(|| fault("free-assignment-is-in-original-window"))?;
                least = Some(least.map_or(ticks, |before| before.min(ticks)));
            }
            let least = least.ok_or_else(|| fault("a-race-has-a-racer"))?;
            let mut tied = self.source_buffer(original_ready.len())?;
            for (identity, ticks) in drawn {
                if *ticks == least {
                    tied.push(self.copy_schedule(identity)?);
                }
            }
            for ((_, identity, delays), selected) in free.iter().zip(&assignment) {
                if delays.get(*selected) == Some(&least) {
                    tied.push(self.copy_schedule(identity)?);
                }
            }
            let start = trajectory
                .states
                .get(
                    usize::try_from(least)
                        .map_err(|_| fault("delay-count"))?
                        .min(trajectory.states.len().saturating_sub(1)),
                )
                .ok_or_else(|| fault("race-delay-is-reachable"))?;
            match self.complete_due_episode(start, original_ready, &tied) {
                Ok(true) => {
                    let mut given = self.source_buffer(drawn.len())?;
                    for (identity, ticks) in drawn {
                        given.push((self.copy_schedule(identity)?, *ticks));
                    }
                    let mut chosen = self.source_buffer(free.len())?;
                    for ((_, identity, delays), selected) in free.iter().zip(&assignment) {
                        let ticks = *delays
                            .get(*selected)
                            .ok_or_else(|| fault("free-assignment-is-in-original-window"))?;
                        chosen.push((
                            self.copy_schedule(identity)?,
                            fsl_replay::FreeDelay::Tick(ticks),
                        ));
                    }
                    return Ok(FreeDelayRow {
                        given,
                        free: chosen,
                    });
                }
                Ok(false) => {}
                Err(
                    stop @ Halt::Refusal(
                        ProductRefusal::NotMarkov(_) | ProductRefusal::NotMarkovOutput(_, _),
                    ),
                ) => {
                    if first_refusal.is_none() {
                        first_refusal = Some(stop);
                    }
                }
                Err(stop) => return Err(stop),
            }
        }
        Err(first_refusal
            .unwrap_or_else(|| fault("original-given-row-has-no-complete-free-assignment").into()))
    }

    /// FR-187's canonical order key of `identity`.
    fn schedule_key(&self, identity: &ScheduledIdentity) -> Step<Vec<u8>> {
        self.system
            .scheduled_identity_key(identity)
            .map_err(|_| fault("schedule-key-encodes").into())
    }

    /// Absorb the first censor cell before a selected given race fires.
    #[implements("FR-877-AC-10", "FR-877-AC-17")]
    fn given_censor(
        &mut self,
        at: usize,
        elapsed_ticks: u64,
        probability: &Rational,
        representative: &ScheduledIdentity,
        planned: &mut Vec<Planned>,
    ) -> Step<bool> {
        if self.lattice_elapsed && !self.source_mode {
            let before = self.nodes[at].state.clone();
            let active = matches!(
                self.nodes[at].key.monitor,
                Some(MonitorState::Measure {
                    phase: MeasurePhase::Active,
                    ..
                })
            );
            if let (true, Some(elapsed), Some(bound)) =
                (active, before.deadline, self.deadline_bound()?)
            {
                if elapsed.saturating_add(elapsed_ticks) > bound {
                    // The draw is already selected, but its firing lies past
                    // the first censor cell. Freeze there before any outcome
                    // observation or reset at the later firing instant.
                    let first = bound.saturating_sub(elapsed).saturating_add(1);
                    let clocks = before
                        .clocks
                        .iter()
                        .zip(&self.caps)
                        .map(|(value, cap)| digital_grid::advance(*value, first, *cap))
                        .collect();
                    let mut edge = self.delay_move(DelayMove {
                        at,
                        state: &before,
                        choice: ProductAction::Identity(representative.clone()),
                        delayed: (clocks, Some(bound + 1)),
                        corner: None,
                        tail: Tail::Running,
                        elapsed_ticks: first,
                        planned,
                        omit_unchanged: false,
                    })?;
                    edge.probability = probability.clone();
                    planned.push(edge);
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Dispatch the original automatic Given distribution without choosing
    /// a latent row or preselecting a PM2 order in its visible path.
    #[implements("FR-204-AC-18", "FR-204-AC-19", "FR-204-AC-20")]
    #[implements("FR-196-AC-13", "FR-202-AC-25")]
    #[implements("FR-204-AC-45")]
    fn race_edges(
        &mut self,
        at: usize,
        trajectory: &Trajectory,
        original_ready: &[ScheduledIdentity],
        outcomes: &[(u64, Vec<usize>, Rational)],
        representative: &ScheduledIdentity,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        let mut histories: Vec<(Rational, ObservedChain)> = Vec::new();
        let mut candidate = None;
        let mut candidate_representative = None;
        for (delay, tied, probability) in outcomes {
            if probability.is_zero() {
                continue;
            }
            let reference = candidate.map(|index: usize| &histories[index].1 .1[..]);
            if let Some(reference) = reference {
                if reference
                    .first()
                    .is_none_or(|hop| hop.elapsed_ticks != *delay)
                {
                    continue;
                }
            }
            let index = usize::try_from(*delay).map_err(|_| fault("delay-count"))?;
            let start = trajectory
                .states
                .get(index.min(trajectory.states.len().saturating_sub(1)))
                .ok_or_else(|| fault("race-delay-is-reachable"))?;
            if self.given_censor(at, *delay, probability, representative, planned)? {
                continue;
            }
            let mut identities = self.source_buffer(tied.len())?;
            for racer in tied {
                let identity = original_ready
                    .get(*racer)
                    .ok_or_else(|| fault("original-given-racer-is-in-ready"))?;
                identities.push(self.copy_schedule(identity)?);
            }
            let due_representative = identities
                .first()
                .ok_or_else(|| fault("a-race-has-a-tied-identity"))?;
            let mut additional = self.source_buffer(0)?;
            self.collect_observed_due(
                at,
                start,
                original_ready,
                &identities,
                probability,
                *delay,
                due_representative,
                None,
                reference,
                &mut additional,
            )?;
            Self::reserve_source_capacity(
                self.caller_admission.as_ref(),
                &mut histories,
                additional.len(),
            )?;
            histories.extend(additional);
            if candidate.is_none() {
                candidate = histories.iter().position(|(_, chain)| chain.0.is_err());
                if candidate.is_some() {
                    candidate_representative = Some(self.copy_schedule(due_representative)?);
                }
            }
        }
        if let Some(candidate) = candidate {
            let representative = candidate_representative
                .as_ref()
                .ok_or_else(|| fault("undefined-race-has-a-representative"))?;
            let (taken, key, hit) =
                self.marginal_undefined(at, representative, None, histories, candidate)?;
            return Err(self.undefined(
                Some(at),
                Some(&taken),
                None,
                self.nodes[at].initial,
                key,
                hit,
            ));
        }
        if histories.is_empty() {
            return Ok(());
        }
        let selected = histories.len();
        self.retain_merged_histories(at, representative, None, selected, histories, planned)
    }

    /// Walk one original due episode. Observation and law completion consume
    /// this same native frontier; only observation attaches keys and reads P.
    #[implements("FR-204-AC-20", "FR-204-AC-21", "FR-196-AC-29", "FR-204-AC-45")]
    fn due_episode<C>(
        &mut self,
        start: &DState,
        original_ready: &[ScheduledIdentity],
        order: TieOrder<'_>,
        probability: Rational,
        state_of: impl for<'state> Fn(&'state C) -> &'state DState,
        mut absorbed: impl FnMut(&Self, &C) -> Step<bool>,
        immediate: impl Fn(&C) -> bool,
        mut advance: impl FnMut(
            &mut Self,
            Option<&C>,
            &DState,
            DState,
            &ScheduledIdentity,
            &EnabledDraw<'_>,
            &Rational,
            &[Enabled<'_>],
        ) -> Step<C>,
        mut finish: impl FnMut(&mut Self, Rational, Option<C>) -> Step<()>,
    ) -> Step<bool> {
        let TieOrder {
            identities,
            factors,
        } = order;
        let mut frontier = self.source_buffer(1)?;
        frontier.push((
            probability,
            None::<C>,
            self.copy_source_schedules(identities)?,
        ));
        let workload = self.workload;
        while let Some((mass, last, remaining)) = frontier.pop() {
            self.poll()?;
            let mut done = remaining.is_empty();
            if let Some(last) = &last {
                done |= absorbed(self, last)?;
            }
            let current = last.as_ref().map_or(start, &state_of);
            let local = if done {
                None
            } else {
                Some(self.local(&current.model)?)
            };
            let available = match &local {
                Some(local) if workload.is_some() => {
                    self.potential_enabled(local, &current.model, &current.clocks)?
                }
                Some(local) => self.enabled(local, &current.model, &current.clocks)?,
                None => Vec::new(),
            };
            let shares = if done {
                Vec::new()
            } else if let Some(workload) = workload {
                self.current_ready_probabilities(workload, original_ready, &remaining, &available)?
            } else {
                let mut shares = self.source_buffer(remaining.len())?;
                shares.resize_with(remaining.len(), zero);
                let share = factors
                    .get(
                        identities
                            .len()
                            .checked_sub(remaining.len())
                            .ok_or_else(|| fault("remaining-due-is-an-original-suffix"))?,
                    )
                    .ok_or_else(|| fault("ordered-identity-has-a-choice-factor"))?;
                shares[0] = self.copy_rational(share)?;
                shares
            };
            if !done && workload.is_some() && shares.iter().all(Rational::is_zero) {
                done = true;
            }
            if done {
                finish(self, mass, last)?;
                continue;
            }
            if workload.is_none()
                && !available
                    .iter()
                    .any(|action| action.identity == remaining[0])
            {
                let mut rest = remaining;
                rest.remove(0);
                Self::reserve_source_capacity(self.caller_admission.as_ref(), &mut frontier, 1)?;
                frontier.push((mass, last, rest));
                continue;
            }
            // Every positive PM2 identity belongs to this current law. Validate
            // all of them before staging any draw or observing any sibling post.
            if workload.is_some() {
                for (selected, share) in shares.iter().enumerate() {
                    if share.is_zero() {
                        continue;
                    }
                    let action = available
                        .iter()
                        .find(|action| action.identity == remaining[selected])
                        .ok_or_else(|| fault("positive-due-share-has-a-current-native-action"))?;
                    self.validate_current_posts(&current.model, action)?;
                }
            }
            // `frontier` is consumed as a stack; push branches in reverse so
            // canonical tie order remains the observed order.
            for selected in (0..shares.len()).rev() {
                let share = &shares[selected];
                if share.is_zero() {
                    continue;
                }
                let identity = &remaining[selected];
                let action = available
                    .iter()
                    .find(|action| action.identity == *identity)
                    .ok_or_else(|| fault("positive-due-share-has-a-current-native-action"))?;
                for draw in action.draws.iter().rev() {
                    if draw.probability.is_zero() {
                        continue;
                    }
                    let [post] = draw.posts.as_slice() else {
                        self.refuse_enabled_draw_posts(&current.model, identity, draw)?;
                        return Err(fault("refused-current-draw-cannot-continue").into());
                    };
                    let mut rest = self.copy_source_schedules(&remaining)?;
                    rest.remove(selected);
                    let mut clocks = self.source_buffer(post.clocks.len())?;
                    clocks.extend_from_slice(&post.clocks);
                    let reached = DState {
                        model: self.copy_model(&post.model)?,
                        activation: current.activation,
                        clocks,
                        corner: self.mean_time_post_corner(current, post)?,
                        deadline: current.deadline,
                        tail: Tail::Running,
                        tied: self.copy_source_schedules(&rest)?,
                        residual: current.residual.clone(),
                        window: current.window.clone(),
                    };
                    let selected_mass = self.source_arithmetic(
                        filament_exact::RationalArithmetic::Multiply(share, &draw.probability),
                    )?;
                    let next_mass = self.source_arithmetic(
                        filament_exact::RationalArithmetic::Multiply(&mass, &selected_mass),
                    )?;
                    let next = advance(
                        self,
                        last.as_ref(),
                        current,
                        reached,
                        identity,
                        draw,
                        &selected_mass,
                        &available,
                    )?;
                    if immediate(&next) {
                        finish(self, next_mass, Some(next))?;
                        continue;
                    }
                    Self::reserve_source_capacity(
                        self.caller_admission.as_ref(),
                        &mut frontier,
                        1,
                    )?;
                    frontier.push((next_mass, Some(next), rest));
                }
            }
        }
        Ok(true)
    }

    #[implements("FR-204-AC-20", "FR-196-AC-29", "FR-204-AC-45")]
    fn complete_due_episode(
        &mut self,
        start: &DState,
        original_ready: &[ScheduledIdentity],
        identities: &[ScheduledIdentity],
    ) -> Step<bool> {
        let mut fired = true;
        let complete = self.due_episode(
            start,
            original_ready,
            TieOrder {
                identities,
                factors: &[],
            },
            one(),
            |state: &DState| state,
            |_, _| Ok(false),
            |_| false,
            |_, _, _, reached, _, _, _, _| Ok(reached),
            |_, _, last| {
                fired &= last.is_some();
                Ok(())
            },
        )?;
        Ok(complete && fired)
    }

    /// Expand the original due episode, observing each physical post before
    /// querying its continuation. The caller freezes the eligible Ready set.
    #[implements("FR-204-AC-20", "FR-877-AC-10", "FR-877-AC-17")]
    #[implements("FR-196-AC-13", "FR-202-AC-25", "FR-204-AC-21", "FR-196-AC-30")]
    fn chain_edges(
        &mut self,
        at: usize,
        start: &DState,
        original_ready: &[ScheduledIdentity],
        order: TieOrder<'_>,
        race_probability: &Rational,
        outcome: (Rational, bool, u64, &ScheduledIdentity),
        outer_choice: Option<&ProductAction>,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        let (probability, zero_delay, elapsed_ticks, representative) = outcome;
        if self.given_censor(at, elapsed_ticks, &probability, representative, planned)? {
            return Ok(());
        }
        self.observed_due_episode(
            at,
            start,
            original_ready,
            order,
            race_probability,
            probability,
            elapsed_ticks,
            representative,
            outer_choice,
            None,
            |builder, mass, last| {
                builder.retain_due_outcome(
                    at,
                    representative,
                    outer_choice,
                    zero_delay,
                    elapsed_ticks,
                    mass,
                    None,
                    false,
                    last.ok_or_else(|| fault("original-due-race-has-an-enabled-winner"))?,
                    planned,
                )
            },
        )
    }

    #[implements(
        "FR-196-AC-13",
        "FR-202-AC-8",
        "FR-202-AC-25",
        "FR-204-AC-20",
        "FR-204-AC-45"
    )]
    fn retain_merged_histories(
        &mut self,
        at: usize,
        representative: &ScheduledIdentity,
        policy: Option<&ProductAction>,
        selected: usize,
        histories: Vec<(Rational, ObservedChain)>,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        let mut conditionals = self.source_buffer(selected)?;
        for (_, chain) in histories.iter().take(selected) {
            conditionals.push(self.marginal_hop_probabilities(&chain.1, &histories)?);
        }
        for ((mass, mut outcome), conditional) in histories.into_iter().zip(conditionals) {
            let elapsed_ticks = outcome
                .1
                .first()
                .ok_or_else(|| fault("an-observed-episode-has-a-native-post"))?
                .elapsed_ticks;
            let mut trace_mass = one();
            for (hop, probability) in outcome.1.iter_mut().zip(conditional) {
                trace_mass = self.source_arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&trace_mass, &probability),
                )?;
                hop.probability = probability;
            }
            self.retain_due_outcome(
                at,
                representative,
                policy,
                elapsed_ticks == 0,
                elapsed_ticks,
                mass,
                Some(trace_mass),
                policy.is_none(),
                outcome,
                planned,
            )?;
        }
        Ok(())
    }

    #[implements("FR-196-AC-13", "FR-202-AC-25", "FR-204-AC-45")]
    #[implements("FR-203-AC-14", "FR-204-AC-3")]
    fn retain_due_outcome(
        &mut self,
        at: usize,
        representative: &ScheduledIdentity,
        outer_choice: Option<&ProductAction>,
        zero_delay: bool,
        elapsed_ticks: u64,
        mass: Rational,
        trace_mass: Option<Rational>,
        merge_automatic: bool,
        outcome: ObservedChain,
        planned: &mut Vec<Planned>,
    ) -> Step<()> {
        let (observed, mut hops, first_draw, rewards, first) = outcome;
        let mut target = match observed {
            Ok(target) => target,
            Err((state, key, hit)) => {
                let choice = match outer_choice {
                    Some(choice) => self.copy_source_action(choice)?,
                    None if hops.len() == 1
                        && self.nodes[at].state.tied.is_empty()
                        && state.tied.is_empty() =>
                    {
                        let physical = ProductAction::Identity(self.copy_schedule(&first)?);
                        if let Some(hop) = hops.first_mut() {
                            hop.choice = Some(self.copy_source_action(&physical)?);
                        }
                        physical
                    }
                    None => ProductAction::Identity(self.copy_schedule(representative)?),
                };
                let taken = TraceStep {
                    choice_source: if outer_choice.is_some() {
                        self.scheduler_choice_source(at)?
                    } else {
                        None
                    },
                    choice: Some(choice),
                    action: Some(first),
                    draw: Some(first_draw),
                    probability: mass,
                    elapsed_ticks,
                    chain: hops,
                };
                return Err(self.undefined(
                    Some(at),
                    Some(&taken),
                    None,
                    self.nodes[at].initial,
                    key,
                    hit,
                ));
            }
        };
        if !target.state.tied.is_empty() {
            target.state.tied.clear();
            target.key = self.key_of(
                &target.state,
                self.binding_of(at)?,
                target.key.monitor,
                None,
            )?;
        }
        if let Some(hop) = hops.last_mut() {
            hop.target = Some(self.copy_source_key(&target.key)?);
        }
        // Parent paths retain the policy's merged visible mass. The product
        // edge below keeps its original row factor for the factored operator.
        let taken = TraceStep {
            choice_source: if outer_choice.is_some() {
                self.scheduler_choice_source(at)?
            } else {
                None
            },
            choice: Some(match outer_choice {
                Some(choice) => self.copy_source_action(choice)?,
                None => ProductAction::Identity(self.copy_schedule(representative)?),
            }),
            action: Some(self.copy_schedule(&first)?),
            draw: Some(self.copy_values(&first_draw)?),
            probability: match trace_mass {
                Some(probability) => probability,
                None => self.copy_rational(&mass)?,
            },
            elapsed_ticks,
            chain: hops,
        };
        target.trace_step = Some(self.copy_source_trace(&taken)?);
        let mut merged = None;
        if merge_automatic {
            let compare_rewards = if self.caller_admission.is_some() {
                Self::same_source_rewards
            } else {
                same_rewards
            };
            for (index, prior) in planned.iter().enumerate() {
                self.poll()?;
                if Self::source_bytes_compare(
                    self.caller_admission.as_ref(),
                    &prior.target.key.model,
                    &target.key.model,
                )? != std::cmp::Ordering::Equal
                    || prior.target.key != target.key
                    || prior.elapsed_ticks != elapsed_ticks
                    || prior.action.as_ref() != Some(&first)
                    || !compare_rewards(&prior.rewards, &rewards)
                {
                    continue;
                }
                let Some(prior_step) = &prior.step else {
                    continue;
                };
                let same_history = if prior_step.chain.len() == 1 && taken.chain.len() == 1 {
                    // FR-203's one-operation draw aliases share one numeric
                    // edge. Its parent still keeps one actual draw's trace.
                    true
                } else {
                    prior_step.chain.len() == taken.chain.len()
                        && self.hop_prefix_matches(&prior_step.chain, &taken.chain)?
                };
                if same_history {
                    merged = Some(index);
                    break;
                }
            }
        }
        let target = self.retain_arrival(target, planned, |_| merged.is_some())?;
        if let Some(index) = merged {
            let prior = planned
                .get_mut(index)
                .ok_or_else(|| fault("the-automatic-history-to-merge-is-retained"))?;
            prior.probability = self.source_arithmetic(filament_exact::RationalArithmetic::Add(
                &prior.probability,
                &mass,
            ))?;
            prior.draw = None;
            return Ok(());
        }
        Self::reserve_source_capacity(self.caller_admission.as_ref(), planned, 1)?;
        super::observe_edge_construction();
        planned.push(Planned {
            choice: ProductAction::Identity(self.copy_schedule(representative)?),
            action: Some(first),
            draw: Some(first_draw),
            target,
            probability: mass,
            rewards,
            elapsed_ticks,
            step: Some(taken),
            zero_delay,
        });
        Ok(())
    }

    #[implements("FR-204-AC-20", "FR-204-AC-21", "FR-196-AC-30", "FR-204-AC-45")]
    fn observed_due_episode(
        &mut self,
        at: usize,
        start: &DState,
        original_ready: &[ScheduledIdentity],
        order: TieOrder<'_>,
        race_probability: &Rational,
        probability: Rational,
        elapsed_ticks: u64,
        representative: &ScheduledIdentity,
        outer_choice: Option<&ProductAction>,
        prefix: Option<&[TraceHop]>,
        mut finish: impl FnMut(&mut Self, Rational, Option<ObservedChain>) -> Step<()>,
    ) -> Step<()> {
        let activation_frontier = self.activation_frontier;
        let elapsed_form = matches!(self.form, Form::Elapsed { .. });
        self.due_episode(
            start,
            original_ready,
            order,
            probability,
            |chain: &ObservedChain| match &chain.0 {
                Ok(target) => &target.state,
                Err((state, _, _)) => state,
            },
            |builder, chain| {
                if let Some(prefix) = prefix {
                    if chain.1.len() >= prefix.len()
                        || !builder.hop_prefix_matches(prefix, &chain.1)?
                    {
                        return Ok(true);
                    }
                }
                Ok(match &chain.0 {
                    Err(_) => true,
                    Ok(target) => {
                        activation_frontier && target.state.window.is_some()
                            || elapsed_form
                                && target.key.monitor.is_some_and(MonitorState::is_decided)
                    }
                })
            },
            |chain| chain.0.is_err(),
            |builder, last, _, reached, identity, draw, selected_mass, _| {
                let first_hop = last.is_none();
                let previous = match last {
                    Some((Ok(target), ..)) => builder.copy_state(&target.state)?,
                    None => builder.copy_state(&builder.nodes[at].state)?,
                    Some((Err(_), ..)) => return Err(fault("undefined-post-is-terminal").into()),
                };
                let source = match last {
                    Some((Ok(target), ..)) => target.key.monitor,
                    None => builder.nodes[at].key.monitor,
                    Some((Err(_), ..)) => return Err(fault("undefined-post-is-terminal").into()),
                };
                let weight = match &builder.form {
                    Form::Window(window) => Some(window.step_reward(&draw.rewards)?),
                    _ => None,
                };
                let cached = if first_hop {
                    None
                } else {
                    builder.race_residual.take()
                };
                let observed = builder.observe_post(
                    at,
                    &previous,
                    reached,
                    source,
                    if first_hop { elapsed_ticks } else { 0 },
                    weight.as_ref(),
                );
                if !first_hop {
                    builder.race_residual = cached;
                }
                let observed = observed?;
                let (state, key) = match &observed {
                    Ok(target) => (&target.state, &target.key),
                    Err((state, key, _)) => (state, key),
                };
                let mut hops = match last {
                    Some((_, hops, ..)) => builder.copy_source_hops(hops)?,
                    None => builder.source_buffer(0)?,
                };
                let choice = if first_hop {
                    match outer_choice {
                        Some(choice) => builder.copy_source_action(choice)?,
                        None => ProductAction::Identity(builder.copy_schedule(representative)?),
                    }
                } else {
                    ProductAction::Identity(builder.copy_schedule(identity)?)
                };
                Self::reserve_source_capacity(builder.caller_admission.as_ref(), &mut hops, 1)?;
                hops.push(TraceHop {
                    choice_source: if first_hop && outer_choice.is_some() {
                        builder.scheduler_choice_source(at)?
                    } else {
                        None
                    },
                    choice: Some(choice),
                    action: builder.copy_schedule(identity)?,
                    draw: builder.copy_values(&draw.random)?,
                    probability: if first_hop {
                        builder.source_arithmetic(filament_exact::RationalArithmetic::Multiply(
                            race_probability,
                            selected_mass,
                        ))?
                    } else {
                        builder.copy_rational(selected_mass)?
                    },
                    elapsed_ticks: if first_hop { elapsed_ticks } else { 0 },
                    reached: builder.copy_state(state)?,
                    target: Some(builder.copy_source_key(key)?),
                });
                let first_draw = match last {
                    Some((_, _, first_draw, ..)) => builder.copy_values(first_draw)?,
                    None => builder.copy_values(&draw.random)?,
                };
                let rewards = match last {
                    Some((_, _, _, rewards, _)) => add_rewards(rewards, &draw.rewards)?,
                    None => add_rewards(&builder.system.zero_rewards(), &draw.rewards)?,
                };
                let first = match last {
                    Some((_, _, _, _, first)) => builder.copy_schedule(first)?,
                    None => builder.copy_schedule(identity)?,
                };
                Ok((observed, hops, first_draw, rewards, first))
            },
            |builder, mass, last| finish(builder, mass, last),
        )?;
        Ok(())
    }

    #[implements("FR-202-AC-8", "FR-202-AC-25", "FR-204-AC-45")]
    fn hop_prefix_matches(&self, expected: &[TraceHop], actual: &[TraceHop]) -> Step<bool> {
        if actual.len() > expected.len() {
            return Ok(false);
        }
        for (expected, actual) in expected.iter().zip(actual) {
            self.poll()?;
            let keys_match = match (&expected.target, &actual.target) {
                (Some(left), Some(right)) => {
                    left == right
                        && match (&left.certificate_state, &right.certificate_state) {
                            (Some(left), Some(right)) => left == right,
                            _ => false,
                        }
                }
                _ => false,
            };
            if expected.action != actual.action
                || expected.elapsed_ticks != actual.elapsed_ticks
                || expected.choice != actual.choice
                || !fsl_eval::simulation::model::same_values(&expected.draw, &actual.draw)
                || !keys_match
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Native histories are disjoint G/PM2/current-draw outcomes of ONE policy.
    /// Their terminal masses recover each visible prefix before conditioning.
    #[implements("FR-202-AC-8", "FR-202-AC-25", "FR-204-AC-20", "FR-204-AC-45")]
    fn marginal_hop_probabilities(
        &self,
        reference: &[TraceHop],
        histories: &[(Rational, ObservedChain)],
    ) -> Step<Vec<Rational>> {
        let mut prefix_masses = self.source_buffer(reference.len())?;
        prefix_masses.resize_with(reference.len(), zero);
        for (mass, (_, hops, ..)) in histories {
            for (index, (expected, actual)) in reference.iter().zip(hops).enumerate() {
                if !self.hop_prefix_matches(
                    std::slice::from_ref(expected),
                    std::slice::from_ref(actual),
                )? {
                    break;
                }
                prefix_masses[index] = self.source_arithmetic(
                    filament_exact::RationalArithmetic::Add(&prefix_masses[index], mass),
                )?;
            }
        }
        let mut before = one();
        for mass in &mut prefix_masses {
            self.poll()?;
            if mass.is_zero() || *mass > before {
                return Err(fault("visible-prefix-masses-are-positive-and-nonincreasing").into());
            }
            let after = self.copy_rational(mass)?;
            *mass =
                self.source_arithmetic(filament_exact::RationalArithmetic::Divide(mass, &before))?;
            before = after;
        }
        Ok(prefix_masses)
    }

    #[implements("FR-196-AC-13", "FR-202-AC-25", "FR-204-AC-20", "FR-204-AC-45")]
    fn collect_observed_due(
        &mut self,
        at: usize,
        start: &DState,
        original_ready: &[ScheduledIdentity],
        identities: &[ScheduledIdentity],
        probability: &Rational,
        elapsed_ticks: u64,
        representative: &ScheduledIdentity,
        policy: Option<&ProductAction>,
        prefix: Option<&[TraceHop]>,
        histories: &mut Vec<(Rational, ObservedChain)>,
    ) -> Step<()> {
        let mass = self.copy_rational(probability)?;
        self.observed_due_episode(
            at,
            start,
            original_ready,
            TieOrder {
                identities,
                factors: &[],
            },
            probability,
            mass,
            elapsed_ticks,
            representative,
            policy,
            prefix,
            |builder, mass, last| {
                let last = last.ok_or_else(|| fault("original-due-race-has-an-enabled-winner"))?;
                Self::reserve_source_capacity(builder.caller_admission.as_ref(), histories, 1)?;
                histories.push((mass, last));
                Ok(())
            },
        )
    }

    #[implements(
        "FR-202-AC-8",
        "FR-202-AC-25",
        "FR-196-AC-30",
        "FR-204-AC-21",
        "FR-204-AC-45"
    )]
    fn tick_policy_histories(
        &mut self,
        at: usize,
        trajectory: &Trajectory,
        original_ready: &[ScheduledIdentity],
        given: &[(Vec<u8>, &ScheduledIdentity, Vec<(u64, Rational)>)],
        observed_row: usize,
        policy: &ProductAction,
        representative: &ScheduledIdentity,
        mut histories: Vec<(Rational, ObservedChain)>,
    ) -> Step<Vec<(Rational, ObservedChain)>> {
        let mut candidate = histories.iter().position(|(_, chain)| chain.0.is_err());
        let ProductAction::FreeDelays(rows) = policy else {
            return Err(fault("tick-policy-remains-free-delays").into());
        };
        for (index, draw) in
            Odometer::new(given.iter().map(|(_, _, support)| support.len())).enumerate()
        {
            if index == observed_row {
                continue;
            }
            let row = rows
                .get(index)
                .ok_or_else(|| fault("every-positive-given-row-is-covered"))?;
            let mut probability = one();
            for ((_, _, support), selected) in given.iter().zip(&draw) {
                let (_, mass) = support
                    .get(*selected)
                    .ok_or_else(|| fault("original-positive-given-support"))?;
                probability = self.source_arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&probability, mass),
                )?;
            }
            let mut least = row.given.iter().map(|(_, ticks)| *ticks).min();
            for (_, delay) in &row.free {
                let fsl_replay::FreeDelay::Tick(ticks) = delay else {
                    return Err(fault("tick-policy-has-no-class-proposal").into());
                };
                least = Some(least.map_or(*ticks, |before| before.min(*ticks)));
            }
            let least = least.ok_or_else(|| fault("a-race-has-a-racer"))?;
            let reference = candidate.map(|index| &histories[index].1 .1[..]);
            if let Some(reference) = reference {
                if reference
                    .first()
                    .is_none_or(|hop| hop.elapsed_ticks != least)
                {
                    continue;
                }
            }
            let mut tied = self.source_buffer(original_ready.len())?;
            for (identity, ticks) in &row.given {
                if *ticks == least {
                    tied.push(self.copy_schedule(identity)?);
                }
            }
            for (identity, delay) in &row.free {
                if *delay == fsl_replay::FreeDelay::Tick(least) {
                    tied.push(self.copy_schedule(identity)?);
                }
            }
            let start = trajectory
                .states
                .get(
                    usize::try_from(least)
                        .map_err(|_| fault("delay-count"))?
                        .min(trajectory.states.len().saturating_sub(1)),
                )
                .ok_or_else(|| fault("race-delay-is-reachable"))?;
            let mut additional = self.source_buffer(0)?;
            self.collect_observed_due(
                at,
                start,
                original_ready,
                &tied,
                &probability,
                least,
                representative,
                Some(policy),
                reference,
                &mut additional,
            )?;
            Self::reserve_source_capacity(
                self.caller_admission.as_ref(),
                &mut histories,
                additional.len(),
            )?;
            histories.extend(additional);
            if candidate.is_none() {
                candidate = histories.iter().position(|(_, chain)| chain.0.is_err());
            }
        }
        let Some(candidate) = candidate else {
            return Ok(histories);
        };
        let (taken, key, hit) =
            self.marginal_undefined(at, representative, Some(policy), histories, candidate)?;
        Err(self.undefined(
            Some(at),
            Some(&taken),
            None,
            self.nodes[at].initial,
            key,
            hit,
        ))
    }

    #[implements("FR-196-AC-13", "FR-202-AC-25", "FR-204-AC-21", "FR-204-AC-45")]
    fn marginal_undefined(
        &self,
        at: usize,
        representative: &ScheduledIdentity,
        policy: Option<&ProductAction>,
        mut histories: Vec<(Rational, ObservedChain)>,
        candidate: usize,
    ) -> Step<(TraceStep, ProbKey, Hit)> {
        let probabilities =
            self.marginal_hop_probabilities(&histories[candidate].1 .1, &histories)?;
        let (_, (observed, mut hops, first_draw, _, first)) = histories.swap_remove(candidate);
        let Err((_, key, hit)) = observed else {
            return Err(fault("undefined-policy-retains-the-original-read").into());
        };
        let mut probability = one();
        for (hop, conditional) in hops.iter_mut().zip(probabilities) {
            probability = self.source_arithmetic(filament_exact::RationalArithmetic::Multiply(
                &probability,
                &conditional,
            ))?;
            hop.probability = conditional;
        }
        let elapsed_ticks = hops
            .first()
            .ok_or_else(|| fault("undefined-episode-has-a-post"))?
            .elapsed_ticks;
        let taken = TraceStep {
            choice_source: if policy.is_some() {
                self.scheduler_choice_source(at)?
            } else {
                None
            },
            choice: Some(match policy {
                Some(policy) => self.copy_source_action(policy)?,
                None => ProductAction::Identity(self.copy_schedule(representative)?),
            }),
            action: Some(first),
            draw: Some(first_draw),
            probability,
            elapsed_ticks,
            chain: hops,
        };
        Ok((taken, key, hit))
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
        let caps: Vec<u64> = self
            .caps
            .iter()
            .map(|cap| u64::div_ceil(*cap, parts))
            .collect();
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
            let letter =
                |atom: usize, _: &[ClockPlace]| node.truths.get(atom).copied().unwrap_or(false);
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

    /// The finished product of a window measure (FR-920's terminal payoff):
    /// a decided state, and a time-locked one read from its own window clock
    /// and monitor, is decided `Accept` when its payoff is 1 for an event;
    /// for `mean of (fraction ...)` it is `Accept` when its value is its sums'
    /// `t/T` (kept in its key) and `Reject` when the time-lock makes it 0. A
    /// zero-weight window has no value: the build stops with its undefined path
    /// [`ProductRefusal::ZeroWeightWindow`] (FSpec FR-407-AC-28, FR-411).
    #[implements("FR-204-AC-27", "FR-204-AC-39", "FR-204-AC-57", "FSpec-FR-407-AC-27")]
    #[implements("FR-196-AC-32", "FR-204-AC-59")]
    fn finish_window(
        self,
        initial: Vec<(u32, Option<ModelInstance>, ProbStateId)>,
    ) -> Result<ProbProduct, ProductRefusal> {
        let Form::Window(window) = &self.form else {
            return Err(fault("finish-window-reads-a-window-form"));
        };
        if self.activation_frontier {
            let outgoing: BTreeSet<usize> =
                self.edges.iter().map(|edge| edge.from.index()).collect();
            let decided = self
                .nodes
                .iter()
                .enumerate()
                .filter_map(|(index, node)| {
                    let accepted = node.state.window.is_some();
                    let terminal = !outgoing.contains(&index);
                    (accepted || terminal).then_some((
                        ProbStateId(index),
                        if accepted {
                            MonitorVerdict::Accept
                        } else {
                            MonitorVerdict::Reject
                        },
                    ))
                })
                .collect();
            return Ok(ProbProduct {
                states: self.nodes.into_iter().map(|node| node.key).collect(),
                kind: if self.decisions || self.workload.is_none() {
                    ProductKind::Mdp
                } else {
                    ProductKind::Dtmc
                },
                edges: self.edges,
                initial,
                decided,
                labels: Vec::new(),
                fairness_operations: Vec::new(),
                fairness: Vec::new(),
            });
        }
        let horizon = window
            .horizon
            .units(self.scale)
            .ok_or_else(|| fault("window-horizon-scales"))?;
        let locked: BTreeSet<usize> = self.time_locked.iter().copied().collect();
        let mut decided = Vec::new();
        for (index, node) in self.nodes.iter().enumerate() {
            let Some(control) = node.state.window.clone() else {
                continue;
            };
            let state = WindowState {
                horizon,
                clock: node.state.deadline.unwrap_or(0),
                positions: window.horizon.positions(),
                control,
            };
            let Some(payoff) = window.measure.funded_payoff(
                &state,
                locked.contains(&index),
                &mut self.system.fresh_meter(),
            )?
            else {
                continue;
            };
            let value = match payoff {
                WindowPayoff::Value(value) => value,
                // A window of total weight 0 is the fraction `t/T` with
                // `t = T = 0`: the claim reads it undefined at this state.
                WindowPayoff::Undefined => {
                    let (_, state_key) = self
                        .system
                        .state_key(
                            &node.state.model,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        )
                        .map_err(|_| fault("state-key-encodes"))?;
                    let hit = Hit {
                        read: UndefinedRead::FractionValue,
                        cause: fsl_eval::temporal::UndefinedCause::Kernel(
                            filament_exact::Undefined::DivisionByZero,
                        ),
                        state_key,
                    };
                    let Halt::Undefined(path) = self.undefined(
                        Some(index),
                        None,
                        None,
                        node.initial,
                        node.key.clone(),
                        hit,
                    ) else {
                        return Err(fault("zero-weight-window-is-undefined"));
                    };
                    return Err(ProductRefusal::ZeroWeightWindow { path });
                }
            };
            let accept = if window.mean {
                // Only a time-lock before the window completes pays 0
                // instead of the sums' value.
                let zero_by_lock = locked.contains(&index)
                    && matches!(
                        state.control,
                        WindowControl::Fraction {
                            phase: FractionPhase::Collecting,
                            ..
                        }
                    )
                    && state.clock < horizon;
                !zero_by_lock
            } else {
                value == one()
            };
            decided.push((
                ProbStateId(index),
                if accept {
                    MonitorVerdict::Accept
                } else {
                    MonitorVerdict::Reject
                },
            ));
        }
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
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        })
    }

    #[implements("FR-924-AC-5")]
    #[implements("FR-1042-AC-11")]
    #[implements("FR-877-AC-8", "FR-877-AC-10")]
    fn finish(
        mut self,
        initial: Vec<(u32, Option<ModelInstance>, ProbStateId)>,
    ) -> Result<ProbProduct, ProductRefusal> {
        // Prefix edges omit successors; symbolic elapsed regions are solved
        // from their source graph. Neither uses this concrete closure pass.
        let components = if self.partial || self.symbolic_elapsed {
            Vec::new()
        } else {
            self.zero_delay_components()
        };
        for component in components {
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
                threshold,
                strict,
                event_at_least,
                ..
            } => Some((
                if threshold < &zero() {
                    0
                } else {
                    self.bound_units(threshold).map_err(|halt| match halt {
                        Halt::Refusal(refusal) => refusal,
                        Halt::Undefined(_) => fault("elapsed-threshold-scales"),
                    })?
                },
                *strict,
                *event_at_least,
                threshold < &zero(),
            )),
            _ => None,
        };
        if matches!(self.form, Form::Window(_)) {
            return self.finish_window(initial);
        }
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
                        (MeasurePhase::Complete, Some(_), Some((_, _, event, true))) => {
                            event == Some(true)
                        }
                        (
                            MeasurePhase::Complete,
                            Some(elapsed),
                            Some((limit, strict, event, false)),
                        ) => match event {
                            Some(true) => elapsed >= limit,
                            Some(false) => elapsed <= limit,
                            None if strict => elapsed < limit,
                            None => elapsed <= limit,
                        },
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
                if reachable {
                    super::tail::WindowReachability::Reachable
                } else {
                    super::tail::WindowReachability::Unreachable
                },
                if body {
                    super::tail::BodyValue::Holds
                } else {
                    super::tail::BodyValue::Fails
                },
                if self.maximise {
                    super::tail::Objective::Maximise
                } else {
                    super::tail::Objective::Minimise
                },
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

#[cfg(test)]
mod constraint_tests;
#[cfg(test)]
mod window_shape_tests;

#[cfg(test)]
mod observer_tests;
#[cfg(test)]
mod source_prefix_tests;

#[cfg(test)]
mod receipt_tests {
    use super::*;
    use ix_trace_rs::trace;

    fn world() -> crate::timed_world::World {
        crate::timed_world::world_with_mode(
            &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &[])]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile d = \"filament.value.integer-division.truncating/v1\";\n",
            &format!(
                "{}\n\
                 function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
                 pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                 post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                 pre B using v on M::Call::b {{ self.phase = 0 }}\n\
                 delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
                 delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
                 workload W on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
                 probabilistic Q using inf on M over (c: M::Call) under W on origin {{ \
                 long_run_fraction holds(quotient(1 - c.phase) >= 0) weighted by delay >= rational(1,2) }}",
                crate::timed_world::DENSE,
            ),
            filament_semantic_value::checking::CheckMode::Kernel,
        )
    }

    #[trace("FR-196-AC-14", "FR-196-AC-31", "FR-203-AC-33")]
    #[test]
    fn undefined_digital_mixed_receipt_names_every_positive_original_row_before_reading_the_post() {
        let world = crate::timed_world::world_with_mode(
            &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &[])]),
            "profile timed = \"filament.temporal.timed/v1\";\n\
             profile d = \"filament.value.integer-division.truncating/v1\";\n",
            &format!("{}\n\
                function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
                pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                pre B using v on M::Call::b {{ self.phase = 0 and self.x >= 1 ms and self.x <= 2 ms }}\n\
                delay M::Call::a ~ discrete {{ 1 ms: 1, 3 ms: 1 }};\n\
                workload W on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
                probabilistic Q using timed on M over (c: M::Call) under W on origin {{ \
                expected elapsed until holds(quotient(1 - c.phase) < 0) <= 4 ms }}", crate::timed_world::DENSE),
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Q")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = Cancel::new();
        let limits = ExactProbLimits::default();
        let mut builder = configured(&system, timed, claim, &limits, &cancel, Some(false)).unwrap();
        let Err(Halt::Undefined(path)) = builder.explore() else {
            panic!("A at the first original tie makes the target undefined");
        };
        let ProductAction::FreeDelays(rows) = path.steps[0]
            .choice
            .as_ref()
            .expect("actual full mixed choice")
        else {
            panic!("mixed action, not Identity(selected)");
        };
        assert_eq!(rows.len(), 2);
        assert_eq!(
            rows.iter().map(|row| row.given[0].1).collect::<Vec<_>>(),
            [1, 3]
        );
        assert!(rows
            .iter()
            .all(|row| row.given.len() == 1 && row.free.len() == 1));
        assert!(rows
            .iter()
            .all(|row| row.free[0].1 == fsl_replay::FreeDelay::Tick(1)));
        assert_eq!(
            path.steps[0].choice_source.as_deref(),
            Some(path.initial_key.as_ref())
        );
        assert_eq!(
            path.position, 1,
            "off-row policy completion must not read a later hypothetical post"
        );
        assert_eq!(path.probability, Rational::new(Integer::one(), Integer::from(4_u64)).unwrap(), "G=1 has mass one half, then A wins the two-operation tie with one half; no other G gives this first-A prefix");
        let product = path
            .steps
            .iter()
            .fold(one(), |mass, step| mass.mul(&step.probability));
        assert_eq!(product, path.probability);
    }

    #[trace("FR-196-AC-8", "FR-196-AC-13", "FR-203-AC-33")]
    #[test]
    fn first_undefined_tied_post_keeps_due_key_and_automatic_choice_receipt() {
        let world = world();
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Q")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = Cancel::new();
        let limits = ExactProbLimits::default();
        let mut builder = configured(&system, timed, claim, &limits, &cancel, None).unwrap();
        let Err(Halt::Undefined(path)) = builder.explore() else {
            panic!("the actual first A post must make P undefined");
        };
        assert_eq!(path.position, 1);
        assert_eq!(path.steps.len(), 1);
        assert_eq!(path.steps[0].draw.as_ref().unwrap().len(), 0);
        assert!(
            path.steps[0].choice_source.is_none(),
            "the workload draw is automatic"
        );
        assert!(
            matches!(&path.steps[0].choice, Some(ProductAction::Identity(identity)) if identity.operation.ends_with("/a\",\"package\":\"test/timed\"}"))
        );
        let key: JsonValue =
            serde_json::from_slice(path.key.certificate_state.as_ref().unwrap().as_bytes())
                .unwrap();
        assert_eq!(key[7][0], "tied");
        assert_eq!(
            key[7][1].as_array().unwrap().len(),
            1,
            "disabled B is retained at the failing read before neutral discharge"
        );
        assert_eq!(
            path.steps[0].target.certificate_state,
            path.key.certificate_state
        );
        assert_eq!(
            path.probability,
            Rational::new(Integer::one(), Integer::from(2_u64)).unwrap()
        );
        assert!(matches!(
            path.read,
            UndefinedRead::Predicate(super::super::PredicateRole::Target)
        ));
    }

    #[trace("FR-196-AC-13", "FR-196-AC-14", "FR-196-AC-28", "FR-204-AC-45")]
    #[test]
    fn original_trace_copy_keeps_context_full_policy_decision_source_and_nonempty_chain() {
        let world = world();
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Q")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let cancel = Cancel::new();
        let limits = ExactProbLimits::default();
        let mut builder = configured(&system, timed, claim, &limits, &cancel, None).unwrap();
        let Err(Halt::Undefined(path)) = builder.explore() else {
            panic!("actual undefined source prefix");
        };
        let state = &builder.nodes[0].state;
        let identities = system
            .actions_with_cancel(&state.model, &cancel)
            .unwrap()
            .unwrap();
        let a = identities
            .iter()
            .find(|action| action.identity.operation.contains("/a\""))
            .unwrap()
            .identity
            .clone();
        let b = identities
            .iter()
            .find(|action| action.identity.operation.contains("/b\""))
            .unwrap()
            .identity
            .clone();
        let policy = ProductAction::FreeDelays(vec![
            FreeDelayRow {
                given: vec![(a.clone(), 1)],
                free: vec![(b.clone(), fsl_replay::FreeDelay::Tick(2))],
            },
            FreeDelayRow {
                given: vec![(a.clone(), 3)],
                free: vec![(b.clone(), fsl_replay::FreeDelay::Tick(1))],
            },
        ]);
        let mut reached = builder
            .copy_state(state)
            .unwrap_or_else(|_| panic!("legacy state copy"));
        reached.tied = vec![b];
        let trace = TraceStep {
            choice_source: Some(Box::new((*path.initial_key).clone())),
            choice: Some(policy.clone()),
            action: Some(a.clone()),
            draw: Some(Vec::new()),
            probability: path.probability.clone(),
            elapsed_ticks: 1,
            chain: vec![TraceHop {
                choice_source: Some(Box::new((*path.initial_key).clone())),
                choice: Some(policy.clone()),
                action: a,
                draw: Vec::new(),
                probability: path.probability.clone(),
                elapsed_ticks: 1,
                reached,
                target: Some((*path.key).clone()),
            }],
        };
        let work = filament_exact::WorkScope::new(system.meter_limits());
        let mut meter = work.meter();
        let mut storage = 31;
        builder.caller_admission = Some(Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            1 << 24,
            &cancel,
        ))));
        let copied = builder
            .copy_source_trace(&trace)
            .unwrap_or_else(|_| panic!("contextual original trace copy"));
        assert_eq!(copied.choice, Some(policy.clone()));
        assert_eq!(
            copied.choice_source.as_deref(),
            trace.choice_source.as_deref()
        );
        assert_eq!(copied.chain.len(), 1);
        assert_eq!(copied.chain[0].choice, Some(policy));
        assert_eq!(copied.chain[0].reached.tied, trace.chain[0].reached.tied);
        assert_eq!(copied.chain[0].target, trace.chain[0].target);
        assert!(copied.choice_source.as_ref().unwrap().binding.is_some());
        let steps = builder
            .path_steps(&copied, &path.key)
            .unwrap_or_else(|_| panic!("the same admitted path projection"));
        assert_eq!(steps[0].choice, copied.chain[0].choice);
        assert_eq!(
            steps[0].choice_source.as_deref(),
            trace.choice_source.as_deref()
        );
        assert!(steps[0].draw.as_ref().is_some_and(Vec::is_empty));
        drop(builder);
        assert!(
            storage > 31,
            "new receipt copies retain the original consumed storage prefix"
        );
    }
}

#[cfg(test)]
mod current_ready_tests {
    use super::*;
    use filament_exact::{CancelCause, WorkScope};
    use ix_trace_rs::trace;

    fn world() -> crate::timed_world::World {
        let mut document: serde_json::Value =
            serde_json::from_slice(&crate::timed_world::document(
                &["x"],
                &[
                    ("a", &["late", "retried"]),
                    ("b", &["phase"]),
                    ("resume", &["phase"]),
                    ("later", &[]),
                ],
            ))
            .unwrap();
        document["types"][1]["operations"][0]["params"] =
            json!([crate::timed_world::boolean_parameter("a", "which")]);
        let body = format!("{}\n\
            pre A using v on M::Call::a {{ self.phase = 0 }}\n\
            post TookA using v on M::Call::a {{ self.late = (pre(self.late) or not which) and self.retried = (pre(self.retried) or which) }}\n\
            pre B using v on M::Call::b {{ true }}\n\
            post TookB using v on M::Call::b {{ self.phase = 1 }}\n\
            pre Resume using v on M::Call::resume {{ true }}\n\
            post Resumed using v on M::Call::resume {{ self.phase = 0 }}\n\
            pre Later using v on M::Call::later {{ self.x >= 0 ms }}\n\
            post LaterSame using v on M::Call::later {{ true }}\n\
            delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
            delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
            delay M::Call::resume ~ discrete {{ 1 ms: 1 }};\n\
            delay M::Call::later ~ discrete {{ 2 ms: 1 }};\n\
            workload Zero on M {{ weight Call::a = 0; weight Call::b = 0; weight Call::resume = 0; weight Call::later = 7; }}\n\
            workload Unit on M {{ weight Call::a = 1; weight Call::b = 1; weight Call::resume = 0; weight Call::later = 7; }}\n\
            workload Mixed on M {{ weight Call::a = 0; weight Call::b = 1; weight Call::resume = 0; weight Call::later = 7; }}\n\
            probabilistic Q using inf on M under Unit on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE);
        crate::timed_world::world(
            &serde_json::to_vec(&document).unwrap(),
            crate::timed_hand_models::PROFILES,
            &body,
        )
    }

    fn fraction(numerator: u64, denominator: u64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator)).unwrap()
    }

    fn identity<'a>(enabled: &'a [Enabled<'_>], operation: &str) -> &'a ScheduledIdentity {
        &enabled
            .iter()
            .find(|choice| choice.identity.operation.contains(operation))
            .expect("the native operation is enabled")
            .identity
    }

    fn post<'a>(enabled: &'a [Enabled<'_>], selected: &ScheduledIdentity) -> &'a EnabledPost {
        let choice = enabled
            .iter()
            .find(|choice| choice.identity == *selected)
            .expect("the selected native identity is enabled");
        assert_eq!(choice.draws.len(), 1);
        assert_eq!(choice.draws[0].posts.len(), 1);
        &choice.draws[0].posts[0]
    }

    #[trace("FR-204-AC-20", "FR-204-AC-45", "FSpec-FR-725-AC-20")]
    #[test]
    fn current_ready_zero_and_unit_keep_two_original_a_denominators_after_a_native_post() {
        for admitted in [false, true] {
            let world = world();
            let system = world.system();
            let claim = world
                .package
                .graph()
                .probabilistic_model()
                .claim("Q")
                .unwrap();
            let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
            let initial = timed
                .initial()
                .expect("the fixture initial domain constructs")
                .remove(0);
            let cancel = Cancel::new();
            let mut builder = configured(
                &system,
                timed,
                claim,
                &ExactProbLimits::default(),
                &cancel,
                Some(false),
            )
            .unwrap();
            let local = builder
                .local(initial.discrete())
                .unwrap_or_else(|_| panic!("native local"));
            let enabled = builder
                .enabled(&local, initial.discrete(), &vec![0; builder.caps.len()])
                .unwrap_or_else(|_| panic!("native Ready choices"));
            let original: Vec<_> = enabled
                .iter()
                .map(|choice| choice.identity.clone())
                .collect();
            let a: Vec<_> = original
                .iter()
                .filter(|id| id.operation.contains("Call/a"))
                .cloned()
                .collect();
            assert_eq!(a.len(), 2, "two native scheduled parameter identities");
            let b = identity(&enabled, "Call/b").clone();
            assert!(original
                .iter()
                .any(|id| id.operation.contains("Call/later")));
            let due = vec![a[0].clone(), a[1].clone(), b.clone()];
            let after_a = post(&enabled, &a[0]);
            let local_after_a = builder
                .local(&after_a.model)
                .unwrap_or_else(|_| panic!("native A post local"));
            let after = builder
                .enabled(&local_after_a, &after_a.model, &after_a.clocks)
                .unwrap_or_else(|_| panic!("native A post choices"));
            assert!(after.iter().any(|choice| choice.identity == a[1]));
            let remaining = vec![a[1].clone(), b];
            let work = WorkScope::new(system.meter_limits());
            let mut meter = work.meter();
            let mut storage = 23;
            if admitted {
                let bound = builder.max_working_bytes;
                let admission =
                    ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
                builder.caller_admission = Some(Rc::new(RefCell::new(admission)));
                builder.working_bytes = None;
            }
            for name in ["Zero", "Unit"] {
                let workload = system.input().probabilistic.workload(name).unwrap();
                assert_eq!(
                    builder
                        .current_ready_probabilities(workload, &original, &due, &enabled)
                        .unwrap_or_else(|_| panic!("initial native shares")),
                    vec![fraction(1, 4), fraction(1, 4), fraction(1, 2)]
                );
                assert_eq!(builder.current_ready_probabilities(workload, &original, &remaining, &after)
                    .unwrap_or_else(|_| panic!("remaining native shares")),
                    vec![fraction(1,3), fraction(2,3)],
                    "remaining counts would incorrectly give halves; outside-due weight7 contributes nothing");
            }
            drop(builder);
            if admitted {
                assert!(storage > 23);
                assert!(work.consumed_work() > 0);
            }
        }
    }

    #[trace("FR-204-AC-20", "FSpec-FR-725-AC-20")]
    #[test]
    fn current_ready_positive_exhaustion_and_native_disable_reenable_preserve_due_order() {
        let world = world();
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Q")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let initial = timed
            .initial()
            .expect("the fixture initial domain constructs")
            .remove(0);
        let cancel = Cancel::new();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &ExactProbLimits::default(),
            &cancel,
            Some(false),
        )
        .unwrap();
        let local = builder
            .local(initial.discrete())
            .unwrap_or_else(|_| panic!("native local"));
        let enabled = builder
            .enabled(&local, initial.discrete(), &vec![0; builder.caps.len()])
            .unwrap_or_else(|_| panic!("native Ready choices"));
        let original: Vec<_> = enabled
            .iter()
            .map(|choice| choice.identity.clone())
            .collect();
        let a: Vec<_> = original
            .iter()
            .filter(|id| id.operation.contains("Call/a"))
            .cloned()
            .collect();
        assert_eq!(a.len(), 2);
        let b = identity(&enabled, "Call/b").clone();
        let resume = identity(&enabled, "Call/resume").clone();
        let due = vec![a[0].clone(), a[1].clone(), b.clone(), resume.clone()];
        let workload = system.input().probabilistic.workload("Mixed").unwrap();
        assert_eq!(
            builder
                .current_ready_probabilities(workload, &original, &due, &enabled)
                .unwrap_or_else(|_| panic!("positive B suppresses the zeros")),
            vec![zero(), zero(), one(), zero()]
        );
        let after_b = post(&enabled, &b);
        let local_b = builder
            .local(&after_b.model)
            .unwrap_or_else(|_| panic!("native B post local"));
        let disabled = builder
            .enabled(&local_b, &after_b.model, &after_b.clocks)
            .unwrap_or_else(|_| panic!("native B post choices"));
        assert!(!disabled.iter().any(|choice| a.contains(&choice.identity)));
        let rest = vec![a[0].clone(), a[1].clone(), resume.clone()];
        assert_eq!(
            builder
                .current_ready_probabilities(workload, &original, &rest, &disabled)
                .unwrap_or_else(|_| panic!("disabled due gets no fallback mass")),
            vec![zero(), zero(), one()]
        );
        assert_eq!(
            builder
                .current_ready_probabilities(workload, &original, &a, &disabled)
                .unwrap_or_else(|_| panic!("all disabled due")),
            vec![zero(), zero()]
        );
        let after_resume = post(&disabled, &resume);
        let local_resume = builder
            .local(&after_resume.model)
            .unwrap_or_else(|_| panic!("native resume post local"));
        let reenabled = builder
            .enabled(&local_resume, &after_resume.model, &after_resume.clocks)
            .unwrap_or_else(|_| panic!("native resume post choices"));
        assert!(a
            .iter()
            .all(|id| reenabled.iter().any(|choice| choice.identity == *id)));
        assert_eq!(
            builder
                .current_ready_probabilities(workload, &original, &a, &reenabled)
                .unwrap_or_else(|_| panic!("positive due exhausted; zero due resumes")),
            vec![fraction(1, 2), fraction(1, 2)]
        );
        assert_eq!(
            builder
                .current_ready_probabilities(workload, &original, &a[1..], &reenabled)
                .unwrap_or_else(|_| panic!("one remaining zero identity")),
            vec![one()]
        );
    }

    #[trace("FR-204-AC-20")]
    #[test]
    fn current_ready_rejects_enabled_foreign_parameter_identity_of_the_same_operation() {
        let world = world();
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Q")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let initial = timed
            .initial()
            .expect("the fixture initial domain constructs")
            .remove(0);
        let cancel = Cancel::new();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &ExactProbLimits::default(),
            &cancel,
            Some(false),
        )
        .unwrap();
        let local = builder
            .local(initial.discrete())
            .unwrap_or_else(|_| panic!("native local"));
        let enabled = builder
            .enabled(&local, initial.discrete(), &vec![0; builder.caps.len()])
            .unwrap_or_else(|_| panic!("native Ready choices"));
        let a: Vec<_> = enabled
            .iter()
            .filter(|choice| choice.identity.operation.contains("Call/a"))
            .map(|choice| choice.identity.clone())
            .collect();
        assert_eq!(a.len(), 2);
        assert_ne!(
            a[0], a[1],
            "native full identities differ while the operation is the same"
        );
        let workload = system.input().probabilistic.workload("Unit").unwrap();
        assert!(matches!(
            builder.current_ready_probabilities(workload, &a[..1], &a[1..], &enabled),
            Err(Halt::Refusal(ProductRefusal::Internal(_)))
        ));
    }

    #[trace("FR-204-AC-45", "FR-877-AC-10")]
    #[test]
    fn current_ready_preserves_original_storage_work_and_first_cancel_prefixes() {
        for case in 0..3 {
            let world = world();
            let system = world.system();
            let claim = world
                .package
                .graph()
                .probabilistic_model()
                .claim("Q")
                .unwrap();
            let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
            let initial = timed
                .initial()
                .expect("the fixture initial domain constructs")
                .remove(0);
            let cancel = Cancel::new();
            let mut builder = configured(
                &system,
                timed,
                claim,
                &ExactProbLimits::default(),
                &cancel,
                Some(false),
            )
            .unwrap();
            let local = builder
                .local(initial.discrete())
                .unwrap_or_else(|_| panic!("native local"));
            let enabled = builder
                .enabled(&local, initial.discrete(), &vec![0; builder.caps.len()])
                .unwrap_or_else(|_| panic!("native Ready choices"));
            let original: Vec<_> = enabled
                .iter()
                .map(|choice| choice.identity.clone())
                .collect();
            let due = vec![identity(&enabled, "Call/b").clone()];
            let workload = system.input().probabilistic.workload("Unit").unwrap();
            let mut scalar = system.meter_limits();
            if case == 1 {
                scalar.work_units = 5;
            }
            let work = WorkScope::new(scalar);
            if case == 1 {
                work.meter()
                    .charge(
                        filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                            .work(Integer::from(5_u64)),
                    )
                    .unwrap();
            }
            let mut meter = work.meter();
            let mut storage = 19;
            let bound = if case == 0 {
                19
            } else {
                builder.max_working_bytes
            };
            if case == 2 {
                cancel.cancel(CancelCause::Deadline);
                cancel.cancel(CancelCause::Requested);
            }
            let admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
            builder.caller_admission = Some(Rc::new(RefCell::new(admission)));
            builder.working_bytes = None;
            let refusal = builder
                .current_ready_probabilities(workload, &original, &due, &enabled)
                .expect_err("the original prefix stops before a probability vector is returned");
            match (case, refusal) {
                (
                    0,
                    Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
                        limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                        value: 19,
                    })),
                ) => {}
                (1, Halt::Refusal(ProductRefusal::PredicateRefused(outcome))) => {
                    let fsl_eval::simulation::model::ClauseOutcome::Incomplete(error) = *outcome
                    else {
                        panic!("the original work limit outcome is retained")
                    };
                    assert_eq!(error.limit_kind, filament_exact::LimitKind::WorkUnits)
                }
                (
                    2,
                    Halt::Refusal(ProductRefusal::Stopped(ProductStop::Cancelled(
                        CancelCause::Deadline,
                    ))),
                ) => {}
                _ => panic!("the native first cause survives"),
            }
            drop(builder);
            assert_eq!(storage, 19);
            match case {
                0 => assert!(work.consumed_work() > 0),
                1 => assert_eq!(work.consumed_work(), 5),
                2 => assert_eq!(work.consumed_work(), 0),
                _ => unreachable!(),
            }
        }
    }
}

#[cfg(test)]
mod potential_enabled_tests {
    use super::*;
    use filament_exact::{CancelCause, WorkScope};
    use ix_trace_rs::trace;

    fn mixed_world(reset: bool) -> crate::timed_world::World {
        crate::timed_world::mixed_due_draw_world(crate::timed_hand_models::PROFILES, reset)
    }

    fn choice<'a, 'local>(choices: &'a [Enabled<'local>], operation: &str) -> &'a Enabled<'local> {
        choices
            .iter()
            .find(|choice| choice.identity.operation.contains(operation))
            .expect("the native operation is offered")
    }

    fn not_markov<T>(result: Step<T>) -> Box<NotMarkov> {
        match result {
            Err(Halt::Refusal(ProductRefusal::NotMarkov(cause)))
            | Err(Halt::Refusal(ProductRefusal::NotMarkovOutput(cause, _))) => cause,
            _ => panic!("the original native NotMarkov diagnostic is required"),
        }
    }

    #[trace("FR-187-AC-3", "FR-204-AC-20", "FR-204-AC-45")]
    #[test]
    fn potential_enabled_retains_later_mixed_draws_until_positive_selection() {
        for reset in [false, true] {
            let world = mixed_world(reset);
            let system = world.system();
            let claim = world
                .package
                .graph()
                .probabilistic_model()
                .claims()
                .first()
                .unwrap();
            let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
            let initial = timed
                .initial()
                .expect("the fixture initial domain constructs")
                .remove(0);
            let fire = timed.delay(&initial, &one()).unwrap().unwrap();
            let cancel = Cancel::new();
            let mut builder = configured(
                &system,
                timed,
                claim,
                &ExactProbLimits::default(),
                &cancel,
                Some(false),
            )
            .unwrap();
            let local = builder
                .local(fire.discrete())
                .unwrap_or_else(|_| panic!("native Fire local"));
            let clocks = builder
                .digital(fire.clocks())
                .unwrap_or_else(|_| panic!("native Fire clocks"));
            let initial_choices = builder
                .enabled(&local, fire.discrete(), &clocks)
                .unwrap_or_else(|_| panic!("the original Ready draw law is complete"));
            let original: Vec<_> = initial_choices
                .iter()
                .map(|choice| choice.identity.clone())
                .collect();
            let a = choice(&initial_choices, "Call/a");
            builder
                .validate_current_posts(fire.discrete(), a)
                .unwrap_or_else(|_| panic!("A has one native post"));
            let after_a = &a.draws[0].posts[0];
            let local_a = builder
                .local(&after_a.model)
                .unwrap_or_else(|_| panic!("native A post local"));
            let potential = builder
                .potential_enabled(&local_a, &after_a.model, &after_a.clocks)
                .unwrap_or_else(|_| panic!("inventory must not select B"));
            let b = choice(&potential, "Call/b");
            let c = choice(&potential, "Call/c");
            assert_eq!(
                b.draws.len(),
                2,
                "both positive native random draws survive inventory"
            );
            assert!(
                b.draws
                    .iter()
                    .all(|draw| draw.probability
                        == Rational::new(1_u64.into(), 2_u64.into()).unwrap())
            );
            assert!(
                b.draws.iter().any(|draw| draw.posts.len() == 1),
                "the favorable actual draw is legal"
            );
            let due = vec![b.identity.clone(), c.identity.clone()];
            let workload = system.input().probabilistic.workload("W").unwrap();
            assert_eq!(
                builder
                    .current_ready_probabilities(workload, &original, &due, &potential)
                    .unwrap_or_else(|_| panic!("potential positive PM2 shares")),
                vec![Rational::new(1_u64.into(), 2_u64.into()).unwrap(); 2]
            );
            let selected = builder.validate_current_posts(&after_a.model, b);
            if reset {
                assert!(b.draws.iter().all(|draw| draw.posts.len() == 1));
                selected
                    .unwrap_or_else(|_| panic!("native reset makes every positive B draw legal"));
                let ordinary = builder
                    .enabled(&local_a, &after_a.model, &after_a.clocks)
                    .unwrap_or_else(|_| panic!("ordinary complete sibling"));
                assert_eq!(choice(&ordinary, "Call/b").draws.len(), 2);
            } else {
                let blocked = b.draws.iter().find(|draw| draw.posts.is_empty()).unwrap();
                let cause = not_markov(selected);
                assert_eq!(cause.transition, b.identity);
                assert_eq!(&cause.drawn_transition, blocked.transition);
                assert!(fsl_eval::simulation::model::same_values(
                    &cause.random,
                    &blocked.random
                ));
                assert_eq!(cause.post_states, 0);
                assert!(cause.post_state_examples.is_empty());
                assert_eq!(
                    cause.state,
                    system
                        .state_key(&after_a.model, IdentityLimits::default())
                        .unwrap()
                        .1
                );
                let ordinary =
                    not_markov(builder.enabled(&local_a, &after_a.model, &after_a.clocks));
                assert_eq!(
                    ordinary, cause,
                    "ordinary still reports its original first empty draw"
                );
            }
        }
    }

    #[trace("FR-204-AC-20")]
    #[test]
    fn potential_enabled_zero_suppressed_or_unselected_mixed_identity_can_be_disabled() {
        let world = mixed_world(false);
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .first()
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let initial = timed
            .initial()
            .expect("the fixture initial domain constructs")
            .remove(0);
        let fire = timed.delay(&initial, &one()).unwrap().unwrap();
        let cancel = Cancel::new();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &ExactProbLimits::default(),
            &cancel,
            Some(false),
        )
        .unwrap();
        let local = builder
            .local(fire.discrete())
            .unwrap_or_else(|_| panic!("native Fire local"));
        let clocks = builder
            .digital(fire.clocks())
            .unwrap_or_else(|_| panic!("native Fire clocks"));
        let initial_choices = builder
            .enabled(&local, fire.discrete(), &clocks)
            .unwrap_or_else(|_| panic!("native original law"));
        let original: Vec<_> = initial_choices
            .iter()
            .map(|choice| choice.identity.clone())
            .collect();
        let after_a = &choice(&initial_choices, "Call/a").draws[0].posts[0];
        let local_a = builder
            .local(&after_a.model)
            .unwrap_or_else(|_| panic!("native A post local"));
        let potential = builder
            .potential_enabled(&local_a, &after_a.model, &after_a.clocks)
            .unwrap_or_else(|_| panic!("mixed inventory remains available"));
        let b = choice(&potential, "Call/b");
        let c = choice(&potential, "Call/c");
        assert!(b.draws.iter().any(|draw| draw.posts.is_empty()));
        let due = vec![b.identity.clone(), c.identity.clone()];
        let quiet = system.input().probabilistic.workload("Quiet").unwrap();
        assert_eq!(
            builder
                .current_ready_probabilities(quiet, &original, &due, &potential)
                .unwrap_or_else(|_| panic!("zero B is suppressed before strict validation")),
            vec![zero(), one()]
        );
        builder
            .validate_current_posts(&after_a.model, c)
            .unwrap_or_else(|_| panic!("selecting C does not validate unselected B"));
        let after_c = &c.draws[0].posts[0];
        let local_c = builder
            .local(&after_c.model)
            .unwrap_or_else(|_| panic!("native C post local"));
        let unavailable = builder
            .potential_enabled(&local_c, &after_c.model, &after_c.clocks)
            .unwrap_or_else(|_| panic!("all-empty B is omitted after C's real disabling post"));
        assert!(!unavailable
            .iter()
            .any(|choice| choice.identity == b.identity));
        let ordinary = builder
            .enabled(&local_c, &after_c.model, &after_c.clocks)
            .unwrap_or_else(|_| panic!("ordinary also omits entirely unavailable B"));
        assert!(!ordinary.iter().any(|choice| choice.identity == b.identity));
        assert_eq!(
            builder
                .current_ready_probabilities(
                    quiet,
                    &original,
                    std::slice::from_ref(&b.identity),
                    &unavailable
                )
                .unwrap_or_else(|_| panic!("disabled due is neutral")),
            vec![zero()]
        );
    }

    #[trace("FR-187-AC-3", "FR-204-AC-20", "FR-204-AC-43")]
    #[test]
    fn potential_enabled_preserves_two_native_posts_and_selected_workload_refuses_them() {
        let body = format!(
            "{}\n\
            pre Fork using v on M::Call::fork {{ self.x >= 0 ms }}\n\
            post Forked using v on M::Call::fork {{ true }}\n\
            workload W on M {{ weight Call::fork = 1; }}\n\
            probabilistic Q using inf on M under W on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("fork", &["late"])]),
            crate::timed_hand_models::PROFILES,
            &body,
        );
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .first()
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        let initial = timed
            .initial()
            .expect("the fixture initial domain constructs")
            .remove(0);
        let cancel = Cancel::new();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &ExactProbLimits::default(),
            &cancel,
            Some(false),
        )
        .unwrap();
        let local = builder
            .local(initial.discrete())
            .unwrap_or_else(|_| panic!("native nondeterministic local"));
        let clocks = builder
            .digital(initial.clocks())
            .unwrap_or_else(|_| panic!("native initial clocks"));
        let ordinary = builder
            .enabled(&local, initial.discrete(), &clocks)
            .unwrap_or_else(|_| panic!("ordinary permits scheduler post alternatives"));
        let potential = builder
            .potential_enabled(&local, initial.discrete(), &clocks)
            .unwrap_or_else(|_| panic!("potential retains every post alternative"));
        let fork = choice(&potential, "Call/fork");
        assert_eq!(fork.draws.len(), 1);
        assert_eq!(
            fork.draws[0].posts.len(),
            2,
            "an unconstrained modified native Boolean gives two posts"
        );
        assert_eq!(choice(&ordinary, "Call/fork").draws[0].posts.len(), 2);
        let cause = not_markov(builder.validate_current_posts(initial.discrete(), fork));
        assert_eq!(cause.transition, fork.identity);
        assert_eq!(cause.post_states, 2);
        assert_eq!(
            cause.post_state_examples,
            fork.draws[0]
                .posts
                .iter()
                .map(|post| system
                    .state_key(&post.model, IdentityLimits::default())
                    .unwrap()
                    .1)
                .collect::<Vec<_>>()
        );
    }

    #[trace("FR-204-AC-45", "FR-877-AC-10")]
    #[test]
    fn potential_enabled_and_selected_validation_preserve_original_stop_prefixes() {
        for potential in [false, true] {
            for case in 0..3 {
                let world = mixed_world(false);
                let system = world.system();
                let claim = world
                    .package
                    .graph()
                    .probabilistic_model()
                    .claims()
                    .first()
                    .unwrap();
                let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
                let initial = timed
                    .initial()
                    .expect("the fixture initial domain constructs")
                    .remove(0);
                let cancel = Cancel::new();
                let mut builder = configured(
                    &system,
                    timed,
                    claim,
                    &ExactProbLimits::default(),
                    &cancel,
                    Some(false),
                )
                .unwrap();
                let local = builder
                    .local(initial.discrete())
                    .unwrap_or_else(|_| panic!("native local before stop"));
                let clocks = builder
                    .digital(initial.clocks())
                    .unwrap_or_else(|_| panic!("native clocks before stop"));
                let offered = builder
                    .potential_enabled(&local, initial.discrete(), &clocks)
                    .unwrap_or_else(|_| panic!("native offered choices before stop"));
                let c = choice(&offered, "Call/c");
                let mut limits = system.meter_limits();
                if case == 1 {
                    limits.work_units = 5;
                }
                let work = WorkScope::new(limits);
                if case == 1 {
                    work.meter()
                        .charge(
                            filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                                .work(Integer::from(5_u64)),
                        )
                        .unwrap();
                }
                let mut meter = work.meter();
                let mut storage = 17;
                if case == 2 {
                    cancel.cancel(CancelCause::Deadline);
                    cancel.cancel(CancelCause::Requested);
                }
                let admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, 17, &cancel);
                builder.caller_admission = Some(Rc::new(RefCell::new(admission)));
                builder.working_bytes = None;
                let result = if potential {
                    builder.potential_enabled(&local, initial.discrete(), &clocks)
                } else {
                    builder.enabled(&local, initial.discrete(), &clocks)
                };
                match (case, result) {
                    (
                        0,
                        Err(Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
                            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                            value: 17,
                        }))),
                    ) => {}
                    (
                        2,
                        Err(Halt::Refusal(ProductRefusal::Stopped(ProductStop::Cancelled(
                            CancelCause::Deadline,
                        )))),
                    ) => {}
                    (1, Err(Halt::Refusal(ProductRefusal::PredicateRefused(outcome)))) => {
                        let fsl_eval::simulation::model::ClauseOutcome::Incomplete(error) =
                            *outcome
                        else {
                            panic!("the original work limit outcome is retained")
                        };
                        assert_eq!(error.limit_kind, filament_exact::LimitKind::WorkUnits)
                    }
                    _ => panic!("the collector retains its original first stop"),
                }
                if case == 2 {
                    assert!(matches!(
                        builder.validate_current_posts(initial.discrete(), c),
                        Err(Halt::Refusal(ProductRefusal::Stopped(
                            ProductStop::Cancelled(CancelCause::Deadline)
                        )))
                    ));
                }
                if case == 1 {
                    match builder.validate_current_posts(initial.discrete(), c) {
                        Err(Halt::Refusal(ProductRefusal::PredicateRefused(outcome))) => {
                            let fsl_eval::simulation::model::ClauseOutcome::Incomplete(error) =
                                *outcome
                            else {
                                panic!("the original work limit outcome is retained")
                            };
                            assert_eq!(error.limit_kind, filament_exact::LimitKind::WorkUnits)
                        }
                        _ => panic!("selected validation preserves the original exhausted work"),
                    }
                }
                drop(builder);
                assert_eq!(storage, 17);
                if case == 1 {
                    assert_eq!(work.consumed_work(), 5);
                }
            }
        }
    }
}

#[cfg(test)]
mod dynamic_chain_tests;

#[cfg(test)]
mod complete_policy_tests;
