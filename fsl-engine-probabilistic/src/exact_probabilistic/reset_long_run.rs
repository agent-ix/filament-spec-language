// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer reconstruction of the reset-position delay-ratio kernel.
//!
//! This module reads the original timed subject. No certificate rows, selected
//! policy, or claimed component membership participates in source admission.
//! The replay crate reconstructs the same relation independently.

use filament_checked::model::timed::CheckedClockWritten;
use filament_checked::model::timed::ClockPlaceStep;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{Cancel, Charge, ChargePoint, Integer, Meter, Rational, Value};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    Action, ClockValuation, GuardedStep, ModelSimState, ModelSystem, PlaceConstraint,
    ScheduledIdentity, TimedState, TimedStop, TimedSystem, TimedTerminalClass,
};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::{One, ToPrimitive};

use super::route::{ProbabilityFunding, ProbabilityOperations};
use super::{ExactProbLimits, ProductRefusal, ProductStop};

mod expand;
pub use expand::{expand, expanded_shape, EndpointSide, Expanded, Stage};

/// A source premise failure remains an admitted general-region obligation.
#[derive(Debug)]
pub enum BuildError {
    OutsideStage,
    UndefinedReplay,
    Refused(ProductRefusal),
    Document(
        fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError,
    ),
}

impl From<ProductRefusal> for BuildError {
    fn from(value: ProductRefusal) -> Self {
        Self::Refused(value)
    }
}

impl From<fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError>
    for BuildError
{
    fn from(
        value: fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError,
    ) -> Self {
        Self::Document(value)
    }
}

type BuildResult<T> = Result<T, BuildError>;

/// A maximal interval with one full conditional draw/post law. Its endpoints
/// are in the declared time unit; scaling is a subsequent wire operation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Interval {
    pub lower: Rational,
    pub lower_closed: bool,
    pub upper: Rational,
    pub upper_closed: bool,
}

impl Interval {
    fn point(value: Rational) -> Self {
        Self {
            lower: value.clone(),
            lower_closed: true,
            upper: value,
            upper_closed: true,
        }
    }

    pub fn interior(&self) -> Rational {
        self.lower
            .add(&self.upper)
            .div(&Rational::from_integer(Integer::from(2_i64)))
            .expect("the constant denominator is nonzero")
    }
}

#[derive(Clone)]
pub struct Draw {
    pub random: Vec<Value>,
    pub probability: Rational,
    pub posts: Vec<usize>,
}

#[derive(Clone)]
pub struct MacroChoice {
    pub identity: ScheduledIdentity,
    pub scheduled: ModelTransition,
    pub interval: Interval,
    pub draws: Vec<Draw>,
}

/// One actual-operation position; the retained live clock ages are zero.
pub struct ResetState {
    pub model: ModelSimState,
    pub key: Vec<u8>,
    pub choices: Vec<MacroChoice>,
    /// `Some(false)` is a lock; `Some(true)` is a quiescent constant tail
    /// whose payoff is its held predicate, read separately for each binding.
    pub terminal: Option<bool>,
    /// A feasible operation-free delay to an actual lock, never an excluded
    /// boundary introduced by topological closure.
    pub lock: Option<Rational>,
}

pub struct Source {
    pub states: Vec<ResetState>,
    pub initial: Vec<usize>,
    pub scale: u64,
    pub caps: Vec<u64>,
    pub retained_fields: Vec<bool>,
    pub full_resets: bool,
    pub tau: Option<Rational>,
    pub retained_bytes: u64,
}

struct Admission<'a> {
    limits: &'a ExactProbLimits,
    cancel: &'a Cancel,
    meter: &'a mut Meter,
    retained: u64,
}

impl Admission<'_> {
    fn step(&mut self) -> BuildResult<()> {
        if self.cancel.poll() {
            if let Some(cause) = self.cancel.tripped() {
                return Err(ProductRefusal::Stopped(ProductStop::Cancelled(cause)).into());
            }
        }
        self.meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::one()))
            .map_err(|error| {
                BuildError::Refused(ProductRefusal::predicate_refused(
                    fsl_eval::simulation::model::ClauseOutcome::Incomplete(error),
                ))
            })
    }

    fn reserve(&mut self, bytes: usize) -> BuildResult<()> {
        let next = self
            .retained
            .checked_add(u64::try_from(bytes).unwrap_or(u64::MAX))
            .ok_or_else(|| limit(ModelCheckLimit::CertificateMaxWorkingBytes, u64::MAX))?;
        if next > self.limits.document.storage_bytes {
            return Err(limit(
                ModelCheckLimit::CertificateMaxWorkingBytes,
                self.limits.document.storage_bytes,
            ));
        }
        self.retained = next;
        self.step()
    }

    fn scalar(&mut self, value: &Rational) -> BuildResult<()> {
        let bits = value
            .numerator()
            .magnitude_bits()
            .max(value.denominator().magnitude_bits());
        if bits > self.limits.max_rational_bits {
            return Err(limit(
                ModelCheckLimit::ExactProbMaxRationalBits,
                self.limits.max_rational_bits,
            ));
        }
        self.reserve(usize::try_from(bits.div_ceil(8)).unwrap_or(usize::MAX))
    }
}

fn limit(limit: ModelCheckLimit, value: u64) -> BuildError {
    ProductRefusal::Stopped(ProductStop::Limit { limit, value }).into()
}

#[implements("FR-203-AC-29")]
fn key<N: ProbabilityOperations>(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    budget: &mut Admission<'_>,
    operations: N,
) -> BuildResult<Vec<u8>> {
    let cancel = budget.cancel;
    let mut admission = operations.admission(
        budget.meter,
        &mut budget.retained,
        budget.limits.document.storage_bytes,
        cancel,
    );
    system
        .state_key_bytes_with_budget(state, IdentityLimits::default(), &mut admission, cancel)
        .map_err(|error| BuildError::Document(admission.refusal(error)))
}

pub fn timed_error(error: TimedStop) -> BuildError {
    match error {
        TimedStop::Expansion(error) => ProductRefusal::Expansion(error).into(),
        TimedStop::MaxClocks { max_clocks } => {
            limit(ModelCheckLimit::ExactProbMaxClocks, max_clocks)
        }
        TimedStop::Undefined(_) | TimedStop::Undecided(_) => BuildError::UndefinedReplay,
        _ => BuildError::OutsideStage,
    }
}

/// Reconstruct every reachable actual operation and its complete conditional
/// law. Every authored operation is visited, including queries, operations
/// with an empty frame, and operations disabled at the current reset point.
/// Delay cells are obtained from all symbolic guards, not a delay grid.
#[implements("FR-204-AC-42", "FR-204-AC-43", "FR-204-AC-44", "FR-204-AC-45")]
#[implements("FR-480-AC-22")]
#[implements("FR-204-AC-48")]
pub fn source<N: ProbabilityOperations>(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    subject: &filament_checked::model::probabilistic::ModelSubjectRef,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &super::item::ItemExec<'_>,
    operations: N,
) -> BuildResult<Source> {
    if timed.timed_model().is_none() {
        // a declared timed model is required.
        return Err(BuildError::OutsideStage);
    }
    if !matches!(
        timed.source().source().clone(),
        filament_checked::model::temporal::TimeSourceKind::Dense
    ) {
        // dense free delays are required.
        return Err(BuildError::OutsideStage);
    }
    if system
        .input()
        .probabilistic
        .delays()
        .iter()
        .any(|delay| subject.owns_operation(delay.operation().model(), delay.operation().key()))
    {
        // every delay must be free.
        return Err(BuildError::OutsideStage);
    }
    let mut budget = Admission {
        limits,
        cancel,
        meter,
        retained: 0,
    };
    let (scale, caps) = scale_and_caps(timed, &mut budget)?;
    let retained_fields = observed_fields(system, timed, &mut budget)?;
    let mut result = Source {
        states: Vec::new(),
        initial: Vec::new(),
        scale,
        caps,
        retained_fields,
        full_resets: true,
        tau: None,
        retained_bytes: 0,
    };
    let mut known = BTreeMap::new();
    initial_states(
        system,
        timed,
        &mut result,
        &mut known,
        &mut budget,
        operations,
    )?;
    for at in 0.. {
        if at == result.states.len() {
            break;
        }
        budget.step()?;
        let model = result.states[at].model.clone();
        let reset = TimedState::new(model.clone(), zeros(timed.places().len()));
        let expansion = timed.guarded_expansion(&model).map_err(timed_error)?;
        if let Some(finding) = expansion.undefined {
            return Err(timed_error(timed.undefined_stop(finding)));
        }
        if let Some(finding) = expansion.refused {
            if let Some(cause) = cancel.tripped() {
                return Err(ProductRefusal::Stopped(ProductStop::Cancelled(cause)).into());
            }
            let evaluation = finding.retained_refused_evaluation().ok_or_else(|| {
                ProductRefusal::Internal(filament_semantic_value::catalog::InternalFault::new(
                    "reset-long-run",
                    "refused-finding-has-an-evaluation",
                ))
            })?;
            return Err(ProductRefusal::PredicateShared(evaluation).into());
        }
        let actions = {
            let mut admission = operations.admission(
                budget.meter,
                &mut budget.retained,
                limits.document.storage_bytes,
                cancel,
            );
            timed
                .actions_with_budget(&model, IdentityLimits::default(), &mut admission, cancel)
                .map_err(|error| BuildError::Document(admission.expansion_refusal(error)))?
                .map_err(|error| ProductRefusal::UndecidedSuccessor(Box::new(error)))?
        };
        // Materialize the declaration scan explicitly. A scan restricted to
        // enabled actions would silently omit query/no-op declarations and
        // clock-disabled operations that become available after waiting.
        let authored = system.operations();
        for (_, _, operation) in &authored {
            budget.step()?;
            for step in expansion
                .steps
                .iter()
                .filter(|step| step.operation() == *operation)
            {
                budget.step()?;
                // The identity is scanned even if every clock guard is
                // false. Effects are checked below on feasible posts.
                for part in step.parts() {
                    for constraint in part {
                        budget.scalar(constraint.bound())?;
                    }
                }
            }
        }
        if expansion.steps.iter().any(|step| {
            !authored
                .iter()
                .any(|(_, _, operation)| *operation == step.operation())
        }) {
            // an operation has no authored identity.
            return Err(BuildError::OutsideStage);
        }
        let invariants = timed.invariants(&model).map_err(timed_error)?;
        let urgent = timed.is_urgent(&model).map_err(timed_error)?;
        let mut points = vec![zero()];
        for constraint in invariants.iter().chain(
            expansion
                .steps
                .iter()
                .flat_map(|step| step.parts().iter().flatten()),
        ) {
            if constraint.bound() >= &zero() {
                budget.reserve(std::mem::size_of::<Rational>())?;
                points.push(constraint.bound().clone());
            }
        }
        // Post invariants can make an otherwise data-enabled post feasible
        // on only part of a source delay interval. Keep their boundaries in
        // the partition before deciding whether its clock effect is reset.
        for step in &expansion.steps {
            for constraint in timed.invariants(step.post()).map_err(timed_error)? {
                if constraint.bound() >= &zero() {
                    budget.scalar(constraint.bound())?;
                    budget.reserve(std::mem::size_of::<Rational>())?;
                    points.push(constraint.bound().clone());
                }
            }
        }
        points.sort();
        points.dedup();
        let mut cells = Vec::new();
        for (index, point) in points.iter().enumerate() {
            cells.push((Interval::point(point.clone()), point.clone()));
            if let Some(next) = points.get(index + 1) {
                let interval = Interval {
                    lower: point.clone(),
                    lower_closed: false,
                    upper: next.clone(),
                    upper_closed: false,
                };
                let interior = interval.interior();
                budget.scalar(&interior)?;
                cells.push((interval, interior));
            }
        }
        let mut choices = Vec::new();
        for action in &actions {
            // A clock-valued parameter is selected before the current draw.
            // Its opaque selector suffix belongs to the complete scheduled
            // identity, although the data Action carries no clock value.
            for selected in scheduled_identities(system, action, &expansion.steps, &mut budget)? {
                let mut pieces: Vec<MacroChoice> = Vec::new();
                for (interval, probe) in &cells {
                    budget.step()?;
                    if !admissible(probe, urgent, &invariants, timed.places().len()) {
                        continue;
                    }
                    if let Some(draws) = law_at(
                        system,
                        timed,
                        action,
                        &selected,
                        &model,
                        &expansion.steps,
                        probe,
                        &mut result,
                        &mut known,
                        &mut budget,
                        operations,
                    )? {
                        if interval.lower <= zero() {
                            return Err(BuildError::OutsideStage);
                        }
                        if let Some(previous) = pieces.last_mut() {
                            if same_law(&previous.draws, &draws)
                                && previous.interval.upper == interval.lower
                                && (previous.interval.upper_closed || interval.lower_closed)
                            {
                                previous.interval.upper = interval.upper.clone();
                                previous.interval.upper_closed = interval.upper_closed;
                                continue;
                            }
                        }
                        // Admit retained typed arguments and the complete opaque
                        // selector before copying either into a macro row.
                        let arguments = action
                            .identity
                            .arguments
                            .iter()
                            .fold(0_usize, |bytes, value| {
                                bytes.saturating_add(value.retained_bytes())
                            });
                        budget.reserve(
                            std::mem::size_of::<MacroChoice>()
                                .saturating_add(action.identity.operation.len())
                                .saturating_add(arguments)
                                .saturating_add(selected.retained_bytes()),
                        )?;
                        budget.scalar(&interval.lower)?;
                        budget.scalar(&interval.upper)?;
                        pieces.push(MacroChoice {
                            identity: action.identity.clone(),
                            scheduled: selected.clone(),
                            interval: interval.clone(),
                            draws,
                        });
                    }
                }
                // The last unbounded atom is part of the premise scan too.
                let tail = points.last().cloned().unwrap_or_else(zero).add(&one());
                if admissible(&tail, urgent, &invariants, timed.places().len())
                    && law_at(
                        system,
                        timed,
                        action,
                        &selected,
                        &model,
                        &expansion.steps,
                        &tail,
                        &mut result,
                        &mut known,
                        &mut budget,
                        operations,
                    )?
                    .is_some()
                {
                    // operation delays must be bounded.
                    return Err(BuildError::OutsideStage);
                }
                choices.extend(pieces);
            }
        }
        for choice in &choices {
            result.tau = Some(result.tau.as_ref().map_or_else(
                || choice.interval.lower.clone(),
                |tau| tau.min(&choice.interval.lower).clone(),
            ));
        }
        let terminal = timed.terminal_class(&reset).map_err(timed_error)?;
        let terminal = match terminal {
            TimedTerminalClass::TimeLock => Some(false),
            TimedTerminalClass::Quiescent(_) => Some(true),
            TimedTerminalClass::NotTerminal => None,
        };
        let admissible_delays = timed.admissible_delays(&reset).map_err(timed_error)?;
        if choices.is_empty() && admissible_delays.upper().is_some_and(|(_, closed)| !closed) {
            // Converging to an excluded invariant boundary reaches no lock.
            // Without a positive operation there is no staged realization.
            return Err(BuildError::OutsideStage);
        }
        if terminal.is_none() && admissible_delays.upper().is_none() {
            return Err(BuildError::OutsideStage);
        }
        let lock = match admissible_delays.upper() {
            Some((end, true)) if terminal.is_none() => {
                match timed.delay(&reset, end).map_err(timed_error)? {
                    Some(reached)
                        if matches!(
                            timed.terminal_class(&reached).map_err(timed_error)?,
                            TimedTerminalClass::TimeLock
                        ) =>
                    {
                        Some(end.clone())
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        result.states[at].choices = choices;
        result.states[at].terminal = terminal;
        result.states[at].lock = lock;
    }
    // Plain required scalar clocks have their complete age-read set in
    // the normalized constraints/selector table. Presence and aggregate
    // reads need a qualified dependency proof before ages can be omitted.
    // Literal full-reset evidence keeps its original complete-clock scan.
    if !result.full_resets
        && timed.model().clocks().iter().any(|clock| {
            clock.presence_bit() || !matches!(clock.path(), [ClockPlaceStep::Field(_)])
        })
    {
        return Err(BuildError::OutsideStage);
    }
    result.retained_bytes = budget.retained;
    Ok(result)
}

#[implements("FR-204-AC-45")]
fn initial_states<N: ProbabilityOperations>(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    result: &mut Source,
    known: &mut BTreeMap<Vec<u8>, usize>,
    budget: &mut Admission<'_>,
    operations: N,
) -> BuildResult<()> {
    for state in timed
        .initial()
        .map_err(|stop| BuildError::Refused(ProductRefusal::Expansion(stop)))?
    {
        if timed.places().iter().enumerate().any(|(at, place)| {
            timed.live(place, state.discrete())
                && state.clocks().get(at).is_none_or(|value| !value.is_zero())
        }) {
            // initial live ages must be zero.
            return Err(BuildError::OutsideStage);
        }
        let id = intern(
            system,
            state.discrete().clone(),
            result,
            known,
            budget,
            operations,
        )?;
        result.initial.push(id);
    }
    Ok(())
}

/// Canonical field dependency closure, independently derived from source
/// declarations. Every placement of a retained field is handled by its owner.
#[implements("FR-204-AC-48", "FR-196-AC-26")]
fn observed_fields(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    budget: &mut Admission<'_>,
) -> BuildResult<Vec<bool>> {
    budget.reserve(timed.model().clocks().len())?;
    let mut retained = vec![false; timed.model().clocks().len()];
    for constraint in super::model_constraints::model_constraints(timed) {
        budget.step()?;
        *retained
            .get_mut(constraint.clock().index())
            .ok_or(BuildError::OutsideStage)? = true;
    }
    for (declaring, name, _) in system.operations() {
        budget.step()?;
        let declarations = system.input().operations.declared_by(declaring.clone());
        let declaration = declarations
            .iter()
            .find(|operation| operation.name() == name)
            .ok_or(BuildError::OutsideStage)?;
        for (position, _) in declaration.clock_parameters() {
            budget.step()?;
            let range = timed.model().clock_parameters().iter().find(|range| {
                range.position() == *position
                    && range.operation().declaring() == &declaring
                    && range.operation().declaration().name() == name
            });
            match range {
                Some(range) => {
                    for clock in range.range() {
                        budget.step()?;
                        *retained
                            .get_mut(clock.index())
                            .ok_or(BuildError::OutsideStage)? = true;
                    }
                }
                None => retained.fill(true),
            }
        }
    }
    // The evaluator owns declared collection-write provenance and its
    // backwards least fixed point; do not invent a second carry kernel.
    timed.raise_by_carries(&mut retained);
    Ok(retained)
}

#[implements("FR-204-AC-45")]
fn intern<N: ProbabilityOperations>(
    system: &ModelSystem<'_>,
    model: ModelSimState,
    source: &mut Source,
    known: &mut BTreeMap<Vec<u8>, usize>,
    budget: &mut Admission<'_>,
    operations: N,
) -> BuildResult<usize> {
    let key = key(system, &model, budget, operations)?;
    if let Some(id) = known.get(&key) {
        return Ok(*id);
    }
    let count = u64::try_from(source.states.len())
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    if count > u64::try_from(budget.limits.model.limits.max_states).unwrap_or(u64::MAX) {
        return Err(limit(
            ModelCheckLimit::ExactProbMaxStates,
            u64::try_from(budget.limits.model.limits.max_states).unwrap_or(u64::MAX),
        ));
    }
    budget
        .reserve(std::mem::size_of::<ResetState>().saturating_add(key.len().saturating_mul(2)))?;
    let id = source.states.len();
    known.insert(key.clone(), id);
    source.states.push(ResetState {
        model,
        key,
        choices: Vec::new(),
        terminal: None,
        lock: None,
    });
    Ok(id)
}

#[implements("FR-204-AC-43")]
#[implements("FR-204-AC-48")]
fn check_live_resets(
    timed: &TimedSystem<'_, '_>,
    step: &GuardedStep,
    retained: &[bool],
) -> BuildResult<bool> {
    let mut full = true;
    for (at, place) in timed.places().iter().enumerate() {
        if timed.live(place, step.post())
            && !step
                .resets()
                .iter()
                .rev()
                .find(|(target, _)| *target == at)
                .is_some_and(|(_, value)| value.is_zero())
        {
            full = false;
            if retained
                .get(place.clock().index())
                .copied()
                .ok_or(BuildError::OutsideStage)?
            {
                return Err(BuildError::OutsideStage);
            }
        }
    }
    Ok(full)
}

fn admissible(
    delay: &Rational,
    urgent: bool,
    invariants: &[PlaceConstraint],
    clocks: usize,
) -> bool {
    if delay.is_zero() {
        return true;
    }
    !urgent
        && invariants
            .iter()
            .all(|constraint| constraint.holds(&ClockValuation::new(vec![delay.clone(); clocks])))
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-204-AC-43")]
#[implements("FR-204-AC-48")]
fn law_at<N: ProbabilityOperations>(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    action: &Action,
    selected: &ModelTransition,
    origin: &ModelSimState,
    steps: &[GuardedStep],
    delay: &Rational,
    source: &mut Source,
    known: &mut BTreeMap<Vec<u8>, usize>,
    budget: &mut Admission<'_>,
    operations: N,
) -> BuildResult<Option<Vec<Draw>>> {
    let clocks = ClockValuation::new(vec![delay.clone(); timed.places().len()]);
    let mut result = Vec::new();
    let mut blocked = None;
    let mut mass = zero();
    for draw in &action.draws {
        budget.step()?;
        if draw.probability.is_zero() {
            continue;
        }
        if draw.probability < zero() {
            // a current draw has negative probability.
            return Err(BuildError::OutsideStage);
        }
        mass = mass.add(&draw.probability);
        budget.scalar(&draw.probability)?;
        let mut posts = Vec::new();
        for (transition, post) in &draw.successors {
            let post_key = key(system, post, budget, operations)?;
            for step in steps
                .iter()
                .filter(|step| data_prefix(step.transition(), transition))
            {
                if system.scheduled_transition(step.transition()).as_ref() != Some(selected) {
                    continue;
                }
                if key(system, step.post(), budget, operations)? != post_key
                    || !step
                        .parts()
                        .iter()
                        .any(|part| part.iter().all(|constraint| constraint.holds(&clocks)))
                {
                    continue;
                }
                let reset = step.reset(&clocks);
                if !timed
                    .invariants(step.post())
                    .map_err(timed_error)?
                    .iter()
                    .all(|bound| bound.holds(&reset))
                {
                    continue;
                }
                source.full_resets &= check_live_resets(timed, step, &source.retained_fields)?;
                budget.step()?;
                let target = intern(system, post.clone(), source, known, budget, operations)?;
                budget.reserve(std::mem::size_of::<usize>())?;
                posts.push(target);
            }
        }
        posts.sort_unstable();
        posts.dedup();
        if posts.is_empty() && blocked.is_none() {
            blocked = Some(draw);
        }
        let arguments = draw.random.iter().fold(0_usize, |bytes, value| {
            bytes.saturating_add(value.retained_bytes())
        });
        budget.reserve(std::mem::size_of::<Draw>().saturating_add(arguments))?;
        result.push(Draw {
            random: draw.random.clone(),
            probability: draw.probability.clone(),
            posts,
        });
    }
    if result.iter().all(|draw| draw.posts.is_empty()) {
        return Ok(None);
    }
    if mass != one() {
        // the current draw law is not complete.
        return Err(BuildError::OutsideStage);
    }
    if let Some(draw) = blocked {
        return Err(
            ProductRefusal::NotMarkov(Box::new(fsl_eval::simulation::model::NotMarkov {
                state: fsl_eval::simulation::StateKey::from_canonical_bytes(key(
                    system, origin, budget, operations,
                )?),
                transition: action.identity.clone(),
                drawn_transition: selected_draw(system, &draw.transition, selected)?,
                random: draw.random.clone(),
                post_states: 0,
                post_state_examples: Vec::new(),
            }))
            .into(),
        );
    }
    Ok(Some(result))
}

#[implements("FR-196-AC-25")]
pub fn data_prefix(full: &ModelTransition, data: &ModelTransition) -> bool {
    full.operation() == data.operation()
        && full.receiver() == data.receiver()
        && full.arguments().starts_with(data.arguments())
}

#[implements("FR-196-AC-25")]
fn scheduled_identities(
    system: &ModelSystem<'_>,
    action: &Action,
    steps: &[GuardedStep],
    budget: &mut Admission<'_>,
) -> BuildResult<Vec<ModelTransition>> {
    let mut identities = BTreeSet::new();
    for step in steps {
        budget.step()?;
        if !action.draws.iter().any(|draw| {
            draw.probability > zero() && data_prefix(step.transition(), &draw.transition)
        }) {
            continue;
        }
        budget.reserve(step.transition().retained_bytes())?;
        let selected = system
            .scheduled_transition(step.transition())
            .ok_or(BuildError::OutsideStage)?;
        if !identities.contains(&selected) {
            budget.reserve(selected.retained_bytes())?;
            identities.insert(selected);
        }
    }
    Ok(identities.into_iter().collect())
}

#[implements("FR-196-AC-25")]
pub fn selected_draw(
    system: &ModelSystem<'_>,
    data: &ModelTransition,
    selected: &ModelTransition,
) -> BuildResult<ModelTransition> {
    let base = system
        .scheduled_transition(data)
        .ok_or(BuildError::OutsideStage)?;
    if !data_prefix(selected, &base) {
        // the selected identity has foreign data arguments.
        return Err(BuildError::OutsideStage);
    }
    let mut arguments = data.arguments().to_vec();
    arguments.extend_from_slice(&selected.arguments()[base.arguments().len()..]);
    let bound = IdentityLimits::default().input_bytes;
    ModelTransition::new(
        data.operation().to_owned(),
        data.receiver().map(str::to_owned),
        arguments,
        filament_canonical::Limits::new(bound),
    )
    .map_err(|_| limit(ModelCheckLimit::IdentityInputBytes, bound))
}

fn same_law(left: &[Draw], right: &[Draw]) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).all(|(left, right)| {
            // Draw order is the qualified evaluator's canonical vector order.
            left.probability == right.probability && left.posts == right.posts
        })
}

#[implements("FR-196-AC-27", "FR-204-AC-45")]
fn scale_and_caps(
    timed: &TimedSystem<'_, '_>,
    budget: &mut Admission<'_>,
) -> BuildResult<(u64, Vec<u64>)> {
    let constants = super::model_constraints::model_constraints(timed);
    let mut scale = BigInt::one();
    let reset_values = source_reset_values_with_budget(timed, |bytes, work| {
        budget.reserve(bytes)?;
        for _ in 0..work {
            budget.step()?;
        }
        Ok::<_, BuildError>(())
    })?;
    for value in constants
        .iter()
        .map(|constant| constant.bound())
        .chain(reset_values)
    {
        budget.step()?;
        budget.scalar(value)?;
        scale = scale.lcm(value.denominator().as_big());
        if scale
            .to_u64()
            .is_none_or(|value| value > budget.limits.max_clock_scale)
        {
            return Err(limit(
                ModelCheckLimit::ExactProbMaxClockScale,
                budget.limits.max_clock_scale,
            ));
        }
    }
    let scale = scale.to_u64().unwrap_or(1);
    let mut largest = vec![0_u64; timed.model().clocks().len()];
    for constant in constants {
        let scaled = constant
            .bound()
            .mul(&Rational::from_integer(Integer::from(scale)));
        let value = scaled
            .numerator()
            .to_u64()
            .filter(|_| scaled.denominator().as_big().is_one())
            .ok_or(BuildError::OutsideStage)?;
        let entry = largest
            .get_mut(constant.clock().index())
            .ok_or(BuildError::OutsideStage)?;
        *entry = (*entry).max(value);
        if value > budget.limits.max_clock_cap {
            return Err(limit(
                ModelCheckLimit::ExactProbMaxClockCap,
                budget.limits.max_clock_cap,
            ));
        }
    }
    if u64::try_from(timed.places().len()).unwrap_or(u64::MAX) > budget.limits.max_clocks {
        return Err(limit(
            ModelCheckLimit::ExactProbMaxClocks,
            budget.limits.max_clocks,
        ));
    }
    timed.raise_by_carries(&mut largest);
    let caps = timed
        .places()
        .iter()
        .map(|place| {
            largest
                .get(place.clock().index())
                .copied()
                .unwrap_or(0)
                .checked_add(1)
                .ok_or(BuildError::OutsideStage)
        })
        .collect::<BuildResult<Vec<_>>>()?;
    Ok((scale, caps))
}

/// Every normalized authored reset, including disabled nested Fresh writes.
/// This is the static source owner; callers fund each visit and retained slot.
#[implements("FR-196-AC-27", "FR-204-AC-45")]
pub fn source_reset_values_with_budget<'t, E>(
    timed: &'t TimedSystem<'_, '_>,
    mut admit: impl FnMut(usize, u64) -> Result<(), E>,
) -> Result<Vec<&'t Rational>, E> {
    // Fresh clock components were cut out of the ordinary data literals.
    // Their checked provenance remains relevant even on disabled writes.
    let mut pending = Vec::new();
    let mut fresh_values = Vec::new();
    for resets in timed.model().resets() {
        admit(0, 1)?;
        for reset in resets.resets() {
            admit(std::mem::size_of::<&Rational>(), 1)?;
            fresh_values.reserve_exact(1);
            fresh_values.push(reset.value());
        }
    }
    for resets in timed.model().resets() {
        admit(
            resets
                .writes()
                .len()
                .saturating_mul(std::mem::size_of::<&CheckedClockWritten>()),
            1,
        )?;
        pending.reserve_exact(resets.writes().len());
        pending.extend(resets.writes().iter().map(|write| write.written()));
    }
    while let Some(written) = pending.pop() {
        admit(0, 1)?;
        match written {
            CheckedClockWritten::Fresh(values) => {
                admit(
                    values
                        .len()
                        .saturating_mul(std::mem::size_of::<&Rational>()),
                    0,
                )?;
                fresh_values.reserve_exact(values.len());
                fresh_values.extend(values.iter().map(|(_, value)| value));
            }
            CheckedClockWritten::Literal { occurrences, .. } => {
                admit(
                    occurrences
                        .len()
                        .saturating_mul(std::mem::size_of::<&CheckedClockWritten>()),
                    0,
                )?;
                pending.reserve_exact(occurrences.len());
                pending.extend(occurrences);
            }
            CheckedClockWritten::Filter(inner)
            | CheckedClockWritten::Flatten(inner)
            | CheckedClockWritten::Convert(inner) => {
                admit(std::mem::size_of::<&CheckedClockWritten>(), 0)?;
                pending.reserve_exact(1);
                pending.push(inner);
            }
            CheckedClockWritten::Map { source, body } => {
                admit(
                    2_usize.saturating_mul(std::mem::size_of::<&CheckedClockWritten>()),
                    0,
                )?;
                pending.reserve_exact(2);
                pending.extend([&**source, &**body]);
            }
            CheckedClockWritten::Field { .. } | CheckedClockWritten::Element(_) => {}
        }
    }
    Ok(fresh_values)
}

fn zeros(clocks: usize) -> ClockValuation {
    ClockValuation::new(vec![zero(); clocks])
}
fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}
fn one() -> Rational {
    Rational::from_integer(Integer::one())
}
