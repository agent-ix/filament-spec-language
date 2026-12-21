// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer reconstruction of the reset-position delay-ratio kernel.
//!
//! This module reads the original timed subject. No certificate rows, selected
//! policy, or claimed component membership participates in source admission.
//! The replay crate reconstructs the same relation independently.

use crate::exact_probabilistic::{Fail, Sid, Values, Q};
use filament_checked::model::timed::CheckedClockWritten;
use filament_checked::model::timed::ClockPlaceStep;
use ix_trace_rs::implements;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{Integer, Rational, Value};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    Action, ClockValuation, GuardedStep, ModelKeyError, ModelSimState, ModelSystem,
    PlaceConstraint, TimedState, TimedStop, TimedSystem, TimedTerminalClass,
};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

use super::item::ItemExec;
use super::route::{ProbabilityFundingCore, ProbabilityOperations};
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
    pub lower: Q,
    pub lower_closed: bool,
    pub upper: Q,
    pub upper_closed: bool,
}

impl Interval {
    fn point(value: Q) -> Self {
        Self {
            lower: value.clone(),
            lower_closed: true,
            upper: value,
            upper_closed: true,
        }
    }

    /// The midpoint of the interval.
    ///
    /// # Errors
    ///
    /// The value, storage or cancellation stop of the arithmetic.
    pub fn interior(&self, item: &ItemExec<'_>) -> BuildResult<Q> {
        let sum = item.add(&self.lower, &self.upper)?;
        let two = item.integer(2)?;
        item.div(&sum, &two)?.ok_or_else(|| {
            crate::exact_probabilistic::product_fault("a-constant-denominator-is-nonzero").into()
        })
    }
}

#[derive(Clone)]
pub struct Draw {
    pub random: Values,
    pub probability: Q,
    pub posts: Vec<usize>,
}

#[derive(Clone)]
pub struct MacroChoice {
    pub identity: Sid,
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
    pub lock: Option<Q>,
}

pub struct Source {
    pub states: Vec<ResetState>,
    pub initial: Vec<usize>,
    pub scale: u64,
    pub caps: Vec<u64>,
    pub retained_fields: Vec<bool>,
    pub full_resets: bool,
    pub tau: Option<Q>,
    pub retained_bytes: u64,
}

struct Admission<
    'borrow,
    'ctx,
    Funding: crate::exact_probabilistic::route::ProbabilityFundingCore<'ctx>,
> {
    limits: &'borrow ExactProbLimits,
    funding: &'borrow mut Funding,
    retained: u64,
    context: std::marker::PhantomData<&'ctx ()>,
}

fn stopped(record: Box<fsl_foundation::stop_record::StopRecord>) -> BuildError {
    ProductRefusal::Stopped(ProductStop::Record(record)).into()
}

impl<
        'borrow,
        'ctx,
        Funding: crate::exact_probabilistic::route::ProbabilityFundingCore<'ctx>,
    > Admission<'borrow, 'ctx, Funding>
{
    fn item(&self) -> &ItemExec<'ctx> {
        self.funding.item()
    }

    fn item_mut(&mut self) -> &mut ItemExec<'ctx> {
        self.funding.item_mut()
    }

    /// One state or edge visit of the item-wide count.
    fn step(&mut self) -> BuildResult<()> {
        self.funding
            .visit()
            .map_err(|_| BuildError::Document(self.funding.denied()))
    }

    /// Cancellation and deadline only; no visit is taken.
    fn poll(&mut self) -> BuildResult<()> {
        self.funding
            .poll()
            .map_err(|_| BuildError::Document(self.funding.denied()))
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
        self.poll()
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

/// A key operation's own failure: a stop keeps its record, any other failure
/// is a fault of the build.
fn key_error(item: &ItemExec<'_>, error: ModelKeyError) -> BuildError {
    match error {
        ModelKeyError::Stopped(stop) => item.fail(stop).into(),
        _ => crate::exact_probabilistic::product_fault("clock-caps-are-keyed").into(),
    }
}

#[implements("FR-203-AC-29")]
fn key<'borrow, 'ctx, N: ProbabilityOperations, Funding>(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    budget: &mut Admission<'borrow, 'ctx, Funding>,
    _operations: N,
) -> BuildResult<Vec<u8>>
where
    Funding: ProbabilityFundingCore<'ctx>,
{
    let read = {
        let item = &*budget.item();
        system.state_key_bytes_with_budget(state, IdentityLimits::default(), &item.ctx())
    };
    match read {
        Ok(key) => Ok(key),
        Err(error) => Err(BuildError::Document(budget.funding.refusal(error))),
    }
}

pub fn timed_error(error: TimedStop, item: &ItemExec<'_>) -> BuildError {
    match error {
        TimedStop::Expansion(error) => ProductRefusal::Expansion(error).into(),
        TimedStop::PredicateStopped(stop) => super::build::kernel_stop_refusal(item, stop).into(),
        TimedStop::MaxClocks { max_clocks } => {
            limit(ModelCheckLimit::ExactProbMaxClocks, max_clocks)
        }
        TimedStop::Undefined(_) | TimedStop::Undecided(_) => BuildError::UndefinedReplay,
        _ => BuildError::OutsideStage,
    }
}

/// An owned copy of random values.
fn copy_values(item: &ItemExec<'_>, values: &[Value]) -> Result<Vec<Value>, BuildError> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(values.len())
        .map_err(|_| crate::exact_probabilistic::product_fault("draw-values-allocate"))?;
    for value in values {
        copy.push(item.kernel(value.checked_copy(item.bounds(), item.storage()))?);
    }
    Ok(copy)
}

/// Every clock holding `value`.
fn uniform(item: &ItemExec<'_>, value: &Rational, clocks: usize) -> Result<ClockValuation, Fail> {
    item.kernel(ClockValuation::from_fn(
        clocks,
        item.bounds(),
        item.storage(),
        |_| value.checked_copy(item.bounds(), item.storage()),
    ))
}

/// Insert `value` into `points`, which stay ascending and free of repeats.
fn insert_point(points: &mut Vec<Q>, value: Q, item: &ItemExec<'_>) -> Result<(), Fail> {
    let (mut low, mut high) = (0, points.len());
    while low < high {
        let middle = low + (high - low) / 2;
        match item.cmp(&points[middle], &value)? {
            Ordering::Less => low = middle + 1,
            Ordering::Greater => high = middle,
            Ordering::Equal => return Ok(()),
        }
    }
    points.insert(low, value);
    Ok(())
}

/// Reconstruct every reachable actual operation and its complete conditional
/// law. Every authored operation is visited, including queries, operations
/// with an empty frame, and operations disabled at the current reset point.
/// Delay cells are obtained from all symbolic guards, not a delay grid.
#[implements("FR-204-AC-42", "FR-204-AC-43", "FR-204-AC-44", "FR-204-AC-45")]
#[implements("FR-480-AC-22")]
#[implements("FR-204-AC-48")]
pub fn source<'call, 'owner, 'ctx, N: ProbabilityOperations + 'owner>(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    subject: &filament_checked::model::probabilistic::ModelSubjectRef,
    limits: &ExactProbLimits,
    budget_owner: &'call mut N::Admission<'owner, 'ctx>,
    operations: N,
) -> BuildResult<Source>
where
    'ctx: 'owner,
    'owner: 'call,
{
    if timed.timed_model().is_none() {
        // a declared timed model is required.
        return Err(BuildError::OutsideStage);
    }
    if !matches!(
        timed.source().source(),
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
    let mut budget: Admission<'_, 'ctx, N::Admission<'owner, 'ctx>> = Admission {
        limits,
        funding: budget_owner,
        retained: 0,
        context: std::marker::PhantomData,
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
    let zero = budget.item().zero()?;
    let one = budget.item().one()?;
    for at in 0.. {
        if at == result.states.len() {
            break;
        }
        budget.step()?;
        let model = result.states[at].model.clone();
        let reset = TimedState::new(
            model.clone(),
            uniform(&*budget.item(), &zero, timed.places().len())?,
        );
        let expanded = timed.guarded_expansion(&model, budget.item_mut().ctx_mut());
        let expansion = expanded.map_err(|error| timed_error(error, &*budget.item()))?;
        if let Some(finding) = expansion.undefined {
            let stop = timed.undefined_stop(finding, &budget.item().ctx());
            return Err(timed_error(stop, &*budget.item()));
        }
        if let Some(finding) = expansion.refused {
            if let Some(cause) = budget.funding.cancel().tripped() {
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
        let read =
            timed.actions_with_budget(&model, IdentityLimits::default(), budget.item_mut().ctx_mut());
        let actions = match read {
            Ok(actions) => {
                actions.map_err(|error| ProductRefusal::UndecidedSuccessor(Box::new(error)))?
            }
            Err(error) => {
                return Err(BuildError::Document(
                    budget.funding.expansion_refusal(error),
                ));
            }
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
        let read = timed.invariants(&model, budget.item_mut().ctx_mut());
        let invariants = read.map_err(|error| timed_error(error, &*budget.item()))?;
        let read = timed.is_urgent(&model, budget.item_mut().ctx_mut());
        let urgent = read.map_err(|error| timed_error(error, &*budget.item()))?;
        let mut points = vec![zero.clone()];
        for constraint in invariants.iter().chain(
            expansion
                .steps
                .iter()
                .flat_map(|step| step.parts().iter().flatten()),
        ) {
            if budget.item().ge(constraint.bound(), &zero)? {
                budget.reserve(std::mem::size_of::<Q>())?;
                insert_point(
                    &mut points,
                    budget.item().copy(constraint.bound())?,
                    &*budget.item(),
                )?;
            }
        }
        // Post invariants can make an otherwise data-enabled post feasible
        // on only part of a source delay interval. Keep their boundaries in
        // the partition before deciding whether its clock effect is reset.
        for step in &expansion.steps {
            let read = timed.invariants(step.post(), budget.item_mut().ctx_mut());
            for constraint in read.map_err(|error| timed_error(error, &*budget.item()))? {
                if budget.item().ge(constraint.bound(), &zero)? {
                    budget.scalar(constraint.bound())?;
                    budget.reserve(std::mem::size_of::<Q>())?;
                    insert_point(
                        &mut points,
                        budget.item().copy(constraint.bound())?,
                        &*budget.item(),
                    )?;
                }
            }
        }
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
                let interior = interval.interior(&*budget.item())?;
                budget.scalar(&interior)?;
                cells.push((interval, interior));
            }
        }
        let mut choices = Vec::new();
        for action in &actions {
            // A clock-valued parameter is selected before the current draw.
            // Its opaque selector suffix belongs to the complete scheduled
            // identity, although the data Action carries no clock value.
            let mut identity: Option<Sid> = None;
            for selected in scheduled_identities(system, action, &expansion.steps, &mut budget)? {
                let mut pieces: Vec<MacroChoice> = Vec::new();
                for (interval, probe) in &cells {
                    budget.step()?;
                    if !admissible(
                        probe,
                        urgent,
                        &invariants,
                        timed.places().len(),
                        &*budget.item(),
                    )? {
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
                        if budget.item().le(&interval.lower, &zero)? {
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
                        // Admit the complete opaque selector before copying
                        // it into a macro row; the typed arguments are
                        // leased when the identity is retained.
                        budget.reserve(
                            std::mem::size_of::<MacroChoice>()
                                .saturating_add(action.identity.operation.len())
                                .saturating_add(selected.retained_bytes()),
                        )?;
                        budget.scalar(&interval.lower)?;
                        budget.scalar(&interval.upper)?;
                        let retained = match &identity {
                            Some(retained) => retained.clone(),
                            None => {
                                let copy =
                                    super::build::copy_identity(&*budget.item(), &action.identity)?;
                                let retained = budget.item().boxed(copy)?;
                                identity = Some(retained.clone());
                                retained
                            }
                        };
                        pieces.push(MacroChoice {
                            identity: retained,
                            scheduled: selected.clone(),
                            interval: interval.clone(),
                            draws,
                        });
                    }
                }
                // The last unbounded atom is part of the premise scan too.
                let last = points.last().cloned().unwrap_or_else(|| zero.clone());
                let tail = budget.item().add(&last, &one)?;
                if admissible(
                    &tail,
                    urgent,
                    &invariants,
                    timed.places().len(),
                    &*budget.item(),
                )?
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
            result.tau = Some(match result.tau.as_ref() {
                Some(tau) => budget.item().min(tau, &choice.interval.lower)?,
                None => choice.interval.lower.clone(),
            });
        }
        let read = timed.terminal_class(&reset, budget.item_mut().ctx_mut());
        let terminal = read.map_err(|error| timed_error(error, &*budget.item()))?;
        let terminal = match terminal {
            TimedTerminalClass::TimeLock => Some(false),
            TimedTerminalClass::Quiescent(_) => Some(true),
            TimedTerminalClass::NotTerminal => None,
        };
        let read = timed.admissible_delays(&reset, budget.item_mut().ctx_mut());
        let admissible_delays = read.map_err(|error| timed_error(error, &*budget.item()))?;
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
                let read = timed.delay(&reset, end, budget.item_mut().ctx_mut());
                match read.map_err(|error| timed_error(error, &*budget.item()))? {
                    Some(reached) => {
                        let read = timed.terminal_class(&reached, budget.item_mut().ctx_mut());
                        match read.map_err(|error| timed_error(error, &*budget.item()))? {
                            TimedTerminalClass::TimeLock => Some(budget.item().copy(end)?),
                            _ => None,
                        }
                    }
                    None => None,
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
fn initial_states<'borrow, 'ctx, N: ProbabilityOperations, Funding>(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    result: &mut Source,
    known: &mut BTreeMap<Vec<u8>, usize>,
    budget: &mut Admission<'borrow, 'ctx, Funding>,
    operations: N,
) -> BuildResult<()>
where
    Funding: ProbabilityFundingCore<'ctx>,
{
    let initial = {
        let item = &*budget.item();
        timed
            .initial(&item.ctx())
            .map_err(|stop| BuildError::Refused(ProductRefusal::Expansion(stop)))?
    };
    for state in initial {
        for (at, place) in timed.places().iter().enumerate() {
            let live = {
                let item = &*budget.item();
                timed
                    .live(place, state.discrete(), &item.ctx())
                    .map_err(|stop| BuildError::Refused(ProductRefusal::Expansion(stop)))?
            };
            if live && state.clocks().get(at).is_none_or(|value| !value.is_zero()) {
                // initial live ages must be zero.
                return Err(BuildError::OutsideStage);
            }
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
fn observed_fields<'borrow, 'ctx, Funding>(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    budget: &mut Admission<'borrow, 'ctx, Funding>,
) -> BuildResult<Vec<bool>>
where
    Funding: ProbabilityFundingCore<'ctx>,
{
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
    let raised = {
        let item = &*budget.item();
        timed.raise_by_carries_with_budget(
            &mut retained,
            |left, right| Ok(*left && !*right),
            &item.ctx(),
        )
    };
    if let Err(error) = raised {
        return Err(key_error(&*budget.item(), error));
    }
    Ok(retained)
}

#[implements("FR-204-AC-45")]
fn intern<'borrow, 'ctx, N: ProbabilityOperations, Funding>(
    system: &ModelSystem<'_>,
    model: ModelSimState,
    source: &mut Source,
    known: &mut BTreeMap<Vec<u8>, usize>,
    budget: &mut Admission<'borrow, 'ctx, Funding>,
    operations: N,
) -> BuildResult<usize>
where
    Funding: ProbabilityFundingCore<'ctx>,
{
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
    item: &ItemExec<'_>,
) -> BuildResult<bool> {
    let mut full = true;
    for (at, place) in timed.places().iter().enumerate() {
        let live = timed
            .live(place, step.post(), &item.ctx())
            .map_err(|stop| BuildError::Refused(ProductRefusal::Expansion(stop)))?;
        if live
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
    item: &ItemExec<'_>,
) -> Result<bool, Fail> {
    if delay.is_zero() {
        return Ok(true);
    }
    if urgent {
        return Ok(false);
    }
    let valuation = uniform(item, delay, clocks)?;
    for constraint in invariants {
        if !item.kernel(constraint.holds(&valuation, item.bounds(), item.storage()))? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-204-AC-43")]
#[implements("FR-204-AC-48")]
fn law_at<'borrow, 'ctx, N: ProbabilityOperations, Funding>(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    action: &Action,
    selected: &ModelTransition,
    origin: &ModelSimState,
    steps: &[GuardedStep],
    delay: &Rational,
    source: &mut Source,
    known: &mut BTreeMap<Vec<u8>, usize>,
    budget: &mut Admission<'borrow, 'ctx, Funding>,
    operations: N,
) -> BuildResult<Option<Vec<Draw>>>
where
    Funding: ProbabilityFundingCore<'ctx>,
{
    let clocks = uniform(&*budget.item(), delay, timed.places().len())?;
    let zero = budget.item().zero()?;
    let mut result = Vec::new();
    let mut blocked = None;
    let mut mass = zero.clone();
    for draw in &action.draws {
        budget.step()?;
        if draw.probability.is_zero() {
            continue;
        }
        if budget.item().lt(&draw.probability, &zero)? {
            // a current draw has negative probability.
            return Err(BuildError::OutsideStage);
        }
        mass = budget.item().add(&mass, &draw.probability)?;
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
                if key(system, step.post(), budget, operations)? != post_key {
                    continue;
                }
                let mut enabled = false;
                for part in step.parts() {
                    let mut holds = true;
                    for constraint in part {
                        let read = constraint.holds(
                            &clocks,
                            budget.item().bounds(),
                            budget.item().storage(),
                        );
                        if !budget.item().kernel(read)? {
                            holds = false;
                            break;
                        }
                    }
                    if holds {
                        enabled = true;
                        break;
                    }
                }
                if !enabled {
                    continue;
                }
                let reset = budget.item().kernel(step.reset(
                    &clocks,
                    budget.item().bounds(),
                    budget.item().storage(),
                ))?;
                let read = timed.invariants(step.post(), budget.item_mut().ctx_mut());
                let mut invariant_holds = true;
                for bound in read.map_err(|error| timed_error(error, &*budget.item()))? {
                    let read = bound.holds(
                        &reset,
                        budget.item().bounds(),
                        budget.item().storage(),
                    );
                    if !budget.item().kernel(read)? {
                        invariant_holds = false;
                        break;
                    }
                }
                if !invariant_holds {
                    continue;
                }
                source.full_resets &=
                    check_live_resets(timed, step, &source.retained_fields, &*budget.item())?;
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
        budget.reserve(std::mem::size_of::<Draw>())?;
        let random = budget
            .item()
            .boxed(copy_values(&*budget.item(), &draw.random)?)?;
        result.push(Draw {
            random,
            probability: budget.item().copy(&draw.probability)?,
            posts,
        });
    }
    if result.iter().all(|draw| draw.posts.is_empty()) {
        return Ok(None);
    }
    if *mass != *budget.item().one()? {
        // the current draw law is not complete.
        return Err(BuildError::OutsideStage);
    }
    if let Some(draw) = blocked {
        let state = key(system, origin, budget, operations)?;
        return Err(
            ProductRefusal::NotMarkov(Box::new(fsl_eval::simulation::model::NotMarkov {
                state: fsl_eval::simulation::StateKey::from_canonical_bytes(state),
                transition: super::build::copy_identity(&*budget.item(), &action.identity)?,
                drawn_transition: selected_draw(system, &draw.transition, selected)?,
                random: copy_values(&*budget.item(), &draw.random)?,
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
fn scheduled_identities<'borrow, 'ctx, Funding>(
    system: &ModelSystem<'_>,
    action: &Action,
    steps: &[GuardedStep],
    budget: &mut Admission<'borrow, 'ctx, Funding>,
) -> BuildResult<Vec<ModelTransition>>
where
    Funding: ProbabilityFundingCore<'ctx>,
{
    let zero = budget.item().zero()?;
    let mut identities = BTreeSet::new();
    for step in steps {
        budget.step()?;
        let mut drawn = false;
        for draw in &action.draws {
            if data_prefix(step.transition(), &draw.transition)
                && budget.item().gt(&draw.probability, &zero)?
            {
                drawn = true;
                break;
            }
        }
        if !drawn {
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

/// The least common multiple, when it fits a `u64`.
fn lcm(left: u64, right: u64) -> Option<u64> {
    let (mut a, mut b) = (left, right);
    while b != 0 {
        (a, b) = (b, a % b);
    }
    (left / a).checked_mul(right)
}

#[implements("FR-196-AC-27", "FR-204-AC-45")]
fn scale_and_caps<'borrow, 'ctx, Funding>(
    timed: &TimedSystem<'_, '_>,
    budget: &mut Admission<'borrow, 'ctx, Funding>,
) -> BuildResult<(u64, Vec<u64>)>
where
    Funding: ProbabilityFundingCore<'ctx>,
{
    let constants = super::model_constraints::model_constraints(timed);
    let mut scale = 1_u64;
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
        // A scale above `u64` is above any clock-scale limit.
        scale = value
            .denominator()
            .to_u64()
            .and_then(|denominator| lcm(scale, denominator))
            .filter(|next| *next <= budget.limits.max_clock_scale)
            .ok_or_else(|| {
                limit(
                    ModelCheckLimit::ExactProbMaxClockScale,
                    budget.limits.max_clock_scale,
                )
            })?;
    }
    let scale_rational = budget.item().from_integer(&Integer::from(scale))?;
    let one = Integer::from(1_u64);
    let mut largest = vec![0_u64; timed.model().clocks().len()];
    for constant in constants {
        let scaled = budget.item().mul(constant.bound(), &scale_rational)?;
        let value = scaled
            .numerator()
            .to_u64()
            .filter(|_| *scaled.denominator() == one)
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
    let raised = {
        let item = budget.item();
        timed.raise_clock_caps_with_budget(&mut largest, &item.ctx())
    };
    raised.map_err(|error| key_error(budget.item(), error))?;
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

impl From<super::item::Fail> for BuildError {
    fn from(fail: super::item::Fail) -> Self {
        Self::Refused(fail.into())
    }
}
