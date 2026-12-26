// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051's checked-expression interpreter for finite untimed state clauses.

#[cfg(any(test, feature = "test-support"))]
use filament_checked::model::timed::CheckedTimedModel;
use std::collections::BTreeMap;

use filament_checked::node::{Arithmetic, Connective, NodeKind, OrderedKind};
use filament_exact::{Rational, Value};
use filament_semantic_value::temporal::StateClauseKind;

use filament_checked::CheckedNode;
use fsl_semantics::check::FrameWrite;
use fsl_semantics::check::SourceCheckedGraph;

use crate::exact::{copy_values, exact};
use crate::{ReferenceRefusal, TinyMdp};

const MAX_EXPRESSION_NODES: usize = 100_000;
const MAX_EXPRESSION_DEPTH: usize = 256;
const MAX_FINITE_STATES: usize = 1 << 16;

/// One exact measure value and its literal rational path mass.
#[derive(Debug, PartialEq)]
pub struct ReferenceMeasureOutcome {
    /// The outcome's exact measure, such as elapsed time or path length.
    pub measure: Rational,
    /// The outcome's probability mass.
    pub probability: Rational,
}

/// Computes the exact cumulative mass whose measure is at most `bound`.
pub fn measure_mass_at_most(
    outcomes: &[ReferenceMeasureOutcome],
    bound: &Rational,
) -> Result<Rational, ReferenceRefusal> {
    if outcomes.is_empty() {
        return Err(unsupported("empty finite measure support"));
    }
    let exact = exact();
    let zero = exact.zero()?;
    let mut total = exact.zero()?;
    let mut cumulative = exact.zero()?;
    for outcome in outcomes {
        if exact.lt(&outcome.probability, &zero)? {
            return Err(unsupported("negative path probability"));
        }
        total = exact.add(&total, &outcome.probability)?;
        if exact.le(&outcome.measure, bound)? {
            cumulative = exact.add(&cumulative, &outcome.probability)?;
        }
    }
    if total != exact.one()? {
        return Err(unsupported("finite measure support does not sum to one"));
    }
    Ok(cumulative)
}

/// Computes the exact probability of a Boolean predicate over one checked
/// random-parameter support, binding each support value into `parameter_slot`.
pub fn checked_support_probability(
    graph: &SourceCheckedGraph,
    random: &filament_checked::model::probabilistic::CheckedRandomParameter,
    parameter_slot: usize,
    locals: &[Value],
    pre_state: &ReferenceFiniteState,
    current_state: &ReferenceFiniteState,
    predicate: CheckedNode<'_>,
) -> Result<Rational, ReferenceRefusal> {
    if parameter_slot >= locals.len() {
        return Err(unsupported("random parameter slot outside checked frame"));
    }
    let exact = exact();
    let mut probability = exact.zero()?;
    for support in random.support() {
        let mut bound = copy_values(locals)?;
        bound[parameter_slot] = exact.copy_value(&support.value().0)?;
        if evaluate_boolean(graph, predicate, &bound, pre_state, current_state)? {
            probability = exact.add(&probability, support.probability())?;
        }
    }
    Ok(probability)
}

/// Computes the exact expected integer or rational reward over one checked
/// random-parameter support.
pub fn checked_support_expected_reward(
    graph: &SourceCheckedGraph,
    random: &filament_checked::model::probabilistic::CheckedRandomParameter,
    parameter_slot: usize,
    locals: &[Value],
    pre_state: &ReferenceFiniteState,
    current_state: &ReferenceFiniteState,
    reward: CheckedNode<'_>,
) -> Result<Rational, ReferenceRefusal> {
    if parameter_slot >= locals.len() {
        return Err(unsupported("random parameter slot outside checked frame"));
    }
    let exact = exact();
    let mut expected = exact.zero()?;
    for support in random.support() {
        let mut bound = copy_values(locals)?;
        bound[parameter_slot] = exact.copy_value(&support.value().0)?;
        let reward = match evaluate_finite_value(graph, reward, &bound, pre_state, current_state)? {
            Value::Integer(value) => exact.of_integer(&value)?,
            Value::Rational(value) => value,
            _ => return Err(unsupported("reward outside integer or rational values")),
        };
        expected = exact.add(&expected, &exact.mul(support.probability(), &reward)?)?;
    }
    Ok(expected)
}

/// Builds an exact one-action MDP from one checked operation and one checked
/// random parameter. Each support value must lead to exactly one enumerated
/// post-state under the checked postconditions.
pub fn checked_random_operation_mdp(
    graph: &SourceCheckedGraph,
    operation: &str,
    parameter: &str,
    locals: &[Value],
    states: Vec<ReferenceFiniteState>,
) -> Result<TinyMdp, ReferenceRefusal> {
    if states.is_empty() || states.len() > MAX_FINITE_STATES {
        return Err(unsupported(
            "finite transition state count outside 1..=2^16",
        ));
    }
    let random = graph
        .checked()
        .probabilistic_model()
        .random_parameters()
        .iter()
        .find(|random| random.operation().name() == operation && random.parameter() == parameter)
        .ok_or_else(|| unsupported("missing checked random support"))?;
    let slot = random
        .position()
        .checked_add(1)
        .ok_or_else(|| unsupported("random parameter slot overflow"))?;
    if slot >= locals.len() {
        return Err(unsupported("random parameter slot outside checked frame"));
    }
    let clauses: Vec<_> = graph
        .checked()
        .state_clauses()
        .iter()
        .filter(|clause| {
            clause
                .operation()
                .is_some_and(|item| item.declaration().name() == operation)
        })
        .collect();
    let preconditions: Vec<_> = clauses
        .iter()
        .copied()
        .filter(|clause| clause.kind() == StateClauseKind::Precondition)
        .collect();
    let postconditions: Vec<_> = clauses
        .iter()
        .copied()
        .filter(|clause| clause.kind() == StateClauseKind::Postcondition)
        .collect();
    if postconditions.is_empty() {
        return Err(unsupported(
            "random operation without a checked postcondition",
        ));
    }
    let mut actions = Vec::with_capacity(states.len());
    for source in &states {
        let mut distribution = BTreeMap::<usize, Rational>::new();
        for support in random.support() {
            let mut bound = copy_values(locals)?;
            bound[slot] = exact().copy_value(&support.value().0)?;
            let mut enabled = true;
            for clause in &preconditions {
                enabled &= evaluate_boolean(graph, clause.body().root(), &bound, source, source)?;
            }
            if !enabled {
                continue;
            }
            let mut destinations = Vec::new();
            for (target_index, target) in states.iter().enumerate() {
                let mut accepted = true;
                for clause in &postconditions {
                    accepted &=
                        evaluate_boolean(graph, clause.body().root(), &bound, source, target)?;
                }
                accepted &=
                    operation_frame_allows_transition(graph, operation, &bound, source, target)?;
                if accepted {
                    destinations.push(target_index);
                }
            }
            if destinations.len() != 1 {
                return Err(unsupported(if destinations.is_empty() {
                    "random operation next-state outside finite valuation domain"
                } else {
                    "random operation has ambiguous next-state effect"
                }));
            }
            let destination = destinations[0];
            let exact = exact();
            let held = match distribution.remove(&destination) {
                Some(held) => held,
                None => exact.zero()?,
            };
            distribution.insert(destination, exact.add(&held, support.probability())?);
        }
        if distribution.is_empty() {
            return Err(unsupported("random operation disabled at a finite state"));
        }
        actions.push(vec![distribution.into_iter().collect()]);
    }
    TinyMdp::new(actions)
}

/// One concrete finite state, indexed by object identity and field name.
#[derive(Debug, Default)]
pub struct ReferenceFiniteState {
    fields: BTreeMap<(String, String), Value>,
}

/// A finite transition graph derived from one operation's checked pre/post
/// clauses over an explicitly enumerated state space.
#[derive(Debug)]
pub struct ReferenceTransitionGraph {
    states: Vec<ReferenceFiniteState>,
    successors: Vec<Vec<usize>>,
}

impl ReferenceTransitionGraph {
    /// Derives an operation relation by evaluating its checked clauses over
    /// every pre/post state pair. When no postcondition exists, the operation
    /// is interpreted as a stutter; unsupported clause nodes refuse by name.
    pub fn from_operation(
        graph: &SourceCheckedGraph,
        operation: &str,
        locals: &[Value],
        states: Vec<ReferenceFiniteState>,
    ) -> Result<Self, ReferenceRefusal> {
        if states.is_empty() || states.len() > MAX_FINITE_STATES {
            return Err(unsupported(
                "finite transition state count outside 1..=2^16",
            ));
        }
        let clauses: Vec<_> = graph
            .checked()
            .state_clauses()
            .iter()
            .filter(|clause| {
                clause
                    .operation()
                    .is_some_and(|item| item.declaration().name() == operation)
            })
            .collect();
        if clauses.is_empty() {
            return Err(unsupported("operation without checked clauses"));
        }
        let preconditions: Vec<_> = clauses
            .iter()
            .copied()
            .filter(|clause| clause.kind() == StateClauseKind::Precondition)
            .collect();
        let postconditions: Vec<_> = clauses
            .iter()
            .copied()
            .filter(|clause| clause.kind() == StateClauseKind::Postcondition)
            .collect();
        let mut successors = vec![Vec::new(); states.len()];
        for (source_index, source) in states.iter().enumerate() {
            let mut enabled = true;
            for clause in &preconditions {
                enabled &= evaluate_boolean(graph, clause.body().root(), locals, source, source)?;
            }
            if !enabled {
                continue;
            }
            for (target_index, target) in states.iter().enumerate() {
                let accepted = if postconditions.is_empty() {
                    source_index == target_index
                } else {
                    let mut accepted = true;
                    for clause in &postconditions {
                        accepted &=
                            evaluate_boolean(graph, clause.body().root(), locals, source, target)?;
                    }
                    accepted
                };
                if accepted
                    && operation_frame_allows_transition(graph, operation, locals, source, target)?
                {
                    successors[source_index].push(target_index);
                }
            }
        }
        Ok(Self { states, successors })
    }

    /// The enumerated states in their deterministic input order.
    pub fn states(&self) -> &[ReferenceFiniteState] {
        &self.states
    }

    /// The successor indices of one state.
    pub fn successors(&self, state: usize) -> Option<&[usize]> {
        self.successors.get(state).map(Vec::as_slice)
    }

    /// Whether any path from `initial` reaches one of the target states.
    pub fn can_reach(&self, initial: usize, targets: &[bool]) -> Result<bool, ReferenceRefusal> {
        if initial >= self.states.len() || targets.len() != self.states.len() {
            return Err(unsupported(
                "reachability target set outside finite state space",
            ));
        }
        let mut seen = vec![false; self.states.len()];
        let mut pending = vec![initial];
        while let Some(state) = pending.pop() {
            if seen[state] {
                continue;
            }
            seen[state] = true;
            if targets[state] {
                return Ok(true);
            }
            pending.extend(self.successors[state].iter().copied());
        }
        Ok(false)
    }
}

/// Checks state changes against the admitted operation effect row. The tiny
/// fragment supports field writes only; object and relationship effects refuse.
pub(crate) fn operation_frame_allows_transition(
    graph: &SourceCheckedGraph,
    operation: &str,
    locals: &[Value],
    before: &ReferenceFiniteState,
    after: &ReferenceFiniteState,
) -> Result<bool, ReferenceRefusal> {
    let rows = graph
        .operation_effects()
        .ok_or_else(|| unsupported("operation without checked effects"))?;
    let mut matching = rows.iter().filter(|row| row.operation == operation);
    let row = matching
        .next()
        .ok_or_else(|| unsupported("operation without a checked effect row"))?;
    if matching.next().is_some() {
        return Err(unsupported("operation name with ambiguous checked effects"));
    }
    if !row.creates.is_empty()
        || !row.deletes.is_empty()
        || row.deletes_receiver
        || !row.deletes_arguments.is_empty()
    {
        return Err(unsupported("object creation or deletion effect"));
    }
    let mut writes = Vec::new();
    for write in &row.writes {
        match write {
            FrameWrite::Field {
                name,
                receiver_only,
                ..
            } => writes.push((name.as_str(), *receiver_only)),
            FrameWrite::Relationship(_) => {
                return Err(unsupported("relationship effect"));
            }
        }
    }
    let receiver = match locals.first() {
        Some(Value::Reference(reference)) => Some(reference.object().as_str()),
        _ => None,
    };
    if before.fields.keys().ne(after.fields.keys()) {
        return Err(unsupported("state shape change without object effect"));
    }
    for ((object, field), value) in &before.fields {
        if after
            .fields
            .get(&(object.clone(), field.clone()))
            .is_some_and(|after| finite_scalar_equal(value, after))
        {
            continue;
        }
        let granted = writes.iter().any(|(name, receiver_only)| {
            name == field && (!receiver_only || receiver == Some(object.as_str()))
        });
        if !granted {
            return Ok(false);
        }
    }
    Ok(true)
}

/// A finite prefix followed by a nonempty loop, representing an infinite trace.
#[derive(Debug)]
pub struct ReferenceLasso {
    states: Vec<ReferenceFiniteState>,
    loop_start: usize,
}

/// A finite sequence of state observations at exact rational times.
#[derive(Debug)]
pub struct ReferenceTimedTrace {
    observations: Vec<(Rational, ReferenceFiniteState)>,
}

impl ReferenceTimedTrace {
    /// Builds a nonempty timed path with nondecreasing observation times.
    pub fn new(
        observations: Vec<(Rational, ReferenceFiniteState)>,
    ) -> Result<Self, ReferenceRefusal> {
        let exact = exact();
        let zero = exact.zero()?;
        let mut invalid = observations.is_empty();
        for (time, _) in &observations {
            invalid = invalid || exact.lt(time, &zero)?;
        }
        for window in observations.windows(2) {
            invalid = invalid || exact.gt(&window[0].0, &window[1].0)?;
        }
        if invalid {
            return Err(unsupported("invalid timed trace observations"));
        }
        Ok(Self { observations })
    }

    /// Evaluates a closed eventually window relative to `origin`. A jump
    /// from before the window to after it does not invent an observation at
    /// an intermediate time.
    pub fn eventually_within(
        &self,
        graph: &SourceCheckedGraph,
        predicate: CheckedNode<'_>,
        locals: &[Value],
        origin: &Rational,
        lower: &Rational,
        upper: &Rational,
    ) -> Result<bool, ReferenceRefusal> {
        let exact = exact();
        if exact.gt(lower, upper)? {
            return Err(unsupported("inverted timed observation window"));
        }
        for (time, state) in &self.observations {
            let elapsed = exact.sub(time, origin)?;
            if exact.ge(&elapsed, lower)?
                && exact.le(&elapsed, upper)?
                && evaluate_boolean(graph, predicate, locals, state, state)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

impl ReferenceLasso {
    /// Creates a lasso whose repeated suffix begins at `loop_start`.
    pub fn new(
        states: Vec<ReferenceFiniteState>,
        loop_start: usize,
    ) -> Result<Self, ReferenceRefusal> {
        if states.is_empty() || loop_start >= states.len() {
            return Err(unsupported("lasso has no nonempty loop"));
        }
        Ok(Self { states, loop_start })
    }

    /// Whether a checked state predicate holds at some position of the
    /// represented infinite trace.
    pub fn eventually(
        &self,
        graph: &SourceCheckedGraph,
        predicate: CheckedNode<'_>,
        locals: &[Value],
    ) -> Result<bool, ReferenceRefusal> {
        for state in &self.states {
            if evaluate_boolean(graph, predicate, locals, state, state)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a checked state predicate holds at every position of the
    /// represented infinite trace.
    pub fn always(
        &self,
        graph: &SourceCheckedGraph,
        predicate: CheckedNode<'_>,
        locals: &[Value],
    ) -> Result<bool, ReferenceRefusal> {
        for state in &self.states {
            if !evaluate_boolean(graph, predicate, locals, state, state)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The first state of the trace.
    pub fn initial(&self) -> &ReferenceFiniteState {
        &self.states[0]
    }

    /// The repeated suffix's first state index.
    pub fn loop_start(&self) -> usize {
        self.loop_start
    }
}

/// A clock valuation's region: each clock's integer part and whether it is
/// whole, and the order of the fractional parts.
#[cfg(any(test, feature = "test-support"))]
type Region = (Vec<(u32, bool)>, Vec<usize>);

/// One exact clock valuation in a checked timed model's clock order.
#[cfg(any(test, feature = "test-support"))]
#[derive(Debug, PartialEq)]
pub struct ReferenceClockState {
    clocks: Vec<Rational>,
}

#[cfg(any(test, feature = "test-support"))]
impl ReferenceClockState {
    /// Creates a nonnegative rational valuation with one value per clock.
    pub fn new(model: &CheckedTimedModel, clocks: Vec<Rational>) -> Result<Self, ReferenceRefusal> {
        let exact = exact();
        let zero = exact.zero()?;
        let mut negative = false;
        for value in &clocks {
            negative = negative || exact.lt(value, &zero)?;
        }
        if clocks.len() != model.clocks().len() || negative {
            return Err(unsupported(
                "clock valuation has wrong dimension or negative value",
            ));
        }
        Ok(Self { clocks })
    }

    /// A copy of this valuation under the reference's bounded context.
    pub fn try_copy(&self) -> Result<Self, ReferenceRefusal> {
        Ok(Self {
            clocks: crate::exact::copy_all(&self.clocks)?,
        })
    }

    /// Returns this state's exact clock values in checked clock order.
    pub fn values(&self) -> &[Rational] {
        &self.clocks
    }

    /// Evaluates the indexed checked guard when it is one clock-only
    /// conjunction. Any other guard feature is refused by name.
    pub fn satisfies_guard(
        &self,
        model: &CheckedTimedModel,
        guard_index: usize,
    ) -> Result<bool, ReferenceRefusal> {
        let guard = model
            .guards()
            .get(guard_index)
            .ok_or_else(|| unsupported("missing checked clock guard"))?;
        if guard.parts().len() != 1 {
            return Err(unsupported("disjunctive timed guard"));
        }
        let part = &guard.parts()[0];
        if part.data().is_some()
            || !part.presences().is_empty()
            || !part.element_presences().is_empty()
            || !part.elements().is_empty()
            || !part.families().is_empty()
        {
            return Err(unsupported(
                "timed guard with data or quantified clock access",
            ));
        }
        let mut satisfied = true;
        for constraint in part.clocks() {
            if !constraint.via().is_empty()
                || !constraint.slots().is_empty()
                || constraint.parameter().is_some()
            {
                return Err(unsupported("indirect or parameterized clock constraint"));
            }
            let value = self
                .clocks
                .get(constraint.clock().index())
                .ok_or_else(|| unsupported("clock constraint outside valuation"))?;
            satisfied &= clock_comparison(value, constraint.op(), constraint.bound())?;
        }
        Ok(satisfied)
    }

    /// Evaluates one checked conjunction of clock bounds from a time invariant.
    pub fn satisfies_invariant(
        &self,
        model: &CheckedTimedModel,
        invariant_index: usize,
    ) -> Result<bool, ReferenceRefusal> {
        let invariant = model
            .invariants()
            .get(invariant_index)
            .ok_or_else(|| unsupported("missing checked time invariant"))?;
        if invariant.alternatives().iter().any(|alternative| {
            !alternative.presences().is_empty()
                || !matches!(
                    alternative.predicate().body(),
                    Some(node) if matches!(node.root().kind(), NodeKind::Literal(literal) if matches!(literal.0, Value::Boolean(true)))
                )
        }) {
            return Err(unsupported("time invariant with a non-constant data predicate"));
        }
        let mut satisfied = true;
        for constraint in invariant.bounds() {
            if !constraint.via().is_empty()
                || !constraint.slots().is_empty()
                || constraint.parameter().is_some()
            {
                return Err(unsupported("indirect or parameterized clock invariant"));
            }
            let value = self
                .clocks
                .get(constraint.clock().index())
                .ok_or_else(|| unsupported("clock invariant outside valuation"))?;
            satisfied &= clock_comparison(value, constraint.op(), constraint.bound())?;
        }
        Ok(satisfied)
    }

    /// Applies the indexed checked reset clause when all its resets are to zero.
    pub fn apply_zero_resets(
        &self,
        model: &CheckedTimedModel,
        reset_index: usize,
    ) -> Result<Self, ReferenceRefusal> {
        let resets = model
            .resets()
            .get(reset_index)
            .ok_or_else(|| unsupported("missing checked clock reset"))?;
        let mut clocks = crate::exact::copy_all(&self.clocks)?;
        for reset in resets.resets() {
            if !reset.value().is_zero()
                || reset.parameter().is_some()
                || reset.selection().is_some()
            {
                return Err(unsupported("nonzero or selected clock reset"));
            }
            let value = clocks
                .get_mut(reset.clock().index())
                .ok_or_else(|| unsupported("clock reset outside valuation"))?;
            *value = exact().zero()?;
        }
        Ok(Self { clocks })
    }

    /// Advances every clock by the same exact nonnegative dense-time delay.
    pub fn delay(&self, delta: &Rational) -> Result<Self, ReferenceRefusal> {
        let exact = exact();
        if exact.lt(delta, &exact.zero()?)? {
            return Err(unsupported("negative clock delay"));
        }
        Ok(Self {
            clocks: self
                .clocks
                .iter()
                .map(|clock| exact.add(clock, delta))
                .collect::<Result<_, _>>()?,
        })
    }
}

#[cfg(any(test, feature = "test-support"))]
impl ReferenceClockState {
    /// Waits `delay`, then fires `operation`: every checked guard of the
    /// operation holds, its zero resets apply, and every checked time
    /// invariant holds after the wait and after the resets. `None` means the
    /// step is not enabled. Invariants are conjunctions of single-clock
    /// bounds, so they are convex in time and checking the wait's endpoint
    /// covers every instant of it.
    pub fn fire(
        &self,
        model: &CheckedTimedModel,
        delay: &Rational,
        operation: &str,
    ) -> Result<Option<Self>, ReferenceRefusal> {
        let waited = self.delay(delay)?;
        if !waited.holds_every_invariant(model)? {
            return Ok(None);
        }
        let mut seen = false;
        for (index, guard) in model.guards().iter().enumerate() {
            if guard.operation().declaration().name() == operation {
                seen = true;
                if !waited.satisfies_guard(model, index)? {
                    return Ok(None);
                }
            }
        }
        if !seen
            && !model
                .resets()
                .iter()
                .any(|reset| reset.operation().declaration().name() == operation)
        {
            return Err(unsupported("operation without checked clock clauses"));
        }
        let mut after = waited;
        for (index, reset) in model.resets().iter().enumerate() {
            if reset.operation().declaration().name() == operation {
                after = after.apply_zero_resets(model, index)?;
            }
        }
        Ok(after.holds_every_invariant(model)?.then_some(after))
    }

    /// Whether some schedule of `operations` from `self` reaches a state at
    /// which one of `targets` is enabled after some delay. This is the
    /// Alur-Dill region quotient decided directly: every constant in `model`
    /// is an integer at most `max_constant`, so the delays that matter from a
    /// state are the instants a clock meets an integer and the open intervals
    /// between them (and one delay beyond the last), and two states with the
    /// same region (each clock's integer part or "above `max_constant`", whether
    /// it is an integer, and the order of the fractional parts) enable the
    /// same steps. Exploration is over regions, so it terminates. A guard or
    /// invariant bound above `max_constant` would merge regions that differ
    /// for it, so the method refuses by name instead of answering.
    pub fn can_enable_eventually(
        &self,
        model: &CheckedTimedModel,
        operations: &[&str],
        targets: &[&str],
        max_constant: u32,
    ) -> Result<bool, ReferenceRefusal> {
        let exact = exact();
        let ceiling = exact.of_i64(i64::from(max_constant))?;
        let bounds = model
            .guards()
            .iter()
            .flat_map(|guard| guard.parts())
            .flat_map(|part| part.clocks())
            .chain(
                model
                    .invariants()
                    .iter()
                    .flat_map(|invariant| invariant.bounds()),
            )
            .map(|constraint| constraint.bound());
        for bound in bounds {
            if exact.gt(bound, &ceiling)? {
                return Err(unsupported(
                    "clock bound above the maximum constant of the region quotient",
                ));
            }
        }
        let mut seen = std::collections::BTreeSet::new();
        let mut pending = vec![self.try_copy()?];
        while let Some(state) = pending.pop() {
            if !seen.insert(state.region(max_constant)?) {
                continue;
            }
            if seen.len() > MAX_FINITE_STATES {
                return Err(unsupported("timed reference state count beyond 2^16"));
            }
            for delay in state.critical_delays(max_constant)? {
                for target in targets {
                    if state.fire(model, &delay, target)?.is_some() {
                        return Ok(true);
                    }
                }
                for operation in operations {
                    if let Some(next) = state.fire(model, &delay, operation)? {
                        pending.push(next);
                    }
                }
            }
        }
        Ok(false)
    }

    /// The delays from this state that stand for every region its time
    /// successors pass through: 0, each delay that brings a clock to an
    /// integer up to `max_constant`, the midpoint of each two consecutive
    /// ones, and one more than the last.
    fn critical_delays(&self, max_constant: u32) -> Result<Vec<Rational>, ReferenceRefusal> {
        let exact = exact();
        let zero = exact.zero()?;
        let mut candidates = vec![exact.zero()?];
        for clock in &self.clocks {
            for constant in 0..=max_constant {
                let at = exact.sub(&exact.of_i64(i64::from(constant))?, clock)?;
                if exact.ge(&at, &zero)? {
                    candidates.push(at);
                }
            }
        }
        let points = exact.sorted_unique(candidates)?;
        let two = exact.of_i64(2)?;
        let mut delays = Vec::new();
        for pair in points.windows(2) {
            delays.push(exact.copy(&pair[0])?);
            delays.push(exact.div(&exact.add(&pair[0], &pair[1])?, &two)?);
        }
        let last = match points.last() {
            Some(last) => exact.copy(last)?,
            None => zero,
        };
        let beyond = exact.add(&last, &exact.one()?)?;
        delays.push(last);
        delays.push(beyond);
        Ok(delays)
    }

    /// The region of this valuation under constants up to `max_constant`.
    fn region(&self, max_constant: u32) -> Result<Region, ReferenceRefusal> {
        let exact = exact();
        let constant = |k: u32| exact.of_i64(i64::from(k));
        let mut parts = Vec::new();
        let mut fractions: Vec<Option<Rational>> = Vec::new();
        for clock in &self.clocks {
            let mut floor = None;
            for k in (0..=max_constant).rev() {
                if exact.le(&constant(k)?, clock)? {
                    floor = Some(k);
                    break;
                }
            }
            match floor {
                Some(k) if exact.le(clock, &constant(max_constant)?)? => {
                    let whole = *clock == constant(k)?;
                    parts.push((k, whole));
                    fractions.push(Some(exact.sub(clock, &constant(k)?)?));
                }
                _ => {
                    parts.push((max_constant + 1, false));
                    fractions.push(None);
                }
            }
        }
        let mut ranks = Vec::with_capacity(fractions.len());
        for fraction in &fractions {
            ranks.push(match fraction {
                Some(own) => {
                    let mut below = 0;
                    for other in fractions.iter().flatten() {
                        if exact.lt(other, own)? {
                            below += 1;
                        }
                    }
                    below
                }
                None => usize::MAX,
            });
        }
        Ok((parts, ranks))
    }

    fn holds_every_invariant(&self, model: &CheckedTimedModel) -> Result<bool, ReferenceRefusal> {
        for index in 0..model.invariants().len() {
            if !self.satisfies_invariant(model, index)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(any(test, feature = "test-support"))]
fn clock_comparison(
    value: &Rational,
    operator: filament_checked::model::task::ClockOp,
    bound: &Rational,
) -> Result<bool, ReferenceRefusal> {
    if *bound.denominator() != filament_exact::Integer::one() {
        return Err(unsupported("clock compared with a non-integer constant"));
    }
    use filament_checked::model::task::ClockOp;
    let exact = exact();
    Ok(match operator {
        ClockOp::Less => exact.lt(value, bound)?,
        ClockOp::LessOrEqual => exact.le(value, bound)?,
        ClockOp::Equal => value == bound,
        ClockOp::GreaterOrEqual => exact.ge(value, bound)?,
        ClockOp::Greater => exact.gt(value, bound)?,
    })
}

impl ReferenceFiniteState {
    /// Creates a state from the supplied `(object, field, value)` entries.
    pub fn new(
        fields: impl IntoIterator<Item = (String, String, Value)>,
    ) -> Result<Self, ReferenceRefusal> {
        let mut state = Self::default();
        for (object, field, value) in fields {
            if !finite_state_value(&value) {
                return Err(unsupported("non-finite or non-admitted state field value"));
            }
            let key = (object, field);
            if state.fields.insert(key, value).is_some() {
                return Err(ReferenceRefusal {
                    construct: "duplicate finite-state field".to_owned(),
                });
            }
        }
        Ok(state)
    }

    /// A copy of this state under the reference's bounded context.
    pub fn try_copy(&self) -> Result<Self, ReferenceRefusal> {
        let exact = exact();
        let mut fields = BTreeMap::new();
        for (key, value) in &self.fields {
            fields.insert(key.clone(), exact.copy_value(value)?);
        }
        Ok(Self { fields })
    }

    /// Whether both states carry the same value for every field.
    pub(crate) fn same_valuation(&self, other: &Self) -> bool {
        self.fields.len() == other.fields.len()
            && self.fields.iter().all(|(key, value)| {
                other
                    .fields
                    .get(key)
                    .is_some_and(|found| finite_scalar_equal(value, found))
            })
    }

    /// The `object.field=value` text of every entry, space separated; a
    /// value outside Boolean and Integer reads `?`.
    pub(crate) fn valuation_text(&self) -> Result<String, ReferenceRefusal> {
        let mut fields = Vec::with_capacity(self.fields.len());
        for ((object, field), value) in &self.fields {
            let value = match value {
                Value::Boolean(value) => value.to_string(),
                Value::Integer(value) => exact().text(value)?,
                _ => "?".to_owned(),
            };
            fields.push(format!("{object}.{field}={value}"));
        }
        Ok(fields.join(" "))
    }

    /// Reads a field value from this state.
    pub fn field(&self, object: &str, field: &str) -> Option<&Value> {
        self.fields.get(&(object.to_owned(), field.to_owned()))
    }

    /// Enumerates the Cartesian product of finite scalar field domains in
    /// deterministic field order, refusing products larger than 2^16.
    pub fn enumerate(
        fields: Vec<(String, String, Vec<Value>)>,
    ) -> Result<Vec<Self>, ReferenceRefusal> {
        let mut seen = std::collections::BTreeSet::new();
        let mut valuation_count = 1_usize;
        for (object, field, values) in &fields {
            if !seen.insert((object.clone(), field.clone())) {
                return Err(unsupported("duplicate finite-state field domain"));
            }
            if values.is_empty() || values.iter().any(|value| !finite_state_value(value)) {
                return Err(unsupported("empty or non-finite field domain"));
            }
            valuation_count = valuation_count
                .checked_mul(values.len())
                .filter(|count| *count <= MAX_FINITE_STATES)
                .ok_or_else(|| unsupported("finite state space exceeds 2^16 valuations"))?;
        }
        let mut states = vec![Self::default()];
        for (object, field, values) in fields {
            let mut expanded = Vec::with_capacity(valuation_count);
            for state in states {
                for value in &values {
                    let mut next = state.try_copy()?;
                    next.fields.insert(
                        (object.clone(), field.clone()),
                        exact().copy_value(value)?,
                    );
                    expanded.push(next);
                }
            }
            states = expanded;
        }
        Ok(states)
    }
}

/// Interprets a checked Boolean expression over explicit current and pre-state
/// values. The admitted expression fragment is literals, locals, field reads,
/// integer comparisons, equality, conjunction, negation, and integer addition
/// or subtraction by a literal. Every other checked node refuses by name.
pub fn evaluate_boolean(
    graph: &SourceCheckedGraph,
    expression: CheckedNode<'_>,
    locals: &[Value],
    pre_state: &ReferenceFiniteState,
    current_state: &ReferenceFiniteState,
) -> Result<bool, ReferenceRefusal> {
    match evaluate_finite_value(graph, expression, locals, pre_state, current_state)? {
        Value::Boolean(value) => Ok(value),
        _ => Err(ReferenceRefusal {
            construct: "checked claim expression is not Boolean".to_owned(),
        }),
    }
}

/// Evaluates one finite scalar value from the checked graph.
pub fn evaluate_finite_value(
    // Kept so the public signature and its workspace callers stay unchanged;
    // the finite fragment reads no graph data.
    _graph: &SourceCheckedGraph,
    expression: CheckedNode<'_>,
    locals: &[Value],
    pre_state: &ReferenceFiniteState,
    current_state: &ReferenceFiniteState,
) -> Result<Value, ReferenceRefusal> {
    let mut budget = MAX_EXPRESSION_NODES;
    let value = evaluate_value(expression, locals, pre_state, current_state, 0, &mut budget)?;
    if finite_scalar(&value) {
        Ok(value)
    } else {
        Err(unsupported(
            "checked expression produced a non-finite value",
        ))
    }
}

fn evaluate_value(
    expression: CheckedNode<'_>,
    locals: &[Value],
    pre_state: &ReferenceFiniteState,
    active_state: &ReferenceFiniteState,
    depth: usize,
    budget: &mut usize,
) -> Result<Value, ReferenceRefusal> {
    if depth > MAX_EXPRESSION_DEPTH {
        return Err(ReferenceRefusal {
            construct: "checked expression exceeds the reference depth bound".to_owned(),
        });
    }
    *budget = budget.checked_sub(1).ok_or_else(|| ReferenceRefusal {
        construct: "checked expression exceeds the reference node bound".to_owned(),
    })?;
    let child = |node, state: &ReferenceFiniteState, budget: &mut usize| {
        evaluate_value(
            expression.at(node),
            locals,
            pre_state,
            state,
            depth + 1,
            budget,
        )
    };
    match expression.kind() {
        NodeKind::Literal(literal) => match &literal.0 {
            Value::Boolean(_) | Value::Integer(_) | Value::Rational(_) | Value::Enum(_) => {
                exact().copy_value(&literal.0)
            }
            _ => Err(unsupported("non-finite literal value")),
        },
        NodeKind::Coerce(operand, interval) => {
            let value = child(*operand, active_state, budget)?;
            let Value::Integer(integer) = &value else {
                return Err(unsupported("non-integer finite coercion"));
            };
            if integer < interval.lower() || integer > interval.upper() {
                return Err(unsupported("integer outside checked finite interval"));
            }
            Ok(value)
        }
        NodeKind::Local(slot) => exact().copy_value(
            locals
                .get(*slot)
                .ok_or_else(|| unsupported("local slot outside checked frame"))?,
        ),
        NodeKind::Attribute {
            reference, field, ..
        } => {
            let reference = child(*reference, active_state, budget)?;
            let Value::Reference(reference) = reference else {
                return Err(unsupported("attribute read without an object reference"));
            };
            exact().copy_value(
                active_state
                    .field(reference.object().as_str(), &field.name)
                    .ok_or_else(|| unsupported("field absent from finite state"))?,
            )
        }
        NodeKind::Order(operator, kind, left, right) => {
            let left = child(*left, active_state, budget)?;
            let right = child(*right, active_state, budget)?;
            let ordering = match (kind, &left, &right) {
                (OrderedKind::Integers, Value::Integer(left), Value::Integer(right)) => {
                    left.cmp(right)
                }
                (OrderedKind::Rationals, Value::Rational(left), Value::Rational(right)) => {
                    exact().cmp(left, right)?
                }
                (OrderedKind::Enums, Value::Enum(left), Value::Enum(right)) => {
                    left.rank().cmp(&right.rank())
                }
                _ => return Err(unsupported("non-finite ordered comparison")),
            };
            Ok(Value::Boolean(operator.holds(ordering)))
        }
        NodeKind::Equality(operator, _, left, right) => {
            let left = child(*left, active_state, budget)?;
            let right = child(*right, active_state, budget)?;
            if !finite_scalar(&left) || !finite_scalar(&right) {
                return Err(unsupported("equality outside finite scalar values"));
            }
            if std::mem::discriminant(&left) != std::mem::discriminant(&right) {
                return Err(unsupported("equality across incompatible scalar types"));
            }
            let equal = finite_scalar_equal(&left, &right);
            Ok(Value::Boolean(match operator {
                filament_semantic_value::declaration::EqualityOperator::Equal => equal,
                filament_semantic_value::declaration::EqualityOperator::NotEqual => !equal,
            }))
        }
        NodeKind::Connective(
            connective @ (Connective::And | Connective::Or | Connective::Implies),
            _,
            left,
            right,
        ) => {
            let operand = |node, budget: &mut usize| match child(node, active_state, budget)? {
                Value::Boolean(value) => Ok(value),
                _ => Err(unsupported("non-Boolean connective operand")),
            };
            let left = operand(*left, budget)?;
            let right = operand(*right, budget)?;
            Ok(Value::Boolean(match connective {
                Connective::And => left && right,
                Connective::Or => left || right,
                _ => !left || right,
            }))
        }
        NodeKind::Not(operand) => {
            let value = child(*operand, active_state, budget)?;
            let Value::Boolean(value) = value else {
                return Err(unsupported("non-Boolean negation operand"));
            };
            Ok(Value::Boolean(!value))
        }
        NodeKind::Arithmetic(Arithmetic::Add, left, right)
        | NodeKind::Arithmetic(Arithmetic::Subtract, left, right) => {
            let is_subtract = matches!(
                expression.kind(),
                NodeKind::Arithmetic(Arithmetic::Subtract, ..)
            );
            let left_is_literal = matches!(
                expression.at(*left).kind(),
                NodeKind::Literal(literal) if matches!(literal.0, Value::Integer(_))
            );
            let right_is_literal = matches!(
                expression.at(*right).kind(),
                NodeKind::Literal(literal) if matches!(literal.0, Value::Integer(_))
            );
            if left_is_literal == right_is_literal {
                return Err(unsupported("non-linear integer term"));
            }
            if is_subtract && left_is_literal {
                return Err(unsupported("literal-minus-state subtraction"));
            }
            let left_value = child(*left, active_state, budget)?;
            let right_value = child(*right, active_state, budget)?;
            match (left_value, right_value) {
                (Value::Integer(left), Value::Integer(right)) => {
                    Ok(Value::Integer(if is_subtract {
                        exact().int_sub(&left, &right)?
                    } else {
                        exact().int_add(&left, &right)?
                    }))
                }
                _ => Err(unsupported("integer arithmetic on non-integer values")),
            }
        }
        NodeKind::Pre(operand) => child(*operand, pre_state, budget),
        kind => Err(unsupported(node_name(kind))),
    }
}

fn finite_scalar(value: &Value) -> bool {
    matches!(
        value,
        Value::Boolean(_) | Value::Integer(_) | Value::Rational(_) | Value::Enum(_)
    )
}

fn finite_state_value(value: &Value) -> bool {
    matches!(
        value,
        Value::Boolean(_) | Value::Integer(_) | Value::Enum(_)
    )
}

pub(crate) fn node_name<Child, Literal>(kind: &NodeKind<Child, Literal>) -> &'static str {
    match kind {
        NodeKind::Literal(_) => "literal",
        NodeKind::ReferenceLiteral { .. } => "reference literal",
        NodeKind::Coerce(..) => "integer coercion",
        NodeKind::Local(_) => "local read",
        NodeKind::Let { .. } => "let binding",
        NodeKind::If { .. } => "conditional expression",
        NodeKind::Arithmetic(Arithmetic::Multiply, ..) => "multiplication",
        NodeKind::Arithmetic(..) => "integer arithmetic",
        NodeKind::IntegerDivision { .. } => "integer division",
        NodeKind::Negate(_) => "integer negation",
        NodeKind::Divide { .. } => "rational division",
        NodeKind::Rational { .. } | NodeKind::RationalNegate(..) => "rational arithmetic",
        NodeKind::Decimal { .. } | NodeKind::DecimalNegate(..) => "decimal arithmetic",
        NodeKind::Ieee(..)
        | NodeKind::IeeeSquareRoot(..)
        | NodeKind::IeeeFloat32Fma(..)
        | NodeKind::IeeeFloat64Fma(..) => "floating-point operation",
        NodeKind::Quantity(..)
        | NodeKind::QuantityScale { .. }
        | NodeKind::QuantityScaleDiv { .. }
        | NodeKind::QuantityNegate(..)
        | NodeKind::QuantityPower(..) => "quantity operation",
        NodeKind::ConvertDecimal(..)
        | NodeKind::ConvertScalar(..)
        | NodeKind::ConvertText(..)
        | NodeKind::IeeeToRational(..) => "numeric conversion",
        NodeKind::Order(..) => "ordered comparison",
        NodeKind::Equality(..) | NodeKind::IeeeNumericEquality(..) => "equality comparison",
        NodeKind::IeeeTotalOrder(..) => "floating-point ordering",
        NodeKind::IeeeBitIdentical(..) => "floating-point identity comparison",
        NodeKind::Connective(Connective::And, ..) => "conjunction",
        NodeKind::Connective(Connective::Or, ..) => "disjunction",
        NodeKind::Connective(Connective::Implies, ..) => "implication",
        NodeKind::Not(_) => "negation",
        NodeKind::Field { .. } => "record field read",
        NodeKind::Attribute { .. } => "model field read",
        NodeKind::TupleProject { .. } => "tuple projection",
        NodeKind::StepIdentityProject { .. } => "step identity projection",
        NodeKind::Index { .. } => "collection indexing",
        NodeKind::Navigate { .. } => "relationship navigation",
        NodeKind::Present(_) | NodeKind::Value(_) | NodeKind::OptionSome(_) => "optional value",
        NodeKind::PlaceReference { .. }
        | NodeKind::PlacePresence { .. }
        | NodeKind::SlotPresence { .. } => "clock place access",
        NodeKind::Call { .. } => "called function",
        NodeKind::ImportedCall { .. } => "imported function call",
        NodeKind::Tuple { .. } | NodeKind::Record { .. } | NodeKind::UnionValue { .. } => {
            "composite construction"
        }
        NodeKind::Collection { .. } | NodeKind::ConvertCollection { .. } => "collection operation",
        NodeKind::Map { .. } => "map construction",
        NodeKind::Query { .. }
        | NodeKind::Fold { .. }
        | NodeKind::Flatten(_)
        | NodeKind::Size(_) => "collection query",
        NodeKind::Contains(..) => "collection membership",
        NodeKind::BytesLength(_) | NodeKind::BytesConcat(..) => "byte operation",
        NodeKind::DropFirst(_) | NodeKind::RemoveOne(..) => "collection mutation",
        NodeKind::AllInstances { .. }
        | NodeKind::NamedPopulation { .. }
        | NodeKind::PopulationObjects { .. }
        | NodeKind::Lookup { .. } => "population operation",
        NodeKind::Pre(_) => "pre-state expression",
        NodeKind::Reaches { .. } | NodeKind::ReachesEnd { .. } => "reachability predicate",
        NodeKind::ProtocolReference { .. } => "protocol reference",
        NodeKind::StepRead { .. } => "protocol step identity read",
        NodeKind::Dispatch { .. } => "dispatched function call",
        NodeKind::Case { .. } => "union case selection",
        NodeKind::History { .. } => "history read",
        NodeKind::Seq { .. } => "sequence construction",
    }
}

fn finite_scalar_equal(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Boolean(left), Value::Boolean(right)) => left == right,
        (Value::Integer(left), Value::Integer(right)) => left == right,
        (Value::Rational(left), Value::Rational(right)) => left == right,
        (Value::Enum(left), Value::Enum(right)) => left == right,
        _ => false,
    }
}

fn unsupported(construct: impl Into<String>) -> ReferenceRefusal {
    ReferenceRefusal {
        construct: construct.into(),
    }
}

#[cfg(test)]
mod tests {
    use super::ReferenceFiniteState;
    use crate::exact::exact;
    use filament_exact::{Integer, Value};
    use ix_trace_rs::trace;

    #[test]
    fn finite_boolean_fields_enumerate_the_complete_product() {
        let states = ReferenceFiniteState::enumerate(vec![
            (
                "a".to_owned(),
                "left".to_owned(),
                vec![Value::Boolean(false), Value::Boolean(true)],
            ),
            (
                "a".to_owned(),
                "right".to_owned(),
                vec![
                    Value::Integer(Integer::from(0_i64)),
                    Value::Integer(Integer::from(1_i64)),
                ],
            ),
        ])
        .expect("the four finite valuations fit the checked state cap");
        assert_eq!(states.len(), 4);
        assert!(ReferenceFiniteState::enumerate(vec![(
            "a".to_owned(),
            "large".to_owned(),
            (0..=65_536)
                .map(|value| Value::Integer(Integer::from(value as i64)))
                .collect(),
        )])
        .is_err());
        assert!(ReferenceFiniteState::enumerate(vec![(
            "a".to_owned(),
            "rational".to_owned(),
            vec![Value::Rational(
                exact().of_integer(&Integer::one()).expect("within the reference limits"),
            )],
        )])
        .is_err());
    }

    #[trace("FR-1051-AC-19")]
    #[test]
    fn refuses_a_non_integer_clock_comparison_constant() {
        let half = exact().ratio(1, 2).expect("a nonzero denominator");
        let value = exact().zero().expect("within the reference limits");
        let refusal =
            super::clock_comparison(&value, filament_checked::model::task::ClockOp::Less, &half)
                .expect_err("the reference fragment admits only integer clock constants");
        assert_eq!(
            refusal.construct,
            "clock compared with a non-integer constant"
        );
    }
}
