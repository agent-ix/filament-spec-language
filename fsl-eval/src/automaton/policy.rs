// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical, caller-metered source-policy states for step-counting plans.

use std::cell::RefCell;

use filament_checked::model::temporal::{
    Activation, CheckedTemporalClause, FormulaNode, FormulaNodeId, TemporalProfile, UnaryTemporal,
};
use filament_exact::{
    CancelCause, Charge, ChargePoint, Incomplete, Meter, NodeKey, NodePathIter, Origin,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::node_wire::{project_node_key, NodeIdentitySink};
use ix_trace_rs::implements;
use quire_canonical::{Error, Limits, Node, NodeRef, Sink, Writer};

use crate::policy_budget::{Budget, Output, Provision};

use super::{
    closure_shape, invariant_atom, BoundedKind, BoundedState, SafetyState, AUTOMATON_STATE_KEY_V1,
};

/// A supported positive-length policy's checked control shape.
#[derive(Clone, Copy, Debug)]
pub struct StepPolicy {
    atom: FormulaNodeId,
    kind: Kind,
}

/// Canonical keys retained for the two states of one eventuality policy
/// instance. A cache belongs to one immutable policy context and instance in
/// one source-plan run; callers must not reuse it across either boundary.
#[derive(Default)]
pub struct PolicyKeyCache {
    eventual: [Option<Vec<u8>>; 2],
    eventual_difference: Option<usize>,
}

impl PolicyKeyCache {
    fn eventual_index(state: PolicyState) -> Option<usize> {
        match state {
            PolicyState::Eventually(false) => Some(0),
            PolicyState::Eventually(true) => Some(1),
            PolicyState::Safety(_) | PolicyState::Bounded(_) => None,
        }
    }

    fn retain_eventual(
        &mut self,
        state: PolicyState,
        bytes: Vec<u8>,
        budget: &Budget<'_>,
    ) -> Result<(), PolicyStateError> {
        let index = Self::eventual_index(state).ok_or(PolicyStateError::Invalid)?;
        if self.eventual[index].is_some() {
            return Ok(());
        }
        let other = 1 - index;
        if let Some(other_bytes) = self.eventual[other].as_deref() {
            let mut difference = None;
            for (position, (left, right)) in bytes.iter().zip(other_bytes).enumerate() {
                budget.work(1)?;
                if left != right {
                    difference = Some(position);
                    break;
                }
            }
            if difference.is_none() {
                budget.work(1)?;
            }
            self.eventual_difference = Some(difference.unwrap_or(bytes.len().min(other_bytes.len())));
        }
        self.eventual[index] = Some(bytes);
        Ok(())
    }

    fn eventual_match(
        &self,
        bytes: &[u8],
        budget: &Budget<'_>,
    ) -> Result<Option<PolicyState>, PolicyStateError> {
        let (Some(false_key), Some(true_key), Some(difference)) = (
            self.eventual[0].as_deref(),
            self.eventual[1].as_deref(),
            self.eventual_difference,
        ) else {
            return Ok(None);
        };
        for position in 0..difference {
            let Some(actual) = bytes.get(position) else {
                return Err(PolicyStateError::Invalid);
            };
            budget.work(1)?;
            if actual != &false_key[position] {
                return Err(PolicyStateError::Invalid);
            }
        }
        let actual = bytes.get(difference);
        let false_byte = false_key.get(difference);
        let true_byte = true_key.get(difference);
        budget.work(1)?;
        let state = if actual == false_byte {
            PolicyState::Eventually(false)
        } else {
            budget.work(1)?;
            if actual != true_byte {
                return Err(PolicyStateError::Invalid);
            }
            PolicyState::Eventually(true)
        };
        let expected = match state {
            PolicyState::Eventually(false) => false_key,
            PolicyState::Eventually(true) => true_key,
            PolicyState::Safety(_) | PolicyState::Bounded(_) => {
                return Err(PolicyStateError::Invalid)
            }
        };
        if bytes.len() != expected.len() {
            return Err(PolicyStateError::Invalid);
        }
        for (actual, expected) in bytes.iter().zip(expected).skip(difference + 1) {
            budget.work(1)?;
            if actual != expected {
                return Err(PolicyStateError::Invalid);
            }
        }
        Ok(Some(state))
    }
}
#[derive(Clone, Copy, Debug)]
enum Kind {
    Safety,
    Eventually,
    Bounded { kind: BoundedKind, upper: u64 },
}

/// One instance's state, independently reconstructible from canonical bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PolicyState {
    /// The shared safety translation state.
    Safety(SafetyState),
    /// Whether an origin `eventually holds(A)` has seen its witness.
    Eventually(bool),
    /// The shared bounded translation state.
    Bounded(BoundedState),
}

/// Borrowed checked identity and actual binding for a policy instance.
#[derive(Clone, Copy)]
pub struct PolicyContext<'a> {
    /// Authored clause node.
    pub node: &'a NodeKey,
    /// The clause's claim occurrence.
    pub claim: &'a Origin,
    /// Checked over parameter.
    pub parameter: &'a NodeKey,
    /// The actual instance key.
    pub instance: &'a str,
}

/// Stable category of a policy representation refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PolicyStateCode {
    /// Original scalar accounting denial.
    Accounting,
    /// Original cancellation.
    Cancelled,
    /// Malformed, unreachable or foreign state.
    Invalid,
    /// Existing model-instance refusal.
    Instances,
    /// Existing identity byte ceiling.
    IdentityLimit,
    /// Actual allocation or encoding error.
    Encoding,
}

/// A policy representation operation stopped before admitting a result.
#[derive(Debug, thiserror::Error)]
pub enum PolicyStateError {
    /// Original scalar denial, with its named point and amount.
    #[error("policy accounting stopped: {0:?}")]
    Accounting(Incomplete),
    /// Original cancellation cause.
    #[error("policy operation cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// Malformed, noncanonical, unreachable or foreign policy state.
    #[error("invalid canonical policy state")]
    Invalid,
    /// Existing model-instance admission refusal.
    #[error(transparent)]
    Instances(#[from] crate::simulation::NotSimulated),
    /// Existing per-identity encoding byte ceiling.
    #[error("policy identity byte limit {value}")]
    IdentityLimit {
        /// The existing bound in force.
        value: u64,
    },
    /// Actual allocation/encoding failure.
    #[error("policy encoding: {0}")]
    Encoding(#[from] Error),
}

impl PolicyStateError {
    /// The stable category, independent of diagnostic wording.
    pub const fn code(&self) -> PolicyStateCode {
        match self {
            Self::Accounting(_) => PolicyStateCode::Accounting,
            Self::Cancelled(_) => PolicyStateCode::Cancelled,
            Self::Invalid => PolicyStateCode::Invalid,
            Self::Instances(_) => PolicyStateCode::Instances,
            Self::IdentityLimit { .. } => PolicyStateCode::IdentityLimit,
            Self::Encoding(_) => PolicyStateCode::Encoding,
        }
    }
}

struct Identity<'a, 'w, 's, 'm, S: Sink + ?Sized> {
    writer: &'w mut Writer<'s, S>,
    budget: &'a Budget<'m>,
}
impl<S: Sink + ?Sized> NodeIdentitySink for Identity<'_, '_, '_, '_, S> {
    type Error = Error;
    fn visit(&mut self) -> Result<(), Error> {
        self.budget.event(1)
    }
    fn begin_object(&mut self) -> Result<(), Error> {
        self.writer.begin_object()
    }
    fn name(&mut self, name: &'static str) -> Result<(), Error> {
        self.budget.event(name.len())?;
        self.writer.name(name)
    }
    fn ordinal(&mut self, ordinal: u64) -> Result<(), Error> {
        self.budget.event(1)?;
        self.writer.integer(i128::from(ordinal))
    }
    fn text(&mut self, text: &str) -> Result<(), Error> {
        self.budget.event(text.len())?;
        self.writer.string(text)
    }
    fn begin_array(&mut self) -> Result<(), Error> {
        self.writer.begin_array()
    }
    fn end_array(&mut self) -> Result<(), Error> {
        self.writer.end_array()
    }
    fn end_object(&mut self) -> Result<(), Error> {
        self.writer.end_object()
    }
    fn push_path<'a>(
        &mut self,
        stack: &mut Vec<NodePathIter<'a>>,
        path: NodePathIter<'a>,
    ) -> Result<(), Error> {
        self.budget
            .growth(stack, 1)
            .map_err(|error| self.budget.bridge(error))?;
        stack.push(path);
        Ok(())
    }
}
fn text<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    budget: &Budget<'_>,
    value: &str,
) -> Result<(), Error> {
    budget.event(value.len())?;
    writer.string(value)
}
fn decimal<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    budget: &Budget<'_>,
    mut value: u64,
) -> Result<(), Error> {
    let mut buffer = [0_u8; 20];
    let mut start = buffer.len();
    loop {
        start -= 1;
        buffer[start] = b'0'
            + u8::try_from(value % 10).map_err(|_| Error::Serialize("decimal digit".into()))?;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    let digits = std::str::from_utf8(&buffer[start..])
        .map_err(|_| Error::Serialize("decimal text".into()))?;
    text(writer, budget, digits)
}
fn empty<S: Sink + ?Sized>(writer: &mut Writer<'_, S>) -> Result<(), Error> {
    writer.begin_array()?;
    writer.end_array()
}
#[implements("FR-1012-AC-1")]
fn state<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    budget: &Budget<'_>,
    value: PolicyState,
    kind: Kind,
) -> Result<(), Error> {
    budget.event(1)?;
    writer.begin_array()?;
    match value {
        PolicyState::Safety(safety) => {
            text(writer, budget, "safety")?;
            writer.begin_array()?;
            if safety == SafetyState::Carried {
                writer.begin_array()?;
                writer.begin_array()?;
                writer.begin_array()?;
                empty(writer)?;
                text(writer, budget, "positive")?;
                writer.end_array()?;
                writer.end_array()?;
                empty(writer)?;
                empty(writer)?;
                empty(writer)?;
                writer.end_array()?;
            }
            writer.end_array()?;
        }
        PolicyState::Eventually(seen) => text(
            writer,
            budget,
            if seen {
                "eventually-seen"
            } else {
                "eventually-pending"
            },
        )?,
        PolicyState::Bounded(BoundedState::Accept) => text(writer, budget, "accept")?,
        PolicyState::Bounded(BoundedState::Reject) => text(writer, budget, "reject")?,
        PolicyState::Bounded(BoundedState::Open { remaining }) => {
            text(writer, budget, "bounded")?;
            writer.begin_array()?;
            text(writer, budget, "origin")?;
            decimal(writer, budget, remaining)?;
            writer.end_array()?;
            writer.begin_array()?;
            writer.begin_array()?;
            empty(writer)?;
            empty(writer)?;
            writer.begin_array()?;
            writer.begin_array()?;
            empty(writer)?;
            text(writer, budget, "positive")?;
            let window = match kind {
                Kind::Bounded { kind, .. } => kind.window(),
                Kind::Safety | Kind::Eventually => {
                    return Err(Error::Serialize("bounded policy kind".into()))
                }
            };
            text(writer, budget, window)?;
            decimal(writer, budget, remaining)?;
            writer.end_array()?;
            writer.end_array()?;
            empty(writer)?;
            writer.end_array()?;
            writer.end_array()?;
        }
        PolicyState::Bounded(BoundedState::Idle) => {
            return Err(Error::Serialize("origin policy is not idle".into()))
        }
    }
    writer.end_array()
}
fn key(
    context: &PolicyContext<'_>,
    value: PolicyState,
    kind: Kind,
    budget: &Budget<'_>,
) -> Result<Vec<u8>, PolicyStateError> {
    let mut output = Output {
        budget,
        bytes: Vec::new(),
    };
    let mut provision = Provision(budget);
    let mut writer = Writer::with_reservation(
        &mut output,
        Limits::new(IdentityLimits::default().input_bytes),
        &mut provision,
    );
    let encoded = (|| {
        budget.event(1)?;
        writer.begin_array()?;
        text(&mut writer, budget, AUTOMATON_STATE_KEY_V1)?;
        writer.begin_array()?;
        writer.begin_array()?;
        project_node_key(
            context.node,
            &mut Identity {
                writer: &mut writer,
                budget,
            },
        )?;
        text(&mut writer, budget, context.claim.role().as_str())?;
        decimal(&mut writer, budget, context.claim.ordinal())?;
        writer.end_array()?;
        text(
            &mut writer,
            budget,
            TemporalProfile::InfiniteTrace.identity(),
        )?;
        text(&mut writer, budget, "infinite")?;
        writer.begin_array()?;
        writer.begin_array()?;
        project_node_key(
            context.parameter,
            &mut Identity {
                writer: &mut writer,
                budget,
            },
        )?;
        writer.begin_array()?;
        text(&mut writer, budget, "instance")?;
        text(&mut writer, budget, context.instance)?;
        writer.end_array()?;
        writer.end_array()?;
        writer.end_array()?;
        writer.end_array()?;
        state(&mut writer, budget, value, kind)?;
        writer.end_array()?;
        writer.finish().map(|_| ())
    })();
    if let Some(error) = budget.stopped.borrow_mut().take() {
        return Err(error);
    }
    encoded.map_err(|error| match error {
        Error::Limit(limit) => PolicyStateError::IdentityLimit { value: limit.bound },
        other => PolicyStateError::Encoding(other),
    })?;
    Ok(output.bytes)
}

impl StepPolicy {
    /// Select only the canonical, capture-free origin step-counting shapes.
    #[implements("FR-1012-AC-1")]
    pub fn new(clause: &CheckedTemporalClause) -> Option<Self> {
        if clause.profile() != TemporalProfile::InfiniteTrace
            || clause.activation() != Activation::Origin
            || !clause.captures().is_empty()
            || !clause.fairness().is_empty()
        {
            return None;
        }
        if let Some(atom) = invariant_atom(clause) {
            return Some(Self {
                atom,
                kind: Kind::Safety,
            });
        }
        if let Some(atom) = unbounded_eventually_atom(clause) {
            return Some(Self {
                atom,
                kind: Kind::Eventually,
            });
        }
        let (kind, upper, atom) = closure_shape(clause)?;
        Some(Self {
            atom,
            kind: Kind::Bounded { kind, upper },
        })
    }

    /// Whether this policy has a finite state set whose canonical keys can be
    /// retained for the lifetime of one source-plan run.
    #[implements("FR-1011-AC-2", "FR-1012-AC-1")]
    pub const fn uses_run_scoped_key_cache(&self) -> bool {
        matches!(self.kind, Kind::Eventually)
    }
    #[implements("FR-1012-AC-1")]
    fn owns(&self, state: PolicyState) -> bool {
        match (self.kind, state) {
            (Kind::Safety, PolicyState::Safety(_)) => true,
            (Kind::Eventually, PolicyState::Eventually(_)) => true,
            (
                Kind::Bounded { .. },
                PolicyState::Bounded(BoundedState::Accept | BoundedState::Reject),
            ) => true,
            (
                Kind::Bounded { upper, .. },
                PolicyState::Bounded(BoundedState::Open { remaining }),
            ) => remaining <= upper,
            _ => false,
        }
    }

    /// The actual checked holds atom read by this monitor.
    pub const fn atom(&self) -> FormulaNodeId {
        self.atom
    }
    /// Whether the next position still needs the atom's actual value.
    #[implements("FR-1012-AC-1")]
    pub fn reads(&self, before: Option<PolicyState>) -> bool {
        !matches!(
            before,
            Some(PolicyState::Eventually(true))
                | Some(PolicyState::Bounded(
                    BoundedState::Accept
                        | BoundedState::Reject
                        | BoundedState::Open { remaining: 0 }
                ))
        )
    }
    /// Advance the shared safety, eventuality or bounded state by one position.
    ///
    /// # Errors
    /// An incompatible state or the original accounting/cancellation stop.
    #[implements("FR-1012-AC-1")]
    pub fn advance(
        &self,
        before: Option<PolicyState>,
        holds: bool,
        meter: &mut Meter,
    ) -> Result<PolicyState, PolicyStateError> {
        if before.is_some_and(|state| !self.owns(state)) {
            return Err(PolicyStateError::Invalid);
        }
        Budget {
            meter: RefCell::new(meter),
            stopped: RefCell::new(None),
        }
        .pay(Charge::new(ChargePoint::TemporalVisit))?;
        Ok(match (self.kind, before) {
            (Kind::Safety, None) => PolicyState::Safety(SafetyState::read(None, holds)),
            (Kind::Safety, Some(PolicyState::Safety(before))) => {
                PolicyState::Safety(SafetyState::read(Some(before), holds))
            }
            (Kind::Eventually, None) => PolicyState::Eventually(holds),
            (Kind::Eventually, Some(PolicyState::Eventually(seen))) => {
                PolicyState::Eventually(seen || holds)
            }
            (Kind::Bounded { kind, upper }, None) => {
                PolicyState::Bounded(kind.decide(upper, holds))
            }
            (Kind::Bounded { kind, .. }, Some(PolicyState::Bounded(before))) => {
                PolicyState::Bounded(kind.step(before, true, holds))
            }
            _ => return Err(PolicyStateError::Invalid),
        })
    }
    /// A safety/deadline rejection excludes every continuation of this prefix.
    #[implements("FR-1012-AC-1")]
    pub fn rejects(&self, value: PolicyState) -> bool {
        matches!(
            value,
            PolicyState::Safety(SafetyState::Rejected) | PolicyState::Bounded(BoundedState::Reject)
        ) || matches!(
            (self.kind, value),
            (
                Kind::Bounded {
                    kind: BoundedKind::Eventually,
                    ..
                },
                PolicyState::Bounded(BoundedState::Open { remaining: 0 })
            )
        )
    }
    /// Decide the actual final letter repeated forever, without false extension.
    ///
    /// # Errors
    /// An incompatible state or the original accounting/cancellation stop.
    #[implements("FR-1012-AC-1")]
    pub fn terminal(
        &self,
        value: PolicyState,
        final_holds: bool,
        meter: &mut Meter,
    ) -> Result<bool, PolicyStateError> {
        if !self.owns(value) {
            return Err(PolicyStateError::Invalid);
        }
        Budget {
            meter: RefCell::new(meter),
            stopped: RefCell::new(None),
        }
        .pay(Charge::new(ChargePoint::TemporalVisit))?;
        Ok(match value {
            PolicyState::Safety(SafetyState::Carried)
            | PolicyState::Eventually(true)
            | PolicyState::Bounded(BoundedState::Accept) => true,
            PolicyState::Eventually(false) => final_holds,
            PolicyState::Safety(SafetyState::Rejected)
            | PolicyState::Bounded(BoundedState::Reject | BoundedState::Idle) => false,
            PolicyState::Bounded(BoundedState::Open { remaining: 0 }) => matches!(
                self.kind,
                Kind::Bounded {
                    kind: BoundedKind::Always,
                    ..
                }
            ),
            PolicyState::Bounded(BoundedState::Open { .. }) => final_holds,
        })
    }
    /// Compare ordered monitor vectors, admitting each actual structural or
    /// byte comparison through the original representation ledger.
    ///
    /// # Errors
    /// The original accounting or cancellation stop before a denied comparison.
    pub fn compare_states(
        left: &[Vec<u8>],
        right: &[Vec<u8>],
        meter: &mut Meter,
    ) -> Result<std::cmp::Ordering, PolicyStateError> {
        let budget = Budget {
            meter: RefCell::new(meter),
            stopped: RefCell::new(None),
        };
        for (left, right) in left.iter().zip(right) {
            budget.work(1)?;
            for (left, right) in left.iter().zip(right) {
                budget.work(1)?;
                let order = left.cmp(right);
                if order != std::cmp::Ordering::Equal {
                    return Ok(order);
                }
            }
            budget.work(1)?;
            let order = left.len().cmp(&right.len());
            if order != std::cmp::Ordering::Equal {
                return Ok(order);
            }
        }
        budget.work(1)?;
        Ok(left.len().cmp(&right.len()))
    }

    /// Copy retained policy vectors on the original representation ledger.
    ///
    /// # Errors
    /// The original accounting, cancellation or allocation stop.
    pub fn copy_states(
        monitors: &[Vec<u8>],
        meter: &mut Meter,
    ) -> Result<Vec<Vec<u8>>, PolicyStateError> {
        let budget = Budget {
            meter: RefCell::new(meter),
            stopped: RefCell::new(None),
        };
        let mut output = Vec::new();
        budget.growth(&mut output, monitors.len())?;
        for monitor in monitors {
            budget.work(1)?;
            let mut copy = Vec::new();
            budget.copy(&mut copy, monitor)?;
            output.push(copy);
        }
        Ok(output)
    }

    /// Encode the ordered vector of full canonical per-instance keys.
    ///
    /// # Errors
    /// Context/state cardinality or shape mismatch, or the original accounting,
    /// cancellation, identity-byte or allocation/encoding refusal.
    pub fn encode(
        &self,
        contexts: &[PolicyContext<'_>],
        states: &[PolicyState],
        meter: &mut Meter,
    ) -> Result<Vec<u8>, PolicyStateError> {
        let budget = Budget {
            meter: RefCell::new(meter),
            stopped: RefCell::new(None),
        };
        budget.work(1)?;
        if contexts.len() != states.len() {
            return Err(PolicyStateError::Invalid);
        }
        for state in states {
            budget.work(1)?;
            if !self.owns(*state) {
                return Err(PolicyStateError::Invalid);
            }
        }
        let mut output = Vec::new();
        budget.copy(
            &mut output,
            &u64::try_from(states.len())
                .map_err(|_| PolicyStateError::Invalid)?
                .to_le_bytes(),
        )?;
        for (context, value) in contexts.iter().zip(states) {
            let encoded = key(context, *value, self.kind, &budget)?;
            budget.copy(
                &mut output,
                &u64::try_from(encoded.len())
                    .map_err(|_| PolicyStateError::Invalid)?
                    .to_le_bytes(),
            )?;
            budget.copy(&mut output, &encoded)?;
        }
        Ok(output)
    }

    /// Encode using keys retained for this policy's individual instances.
    /// The cache slots must be bound to the same contexts in the same order
    /// for their entire lifetime.
    ///
    /// # Errors
    /// Context/state/cache cardinality or shape mismatch, or the original
    /// accounting, cancellation, identity-byte or allocation/encoding refusal.
    #[implements("FR-1011-AC-2", "FR-1012-AC-1")]
    pub fn encode_with_key_cache(
        &self,
        contexts: &[PolicyContext<'_>],
        states: &[PolicyState],
        caches: &mut [PolicyKeyCache],
        meter: &mut Meter,
    ) -> Result<Vec<u8>, PolicyStateError> {
        if !matches!(self.kind, Kind::Eventually) {
            return self.encode(contexts, states, meter);
        }
        let budget = Budget {
            meter: RefCell::new(meter),
            stopped: RefCell::new(None),
        };
        budget.work(1)?;
        if contexts.len() != states.len() || contexts.len() != caches.len() {
            return Err(PolicyStateError::Invalid);
        }
        for state in states {
            budget.work(1)?;
            if !self.owns(*state) {
                return Err(PolicyStateError::Invalid);
            }
        }
        let mut output = Vec::new();
        budget.copy(
            &mut output,
            &u64::try_from(states.len())
                .map_err(|_| PolicyStateError::Invalid)?
                .to_le_bytes(),
        )?;
        for ((context, value), cache) in contexts.iter().zip(states).zip(caches.iter_mut()) {
            let index = PolicyKeyCache::eventual_index(*value)
                .ok_or(PolicyStateError::Invalid)?;
            if cache.eventual[index].is_none() {
                let encoded = key(context, *value, self.kind, &budget)?;
                cache.retain_eventual(*value, encoded, &budget)?;
            } else {
                // The state-specific canonical key is unchanged. Charge the
                // cache lookup, while output byte copies remain fully metered.
                budget.work(1)?;
            }
            let encoded = cache.eventual[index]
                .as_deref()
                .ok_or(PolicyStateError::Invalid)?;
            budget.copy(
                &mut output,
                &u64::try_from(encoded.len())
                    .map_err(|_| PolicyStateError::Invalid)?
                    .to_le_bytes(),
            )?;
            budget.copy(&mut output, encoded)?;
        }
        Ok(output)
    }
    /// Strictly admit vector framing and every context/state; no local IDs exist.
    ///
    /// # Errors
    /// Malformed, unreachable, noncanonical or foreign state, or the original
    /// accounting, cancellation, identity-byte or allocation/encoding refusal.
    pub fn admit(
        &self,
        contexts: &[PolicyContext<'_>],
        bytes: &[u8],
        meter: &mut Meter,
    ) -> Result<Vec<PolicyState>, PolicyStateError> {
        let budget = Budget {
            meter: RefCell::new(meter),
            stopped: RefCell::new(None),
        };
        let mut input = bytes;
        if take_count(&mut input, &budget)? != contexts.len() {
            return Err(PolicyStateError::Invalid);
        }
        let mut states = Vec::new();
        for context in contexts {
            let count = take_count(&mut input, &budget)?;
            let octets = input.get(..count).ok_or(PolicyStateError::Invalid)?;
            input = input.get(count..).ok_or(PolicyStateError::Invalid)?;
            budget.work(1)?;
            if let Some(value) = cache.eventual_match(octets, &budget)? {
                budget.growth(&mut states, 1)?;
                states.push(value);
                continue;
            }
            budget.work(octets.len())?;
            let document = quire_canonical::read_with_reservation(
                octets,
                IdentityLimits::default().input_bytes,
                &mut Provision(&budget),
            );
            if let Some(error) = budget.stopped.borrow_mut().take() {
                return Err(error);
            }
            let document = document.map_err(|error| match error {
                quire_canonical::ReadError::Limit(limit) => {
                    PolicyStateError::IdentityLimit { value: limit.bound }
                }
                quire_canonical::ReadError::Allocation { requested } => {
                    PolicyStateError::Encoding(Error::Allocation { requested })
                }
                _ => PolicyStateError::Invalid,
            })?;
            let Node::Array(mut members) = document.root().node() else {
                return Err(PolicyStateError::Invalid);
            };
            let body = members.nth(2).ok_or(PolicyStateError::Invalid)?;
            let value = self.read_state(body, &budget)?;
            let expected = key(context, value, self.kind, &budget)?;
            if expected.len() != octets.len() {
                return Err(PolicyStateError::Invalid);
            }
            for (left, right) in expected.iter().zip(octets) {
                budget.work(1)?;
                if left != right {
                    return Err(PolicyStateError::Invalid);
                }
            }
            budget.growth(&mut states, 1)?;
            states.push(value);
        }
        if !input.is_empty() {
            return Err(PolicyStateError::Invalid);
        }
        Ok(states)
    }

    /// Strictly admit a vector while reusing canonical keys for this policy's
    /// individual instances. Input reads and byte comparisons are charged on
    /// every call, including cache hits.
    ///
    /// # Errors
    /// Malformed, unreachable, noncanonical or foreign state, or the original
    /// accounting, cancellation, identity-byte or allocation/encoding refusal.
    #[implements("FR-1011-AC-2", "FR-1012-AC-1")]
    pub fn admit_with_key_cache(
        &self,
        contexts: &[PolicyContext<'_>],
        bytes: &[u8],
        caches: &mut [PolicyKeyCache],
        meter: &mut Meter,
    ) -> Result<Vec<PolicyState>, PolicyStateError> {
        if !matches!(self.kind, Kind::Eventually) {
            return self.admit(contexts, bytes, meter);
        }
        let budget = Budget {
            meter: RefCell::new(meter),
            stopped: RefCell::new(None),
        };
        let mut input = bytes;
        if caches.len() != contexts.len() || take_count(&mut input, &budget)? != contexts.len() {
            return Err(PolicyStateError::Invalid);
        }
        let mut states = Vec::new();
        for (context, cache) in contexts.iter().zip(caches.iter_mut()) {
            let count = take_count(&mut input, &budget)?;
            let octets = input.get(..count).ok_or(PolicyStateError::Invalid)?;
            input = input.get(count..).ok_or(PolicyStateError::Invalid)?;
            budget.work(octets.len())?;
            let document = quire_canonical::read_with_reservation(
                octets,
                IdentityLimits::default().input_bytes,
                &mut Provision(&budget),
            );
            if let Some(error) = budget.stopped.borrow_mut().take() {
                return Err(error);
            }
            let document = document.map_err(|error| match error {
                quire_canonical::ReadError::Limit(limit) => {
                    PolicyStateError::IdentityLimit { value: limit.bound }
                }
                quire_canonical::ReadError::Allocation { requested } => {
                    PolicyStateError::Encoding(Error::Allocation { requested })
                }
                _ => PolicyStateError::Invalid,
            })?;
            let Node::Array(mut members) = document.root().node() else {
                return Err(PolicyStateError::Invalid);
            };
            let body = members.nth(2).ok_or(PolicyStateError::Invalid)?;
            let value = self.read_state(body, &budget)?;
            let index = PolicyKeyCache::eventual_index(value)
                .ok_or(PolicyStateError::Invalid)?;
            if cache.eventual[index].is_none() {
                let expected = key(context, value, self.kind, &budget)?;
                cache.retain_eventual(value, expected, &budget)?;
            } else {
                budget.work(1)?;
            }
            let expected = cache.eventual[index]
                .as_deref()
                .ok_or(PolicyStateError::Invalid)?;
            if expected.len() != octets.len() {
                return Err(PolicyStateError::Invalid);
            }
            for (left, right) in expected.iter().zip(octets) {
                budget.work(1)?;
                if left != right {
                    return Err(PolicyStateError::Invalid);
                }
            }
            budget.growth(&mut states, 1)?;
            states.push(value);
        }
        if !input.is_empty() {
            return Err(PolicyStateError::Invalid);
        }
        Ok(states)
    }
    #[implements("FR-1012-AC-1")]
    fn read_state(
        &self,
        body: NodeRef<'_>,
        budget: &Budget<'_>,
    ) -> Result<PolicyState, PolicyStateError> {
        budget.work(1)?;
        let Node::Array(mut items) = body.node() else {
            return Err(PolicyStateError::Invalid);
        };
        match (self.kind, items.next().map(|tag| tag.node())) {
            (Kind::Safety, Some(Node::String("safety"))) => {
                let Some(Node::Array(branches)) = items.next().map(|value| value.node()) else {
                    return Err(PolicyStateError::Invalid);
                };
                Ok(PolicyState::Safety(if branches.len() == 0 {
                    SafetyState::Rejected
                } else {
                    SafetyState::Carried
                }))
            }
            (Kind::Eventually, Some(Node::String("eventually-seen"))) => {
                Ok(PolicyState::Eventually(true))
            }
            (Kind::Eventually, Some(Node::String("eventually-pending"))) => {
                Ok(PolicyState::Eventually(false))
            }
            (Kind::Bounded { .. }, Some(Node::String("accept"))) => {
                Ok(PolicyState::Bounded(BoundedState::Accept))
            }
            (Kind::Bounded { .. }, Some(Node::String("reject"))) => {
                Ok(PolicyState::Bounded(BoundedState::Reject))
            }
            (Kind::Bounded { upper, .. }, Some(Node::String("bounded"))) => {
                let Some(Node::Array(mut clock)) = items.next().map(|value| value.node()) else {
                    return Err(PolicyStateError::Invalid);
                };
                let Some(Node::String(distance)) = clock.nth(1).map(|value| value.node()) else {
                    return Err(PolicyStateError::Invalid);
                };
                budget.work(distance.len())?;
                let remaining = distance
                    .parse::<u64>()
                    .map_err(|_| PolicyStateError::Invalid)?;
                if remaining > upper {
                    return Err(PolicyStateError::Invalid);
                }
                Ok(PolicyState::Bounded(BoundedState::Open { remaining }))
            }
            _ => Err(PolicyStateError::Invalid),
        }
    }
}

#[implements("FR-1012-AC-1")]
fn unbounded_eventually_atom(clause: &CheckedTemporalClause) -> Option<FormulaNodeId> {
    let FormulaNode::Unary {
        operator: UnaryTemporal::Eventually,
        interval: None,
        operand,
    } = clause
        .formula()
        .nodes()
        .get(clause.formula().root().index())?
    else {
        return None;
    };
    matches!(
        clause.formula().nodes().get(operand.index()),
        Some(FormulaNode::Holds { .. })
    )
    .then_some(*operand)
}
fn take_count(input: &mut &[u8], budget: &Budget<'_>) -> Result<usize, PolicyStateError> {
    budget.work(input.len().min(8))?;
    let (head, rest) = input.split_at_checked(8).ok_or(PolicyStateError::Invalid)?;
    let bytes: [u8; 8] = head.try_into().map_err(|_| PolicyStateError::Invalid)?;
    *input = rest;
    usize::try_from(u64::from_le_bytes(bytes)).map_err(|_| PolicyStateError::Invalid)
}
