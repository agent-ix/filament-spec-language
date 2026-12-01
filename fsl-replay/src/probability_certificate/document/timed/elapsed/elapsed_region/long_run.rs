// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent General source reconstruction under the original claim context.

mod law_cell;

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::{Integer, ObjectReference, Rational};
use fsl_eval::simulation::model::{
    ClockValuation, GuardedStep, ModelSimState, PredicateReading, ScheduledIdentity, TimedState,
    TimedSystem,
};
use fsl_semantics::check::{
    CheckedPredicate, CheckedProbabilisticClaim, ClaimActivation, ProbForm, ProbScheduler,
    Weighting,
};
use ix_trace_rs::implements;
use num_traits::ToPrimitive;

use crate::probability_certificate::document::timed::region::CheckerRegion;
use crate::probability_certificate::document::ProbabilityDocumentError;
use crate::probability_certificate::document::{
    fairness, long_run as numerical, LongRunPolicyChoice, LongRunProbabilityComponent,
};
use crate::probability_certificate::document::{reset_long_run, timed};
use crate::probability_certificate::ProbabilityKeyAdmission;
use crate::{
    ActivationPhase, ClaimClock, ClockPlace, Corner, DigitalTail, GeneralLongRunControl,
    ProbabilityProductKey, ProductAction, RegionClock, RegionKey, Schedule,
};
use crate::{
    ProbabilityCertificateLocus, ProbabilityCertificateRejection, ProbabilityCertificateRule,
};
use filament_semantic_value::fairness::FairnessGranularity;
use law_cell::{unavailable, Budget};

type Error = ProbabilityDocumentError;

/// An actual source region and one closure corner, with only live coordinates.
/// Complete native key encoding restores canonical inactive slots separately.
#[derive(Clone)]
struct Frame {
    state: ModelSimState,
    live_slots: Vec<usize>,
    region: CheckerRegion,
    corner: Vec<u64>,
    /// The current plan's extra live dimension is always last.
    commit: Option<u64>,
}

impl Frame {
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-14", "FSpec-FR-725-AC-16")]
    fn begin_free_wait(&self, caps: &[u64], budget: &mut Budget<'_>) -> Result<Self, Error> {
        if self.commit.is_some() {
            return Err(unavailable());
        }
        budget.retain(self.live_slots.len().saturating_add(1).saturating_mul(128))?;
        let mut live_caps = self
            .live_slots
            .iter()
            .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
            .collect::<Result<Vec<_>, _>>()?;
        let mut sources = (0..self.live_slots.len()).map(Some).collect::<Vec<_>>();
        let mut resets = vec![None; self.live_slots.len()];
        live_caps.push(1);
        sources.push(None);
        resets.push(Some(0));
        let (region, corner) = self
            .region
            .post_image(&self.corner, &live_caps, &sources, &resets)
            .ok_or_else(unavailable)?;
        Ok(Self {
            state: self.state.clone(),
            live_slots: self.live_slots.clone(),
            region,
            corner,
            commit: Some(0),
        })
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-14")]
    fn remove_commit(&self, caps: &[u64], budget: &mut Budget<'_>) -> Result<Self, Error> {
        if self.commit.is_none() {
            return Err(unavailable());
        }
        budget.retain(self.live_slots.len().saturating_mul(128))?;
        let live_caps = self
            .live_slots
            .iter()
            .map(|slot| caps.get(*slot).copied().ok_or_else(unavailable))
            .collect::<Result<Vec<_>, _>>()?;
        let sources = (0..self.live_slots.len()).map(Some).collect::<Vec<_>>();
        let (region, corner) = self
            .region
            .post_image(
                &self.corner,
                &live_caps,
                &sources,
                &vec![None; sources.len()],
            )
            .ok_or_else(unavailable)?;
        Ok(Self {
            state: self.state.clone(),
            live_slots: self.live_slots.clone(),
            region,
            corner,
            commit: None,
        })
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn lawful_region(
        &self,
        timed: &TimedSystem<'_, '_>,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        let point = self.physical(timed, scale, budget)?;
        let bounds = timed
            .invariants(&self.state)
            .map_err(reset_long_run::timed_stop)?;
        for bound in bounds {
            budget.work(1)?;
            if !bound.holds(point.clocks()) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A genuine primitive virtual wait; even abstract duration zero needs
    /// a positive physical wait, so urgency excludes both alternatives.
    #[implements("FR-921-AC-33", "FR-922-AC-13")]
    fn wait_successor(
        &self,
        timed: &TimedSystem<'_, '_>,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<Option<(Self, Rational)>, Error> {
        if !self.lawful_region(timed, scale, budget)?
            || timed
                .is_urgent(&self.state)
                .map_err(reset_long_run::timed_stop)?
        {
            return Ok(None);
        }
        budget.work(self.live_slots.len().saturating_add(1))?;
        let (region, corner, elapsed) = if let Some(corner) = self.region.unit_corner(&self.corner)
        {
            (
                self.region.clone(),
                corner,
                Rational::new(Integer::from(1_u64), Integer::from(scale))
                    .map_err(|_| unavailable())?,
            )
        } else if let Some(region) = self.region.successor_at_corner(&self.corner) {
            if region == self.region {
                return Ok(None);
            }
            (
                region,
                self.corner.clone(),
                Rational::from_integer(Integer::from(0_u64)),
            )
        } else {
            return Ok(None);
        };
        let target = Self {
            state: self.state.clone(),
            live_slots: self.live_slots.clone(),
            region,
            corner,
            commit: self.commit,
        };
        if target.lawful_region(timed, scale, budget)? {
            Ok(Some((target, elapsed)))
        } else {
            Ok(None)
        }
    }
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn initial(
        timed: &TimedSystem<'_, '_>,
        state: &TimedState,
        caps: &[u64],
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        if timed.places().len() != caps.len() || state.clocks().values().len() != caps.len() {
            return Err(unavailable());
        }
        let mut live_slots = Vec::new();
        let mut live_caps = Vec::new();
        let mut values = Vec::new();
        for (slot, place) in timed.places().iter().enumerate() {
            budget.work(1)?;
            if timed.live(place, state.discrete()) {
                let value = state.clocks().get(slot).ok_or_else(unavailable)?;
                if !value.is_zero() {
                    return Err(unavailable());
                }
                live_slots.push(slot);
                live_caps.push(caps[slot]);
                values.push(value.clone());
            }
        }
        budget.retain(live_slots.len().saturating_mul(192))?;
        let region =
            CheckerRegion::from_valuation(&values, &live_caps, 1).ok_or_else(unavailable)?;
        Ok(Self {
            state: state.discrete().clone(),
            corner: vec![0; live_slots.len()],
            live_slots,
            region,
            commit: None,
        })
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-14")]
    fn physical(
        &self,
        timed: &TimedSystem<'_, '_>,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<TimedState, Error> {
        budget.work(self.live_slots.len())?;
        budget.retain(
            timed
                .places()
                .len()
                .saturating_add(1)
                .saturating_mul(std::mem::size_of::<Rational>()),
        )?;
        let values = self.region.representative(scale).ok_or_else(unavailable)?;
        let mut clocks = vec![Rational::from_integer(Integer::from(0_u64)); timed.places().len()];
        for (slot, value) in self.live_slots.iter().zip(&values) {
            if !timed.live(
                timed.places().get(*slot).ok_or_else(unavailable)?,
                &self.state,
            ) {
                return Err(unavailable());
            }
            *clocks.get_mut(*slot).ok_or_else(unavailable)? = value.clone();
        }
        Ok(TimedState::new(
            self.state.clone(),
            ClockValuation::new(clocks),
        ))
    }

    /// Every actual operation, including a data/clock no-op, samples P again.
    /// Waiting/accounting/draw stages call no observation reader.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-19")]
    fn observe(
        &self,
        timed: &TimedSystem<'_, '_>,
        predicate: &CheckedPredicate,
        binding: Option<&ObjectReference>,
        active: bool,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<bool, Error> {
        if !active {
            return Ok(false);
        }
        budget.work(1)?;
        let point = self.physical(timed, scale, budget)?;
        let readings = timed
            .claim_readings(&point, &[(predicate, binding)])
            .map_err(|stop| Error::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop))))?;
        let [reading] = readings.as_slice() else {
            return Err(unavailable());
        };
        match reading.at(point.clocks()) {
            PredicateReading::True => Ok(true),
            PredicateReading::False => Ok(false),
            PredicateReading::Undefined { cause, .. } => Err(Error::UndefinedPredicate(cause)),
            PredicateReading::Refused(outcome) => Err(Error::Build(Box::new(
                crate::ExactProbBuildIssue::Predicate(outcome),
            ))),
        }
    }

    /// The source owns both the place identities and the live reindex map.
    /// All old-coordinate selections are completed before reset overrides.
    #[implements("FR-921-AC-33", "FR-922-AC-14", "FSpec-FR-725-AC-19")]
    fn post(
        &self,
        timed: &TimedSystem<'_, '_>,
        step: &GuardedStep,
        caps: &[u64],
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<Self, Error> {
        if caps.len() != timed.places().len() {
            return Err(unavailable());
        }
        budget.retain(caps.len().saturating_mul(128))?;
        let positions = self
            .live_slots
            .iter()
            .enumerate()
            .map(|(index, slot)| (*slot, index))
            .collect::<BTreeMap<_, _>>();
        let mut carried = BTreeMap::new();
        for (to, from) in step.carries() {
            budget.work(1)?;
            if carried.insert(*to, *from).is_some() {
                return Err(unavailable());
            }
        }
        let mut written = BTreeMap::new();
        for (slot, value) in step.resets() {
            budget.work(1)?;
            let value = budget
                .ticks(value, scale)?
                .as_big()
                .to_u64()
                .ok_or_else(unavailable)?;
            written.insert(*slot, value);
        }
        let mut live_slots = Vec::new();
        let mut live_caps = Vec::new();
        let mut sources = Vec::new();
        let mut resets = Vec::new();
        for (slot, place) in timed.places().iter().enumerate() {
            budget.work(1)?;
            if !timed.live(place, step.post()) {
                continue;
            }
            let old_slot = carried.get(&slot).copied().unwrap_or(slot);
            sources.push(positions.get(&old_slot).copied());
            resets.push(written.get(&slot).copied());
            live_slots.push(slot);
            live_caps.push(caps[slot]);
        }
        let (region, corner) = self
            .region
            .post_image(&self.corner, &live_caps, &sources, &resets)
            .ok_or_else(unavailable)?;
        Ok(Self {
            state: step.post().clone(),
            live_slots,
            region,
            corner,
            commit: None,
        })
    }

    /// Encode through the existing complete-key owner, with original bindings
    /// and instance phase; a clock discovery index never becomes an identity.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-14")]
    fn key(
        &self,
        timed: &TimedSystem<'_, '_>,
        caps: &[u64],
        scale: u64,
        binding: Option<&ObjectReference>,
        activation: Option<(&ObjectReference, ActivationPhase)>,
        control: &GeneralLongRunControl,
        pending: Option<&[u8]>,
        tail: DigitalTail,
        budget: &mut Budget<'_>,
    ) -> Result<ProbabilityProductKey, Error> {
        use crate::probability_certificate::ProbabilityKeyAdmission;
        if caps.len() != timed.places().len() {
            return Err(unavailable());
        }
        budget.work(caps.len())?;
        budget.retain(caps.len().saturating_mul(1024))?;
        let discrete = {
            let mut admission = ProbabilityKeyAdmission::new(
                budget.meter,
                budget.storage,
                budget.limits.storage_bytes,
                budget.cancel,
            );
            let bytes = timed
                .system()
                .state_key_bytes_with_budget(
                    &self.state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?;
            serde_json::from_slice(&bytes).map_err(|_| Error::Malformed)?
        };
        let mut clock_rows = Vec::with_capacity(caps.len());
        let mut corner_rows = Vec::with_capacity(
            caps.len()
                .saturating_add(usize::from(self.commit.is_some())),
        );
        let mut identities = BTreeSet::new();
        let places = self.region.places();
        for (slot, source_place) in timed.places().iter().enumerate() {
            let identity = timed.clock_place_identity(slot).ok_or_else(unavailable)?;
            if !identities.insert(identity.clone()) {
                return Err(unavailable());
            }
            let identity = serde_json::from_str(&identity).map_err(|_| Error::Malformed)?;
            let (place, corner) = if timed.live(source_place, &self.state) {
                let index = self
                    .live_slots
                    .binary_search(&slot)
                    .map_err(|_| unavailable())?;
                (
                    *places.get(index).ok_or_else(unavailable)?,
                    *self.corner.get(index).ok_or_else(unavailable)?,
                )
            } else {
                (ClockPlace::Integer(0), 0)
            };
            clock_rows.push(RegionClock {
                identity,
                cap: caps[slot],
                place,
            });
            corner_rows.push(corner);
        }
        let claim_clocks = match self.commit {
            None => Vec::new(),
            Some(bound) => {
                let index = self.live_slots.len();
                corner_rows.push(*self.corner.get(index).ok_or_else(unavailable)?);
                vec![ClaimClock::Commit {
                    bound,
                    place: *places.get(index).ok_or_else(unavailable)?,
                }]
            }
        };
        let binding = binding
            .map(|reference| {
                let bytes = fsl_eval::simulation::model::reference_canonical_text(reference)
                    .map_err(|_| unavailable())?;
                serde_json::from_str(&bytes).map_err(|_| Error::Malformed)
            })
            .transpose()?;
        let key = RegionKey {
            binding,
            discrete,
            unit: serde_json::to_value((
                "declared",
                fsl_foundation::node_wire::NodeId(timed.source().unit_node.clone()),
            ))
            .map_err(|_| Error::Malformed)?,
            scale,
            clocks: clock_rows,
            claim_clocks,
            tail,
            monitor: None,
            accumulator: None,
            pending: None,
            corner: Some(Corner {
                coordinates: corner_rows,
                ticks_per_unit: 1,
            }),
        };
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let mut key = key
            .encode_general_with_budget(control, pending, identity, &mut admission, budget.cancel)
            .map_err(|error| admission.refusal(error))?;
        if let Some((instance, phase)) = activation {
            key = key
                .with_activation_with_budget(
                    instance,
                    phase,
                    identity,
                    &mut admission,
                    budget.cancel,
                )
                .map_err(|error| admission.refusal(error))?;
        }
        budget.retain(key.as_bytes().len().saturating_mul(4))?;
        Ok(key)
    }
}

#[derive(Clone)]
struct PhysicalDraw {
    probability: Rational,
    pending: Vec<u8>,
    posts: Vec<GuardedStep>,
}

#[derive(Clone)]
struct PhysicalChoice {
    schedule: Schedule,
    identity: ScheduledIdentity,
    draws: Vec<PhysicalDraw>,
}

#[derive(Clone)]
enum Payload {
    None,
    Fire(PhysicalChoice),
    Operation {
        identity: ScheduledIdentity,
        posts: Vec<GuardedStep>,
    },
}

#[derive(Clone)]
struct SourceAction {
    choice: ProductAction,
    successors: Vec<(ProbabilityProductKey, Rational)>,
    elapsed: Rational,
    /// Only physical post edges take operations. Dispatch/draw identities do not.
    taken: Option<ScheduledIdentity>,
    observed: bool,
}

#[derive(Clone)]
struct SourceNode {
    frame: Frame,
    control: GeneralLongRunControl,
    binding: Option<ObjectReference>,
    pending: Option<Vec<u8>>,
    tail: DigitalTail,
    payload: Payload,
    actions: Vec<SourceAction>,
}

/// The independent graph remains private to Replay. A completed source graph
/// is required before any document row or component can establish a bound.
pub(super) struct SourceGraph {
    nodes: BTreeMap<ProbabilityProductKey, SourceNode>,
    roots: Vec<(u32, ProbabilityProductKey, Option<ObjectReference>)>,
    edges: usize,
    pending_nodes: VecDeque<ProbabilityProductKey>,
    #[cfg(test)]
    key_attempts: usize,
    #[cfg(test)]
    last_key_bytes: usize,
    #[cfg(test)]
    max_key_bytes: usize,
}

struct AcceptingComponent {
    keys: BTreeSet<ProbabilityProductKey>,
}

impl SourceGraph {
    /// Source enabledness is rederived on every actual region visited during
    /// waiting as well as at actual positions; dispatch is never a taken step.
    #[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    fn accepting_components(
        &self,
        timed: &TimedSystem<'_, '_>,
        claim: &CheckedProbabilisticClaim,
        scale: u64,
        budget: &mut Budget<'_>,
    ) -> Result<Vec<AcceptingComponent>, Error> {
        let keys = self.nodes.keys().collect::<Vec<_>>();
        budget.retain(
            keys.len()
                .saturating_mul(256)
                .saturating_add(self.edges.saturating_mul(32)),
        )?;
        let positions = keys
            .iter()
            .enumerate()
            .map(|(index, key)| (*key, index))
            .collect::<BTreeMap<_, _>>();
        let mut nodes = Vec::with_capacity(keys.len());
        for key in &keys {
            budget.work(1)?;
            let node = self.nodes.get(*key).ok_or_else(unavailable)?;
            let choices = physical_choices(&node.frame, timed, scale, budget)?;
            let mut enabled = Vec::new();
            for choice in choices {
                if claim
                    .fairness
                    .iter()
                    .any(|constraint| constraint.granularity() == FairnessGranularity::Each)
                    && Schedule::of(timed.system(), &choice.identity).map_err(|_| unavailable())?
                        != choice.schedule
                {
                    // A source selector must be authenticated, not merged into
                    // another per-instance identity for fairness.
                    return Err(unavailable());
                }
                if !enabled.contains(&choice.identity) {
                    enabled.push(choice.identity);
                }
            }
            let mut actions = Vec::new();
            for action in &node.actions {
                let mut successors = Vec::new();
                for (target, probability) in &action.successors {
                    budget.work(1)?;
                    if probability > &Rational::from_integer(Integer::from(0_u64)) {
                        successors.push(*positions.get(target).ok_or_else(unavailable)?);
                    }
                }
                actions.push(fairness::FairGraphAction {
                    identity: action.taken.clone(),
                    successors,
                });
            }
            nodes.push(fairness::FairGraphState { actions, enabled });
        }
        let mut obligations = Vec::new();
        for constraint in &claim.fairness {
            budget.work(1)?;
            let operation = constraint.operation();
            let operation = timed
                .system()
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or_else(unavailable)?
                .to_owned();
            if constraint.granularity() == FairnessGranularity::Whole {
                obligations.push(fairness::FairObligation {
                    operation,
                    kind: constraint.kind(),
                    whole: true,
                    identity: None,
                });
            } else {
                let mut identities = Vec::new();
                for node in &nodes {
                    for identity in &node.enabled {
                        budget.work(1)?;
                        if identity.operation == operation && !identities.contains(identity) {
                            identities.push(identity.clone());
                        }
                    }
                }
                for identity in identities {
                    obligations.push(fairness::FairObligation {
                        operation: operation.clone(),
                        kind: constraint.kind(),
                        whole: false,
                        identity: Some(identity),
                    });
                }
            }
        }
        let candidates = fairness::reconstructed_components(
            &nodes,
            &obligations,
            (0..keys.len()).collect(),
            budget.limits,
            budget.cancel,
            budget.meter,
            budget.storage,
        )?;
        let mut accepting = Vec::new();
        for candidate in candidates {
            let mut elapsed = false;
            let mut observed = false;
            for state in &candidate {
                let node = self.nodes.get(keys[*state]).ok_or_else(unavailable)?;
                for action in &node.actions {
                    budget.work(1)?;
                    if action.successors.iter().all(|(target, _)| {
                        positions
                            .get(target)
                            .is_some_and(|target| candidate.contains(target))
                    }) {
                        elapsed |= action.elapsed > Rational::from_integer(Integer::from(0_u64));
                        observed |= action.observed;
                    }
                }
            }
            if elapsed && observed {
                accepting.push(AcceptingComponent {
                    keys: candidate
                        .into_iter()
                        .map(|index| (*keys[index]).clone())
                        .collect(),
                });
            }
        }
        accepting.sort_by(|left, right| left.keys.first().cmp(&right.keys.first()));
        Ok(accepting)
    }

    /// Derive this delta controller's OWN positive rate before any geometric
    /// error is selected. The cover uses every internal source action.
    #[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    fn controller_rate(
        &self,
        component: &AcceptingComponent,
        delta: &Rational,
        budget: &mut Budget<'_>,
    ) -> Result<Rational, Error> {
        let mut most_actions = 0;
        let mut least_branch = Rational::from_integer(Integer::from(1_u64));
        let mut least_elapsed: Option<Rational> = None;
        for key in &component.keys {
            let node = self.nodes.get(key).ok_or_else(unavailable)?;
            let mut count = 0;
            for action in &node.actions {
                budget.work(1)?;
                if !action
                    .successors
                    .iter()
                    .all(|(target, _)| component.keys.contains(target))
                {
                    continue;
                }
                count += 1;
                for (_, probability) in &action.successors {
                    if probability <= &Rational::from_integer(Integer::from(0_u64)) {
                        return Err(unavailable());
                    }
                    least_branch = least_branch.min(probability.clone());
                }
                if action.elapsed > Rational::from_integer(Integer::from(0_u64)) {
                    least_elapsed = Some(least_elapsed.map_or(action.elapsed.clone(), |value| {
                        value.min(action.elapsed.clone())
                    }));
                }
            }
            if count == 0 {
                return Err(unavailable());
            }
            most_actions = most_actions.max(count);
        }
        numerical::approximation_rate_bound(
            component.keys.len(),
            most_actions,
            &least_branch,
            &least_elapsed.ok_or_else(unavailable)?,
            delta,
            budget.limits,
            budget.cancel,
            budget.meter,
        )
    }

    /// Verify all internal source actions, then the selected tight core and
    /// every recurrent denominator. Fairness/observations belong to the cover.
    #[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    fn check_core(
        &self,
        component: &AcceptingComponent,
        offered: &LongRunProbabilityComponent,
        minimum: bool,
        budget: &mut Budget<'_>,
    ) -> Result<Option<ProbabilityCertificateRejection>, Error> {
        let first = component.keys.first().ok_or_else(unavailable)?;
        let fail = |state: &ProbabilityProductKey| {
            Some(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::InequalityFails,
                at: ProbabilityCertificateLocus::ProductState(state.clone()),
            })
        };
        if !component
            .keys
            .iter()
            .eq(offered.bias.iter().map(|row| &row.state))
        {
            return Err(Error::MalformedMember("components"));
        }
        let policy = offered
            .policy
            .as_deref()
            .ok_or(Error::MissingMember("policy"))?;
        if !component
            .keys
            .iter()
            .eq(policy.iter().map(|row| &row.state))
        {
            return Err(Error::MalformedMember("policy"));
        }
        if offered.gain != offered.value
            || offered.bias.first().is_none_or(|row| !row.value.is_zero())
        {
            return Ok(fail(first));
        }
        let keys = component.keys.iter().collect::<Vec<_>>();
        budget.retain(keys.len().saturating_mul(256))?;
        let positions = keys
            .iter()
            .enumerate()
            .map(|(index, key)| (*key, index))
            .collect::<BTreeMap<_, _>>();
        let bias = offered
            .bias
            .iter()
            .map(|row| (&row.state, &row.value))
            .collect::<BTreeMap<_, _>>();
        let mut chain = Vec::new();
        let mut elapsed = Vec::new();
        for (key, row) in keys.iter().zip(policy) {
            budget.work(1)?;
            let node = self.nodes.get(*key).ok_or_else(unavailable)?;
            let LongRunPolicyChoice::Deterministic(selected) = &row.choice else {
                return Err(Error::MalformedMember("policy"));
            };
            let mut chosen = None;
            for action in &node.actions {
                if !action
                    .successors
                    .iter()
                    .all(|(target, _)| component.keys.contains(target))
                {
                    continue;
                }
                let indicator =
                    Rational::from_integer(Integer::from(u64::from(node.control.held())));
                let centered = crate::probability_certificate::document::arithmetic(
                    filament_exact::RationalArithmetic::Subtract(&indicator, &offered.value),
                    budget.meter,
                    budget.cancel,
                )?;
                let mut next = crate::probability_certificate::document::arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&action.elapsed, &centered),
                    budget.meter,
                    budget.cancel,
                )?;
                for (target, probability) in &action.successors {
                    budget.work(1)?;
                    let target = *bias.get(target).ok_or_else(unavailable)?;
                    let weighted = crate::probability_certificate::document::arithmetic(
                        filament_exact::RationalArithmetic::Multiply(probability, target),
                        budget.meter,
                        budget.cancel,
                    )?;
                    crate::probability_certificate::document::check_scalar(
                        &weighted,
                        budget.limits,
                    )?;
                    next = crate::probability_certificate::document::arithmetic(
                        filament_exact::RationalArithmetic::Add(&next, &weighted),
                        budget.meter,
                        budget.cancel,
                    )?;
                    crate::probability_certificate::document::check_scalar(&next, budget.limits)?;
                }
                let own = *bias.get(*key).ok_or_else(unavailable)?;
                if if minimum { &next < own } else { &next > own } {
                    return Ok(fail(key));
                }
                if &action.choice == selected {
                    if &next != own {
                        return Ok(fail(key));
                    }
                    chosen = Some(action);
                }
            }
            let chosen = chosen.ok_or(Error::MalformedMember("policy"))?;
            chain.push(
                chosen
                    .successors
                    .iter()
                    .map(|(target, probability)| {
                        Ok((
                            *positions.get(target).ok_or_else(unavailable)?,
                            probability.clone(),
                        ))
                    })
                    .collect::<Result<Vec<_>, Error>>()?,
            );
            elapsed.push(chosen.elapsed.clone());
        }
        if !numerical::positive_core_elapsed(
            &chain,
            &elapsed,
            budget.limits,
            budget.cancel,
            budget.meter,
            budget.storage,
        )? {
            return Ok(fail(first));
        }
        Ok(None)
    }
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-14")]
    fn admit(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        caps: &[u64],
        scale: u64,
        node: SourceNode,
        budget: &mut Budget<'_>,
    ) -> Result<ProbabilityProductKey, Error> {
        #[cfg(test)]
        {
            self.key_attempts = self.key_attempts.saturating_add(1);
        }
        let result = node.frame.key(
            timed,
            caps,
            scale,
            node.binding.as_ref(),
            None,
            &node.control,
            node.pending.as_deref(),
            node.tail,
            budget,
        );
        #[cfg(test)]
        if result.is_err() {
            let (stage, reference_bytes) = match &node.control {
                GeneralLongRunControl::Ready { .. } => ("ready", None),
                GeneralLongRunControl::Free { ready, .. } => ("free", Some(ready.as_bytes().len())),
                GeneralLongRunControl::Given { ready, .. } => {
                    ("given", Some(ready.as_bytes().len()))
                }
                GeneralLongRunControl::Fire { ready, .. } => ("fire", Some(ready.as_bytes().len())),
                GeneralLongRunControl::Wait { fire, .. } => ("wait", Some(fire.as_bytes().len())),
                GeneralLongRunControl::Tied { fire, .. } => ("tied", Some(fire.as_bytes().len())),
                GeneralLongRunControl::Operation { physical_pre, .. } => {
                    ("operation", Some(physical_pre.as_bytes().len()))
                }
            };
            eprintln!("Replay General key failure: attempts={} states={} edges={} stage={} current_key_bytes=unavailable last_key_bytes={} max_key_bytes={} reference_bytes={:?} pending_bytes={}",
                self.key_attempts, self.nodes.len(), self.edges, stage, self.last_key_bytes, self.max_key_bytes,
                reference_bytes, node.pending.as_ref().map_or(0, Vec::len));
        }
        let key = result?;
        #[cfg(test)]
        {
            self.last_key_bytes = key.as_bytes().len();
            self.max_key_bytes = self.max_key_bytes.max(key.as_bytes().len());
        }
        if self.nodes.contains_key(&key) {
            return Ok(key);
        }
        let count = self
            .nodes
            .len()
            .checked_add(1)
            .ok_or(Error::KeySizeOverflow)?;
        if count > budget.limits.states {
            return Err(crate::probability_certificate::document::exceeded(
                crate::probability_certificate::document::ProbabilityDocumentLimit::States,
                u64::try_from(budget.limits.states).unwrap_or(u64::MAX),
                u64::try_from(count).unwrap_or(u64::MAX),
            ));
        }
        budget.retain(
            key.as_bytes()
                .len()
                .saturating_mul(3)
                .saturating_add(std::mem::size_of::<SourceNode>())
                .saturating_add(node.frame.live_slots.len().saturating_mul(192)),
        )?;
        self.nodes.insert(key.clone(), node);
        self.pending_nodes.push_back(key.clone());
        Ok(key)
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn action(
        &mut self,
        key: &ProbabilityProductKey,
        action: SourceAction,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        if let Some(previous) = self
            .nodes
            .get(key)
            .ok_or_else(unavailable)?
            .actions
            .iter()
            .find(|old| old.choice == action.choice)
        {
            if previous.successors == action.successors
                && previous.elapsed == action.elapsed
                && previous.taken == action.taken
                && previous.observed == action.observed
            {
                return Ok(());
            }
            return Err(unavailable());
        }
        self.edges = self
            .edges
            .checked_add(action.successors.len())
            .ok_or(Error::KeySizeOverflow)?;
        if self.edges > budget.limits.edges {
            return Err(crate::probability_certificate::document::exceeded(
                crate::probability_certificate::document::ProbabilityDocumentLimit::Edges,
                u64::try_from(budget.limits.edges).unwrap_or(u64::MAX),
                u64::try_from(self.edges).unwrap_or(u64::MAX),
            ));
        }
        budget.work(action.successors.len())?;
        budget.retain(
            action
                .successors
                .iter()
                .map(|(key, _)| key.as_bytes().len().saturating_add(128))
                .sum::<usize>()
                .saturating_add(std::mem::size_of::<SourceAction>()),
        )?;
        self.nodes
            .get_mut(key)
            .ok_or_else(unavailable)?
            .actions
            .push(action);
        Ok(())
    }

    fn deterministic(
        &mut self,
        key: &ProbabilityProductKey,
        choice: ProductAction,
        target: ProbabilityProductKey,
        elapsed: Rational,
        taken: Option<ScheduledIdentity>,
        observed: bool,
        budget: &mut Budget<'_>,
    ) -> Result<(), Error> {
        self.action(
            key,
            SourceAction {
                choice,
                successors: vec![(target, Rational::from_integer(Integer::from(1_u64)))],
                elapsed,
                taken,
                observed,
            },
            budget,
        )
    }
}

/// The Every/free source lane. Other original source lanes are retained for
/// subsequent construction; this function never reauthors their claim as Origin.
#[implements(
    "FR-921-AC-33",
    "FR-196-AC-30",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-19"
)]
fn enumerate_every_free(
    timed_system: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    scale: u64,
    caps: &[u64],
    budget: &mut Budget<'_>,
) -> Result<SourceGraph, Error> {
    let ProbForm::LongRunFraction {
        predicate,
        weight: Some(Weighting::Delay),
        ..
    } = &claim.form
    else {
        return Err(Error::ObjectiveMismatch);
    };
    if !matches!(claim.scheduler, ProbScheduler::Every)
        || !matches!(claim.activation, ClaimActivation::Origin)
        || timed::admission::delays_of(timed_system.system(), claim)?
            != fsl_eval::simulation::model::DelayClass::Free
    {
        return Err(unavailable());
    }
    if scale == 0 || caps.len() != timed_system.places().len() {
        return Err(unavailable());
    }
    if timed_system.is_free_delay()
        || timed_system.tick_period().is_some()
        || timed_system.source().source != fsl_semantics::check::TimeSourceKind::Dense
    {
        return Err(unavailable());
    }
    let bindings = match &claim.over {
        None => vec![None],
        Some(over) => {
            let filament_exact::ValueType::Reference(object) = &over.value_type else {
                return Err(
                    crate::probability_certificate::ExactProbabilityGraphError::UnsupportedBinding
                        .into(),
                );
            };
            let instances = timed_system
                .system()
                .claim_instances(&over.value_type)
                .map_err(|error| match error {
                    fsl_eval::simulation::model::NoClaimInstances::NotSimulated(error) => {
                        crate::probability_certificate::instance_graph_error(error)
                    }
                    fsl_eval::simulation::model::NoClaimInstances::NoInitialState => {
                        crate::probability_certificate::ExactProbabilityGraphError::NoInitialState
                    }
                    fsl_eval::simulation::model::NoClaimInstances::NoInstance => {
                        crate::probability_certificate::ExactProbabilityGraphError::NoInstance
                    }
                })?;
            budget.retain(instances.as_slice().len().saturating_mul(256))?;
            let mut bindings = Vec::new();
            for instance in instances.as_slice() {
                budget.work(1)?;
                bindings.push(Some(timed_system.system().written_reference(object.clone(), instance).map_err(|_| crate::probability_certificate::ExactProbabilityGraphError::ExpansionRefused)?));
            }
            bindings
        }
    };
    let mut graph = SourceGraph {
        nodes: BTreeMap::new(),
        roots: Vec::new(),
        edges: 0,
        pending_nodes: VecDeque::new(),
        #[cfg(test)]
        key_attempts: 0,
        #[cfg(test)]
        last_key_bytes: 0,
        #[cfg(test)]
        max_key_bytes: 0,
    };
    for (position, initial) in timed_system.initial().into_iter().enumerate() {
        for binding in &bindings {
            let frame = Frame::initial(timed_system, &initial, caps, budget)?;
            if !frame.lawful_region(timed_system, scale, budget)? {
                return Err(unavailable());
            }
            let held = frame.observe(
                timed_system,
                predicate,
                binding.as_ref(),
                true,
                scale,
                budget,
            )?;
            let key = graph.admit(
                timed_system,
                caps,
                scale,
                SourceNode {
                    frame,
                    control: GeneralLongRunControl::Ready { held },
                    binding: binding.clone(),
                    pending: None,
                    tail: DigitalTail::Running,
                    payload: Payload::None,
                    actions: Vec::new(),
                },
                budget,
            )?;
            budget.retain(key.as_bytes().len().saturating_add(256))?;
            graph.roots.push((
                u32::try_from(position).map_err(|_| Error::KeySizeOverflow)?,
                key,
                binding.clone(),
            ));
        }
    }
    if graph.roots.is_empty() {
        return Err(
            crate::probability_certificate::ExactProbabilityGraphError::NoInitialState.into(),
        );
    }
    while let Some(key) = graph.pending_nodes.pop_front() {
        budget.work(1)?;
        budget.retain(
            key.as_bytes()
                .len()
                .saturating_mul(4)
                .saturating_add(std::mem::size_of::<SourceNode>()),
        )?;
        let current = graph.nodes.get(&key).ok_or_else(unavailable)?.clone();
        let held = current.control.held();
        let zero = Rational::from_integer(Integer::from(0_u64));
        match &current.control {
            GeneralLongRunControl::Ready { .. } => {
                let waiting = current.frame.begin_free_wait(caps, budget)?;
                let target = graph.admit(
                    timed_system,
                    caps,
                    scale,
                    SourceNode {
                        frame: waiting,
                        control: GeneralLongRunControl::Free {
                            held,
                            ready: key.clone(),
                        },
                        binding: current.binding.clone(),
                        pending: None,
                        tail: if current.tail == DigitalTail::Running {
                            DigitalTail::Running
                        } else {
                            DigitalTail::IdleDelayed
                        },
                        payload: Payload::None,
                        actions: Vec::new(),
                    },
                    budget,
                )?;
                // Starting a plan is not a positive physical delay, including
                // a plan for an already selected idle continuation.
                let choice = ProductAction::PostState(target.clone());
                graph.deterministic(&key, choice, target, zero.clone(), None, false, budget)?;
                if current.tail == DigitalTail::Running
                    && timed_system
                        .is_quiescent(&current.frame.state)
                        .map_err(reset_long_run::timed_stop)?
                {
                    let target = graph.admit(
                        timed_system,
                        caps,
                        scale,
                        SourceNode {
                            frame: current.frame.clone(),
                            control: current.control.clone(),
                            binding: current.binding.clone(),
                            pending: None,
                            tail: DigitalTail::IdleReady,
                            payload: Payload::None,
                            actions: Vec::new(),
                        },
                        budget,
                    )?;
                    graph.deterministic(
                        &key,
                        ProductAction::EnterIdleTail,
                        target,
                        zero,
                        None,
                        false,
                        budget,
                    )?;
                }
            }
            GeneralLongRunControl::Free { ready, .. } => {
                if let Some((frame, elapsed)) =
                    current.frame.wait_successor(timed_system, scale, budget)?
                {
                    let target = graph.admit(
                        timed_system,
                        caps,
                        scale,
                        SourceNode {
                            frame,
                            control: current.control.clone(),
                            binding: current.binding.clone(),
                            pending: None,
                            tail: current.tail,
                            payload: Payload::None,
                            actions: Vec::new(),
                        },
                        budget,
                    )?;
                    let choice = if elapsed.is_zero() {
                        ProductAction::PostState(target.clone())
                    } else if current.tail == DigitalTail::Running {
                        ProductAction::UnitDelay
                    } else {
                        ProductAction::IdleDelay
                    };
                    graph.deterministic(&key, choice, target, elapsed, None, false, budget)?;
                }
                if current.tail == DigitalTail::Running
                    && timed_system
                        .is_quiescent(&current.frame.state)
                        .map_err(reset_long_run::timed_stop)?
                {
                    // The wait has made no new position. Selecting the idle
                    // continuation preserves its ORIGINAL Ready and COMMIT;
                    // its first stutter may use that already-positive wait.
                    let target = graph.admit(
                        timed_system,
                        caps,
                        scale,
                        SourceNode {
                            frame: current.frame.clone(),
                            control: current.control.clone(),
                            binding: current.binding.clone(),
                            pending: None,
                            tail: DigitalTail::IdleDelayed,
                            payload: Payload::None,
                            actions: Vec::new(),
                        },
                        budget,
                    )?;
                    graph.deterministic(
                        &key,
                        ProductAction::EnterIdleTail,
                        target,
                        zero.clone(),
                        None,
                        false,
                        budget,
                    )?;
                }
                if current.tail == DigitalTail::IdleDelayed {
                    if current.frame.region.places().last() == Some(&ClockPlace::Saturated) {
                        let frame = current.frame.remove_commit(caps, budget)?;
                        let held = frame.observe(
                            timed_system,
                            predicate,
                            current.binding.as_ref(),
                            true,
                            scale,
                            budget,
                        )?;
                        let target = graph.admit(
                            timed_system,
                            caps,
                            scale,
                            SourceNode {
                                frame,
                                control: GeneralLongRunControl::Ready { held },
                                binding: current.binding.clone(),
                                pending: None,
                                tail: DigitalTail::IdleReady,
                                payload: Payload::None,
                                actions: Vec::new(),
                            },
                            budget,
                        )?;
                        graph.deterministic(
                            &key,
                            ProductAction::IdleObserve,
                            target,
                            zero,
                            None,
                            true,
                            budget,
                        )?;
                    }
                } else {
                    for choice in physical_choices(&current.frame, timed_system, scale, budget)? {
                        let target = graph.admit(
                            timed_system,
                            caps,
                            scale,
                            SourceNode {
                                frame: current.frame.clone(),
                                control: GeneralLongRunControl::Fire {
                                    held,
                                    ready: ready.clone(),
                                    given: Vec::new(),
                                    tie: vec![choice.schedule.clone()],
                                },
                                binding: current.binding.clone(),
                                pending: None,
                                tail: DigitalTail::Running,
                                payload: Payload::Fire(choice),
                                actions: Vec::new(),
                            },
                            budget,
                        )?;
                        graph.deterministic(
                            &key,
                            ProductAction::PostState(target.clone()),
                            target,
                            zero.clone(),
                            None,
                            false,
                            budget,
                        )?;
                    }
                }
            }
            GeneralLongRunControl::Fire { .. } => {
                let Payload::Fire(choice) = current.payload else {
                    return Err(unavailable());
                };
                let mut successors = Vec::new();
                for draw in choice.draws {
                    let target = graph.admit(
                        timed_system,
                        caps,
                        scale,
                        SourceNode {
                            frame: current.frame.clone(),
                            control: GeneralLongRunControl::Operation {
                                held,
                                physical_pre: key.clone(),
                                identity: Box::new(choice.schedule.clone()),
                            },
                            binding: current.binding.clone(),
                            pending: Some(draw.pending),
                            tail: DigitalTail::Running,
                            payload: Payload::Operation {
                                identity: choice.identity.clone(),
                                posts: draw.posts,
                            },
                            actions: Vec::new(),
                        },
                        budget,
                    )?;
                    successors.push((target, draw.probability));
                }
                successors.sort_by(|left, right| left.0.cmp(&right.0));
                graph.action(
                    &key,
                    SourceAction {
                        choice: ProductAction::Identity(choice.schedule),
                        successors,
                        elapsed: zero,
                        taken: None,
                        observed: false,
                    },
                    budget,
                )?;
            }
            GeneralLongRunControl::Operation { .. } => {
                let Payload::Operation { identity, posts } = current.payload else {
                    return Err(unavailable());
                };
                for step in posts {
                    let frame = current
                        .frame
                        .post(timed_system, &step, caps, scale, budget)?;
                    if !frame.lawful_region(timed_system, scale, budget)? {
                        return Err(unavailable());
                    }
                    let held = frame.observe(
                        timed_system,
                        predicate,
                        current.binding.as_ref(),
                        true,
                        scale,
                        budget,
                    )?;
                    let target = graph.admit(
                        timed_system,
                        caps,
                        scale,
                        SourceNode {
                            frame,
                            control: GeneralLongRunControl::Ready { held },
                            binding: current.binding.clone(),
                            pending: None,
                            tail: DigitalTail::Running,
                            payload: Payload::None,
                            actions: Vec::new(),
                        },
                        budget,
                    )?;
                    graph.deterministic(
                        &key,
                        ProductAction::PostState(target.clone()),
                        target,
                        zero.clone(),
                        Some(identity.clone()),
                        true,
                        budget,
                    )?;
                }
            }
            GeneralLongRunControl::Given { .. }
            | GeneralLongRunControl::Wait { .. }
            | GeneralLongRunControl::Tied { .. } => return Err(unavailable()),
        }
    }
    Ok(graph)
}

#[implements("FR-921-AC-33", "FSpec-FR-725-AC-14")]
fn discrete_key(
    timed: &TimedSystem<'_, '_>,
    state: &ModelSimState,
    budget: &mut Budget<'_>,
) -> Result<Vec<u8>, Error> {
    let mut admission = ProbabilityKeyAdmission::new(
        budget.meter,
        budget.storage,
        budget.limits.storage_bytes,
        budget.cancel,
    );
    timed
        .system()
        .state_key_bytes_with_budget(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admission,
            budget.cancel,
        )
        .map_err(|error| admission.refusal(error))
}

/// Complete positive current argument draws and every feasible physical post
/// on the ACTUAL ordinary region, including qualified clock selectors.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn physical_choices(
    frame: &Frame,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<Vec<PhysicalChoice>, Error> {
    let expansion = timed
        .guarded_expansion(&frame.state)
        .map_err(reset_long_run::timed_stop)?;
    if let Some(finding) = expansion.undefined {
        return Err(reset_long_run::timed_stop(timed.undefined_stop(finding)));
    }
    if let Some(finding) = expansion.refused {
        return Err(reset_long_run::refused_finding(&finding, budget.cancel));
    }
    let actions = {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        timed
            .actions_with_budget(
                &frame.state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                budget.cancel,
            )
            .map_err(|error| admission.expansion_refusal(error))?
            .map_err(|_| Error::Build(Box::new(crate::ExactProbBuildIssue::UndecidedSuccessor)))?
    };
    let point = frame.physical(timed, scale, budget)?;
    let steps = timed.steps(&point).map_err(reset_long_run::timed_stop)?;
    budget.retain(steps.len().saturating_mul(384))?;
    let mut keyed_steps = Vec::with_capacity(steps.len());
    for (step, post) in steps {
        keyed_steps.push((step, discrete_key(timed, post.discrete(), budget)?));
    }
    let mut result = Vec::new();
    for action in actions {
        let scheduled = reset_long_run::scheduled_identities_with_budget(
            timed.system(),
            &action,
            &expansion.steps,
            budget.limits,
            budget.cancel,
            budget.meter,
            budget.storage,
        )?;
        for scheduled in scheduled {
            budget.work(1)?;
            let identity_bytes = timed
                .system()
                .transition_key(&scheduled)
                .map_err(Error::KeyEncoding)?;
            let schedule = Schedule::read_transition(
                &identity_bytes,
                quire_canonical::Limits::new(budget.limits.bytes),
            )
            .map_err(|_| unavailable())?;
            let mut draws = Vec::new();
            let mut mass = Rational::from_integer(Integer::from(0_u64));
            let mut complete = true;
            for draw in &action.draws {
                budget.work(1)?;
                crate::probability_certificate::document::check_scalar(
                    &draw.probability,
                    budget.limits,
                )?;
                if draw.probability < Rational::from_integer(Integer::from(0_u64)) {
                    return Err(unavailable());
                }
                if draw.probability.is_zero() {
                    continue;
                }
                if draw.successors.is_empty() {
                    let state = fsl_eval::simulation::StateKey::from_canonical_bytes(discrete_key(
                        timed,
                        &frame.state,
                        budget,
                    )?);
                    budget.retain(
                        std::mem::size_of::<fsl_eval::simulation::model::NotMarkov>()
                            .saturating_add(std::mem::size_of::<crate::ExactProbBuildIssue>()),
                    )?;
                    return Err(Error::Build(Box::new(
                        crate::ExactProbBuildIssue::NotMarkov(Box::new(
                            fsl_eval::simulation::model::NotMarkov {
                                state,
                                transition: action.identity.clone(),
                                drawn_transition: draw.transition.clone(),
                                random: draw.random.clone(),
                                post_states: 0,
                                post_state_examples: Vec::new(),
                            },
                        )),
                    )));
                }
                let pending = {
                    let mut admission = ProbabilityKeyAdmission::new(
                        budget.meter,
                        budget.storage,
                        budget.limits.storage_bytes,
                        budget.cancel,
                    );
                    let bytes = timed
                        .system()
                        .pending_transition_key_bytes_with_budget(
                            &scheduled,
                            &draw.random,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &mut admission,
                            budget.cancel,
                        )
                        .map_err(|error| admission.refusal(error))?;
                    bytes
                };
                let mut posts = Vec::new();
                let mut seen = BTreeSet::new();
                for (transition, post) in &draw.successors {
                    let expected = discrete_key(timed, post, budget)?;
                    for (step, actual) in &keyed_steps {
                        budget.work(1)?;
                        if actual == &expected
                            && reset_long_run::matches_selected_draw(
                                step.transition(),
                                transition,
                                &scheduled,
                                action.identity.arguments.len(),
                            )
                        {
                            let transition = timed
                                .system()
                                .transition_key(step.transition())
                                .map_err(Error::KeyEncoding)?;
                            if seen.insert((transition, actual.clone())) {
                                budget.retain(384)?;
                                posts.push(step.clone());
                            }
                        }
                    }
                }
                if posts.is_empty() {
                    complete = false;
                    break;
                }
                mass = crate::probability_certificate::document::arithmetic(
                    filament_exact::RationalArithmetic::Add(&mass, &draw.probability),
                    budget.meter,
                    budget.cancel,
                )?;
                crate::probability_certificate::document::check_scalar(&mass, budget.limits)?;
                draws.push(PhysicalDraw {
                    probability: draw.probability.clone(),
                    pending,
                    posts,
                });
            }
            if !complete {
                continue;
            }
            if mass != Rational::from_integer(Integer::from(1_u64)) {
                return Err(unavailable());
            }
            result.push(PhysicalChoice {
                schedule,
                identity: action.identity.clone(),
                draws,
            });
        }
    }
    result.sort_by(|left, right| left.schedule.cmp(&right.schedule));
    if result
        .windows(2)
        .any(|pair| pair[0].schedule == pair[1].schedule)
    {
        return Err(unavailable());
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace(
        "FR-921-AC-33",
        "FR-196-AC-30",
        "FSpec-FR-725-AC-16",
        "FSpec-FR-725-AC-19"
    )]
    #[test]
    fn general_every_free_source_graph_rereads_clock_p_on_noop_and_qualified_idle_observations() {
        let document = crate::timed_world::document(&["x"], &[("read", &[])]);
        let body = format!(
            "{}\
            pre ReadReady using v on M::Call::read {{ self.x > 0 ms }}\n\
            post ReadSame using v on M::Call::read {{ true }}\n\
            probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1, 2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Upper")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject).unwrap();
        assert_eq!(timed.places().len(), 1);
        let cancel = filament_exact::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.states = 2048;
        limits.edges = 16384;
        limits.storage_bytes = 256_000_000;
        limits.accounting = system.meter_limits();
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter: &mut meter,
            storage: &mut storage,
        };
        let graph = enumerate_every_free(&timed, claim, 1, &[2], &mut budget).unwrap();
        assert_eq!(graph.roots.len(), 1);
        let mut noop_changes = 0;
        let mut idle_changes = 0;
        let mut held_wait = false;
        for (key, node) in &graph.nodes {
            if matches!(node.control, GeneralLongRunControl::Operation { .. }) {
                assert!(node.pending.is_some());
            }
            if matches!(node.control, GeneralLongRunControl::Free { .. })
                && node.tail == DigitalTail::Running
            {
                assert!(node.actions.iter().any(|action| action.choice == ProductAction::EnterIdleTail),
                    "quiescent free waits retain their lawful idle continuation without inventing a position");
            }
            for action in &node.actions {
                if matches!(
                    action.choice,
                    ProductAction::UnitDelay | ProductAction::IdleDelay
                ) {
                    assert!(action.elapsed > Rational::from_integer(Integer::from(0_u64)));
                    assert_eq!(
                        action.choice == ProductAction::UnitDelay,
                        node.tail == DigitalTail::Running
                    );
                }
                if matches!(node.control, GeneralLongRunControl::Ready { .. })
                    && node.tail == DigitalTail::IdleReady
                {
                    assert!(matches!(action.choice, ProductAction::PostState(_)));
                    assert!(action.elapsed.is_zero());
                }
                for (target, probability) in &action.successors {
                    assert!(probability > &Rational::from_integer(Integer::from(0_u64)));
                    let after = graph.nodes.get(target).unwrap();
                    if node.control.held() && !after.control.held() {
                        if action.taken.is_some() {
                            assert!(action.observed);
                            noop_changes += 1;
                        }
                        if action.choice == ProductAction::IdleObserve {
                            assert!(action.observed);
                            idle_changes += 1;
                        }
                    }
                    if action.choice == ProductAction::UnitDelay {
                        assert!(!action.observed);
                        assert!(action.taken.is_none());
                        assert_eq!(node.control.held(), after.control.held());
                        held_wait |= node.control.held()
                            && target == key
                            && action.elapsed > Rational::from_integer(Integer::from(0_u64));
                    }
                }
            }
        }
        assert!(
            noop_changes > 0,
            "an actual no-op after x>1 must reread the original clock predicate"
        );
        assert!(
            idle_changes > 0,
            "qualified idle stutters must reread P after advancing x"
        );
        assert!(
            held_wait,
            "the graph retains virtual waits for separate observation/progress acceptance"
        );
    }
}
