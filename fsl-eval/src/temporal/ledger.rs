// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-502: the spine's progress ledger.
//!
//! A caller that evaluates one temporal clause repeatedly as observation
//! arrives carries one [`ProgressLedger`]. For each [`LedgerBinding`] the ledger
//! retains what that binding has already asserted about its watermark,
//! completeness and closure, and the identity and stamp of each position it
//! covered.
//! [`ProgressLedger::admit`] refuses an assertion that contradicts the retained
//! entry and returns the updated ledger otherwise; the ledger it was called on
//! is never changed, so a refusal rolls back nothing and rewrites no earlier
//! result.
//!
//! The ledger does not verify or repair an assertion. It only keeps one
//! binding from asserting less than it already asserted.

use std::collections::BTreeMap;

use super::covered::CoveredList;
use super::OrderKey;
use filament_observation::authority::completeness::{
    FactStatus, HeldFact, ListedContradiction, ListedFact, RetainedHolding, State,
};
pub(crate) use fsl_foundation::progress::{
    ContradictedDimension, LedgerBinding, ObservedPosition, ProgressAssertion, ProgressClosure,
    ProgressCompleteness, ProgressContradiction, ProgressValue,
};

/// FR-255's setting that raises the covered-position capacity.
pub const COVERED_POSITIONS_SETTING: &str = "progress.covered_positions";

/// FR-255's default for [`COVERED_POSITIONS_SETTING`], in positions.
pub const DEFAULT_COVERED_POSITIONS: u64 = 1_000_000;

/// The kind of limit [`COVERED_POSITIONS_SETTING`] names (FR-255).
const COVERED_POSITIONS_LIMIT: &str = "node count";

/// What one binding has retained.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LedgerEntry {
    watermark: u64,
    completeness: ProgressCompleteness,
    scope: ProgressClosure,
    execution: ProgressClosure,
    covered: CoveredList,
    monitor_boundary: Option<MonitorCoverageBoundary>,
}

/// The range of positions an incremental ledger can no longer verify.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct MonitorCoverageBoundary {
    /// The first absolute position whose identity could still be retained.
    pub first_position: u64,
    /// The greatest stamp of any evicted entry.
    pub expired_through: u64,
}

/// The monitor's ordering metadata for a covered position.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct MonitorPositionOrder {
    /// The absolute position in the incrementally carried trace.
    pub ordinal: u64,
    /// The order key that distinguishes observations with a common stamp.
    #[serde(deserialize_with = "serde::Deserialize::deserialize")]
    pub order_key: Option<OrderKey>,
}

impl LedgerEntry {
    /// Apply a caller's identity retention without changing asserted coverage.
    pub fn limit_monitor_coverage(&mut self, limit: u64) {
        while u64::try_from(self.covered.len()).unwrap_or(u64::MAX) > limit {
            let Some((ordinal, oldest)) = self.covered.pop_oldest() else {
                break;
            };
            let oldest = MonitorCoverageBoundary {
                first_position: ordinal.saturating_add(1),
                expired_through: oldest.stamp,
            };
            self.monitor_boundary =
                Some(
                    self.monitor_boundary
                        .map_or(oldest, |previous| MonitorCoverageBoundary {
                            first_position: previous.first_position.max(oldest.first_position),
                            expired_through: previous.expired_through.max(oldest.expired_through),
                        }),
                );
        }
    }

    /// Fallible monitor publication eviction; the current entry is local to
    /// its caller until this completes, so a reservation refusal publishes no
    /// partially trimmed ledger.
    #[ix_trace_rs::implements("FR-643-AC-29")]
    pub(crate) fn try_limit_monitor_coverage(&mut self, limit: u64) -> Result<(), usize> {
        while u64::try_from(self.covered.len()).unwrap_or(u64::MAX) > limit {
            let Some((ordinal, oldest)) = self.covered.try_pop_oldest()? else {
                break;
            };
            let boundary = MonitorCoverageBoundary {
                first_position: ordinal.saturating_add(1),
                expired_through: oldest.stamp,
            };
            self.monitor_boundary =
                Some(
                    self.monitor_boundary
                        .map_or(boundary, |previous| MonitorCoverageBoundary {
                            first_position: previous.first_position.max(boundary.first_position),
                            expired_through: previous.expired_through.max(boundary.expired_through),
                        }),
                );
        }
        Ok(())
    }

    /// The retained entries with the absolute positions carried by a monitor checkpoint.
    pub fn monitor_positions(&self) -> impl Iterator<Item = (&ObservedPosition, u64)> {
        self.covered
            .with_order()
            .map(|(position, ordinal, _)| (position, ordinal))
    }

    /// The monitor ordering metadata in the ledger's covered-position order.
    pub fn monitor_order(&self) -> impl Iterator<Item = MonitorPositionOrder> + '_ {
        self.covered
            .with_order()
            .map(|(_, ordinal, order_key)| MonitorPositionOrder {
                ordinal,
                order_key: order_key.cloned(),
            })
    }

    /// Recover the checkpoint's ordinals without changing its asserted progress.
    pub fn with_monitor_positions(
        self,
        order: Vec<MonitorPositionOrder>,
        boundary: Option<MonitorCoverageBoundary>,
        seen: u64,
    ) -> Option<Self> {
        if order.len() != self.covered.len()
            || boundary.is_some_and(|cut| cut.first_position == 0 || cut.first_position > seen)
        {
            return None;
        }
        let first = boundary.map_or(0, |cut| cut.first_position);
        let mut covered = CoveredList::new();
        for (position, MonitorPositionOrder { ordinal, order_key }) in self.covered().zip(order) {
            if !(first..seen).contains(&ordinal) {
                return None;
            }
            covered.insert_at(position.clone(), ordinal, order_key);
        }
        Some(Self {
            covered,
            monitor_boundary: boundary,
            ..self
        })
    }

    /// The retained watermark.
    pub fn watermark(&self) -> u64 {
        self.watermark
    }

    /// The retained completeness assertion.
    pub fn completeness(&self) -> ProgressCompleteness {
        self.completeness
    }

    /// The retained decision-scope closure.
    pub fn scope(&self) -> ProgressClosure {
        self.scope
    }

    /// The retained surrounding-execution closure.
    pub fn execution(&self) -> ProgressClosure {
        self.execution
    }

    /// The identity and stamp of every position an accepted request of this
    /// binding supplied, in identity-then-stamp order.
    pub fn covered(&self) -> impl Iterator<Item = &ObservedPosition> {
        self.covered.iter()
    }

    /// The covered positions as the shared set itself (FR-820): a clone is
    /// O(1) and keeps this entry's set as it is now.
    pub fn covered_list(&self) -> &CoveredList {
        &self.covered
    }

    /// The incremental ledger's evicted coverage, if it has evicted any.
    pub fn monitor_boundary(&self) -> Option<MonitorCoverageBoundary> {
        self.monitor_boundary
    }

    /// A covered position without its retained identity or sample fingerprint.
    pub fn expired_position(
        &self,
        stamp: u64,
        matches: impl Fn(&ObservedPosition, Option<&OrderKey>) -> bool,
    ) -> Option<MonitorCoverageBoundary> {
        let boundary = self.monitor_boundary?;
        (stamp <= boundary.expired_through
            && matches!(self.completeness, ProgressCompleteness::Complete { through } if stamp <= through)
            && !self.covered.with_order().any(|(position, _, order)| {
                position.stamp == stamp && matches(position, order)
            }))
        .then_some(boundary)
    }

    /// The retained assertion.
    pub fn assertion(&self) -> ProgressAssertion {
        ProgressAssertion {
            watermark: self.watermark,
            completeness: self.completeness,
            scope: self.scope,
            execution: self.execution,
        }
    }

    /// An entry retaining `assertion` and the `covered` positions, as a
    /// caller that carries a ledger in its own form hands it back.
    pub fn new(assertion: ProgressAssertion, covered: CoveredList) -> Self {
        Self {
            watermark: assertion.watermark,
            completeness: assertion.completeness,
            scope: assertion.scope,
            execution: assertion.execution,
            covered,
            monitor_boundary: None,
        }
    }
}

/// The covered-position set outgrew its capacity (FR-502, FR-255).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CoveredPositionsLimitReached {
    /// The limit's kind, `node count`.
    pub limit: &'static str,
    /// The capacity in this run.
    pub value: u64,
    /// The setting that raises it, `progress.covered_positions`.
    pub setting: &'static str,
}

/// Why [`ProgressLedger::admit`] returned no ledger.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LedgerRefusal {
    /// The assertion contradicts the retained progress.
    Contradiction(ProgressContradiction),
    /// Recording the positions would exceed the ledger's capacity.
    LimitReached(CoveredPositionsLimitReached),
    /// A monitor publication allocation could not be reserved.
    Allocation(usize),
}

/// Progress retained per binding across requests (FR-502).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ProgressLedger {
    entries: BTreeMap<LedgerBinding, LedgerEntry>,
}

impl ProgressLedger {
    /// Admit progress with a per-binding sliding identity window. `first`
    /// identifies the first supplied position in the original trace.
    #[ix_trace_rs::implements("FSpec-FR-094-AC-14")]
    pub fn admit_monitor_window(
        &self,
        binding: &LedgerBinding,
        assertion: ProgressAssertion,
        first: u64,
        positions: &[ObservedPosition],
        mut order_key_at: impl FnMut(usize) -> Option<OrderKey>,
        (limit, covered_positions): (u64, u64),
    ) -> Result<Self, LedgerRefusal> {
        self.admit_monitor_window_with_prefix(
            binding,
            assertion,
            first,
            positions,
            &mut order_key_at,
            (limit, covered_positions),
            None,
            None,
            None,
            None,
        )
    }

    /// Admit a monitor suffix using an independently validated covered-prefix
    /// seed. Contradiction and boundary checks still use this ledger's entry;
    /// the seed supplies only the prefix rows that the caller has already
    /// validated against its carried canonical trace. If checkpoint buffers
    /// are supplied, the caller reserves one row per supplied position first;
    /// the method checks that capacity and writes the persistent prefixes
    /// without growing either buffer.
    #[ix_trace_rs::implements("FSpec-FR-094-AC-14", "FR-643-AC-29")]
    pub fn admit_monitor_window_with_prefix(
        &self,
        binding: &LedgerBinding,
        assertion: ProgressAssertion,
        first: u64,
        positions: &[ObservedPosition],
        mut order_key_at: impl FnMut(usize) -> Option<OrderKey>,
        (limit, covered_positions): (u64, u64),
        validated_prefix: Option<LedgerEntry>,
        published_prefix: Option<LedgerEntry>,
        checkpoints: Option<&mut Vec<LedgerEntry>>,
        published_checkpoints: Option<&mut Vec<LedgerEntry>>,
    ) -> Result<Self, LedgerRefusal> {
        self.admit_monitor_window_with_fallible_order_key(
            binding,
            assertion,
            first,
            positions,
            |offset| Ok(order_key_at(offset)),
            (limit, covered_positions),
            validated_prefix,
            published_prefix,
            checkpoints,
            published_checkpoints,
        )
    }

    /// Fallible order-key variant for callers that must reserve copied
    /// authority data before ledger publication.
    #[ix_trace_rs::implements("FSpec-FR-094-AC-14", "FR-643-AC-29")]
    pub fn admit_monitor_window_with_fallible_order_key(
        &self,
        binding: &LedgerBinding,
        assertion: ProgressAssertion,
        first: u64,
        positions: &[ObservedPosition],
        mut order_key_at: impl FnMut(usize) -> Result<Option<OrderKey>, usize>,
        (limit, covered_positions): (u64, u64),
        validated_prefix: Option<LedgerEntry>,
        published_prefix: Option<LedgerEntry>,
        mut checkpoints: Option<&mut Vec<LedgerEntry>>,
        mut published_checkpoints: Option<&mut Vec<LedgerEntry>>,
    ) -> Result<Self, LedgerRefusal> {
        for available in [
            checkpoints
                .as_deref()
                .map(|rows| rows.capacity().saturating_sub(rows.len())),
            published_checkpoints
                .as_deref()
                .map(|rows| rows.capacity().saturating_sub(rows.len())),
        ]
        .into_iter()
        .flatten()
        {
            if available < positions.len() {
                return Err(LedgerRefusal::Allocation(
                    positions
                        .len()
                        .saturating_sub(available)
                        .saturating_mul(std::mem::size_of::<LedgerEntry>()),
                ));
            }
        }
        let retained = self.entry(binding);
        let authoritative_boundary = retained.and_then(LedgerEntry::monitor_boundary);
        let boundary = validated_prefix
            .as_ref()
            .and_then(LedgerEntry::monitor_boundary)
            .or(authoritative_boundary);
        let mut covered = validated_prefix
            .as_ref()
            .map(|entry| entry.covered.clone())
            .unwrap_or_else(|| {
                retained
                    .map(|entry| entry.covered.clone())
                    .unwrap_or_default()
            });
        let mut published_boundary = published_prefix
            .as_ref()
            .and_then(LedgerEntry::monitor_boundary)
            .or(authoritative_boundary);
        let mut published = published_prefix
            .as_ref()
            .or(validated_prefix.as_ref())
            .map(|entry| entry.covered.clone())
            .unwrap_or_else(|| {
                retained
                    .map(|entry| entry.covered.clone())
                    .unwrap_or_default()
            });
        if let Some(retained) = retained {
            if let (Some(boundary), ProgressCompleteness::Complete { through }) =
                (authoritative_boundary, retained.completeness)
            {
                for (offset, position) in positions.iter().enumerate() {
                    let ordinal = first.saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
                    if ordinal < boundary.first_position
                        && position.stamp <= boundary.expired_through.min(through)
                        && covered.get_by_identity(&position.identity).is_none()
                    {
                        return Err(LedgerRefusal::Contradiction(ProgressContradiction {
                            dimension: ContradictedDimension::Completeness,
                            clock: binding.clock.clone(),
                            retained: ProgressValue::MonitorBoundary {
                                package: binding.package.clone(),
                                occurrence: binding.occurrence,
                                profile: binding.profile.clone(),
                                first_position: boundary.first_position,
                            },
                            asserted: ProgressValue::Position(Box::new(ObservedPosition {
                                fingerprint: None,
                                ..position.clone()
                            })),
                        }));
                    }
                }
            }
            check_progress(binding, retained, assertion, positions)
                .map_err(LedgerRefusal::Contradiction)?;
        }
        let mut initial_publication = LedgerEntry::new(assertion, std::mem::take(&mut published));
        initial_publication.monitor_boundary = published_boundary;
        initial_publication
            .try_limit_monitor_coverage(limit)
            .map_err(LedgerRefusal::Allocation)?;
        published_boundary = initial_publication.monitor_boundary;
        published = initial_publication.covered;
        for (offset, position) in positions.iter().enumerate() {
            if covered.get_by_identity(&position.identity).is_none() {
                let ordinal = first.saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
                let order_key = order_key_at(offset)
                    .map_err(LedgerRefusal::Allocation)?
                    .map(std::sync::Arc::new);
                let shared_prefix = covered.shares(&published);
                covered
                    .try_insert_at(position, ordinal, order_key.clone())
                    .map_err(LedgerRefusal::Allocation)?;
                if shared_prefix {
                    published = covered.clone();
                } else {
                    published
                        .try_insert_at(position, ordinal, order_key)
                        .map_err(LedgerRefusal::Allocation)?;
                }
                let mut publication = LedgerEntry::new(assertion, std::mem::take(&mut published));
                publication.monitor_boundary = published_boundary;
                publication
                    .try_limit_monitor_coverage(limit)
                    .map_err(LedgerRefusal::Allocation)?;
                published_boundary = publication.monitor_boundary;
                published = publication.covered;
            }
            if let Some(checkpoints) = checkpoints.as_mut() {
                let mut checkpoint = LedgerEntry::new(assertion, covered.clone());
                checkpoint.monitor_boundary = boundary;
                checkpoints.push(checkpoint);
            }
            if let Some(checkpoints) = published_checkpoints.as_mut() {
                let mut checkpoint = LedgerEntry::new(assertion, published.clone());
                checkpoint.monitor_boundary = published_boundary;
                checkpoints.push(checkpoint);
            }
        }
        let mut entry = LedgerEntry::new(assertion, published);
        entry.monitor_boundary = published_boundary;
        if u64::try_from(entry.covered.len()).unwrap_or(u64::MAX) > covered_positions {
            return Err(LedgerRefusal::LimitReached(CoveredPositionsLimitReached {
                limit: COVERED_POSITIONS_LIMIT,
                value: covered_positions,
                setting: COVERED_POSITIONS_SETTING,
            }));
        }
        let mut entries = self.entries.clone();
        entries.insert(binding.clone(), entry);
        Ok(Self { entries })
    }

    /// An empty ledger.
    pub fn new() -> Self {
        Self::default()
    }

    /// The entry retained under `binding`, where that binding has asserted
    /// any. Progress under another binding is never reported here.
    pub fn entry(&self, binding: &LedgerBinding) -> Option<&LedgerEntry> {
        self.entries.get(binding)
    }

    /// Every binding with its entry, in binding order.
    pub fn entries(&self) -> impl Iterator<Item = (&LedgerBinding, &LedgerEntry)> {
        self.entries.iter()
    }

    /// Count the retained input fields within a logical byte allowance.
    /// Strings cost UTF-8 bytes, ordinals and stamps eight bytes, and
    /// optional fields one tag byte plus their payload when present.
    pub fn input_payload_bytes(&self, limit: usize) -> Option<usize> {
        let mut remaining = limit;
        let mut charge = |bytes| {
            remaining = remaining.checked_sub(bytes)?;
            Some(())
        };
        for (binding, entry) in &self.entries {
            charge(binding.package.len())?;
            charge(binding.clock.len())?;
            charge(binding.profile.len())?;
            charge(8)?;
            charge_clause_key(binding.clause.view(), &mut charge)?;
            charge(entry.assertion().input_payload_bytes())?;
            charge(1)?;
            if entry.monitor_boundary.is_some() {
                charge(16)?;
            }
            for (position, _, order) in entry.covered.with_order() {
                charge(position.identity.len())?;
                charge(16)?;
                charge(1)?;
                if let Some(fingerprint) = &position.fingerprint {
                    charge(fingerprint.len())?;
                }
                charge(1)?;
                if let Some(order) = order {
                    charge(order.authority.len())?;
                    charge(8)?;
                }
            }
        }
        Some(limit - remaining)
    }

    /// How many bindings have an entry.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether no binding has an entry.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Admit one request's progress: `assertion` under `binding` over the
    /// request trace's `positions`, against a covered-position `capacity`.
    ///
    /// Returns the updated ledger, or the refusal with `self` unchanged.
    /// Dimensions are checked in the order watermark, completeness, closure.
    /// Positions the retained entry covered stay covered when a later trace
    /// omits them.
    pub fn admit(
        &self,
        binding: &LedgerBinding,
        assertion: ProgressAssertion,
        positions: &[ObservedPosition],
        capacity: u64,
    ) -> Result<Self, LedgerRefusal> {
        let covered = self
            .entries
            .get(binding)
            .map(|entry| entry.covered.clone())
            .unwrap_or_default();
        self.admit_continued(binding, assertion, covered, positions, capacity)
    }

    /// FR-820: [`Self::admit`] for a caller that carries one trace forward
    /// and admitted its earlier positions already. `covered` is the retained
    /// entry's covered set with those earlier positions added, each of which
    /// passed the position check against the retained entry; `positions` are
    /// the trace's positions after them. Only `positions` are checked and
    /// added, so the work is proportional to them, and the result equals
    /// [`Self::admit`] over the whole trace.
    ///
    /// Returns the updated ledger, or the refusal with `self` unchanged.
    pub fn admit_continued(
        &self,
        binding: &LedgerBinding,
        assertion: ProgressAssertion,
        mut covered: CoveredList,
        positions: &[ObservedPosition],
        capacity: u64,
    ) -> Result<Self, LedgerRefusal> {
        if let Some(retained) = self.entries.get(binding) {
            check_progress(binding, retained, assertion, positions)
                .map_err(LedgerRefusal::Contradiction)?;
        }
        // FR-502: membership uses the identity only, so a position whose
        // identity is held already adds no second entry.
        for position in positions {
            if covered.get_by_identity(&position.identity).is_none() {
                covered.insert(position.clone());
            }
        }
        let others: usize = self
            .entries
            .iter()
            .filter(|(key, _)| *key != binding)
            .map(|(_, entry)| entry.covered.len())
            .sum();
        let total = u64::try_from(others)
            .ok()
            .zip(u64::try_from(covered.len()).ok())
            .and_then(|(others, own)| others.checked_add(own));
        if total.is_none_or(|total| total > capacity) {
            return Err(LedgerRefusal::LimitReached(CoveredPositionsLimitReached {
                limit: COVERED_POSITIONS_LIMIT,
                value: capacity,
                setting: COVERED_POSITIONS_SETTING,
            }));
        }
        let mut entries = self.entries.clone();
        entries.insert(binding.clone(), LedgerEntry::new(assertion, covered));
        Ok(Self { entries })
    }

    /// A ledger holding `entries`, one per binding: a caller's own form of
    /// a ledger handed back, each covered set shared, not copied.
    pub fn from_entries(entries: impl IntoIterator<Item = (LedgerBinding, LedgerEntry)>) -> Self {
        Self {
            entries: entries.into_iter().collect(),
        }
    }
}

fn charge_clause_key(
    key: filament_exact::NodeKeyView<'_>,
    charge: &mut impl FnMut(usize) -> Option<()>,
) -> Option<()> {
    use filament_exact::PathSegmentView;

    charge(key.package().len())?;
    charge(8)?;
    let mut pending = Vec::new();
    pending.try_reserve(1).ok()?;
    pending.push(key.path());
    while let Some(path) = pending.last_mut() {
        match path.next() {
            Some(PathSegmentView::Text(text)) => {
                charge(1)?;
                charge(text.len())?;
            }
            Some(PathSegmentView::Node(node)) => {
                charge(1)?;
                charge(node.package().len())?;
                charge(8)?;
                pending.try_reserve(1).ok()?;
                pending.push(node.path());
            }
            None => {
                pending.pop();
            }
        }
    }
    Some(())
}

/// The owner's `(upper bound, state)` reading of one completeness assertion
/// (FR-944 "Completeness"): `Complete { through }` states `through` as its
/// bound, and `Incomplete` states none.
fn owner_reading(completeness: ProgressCompleteness) -> (Option<i128>, State) {
    match completeness {
        ProgressCompleteness::Complete { through } => (Some(i128::from(through)), State::Complete),
        ProgressCompleteness::Incomplete => (None, State::Incomplete),
    }
}

/// The retained covered set as the owner's `check_revision` reads it: a
/// position is looked up by its identity alone (FR-502), is `Available`, and
/// carries its fingerprint as its observation, when it has one.
impl RetainedHolding for CoveredList {
    type Key = str;

    fn held(&self, key: &str) -> Option<HeldFact<'_>> {
        self.get_by_identity(key).map(|position| HeldFact {
            status: FactStatus::Available,
            observation_identity: position.fingerprint.as_deref(),
        })
    }
}

/// The first contradiction of `retained` by `assertion` over `positions`:
/// the watermark check, the owner's `check_revision`, then the closure
/// checks (FR-861, FR-944 "Completeness").
fn check_progress(
    binding: &LedgerBinding,
    retained: &LedgerEntry,
    assertion: ProgressAssertion,
    positions: &[ObservedPosition],
) -> Result<(), ProgressContradiction> {
    let contradiction =
        |dimension, retained: ProgressValue, asserted: ProgressValue| ProgressContradiction {
            dimension,
            clock: binding.clock.clone(),
            retained,
            asserted,
        };
    if assertion.watermark < retained.watermark {
        return Err(contradiction(
            ContradictedDimension::Watermark,
            ProgressValue::Watermark(retained.watermark),
            ProgressValue::Watermark(assertion.watermark),
        ));
    }
    let (prior_upper, prior_state) = owner_reading(retained.completeness);
    let (asserted_upper, successor_state) = owner_reading(assertion.completeness);
    let listed: Vec<ListedFact<'_, str>> = positions
        .iter()
        .map(|position| ListedFact {
            key: position.identity.as_str(),
            status: FactStatus::Available,
            observation_identity: position.fingerprint.as_deref(),
            placed: i128::from(position.stamp),
        })
        .collect();
    if let Err(found) = filament_observation::authority::completeness::check_revision(
        prior_upper,
        prior_state,
        &retained.covered,
        asserted_upper.or(prior_upper),
        successor_state,
        &listed,
    ) {
        let asserted = match found {
            ListedContradiction::BoundaryRegressed { .. }
            | ListedContradiction::CompleteRegressed { .. } => {
                ProgressValue::Completeness(assertion.completeness)
            }
            ListedContradiction::UncoveredMember { listed } => {
                ProgressValue::Position(Box::new(positions[listed].clone()))
            }
            // FR-993: the contradiction names the position by its identity
            // and stamp only.
            ListedContradiction::MemberObservationChanged { listed, .. } => {
                ProgressValue::Position(Box::new(ObservedPosition {
                    fingerprint: None,
                    ..positions[listed].clone()
                }))
            }
        };
        return Err(contradiction(
            ContradictedDimension::Completeness,
            ProgressValue::Completeness(retained.completeness),
            asserted,
        ));
    }
    if retained.scope == ProgressClosure::Closed && assertion.scope == ProgressClosure::Open {
        return Err(contradiction(
            ContradictedDimension::Closure,
            ProgressValue::DecisionScope(retained.scope),
            ProgressValue::DecisionScope(assertion.scope),
        ));
    }
    if retained.execution == ProgressClosure::Closed && assertion.execution == ProgressClosure::Open
    {
        return Err(contradiction(
            ContradictedDimension::Closure,
            ProgressValue::SurroundingExecution(retained.execution),
            ProgressValue::SurroundingExecution(assertion.execution),
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    const CAPACITY: u64 = DEFAULT_COVERED_POSITIONS;

    #[test]
    #[trace("FR-643-AC-29")]
    fn monitor_window_seed_keeps_the_validated_prefix_with_a_fresh_ledger() {
        let binding = binding();
        let positions: Vec<_> = (0..4)
            .map(|position| at(&position.to_string(), position))
            .collect();
        let complete = || assertion(3, complete(3));
        let prefix = ProgressLedger::new()
            .admit_monitor_window(&binding, complete(), 0, &positions[..2], |_| None, (16, 16))
            .unwrap();
        let seed = prefix.entry(&binding).unwrap().clone();
        let mut checkpoints = Vec::with_capacity(2);
        let mut published = Vec::with_capacity(2);

        let continued = ProgressLedger::new()
            .admit_monitor_window_with_prefix(
                &binding,
                complete(),
                2,
                &positions[2..],
                |_| None,
                (16, 16),
                Some(seed),
                None,
                Some(&mut checkpoints),
                Some(&mut published),
            )
            .unwrap();
        assert_eq!(
            continued
                .entry(&binding)
                .unwrap()
                .covered()
                .map(|position| position.identity.as_str())
                .collect::<Vec<_>>(),
            ["0", "1", "2", "3"]
        );
        assert_eq!(checkpoints.len(), 2);
        assert!(continued
            .entry(&binding)
            .unwrap()
            .covered_list()
            .shares(&checkpoints[1].covered_list()));
        assert_eq!(
            checkpoints[0]
                .covered()
                .map(|position| position.identity.as_str())
                .collect::<Vec<_>>(),
            ["0", "1", "2"]
        );
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn monitor_prefix_checkpoints_replay_only_the_bounded_disorder_suffix() {
        let binding = binding();
        let ingress = [0_u64, 2, 1, 4, 3];
        let complete = || assertion(4, complete(4));
        let mut canonical = Vec::new();
        let mut checkpoints = Vec::<(usize, LedgerEntry)>::new();
        let mut published_checkpoints = Vec::<(usize, LedgerEntry)>::new();
        let mut replayed = 0;
        let mut final_ledger = ProgressLedger::new();

        for (index, stamp) in ingress.into_iter().enumerate() {
            let row = at(&stamp.to_string(), stamp);
            let insertion = canonical
                .partition_point(|existing: &ObservedPosition| existing.stamp <= row.stamp);
            canonical.insert(insertion, row);
            let suffix = &canonical[insertion..];
            let seed = if insertion == 0 {
                None
            } else {
                checkpoints
                    .iter()
                    .find(|(ordinal, _)| *ordinal == insertion)
                    .map(|(_, entry)| entry.clone())
            };
            let published_seed = if insertion == 0 {
                None
            } else {
                published_checkpoints
                    .iter()
                    .find(|(ordinal, _)| *ordinal == insertion)
                    .map(|(_, entry)| entry.clone())
            };
            assert!(
                insertion == 0 || seed.is_some(),
                "the unchanged canonical prefix has an exact checkpoint"
            );
            let mut suffix_checkpoints = Vec::with_capacity(suffix.len());
            let mut suffix_published = Vec::with_capacity(suffix.len());
            final_ledger = ProgressLedger::new()
                .admit_monitor_window_with_prefix(
                    &binding,
                    complete(),
                    u64::try_from(insertion).unwrap_or(u64::MAX),
                    suffix,
                    |_| None,
                    (16, 16),
                    seed,
                    published_seed,
                    Some(&mut suffix_checkpoints),
                    Some(&mut suffix_published),
                )
                .expect("the canonical suffix is admitted");
            replayed += suffix.len();
            checkpoints.truncate(insertion);
            checkpoints.extend(
                suffix_checkpoints
                    .into_iter()
                    .enumerate()
                    .map(|(offset, entry)| (insertion + offset + 1, entry)),
            );
            published_checkpoints.truncate(insertion);
            published_checkpoints.extend(
                suffix_published
                    .into_iter()
                    .enumerate()
                    .map(|(offset, entry)| (insertion + offset + 1, entry)),
            );
        }

        assert_eq!(
            replayed, 7,
            "only each changed canonical suffix is replayed"
        );
        assert_eq!(checkpoints.len(), ingress.len());
        let oracle = ProgressLedger::new()
            .admit_monitor_window(&binding, complete(), 0, &canonical, |_| None, (16, 16))
            .expect("full canonical oracle admission");
        assert_eq!(final_ledger, oracle, "incremental and full ledgers agree");
        assert_eq!(
            final_ledger
                .entry(&binding)
                .unwrap()
                .covered()
                .map(|position| position.identity.as_str())
                .collect::<Vec<_>>(),
            ["0", "1", "2", "3", "4"]
        );
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn monitor_checkpoints_keep_dedup_before_window_trimming() {
        let binding = binding();
        let positions = [at("a", 0), at("b", 1), at("c", 2), at("a", 3)];
        let assertion = assertion(3, complete(3));
        let batch = ProgressLedger::new()
            .admit_monitor_window(&binding, assertion, 0, &positions, |_| None, (2, 2))
            .expect("batch admission");
        let mut checkpoints = Vec::with_capacity(positions.len());
        let mut published_checkpoints = Vec::with_capacity(positions.len());
        let incremental = ProgressLedger::new()
            .admit_monitor_window_with_prefix(
                &binding,
                assertion,
                0,
                &positions,
                |_| None,
                (2, 2),
                None,
                None,
                Some(&mut checkpoints),
                Some(&mut published_checkpoints),
            )
            .expect("checkpointed admission");
        assert_eq!(incremental, batch);
        assert_eq!(
            incremental
                .entry(&binding)
                .unwrap()
                .covered()
                .map(|position| position.identity.as_str())
                .collect::<Vec<_>>(),
            ["b", "c"]
        );
        assert_eq!(checkpoints.len(), positions.len());

        let next = at("d", 4);
        let advanced = ProgressLedger::new()
            .admit_monitor_window_with_prefix(
                &binding,
                assertion,
                4,
                &[next.clone()],
                |_| None,
                (2, 2),
                Some(checkpoints.last().unwrap().clone()),
                Some(published_checkpoints.last().unwrap().clone()),
                None,
                None,
            )
            .expect("a one-row suffix advances bounded publication");
        let mut all_positions = positions.to_vec();
        all_positions.push(next);
        let oracle = ProgressLedger::new()
            .admit_monitor_window(&binding, assertion, 0, &all_positions, |_| None, (2, 2))
            .expect("the full retained-window oracle admits");
        assert_eq!(advanced, oracle);
        assert_eq!(
            advanced
                .entry(&binding)
                .unwrap()
                .covered()
                .map(|position| position.identity.as_str())
                .collect::<Vec<_>>(),
            ["c", "d"]
        );
    }

    /// FR-643-AC-29: contradiction checks precede fallible publication work,
    /// so an allocation refusal cannot replace the first semantic refusal.
    #[trace("FR-643-AC-29")]
    #[test]
    fn monitor_contradiction_precedes_fallible_order_key_and_trimming() {
        let binding = binding();
        let positions = [at("a", 0), at("b", 1), at("c", 2)];
        let retained = ProgressLedger::new()
            .admit_monitor_window(
                &binding,
                assertion(10, complete(10)),
                0,
                &positions,
                |_| None,
                (3, 3),
            )
            .expect("initial complete progress");
        let mut order_key_called = false;
        let refusal = retained
            .admit_monitor_window_with_fallible_order_key(
                &binding,
                assertion(9, complete(9)),
                3,
                &[],
                |_| {
                    order_key_called = true;
                    Err(usize::MAX)
                },
                (1, 1),
                None,
                Some(retained.entry(&binding).unwrap().clone()),
                None,
                None,
            )
            .expect_err("watermark contradiction has priority");
        assert!(matches!(
            refusal,
            LedgerRefusal::Contradiction(ProgressContradiction {
                dimension: ContradictedDimension::Watermark,
                ..
            })
        ));
        assert!(!order_key_called);
        assert_eq!(retained.entry(&binding).unwrap().watermark(), 10);
    }

    /// FR-643-AC-29: a caller's fallible order-authority copy keeps allocation
    /// failure typed and leaves the immutable input ledger unchanged.
    #[trace("FR-643-AC-29")]
    #[test]
    fn monitor_order_key_reservation_failure_is_typed() {
        let binding = binding();
        let ledger = ProgressLedger::new();
        let positions = [at("a", 0)];
        let refusal = ledger
            .admit_monitor_window_with_fallible_order_key(
                &binding,
                assertion(1, ProgressCompleteness::Incomplete),
                0,
                &positions,
                |_| Err(37),
                (8, 8),
                None,
                None,
                None,
                None,
            )
            .expect_err("order authority reservation failure is returned");
        assert!(matches!(refusal, LedgerRefusal::Allocation(37)));
        assert!(ledger.entry(&binding).is_none());
    }

    #[test]
    #[trace("FSpec-FR-094-AC-14")]
    fn monitor_coverage_refuses_an_evicted_redelivery_without_losing_progress() {
        let binding = binding();
        let positions: Vec<_> = (0..=5)
            .map(|position| at(&position.to_string(), position))
            .collect();
        let complete = |through| assertion(through, complete(through));
        let ledger = ProgressLedger::new()
            .admit_monitor_window(&binding, complete(4), 0, &positions[..5], |_| None, (4, 4))
            .unwrap();
        let held = ledger.entry(&binding).unwrap();
        assert_eq!(
            held.covered()
                .map(|position| position.stamp)
                .collect::<Vec<_>>(),
            [1, 2, 3, 4]
        );
        let boundary = held.monitor_boundary().unwrap();
        assert_eq!(boundary.first_position, 1);
        assert_eq!(boundary.expired_through, 0);
        let saved_order = held.monitor_order().collect();
        let restored = LedgerEntry::new(held.assertion(), held.covered_list().clone())
            .with_monitor_positions(saved_order, Some(boundary), 5)
            .unwrap();
        let restored = ProgressLedger::from_entries([(binding.clone(), restored)]);
        for ledger in [ledger, restored] {
            let refusal = ledger
                .admit_monitor_window(&binding, complete(4), 0, &positions[..1], |_| None, (4, 4))
                .unwrap_err();
            assert!(
                matches!(refusal, LedgerRefusal::Contradiction(ProgressContradiction {
                dimension: ContradictedDimension::Completeness,
                retained: ProgressValue::MonitorBoundary { first_position: 1, .. },
                asserted: ProgressValue::Position(position),
                ..
            }) if position.identity == "0")
            );
            assert_eq!(
                ledger
                    .admit_monitor_window(
                        &binding,
                        complete(4),
                        1,
                        &positions[1..2],
                        |_| None,
                        (4, 4)
                    )
                    .unwrap(),
                ledger
            );
            let advanced = ledger
                .admit_monitor_window(&binding, complete(5), 5, &positions[5..], |_| None, (4, 4))
                .unwrap();
            assert_eq!(
                advanced
                    .entry(&binding)
                    .unwrap()
                    .monitor_boundary()
                    .unwrap()
                    .first_position,
                2
            );
        }
    }

    fn binding() -> LedgerBinding {
        LedgerBinding {
            package: package_identity("pkg"),
            clause: clause_identity("Refund", 0),
            occurrence: 0,
            clock: "ms".to_owned(),
            profile: "finite-window".to_owned(),
        }
    }

    fn package_identity(identity: &str) -> String {
        identity.to_owned()
    }

    fn clause_identity(name: &str, ordinal: u64) -> filament_exact::NodeKey {
        let (bounds, storage) = crate::test_support::context();
        filament_exact::NodeKey::construct(
            "pkg".to_owned(),
            vec![filament_exact::PathSegment::Text(name.to_owned())],
            ordinal,
            &bounds,
            &storage,
        )
        .expect("test clause identity is valid")
    }

    fn at(identity: &str, stamp: u64) -> ObservedPosition {
        ObservedPosition {
            identity: identity.to_owned(),
            stamp,
            fingerprint: None,
        }
    }

    fn assertion(watermark: u64, completeness: ProgressCompleteness) -> ProgressAssertion {
        ProgressAssertion {
            watermark,
            completeness,
            scope: ProgressClosure::Open,
            execution: ProgressClosure::Open,
        }
    }

    fn complete(through: u64) -> ProgressCompleteness {
        ProgressCompleteness::Complete { through }
    }

    fn zero_to_three() -> Vec<ObservedPosition> {
        (0..4).map(|n| at(&format!("p{n}"), n)).collect()
    }

    fn admit(
        ledger: &ProgressLedger,
        binding: &LedgerBinding,
        assertion: ProgressAssertion,
        positions: &[ObservedPosition],
    ) -> Result<ProgressLedger, LedgerRefusal> {
        ledger.admit(binding, assertion, positions, CAPACITY)
    }

    fn contradiction(refusal: LedgerRefusal) -> ProgressContradiction {
        match refusal {
            LedgerRefusal::Contradiction(contradiction) => contradiction,
            LedgerRefusal::LimitReached(reached) => panic!("unexpected limit {reached:?}"),
            LedgerRefusal::Allocation(requested) => {
                panic!("unexpected allocation refusal of {requested} bytes")
            }
        }
    }

    fn retaining(assertion: ProgressAssertion, positions: &[ObservedPosition]) -> ProgressLedger {
        admit(&ProgressLedger::new(), &binding(), assertion, positions).expect("first assertion")
    }

    #[trace("FR-502-AC-1", "TC-1296", "FR-043-AC-12")]
    #[test]
    fn a_regressing_watermark_is_refused_and_the_ledger_keeps_the_retained_one() {
        let ledger = retaining(assertion(100, ProgressCompleteness::Incomplete), &[]);
        let refusal = admit(
            &ledger,
            &binding(),
            assertion(60, ProgressCompleteness::Incomplete),
            &[],
        )
        .expect_err("regression");
        assert_eq!(
            contradiction(refusal),
            ProgressContradiction {
                dimension: ContradictedDimension::Watermark,
                clock: "ms".to_owned(),
                retained: ProgressValue::Watermark(100),
                asserted: ProgressValue::Watermark(60),
            }
        );
        assert_eq!(
            ledger.entry(&binding()).map(LedgerEntry::watermark),
            Some(100)
        );
        let same = admit(
            &ledger,
            &binding(),
            assertion(100, ProgressCompleteness::Incomplete),
            &[],
        )
        .expect("equal watermark");
        let later = admit(
            &same,
            &binding(),
            assertion(130, ProgressCompleteness::Incomplete),
            &[],
        )
        .expect("later watermark");
        assert_eq!(
            later.entry(&binding()).map(LedgerEntry::watermark),
            Some(130)
        );
    }

    #[trace("FR-502-AC-2", "TC-1296")]
    #[test]
    fn a_retreating_completeness_or_an_uncovered_position_is_refused() {
        let ledger = retaining(assertion(100, complete(100)), &zero_to_three());
        for (asserted, positions, value) in [
            (
                complete(60),
                Vec::new(),
                ProgressValue::Completeness(complete(60)),
            ),
            (
                ProgressCompleteness::Incomplete,
                Vec::new(),
                ProgressValue::Completeness(ProgressCompleteness::Incomplete),
            ),
            (
                complete(100),
                vec![at("late", 80)],
                ProgressValue::Position(Box::new(at("late", 80))),
            ),
        ] {
            let refusal = admit(&ledger, &binding(), assertion(100, asserted), &positions)
                .expect_err("completeness contradiction");
            let found = contradiction(refusal);
            assert_eq!(found.dimension, ContradictedDimension::Completeness);
            assert_eq!(found.retained, ProgressValue::Completeness(complete(100)));
            assert_eq!(found.asserted, value);
        }
        assert_eq!(
            ledger.entry(&binding()).map(LedgerEntry::completeness),
            Some(complete(100))
        );
        let same = admit(&ledger, &binding(), assertion(100, complete(100)), &[]).expect("same");
        let later = admit(&same, &binding(), assertion(100, complete(140)), &[]).expect("later");
        assert_eq!(
            later.entry(&binding()).map(LedgerEntry::completeness),
            Some(complete(140))
        );
    }

    #[trace("FR-502-AC-2", "TC-1296")]
    #[test]
    fn an_incomplete_assertion_after_an_incomplete_one_is_accepted() {
        let ledger = retaining(assertion(5, ProgressCompleteness::Incomplete), &[]);
        let next = admit(
            &ledger,
            &binding(),
            assertion(5, ProgressCompleteness::Incomplete),
            &[],
        )
        .expect("incomplete after incomplete");
        assert_eq!(
            next.entry(&binding()).map(LedgerEntry::completeness),
            Some(ProgressCompleteness::Incomplete)
        );
    }

    #[trace("FR-502-AC-3", "TC-1296")]
    #[test]
    fn a_closed_scope_or_execution_does_not_reopen_and_closure_is_independent_of_completeness() {
        let closed = ProgressAssertion {
            scope: ProgressClosure::Closed,
            execution: ProgressClosure::Closed,
            ..assertion(10, ProgressCompleteness::Incomplete)
        };
        let ledger = retaining(closed, &[]);
        let entry = ledger.entry(&binding()).expect("entry");
        assert_eq!(entry.completeness(), ProgressCompleteness::Incomplete);
        assert_eq!(entry.scope(), ProgressClosure::Closed);

        let reopen_scope = ProgressAssertion {
            scope: ProgressClosure::Open,
            ..closed
        };
        let found =
            contradiction(admit(&ledger, &binding(), reopen_scope, &[]).expect_err("scope reopen"));
        assert_eq!(found.dimension, ContradictedDimension::Closure);
        assert_eq!(
            found.retained,
            ProgressValue::DecisionScope(ProgressClosure::Closed)
        );
        assert_eq!(
            found.asserted,
            ProgressValue::DecisionScope(ProgressClosure::Open)
        );

        let reopen_execution = ProgressAssertion {
            execution: ProgressClosure::Open,
            ..closed
        };
        let found = contradiction(
            admit(&ledger, &binding(), reopen_execution, &[]).expect_err("execution reopen"),
        );
        assert_eq!(found.dimension, ContradictedDimension::Closure);
        assert_eq!(
            found.asserted,
            ProgressValue::SurroundingExecution(ProgressClosure::Open)
        );

        let completed = retaining(assertion(100, complete(100)), &[]);
        let entry = completed.entry(&binding()).expect("entry");
        assert_eq!(entry.completeness(), complete(100));
        assert_eq!(entry.scope(), ProgressClosure::Open);
    }

    #[trace("FR-502-AC-4", "TC-1296")]
    #[test]
    fn a_foreign_binding_is_its_own_entry_and_leaves_the_binding_unchanged() {
        let base = retaining(assertion(100, complete(100)), &zero_to_three());
        let before = base.entry(&binding()).cloned();
        let variants = [
            LedgerBinding {
                package: package_identity("other"),
                ..binding()
            },
            LedgerBinding {
                clause: clause_identity("Other", 0),
                ..binding()
            },
            LedgerBinding {
                clock: "us".to_owned(),
                ..binding()
            },
            LedgerBinding {
                profile: "other".to_owned(),
                ..binding()
            },
        ];
        let mut ledger = base.clone();
        for variant in &variants {
            // A lower watermark and Incomplete would contradict `binding()`,
            // so acceptance shows the variant is a different key.
            ledger = admit(
                &ledger,
                variant,
                assertion(1, ProgressCompleteness::Incomplete),
                &[],
            )
            .expect("foreign binding");
        }
        assert_eq!(ledger.len(), 5);
        assert_eq!(ledger.entry(&binding()).cloned(), before);
        for variant in &variants {
            assert_eq!(ledger.entry(variant).map(LedgerEntry::watermark), Some(1));
        }
    }

    #[trace("FR-502-AC-6", "TC-1296")]
    #[test]
    fn the_returned_ledger_replays_the_same_sequence_and_a_fresh_ledger_accepts_a_lower_watermark()
    {
        let first = assertion(100, ProgressCompleteness::Incomplete);
        let second = assertion(60, ProgressCompleteness::Incomplete);
        let empty = ProgressLedger::new();
        // With no carried ledger, each call stands alone.
        assert!(admit(&empty, &binding(), first, &[]).is_ok());
        assert!(admit(&empty, &binding(), second, &[]).is_ok());
        // With a carried ledger the second is refused.
        let after_first = admit(&empty, &binding(), first, &[]).expect("first");
        assert!(admit(&after_first, &binding(), second, &[]).is_err());
        // The same sequence from the same initial ledger gives the same outcomes.
        let sequence = [
            first,
            assertion(130, ProgressCompleteness::Incomplete),
            second,
        ];
        let run = || {
            let mut ledger = ProgressLedger::new();
            let mut outcomes = Vec::new();
            for step in sequence {
                match admit(&ledger, &binding(), step, &[]) {
                    Ok(next) => {
                        outcomes.push(Ok(step.watermark));
                        ledger = next;
                    }
                    Err(refusal) => outcomes.push(Err(refusal)),
                }
            }
            (outcomes, ledger)
        };
        assert_eq!(run(), run());
        assert_eq!(
            run().1.entry(&binding()).map(LedgerEntry::watermark),
            Some(130)
        );
    }

    #[trace("FR-502-AC-7", "TC-1296")]
    #[test]
    fn a_new_position_inside_the_retained_extent_is_refused_and_one_beyond_it_is_covered() {
        let ledger = retaining(assertion(100, complete(100)), &zero_to_three());
        let found = contradiction(
            admit(
                &ledger,
                &binding(),
                assertion(100, complete(100)),
                &[at("p80", 80)],
            )
            .expect_err("uncovered position at 80"),
        );
        assert_eq!(found.dimension, ContradictedDimension::Completeness);
        let next = admit(
            &ledger,
            &binding(),
            assertion(120, complete(120)),
            &[at("p120", 120)],
        )
        .expect("position at 120");
        let covered: Vec<(&str, u64)> = next
            .entry(&binding())
            .expect("entry")
            .covered()
            .map(|position| (position.identity.as_str(), position.stamp))
            .collect();
        assert_eq!(
            covered,
            [("p0", 0), ("p1", 1), ("p120", 120), ("p2", 2), ("p3", 3)]
        );
    }

    #[trace("FR-502-AC-7", "TC-1296")]
    #[test]
    fn a_retained_identity_at_one_stamp_is_held_at_another_stamp() {
        // FR-502: "Ordering and membership use the identity only", so the
        // identity covered at stamp 0 is held, and the request is accepted.
        let ledger = retaining(assertion(100, complete(100)), &[at("same-id", 0)]);
        let admitted = admit(
            &ledger,
            &binding(),
            assertion(100, complete(100)),
            &[at("same-id", 80)],
        )
        .expect("the same identity at a new in-range stamp is held");
        let covered: Vec<(&str, u64)> = admitted
            .entry(&binding())
            .expect("retained entry")
            .covered()
            .map(|position| (position.identity.as_str(), position.stamp))
            .collect();
        assert_eq!(covered, [("same-id", 0)], "the one entry it holds");
    }

    #[trace("FR-944-AC-16", "TC-2624")]
    #[test]
    fn a_re_stamped_record_sample_index_is_the_same_member_or_a_changed_sample() {
        let f = Some("sha256:f");
        let ledger = retaining(assertion(5, complete(5)), &[sample("1", 1, f)]);
        let before = ledger.clone();
        let refusal = admit(
            &ledger,
            &binding(),
            assertion(5, complete(5)),
            &[sample("1", 2, Some("sha256:g"))],
        )
        .expect_err("index 1 re-delivered at stamp 2 with changed content");
        assert_eq!(named_position(refusal), sample("1", 2, None));
        assert_eq!(ledger, before, "refusal leaves the input ledger unchanged");
        let admitted = admit(
            &ledger,
            &binding(),
            assertion(5, complete(5)),
            &[sample("1", 2, f)],
        )
        .expect("the same content is the same member");
        assert_eq!(
            covered_of(&admitted),
            [("1".to_owned(), 1, f.map(str::to_owned))],
            "index 1 is listed once, at stamp 1 with fingerprint F"
        );
    }

    #[trace("FR-502-AC-8", "TC-1296")]
    #[test]
    fn the_covered_set_is_bounded_and_a_later_trace_may_omit_covered_positions() {
        let ledger = ProgressLedger::new();
        let over = ledger
            .admit(&binding(), assertion(3, complete(3)), &zero_to_three(), 3)
            .expect_err("four positions over a capacity of three");
        assert_eq!(
            over,
            LedgerRefusal::LimitReached(CoveredPositionsLimitReached {
                limit: "node count",
                value: 3,
                setting: "progress.covered_positions",
            })
        );
        assert!(ledger.is_empty());

        let three: Vec<ObservedPosition> = (0..3).map(|n| at(&format!("p{n}"), n)).collect();
        let held = ledger
            .admit(&binding(), assertion(3, complete(3)), &three, 4)
            .expect("three positions");
        let next = held
            .admit(
                &binding(),
                assertion(9, complete(3)),
                &[at("p0", 0), at("far", 9)],
                4,
            )
            .expect("omits p1 and p2, adds one beyond through");
        let covered: Vec<(&str, u64)> = next
            .entry(&binding())
            .expect("entry")
            .covered()
            .map(|position| (position.identity.as_str(), position.stamp))
            .collect();
        assert_eq!(covered, [("far", 9), ("p0", 0), ("p1", 1), ("p2", 2)]);
        let refused = next
            .admit(
                &binding(),
                assertion(10, complete(10)),
                &[at("more", 10)],
                4,
            )
            .expect_err("fifth covered position");
        assert!(matches!(refused, LedgerRefusal::LimitReached(_)));
        assert_eq!(next.entry(&binding()).expect("entry").covered().count(), 4);
    }

    #[trace("FR-502-AC-7", "FR-820-AC-1")]
    #[test]
    fn a_continued_admission_equals_the_admission_of_the_whole_trace() {
        let start = retaining(assertion(2, complete(2)), &zero_to_three()[..3]);
        let all: Vec<ObservedPosition> = (3..43).map(|n| at(&format!("q{n}"), n)).collect();
        let mut carried = start
            .entry(&binding())
            .map(|entry| entry.covered_list().clone())
            .unwrap_or_default();
        for k in 1..=all.len() {
            let progress = assertion(43, complete(2));
            let whole = admit(&start, &binding(), progress, &all[..k]).expect("whole");
            let continued = start
                .admit_continued(
                    &binding(),
                    progress,
                    carried.clone(),
                    &all[k - 1..k],
                    CAPACITY,
                )
                .expect("continued");
            assert_eq!(continued, whole);
            carried = continued
                .entry(&binding())
                .map(|entry| entry.covered_list().clone())
                .unwrap_or_default();
        }
        let late = start
            .admit_continued(
                &binding(),
                assertion(43, complete(2)),
                carried,
                &[at("late", 1)],
                CAPACITY,
            )
            .expect_err("a new position inside the retained extent");
        assert!(matches!(late, LedgerRefusal::Contradiction(_)));
    }

    fn sample(index: &str, stamp: u64, fingerprint: Option<&str>) -> ObservedPosition {
        ObservedPosition {
            identity: index.to_owned(),
            stamp,
            fingerprint: fingerprint.map(str::to_owned),
        }
    }

    fn covered_of(ledger: &ProgressLedger) -> Vec<(String, u64, Option<String>)> {
        ledger
            .entry(&binding())
            .expect("retained entry")
            .covered()
            .map(|position| {
                (
                    position.identity.clone(),
                    position.stamp,
                    position.fingerprint.clone(),
                )
            })
            .collect()
    }

    /// The position a contradiction on `Completeness` names, or a failure.
    fn named_position(refusal: LedgerRefusal) -> ObservedPosition {
        match contradiction(refusal).asserted {
            ProgressValue::Position(position) => *position,
            other => panic!("a position, not {other:?}"),
        }
    }

    #[trace("FR-944-AC-4", "TC-2624")]
    #[test]
    fn a_covered_position_omitted_then_re_supplied_is_accepted_and_stays_covered() {
        let held = [at("a", 0), at("b", 50), at("c", 100)];
        let first = retaining(assertion(100, complete(100)), &held);
        let second = admit(
            &first,
            &binding(),
            assertion(100, complete(100)),
            &[at("a", 0), at("c", 100)],
        )
        .expect("a request that omits a covered position");
        assert_eq!(covered_of(&second).len(), 3, "the omitted position stays");
        let third = admit(
            &second,
            &binding(),
            assertion(100, complete(140)),
            &[at("b", 50)],
        )
        .expect("the omitted position re-supplied at or before the retained through");
        assert_eq!(
            covered_of(&third)
                .iter()
                .map(|(identity, stamp, _)| (identity.as_str(), *stamp))
                .collect::<Vec<_>>(),
            [("a", 0), ("b", 50), ("c", 100)]
        );
    }

    #[trace("FR-944-AC-16", "TC-2624")]
    #[test]
    fn a_new_position_at_stamp_zero_after_an_incomplete_assertion_is_accepted() {
        let held = [at("p1", 1), at("p2", 2), at("p3", 3)];
        let ledger = retaining(assertion(3, ProgressCompleteness::Incomplete), &held);
        for asserted in [ProgressCompleteness::Incomplete, complete(5)] {
            let admitted = admit(&ledger, &binding(), assertion(3, asserted), &[at("new", 0)])
                .unwrap_or_else(|refusal| panic!("{asserted:?}: {refusal:?}"));
            assert_eq!(covered_of(&admitted).len(), 4);
        }
    }

    #[trace("FR-944-AC-16", "TC-2624")]
    #[test]
    fn a_changed_fingerprint_is_refused_after_an_incomplete_and_after_a_complete_assertion() {
        let f = Some("sha256:f");
        let g = Some("sha256:g");
        for retained in [ProgressCompleteness::Incomplete, complete(5)] {
            let ledger = retaining(assertion(5, retained), &[sample("1", 1, f)]);
            let before = ledger.clone();
            admit(
                &ledger,
                &binding(),
                assertion(5, retained),
                &[sample("1", 1, f)],
            )
            .unwrap_or_else(|refusal| panic!("{retained:?} same sample: {refusal:?}"));
            let refusal = admit(
                &ledger,
                &binding(),
                assertion(5, retained),
                &[sample("1", 1, g)],
            )
            .expect_err("a changed sample at a covered index");
            let report = contradiction(refusal);
            assert_eq!(report.dimension, ContradictedDimension::Completeness);
            assert_eq!(report.clock, "ms");
            assert_eq!(report.retained, ProgressValue::Completeness(retained));
            assert_eq!(
                report.asserted,
                ProgressValue::Position(Box::new(sample("1", 1, None))),
                "the position without its fingerprint"
            );
            assert_eq!(ledger, before, "refusal leaves the input ledger unchanged");
        }
    }

    #[trace("FR-944-AC-16", "TC-2624")]
    #[test]
    fn a_fingerprint_present_against_absent_is_a_changed_sample_in_both_directions() {
        let with = retaining(
            assertion(5, ProgressCompleteness::Incomplete),
            &[sample("1", 1, Some("sha256:f"))],
        );
        let without = retaining(
            assertion(5, ProgressCompleteness::Incomplete),
            &[sample("1", 1, None)],
        );
        for (ledger, listed) in [(&with, None), (&without, Some("sha256:f"))] {
            let refusal = admit(
                ledger,
                &binding(),
                assertion(5, ProgressCompleteness::Incomplete),
                &[sample("1", 1, listed)],
            )
            .expect_err("present against absent");
            assert_eq!(named_position(refusal), sample("1", 1, None));
        }
        admit(
            &without,
            &binding(),
            assertion(5, ProgressCompleteness::Incomplete),
            &[sample("1", 1, None)],
        )
        .expect("none against none");
    }
}
