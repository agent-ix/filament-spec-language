// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cumulative candidate identity admission shared by quantitative proof profiles.

use super::*;
use crate::exact_probabilistic::route::ProbabilityFunding;
use crate::exact_probabilistic::{action_steps, policy_action, ProbStateId};
use fsl_replay::{NativeGeneralLongRunControl, NativeRegionKey, ProbabilityKeyAdmission};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[cfg(test)]
mod funded_key_tests;

#[cfg(test)]
mod canonical_vectors_tests;

#[cfg(test)]
mod native_reservation_observer;

#[cfg(all(test, feature = "test-support"))]
mod private_probability_scenarios;

/// Supplies native operations on the accounting views the producer already uses.
#[derive(Clone, Copy)]
pub(super) struct NativeProbabilityOperations;

impl crate::exact_probabilistic::route::ProbabilityOperations for NativeProbabilityOperations {
    type Admission<'a> = NativeProbabilityAdmission<'a>;

    #[implements("FR-204-AC-45")]
    fn admission<'a>(
        &self,
        meter: &'a mut filament_exact::Meter,
        storage: &'a mut u64,
        storage_bound: u64,
        cancel: &'a Cancel,
    ) -> Self::Admission<'a> {
        NativeProbabilityAdmission::new(ProbabilityKeyAdmission::new(
            meter,
            storage,
            storage_bound,
            cancel,
        ))
    }
}

/// Native operations on an existing probability admission. This adapter owns
/// neither a replacement meter nor a replacement cumulative storage count.
pub(super) struct NativeProbabilityAdmission<'a>(ProbabilityKeyAdmission<'a>);

impl<'a> NativeProbabilityAdmission<'a> {
    #[implements("FR-204-AC-45")]
    pub(super) fn new(admission: ProbabilityKeyAdmission<'a>) -> Self {
        Self(admission)
    }
}

impl filament_exact::Reservation for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        filament_exact::Reservation::reserve(&mut self.0, bytes)
    }
}

impl filament_canonical::Reservation for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        filament_canonical::Reservation::reserve(&mut self.0, bytes)
    }
}

impl filament_exact::IntegerDecimalBudget for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        filament_exact::IntegerDecimalBudget::work(&mut self.0, units)
    }
}

impl fsl_eval::simulation::model::ModelKeyBudget for NativeProbabilityAdmission<'_> {
    fn permit_key_allocation(
        &mut self,
        requested: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::permit_key_allocation(&mut self.0, requested)
    }

    fn initialize_key_storage(
        &mut self,
        initialized_bytes: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::initialize_key_storage(
            &mut self.0,
            initialized_bytes,
        )
    }

    fn preserve_key_failure(
        &mut self,
        original: fsl_eval::simulation::model::ModelKeyError,
    ) -> fsl_eval::simulation::model::ModelKeyError {
        fsl_eval::simulation::model::ModelKeyBudget::preserve_key_failure(&mut self.0, original)
    }

    #[implements("FR-204-AC-45")]
    fn integer(
        &mut self,
        value: &filament_exact::Integer,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::integer(&mut self.0, value)
    }

    fn owned_storage(
        &mut self,
        units: u128,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        fsl_eval::simulation::model::ModelKeyBudget::owned_storage(&mut self.0, units)
    }
}

impl fsl_eval::simulation::model::ModelRestoreBudget for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn meter(&mut self) -> &mut filament_exact::Meter {
        fsl_eval::simulation::model::ModelRestoreBudget::meter(&mut self.0)
    }
}

impl<'a> crate::exact_probabilistic::route::ProbabilityFunding<'a>
    for NativeProbabilityAdmission<'a>
{
    #[implements("FR-204-AC-45")]
    fn cancel(&self) -> &'a Cancel {
        self.0.cancel()
    }

    #[implements("FR-204-AC-45")]
    fn check_storage(&mut self, bytes: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0.check_storage(bytes)
    }

    #[implements("FR-204-AC-45")]
    fn reserve_storage(&mut self, bytes: u64) -> Result<(), filament_exact::ReservationDenied> {
        #[cfg(test)]
        native_reservation_observer::record(bytes);
        self.0.reserve_storage(bytes)
    }

    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn read_identity(
        &mut self,
        bytes: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<filament_canonical::Document, fsl_eval::simulation::model::ModelKeyError> {
        self.0.read_identity(bytes, identity)
    }

    #[implements("FR-196-AC-6", "FR-204-AC-45")]
    fn ordinary_region_key(
        &mut self,
        key: &fsl_replay::RegionKey,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        key.encode_from_canonical_with_budget(
            model,
            clocks,
            binding,
            unit,
            identity,
            &mut self.0,
            cancel,
        )
    }

    #[implements("FR-196-AC-25", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    fn pending_product_key(
        &mut self,
        key: &ProbabilityProductKey,
        pending: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        fsl_replay::pending_product_key_with_budget(key, pending, identity, &mut self.0, cancel)
    }

    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    fn activated_product_key(
        &mut self,
        key: &ProbabilityProductKey,
        instance: &ObjectReference,
        phase: fsl_replay::ActivationPhase,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        fsl_replay::activated_product_key_with_budget(
            key,
            instance,
            phase,
            identity,
            &mut self.0,
            cancel,
        )
    }

    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn refusal(
        &mut self,
        error: fsl_eval::simulation::model::ModelKeyError,
    ) -> ProbabilityDocumentError {
        self.0.refusal(error)
    }

    #[implements("FR-204-AC-45")]
    fn expansion_refusal(
        &mut self,
        error: fsl_eval::simulation::model::ModelKeyExpansionError,
    ) -> ProbabilityDocumentError {
        self.0.expansion_refusal(error)
    }
}

impl<'a> crate::exact_probabilistic::route::FundedProbability<'a>
    for NativeProbabilityAdmission<'a>
{
    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    fn encode_identity(
        &mut self,
        value: &impl filament_canonical::Encode,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<Vec<u8>, fsl_eval::simulation::model::ModelKeyError> {
        self.0.encode_identity(value, identity)
    }

    #[implements("FR-920-AC-15")]
    fn digital_key_with_delay(
        &mut self,
        input: fsl_replay::DigitalProductKeyInput,
        unit: &filament_exact::NodeKey,
        true_sum: &Rational,
        total_sum: &Rational,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        fsl_replay::digital_probability_product_key_with_delay(
            input,
            unit,
            true_sum,
            total_sum,
            identity,
            &mut self.0,
            cancel,
        )
    }

    #[implements("FR-196-AC-28", "FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn general_region_key(
        &mut self,
        key: &fsl_replay::RegionKey,
        control: &fsl_replay::GeneralLongRunControl,
        pending: Option<&[u8]>,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        key.encode_general_from_canonical_with_budget(
            control,
            pending,
            model,
            clocks,
            binding,
            unit,
            identity,
            &mut self.0,
            cancel,
        )
    }

    #[implements("FR-204-AC-45")]
    fn clone_general_control(
        &mut self,
        control: &fsl_replay::GeneralLongRunControl,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<fsl_replay::GeneralLongRunControl, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        control.clone_with_budget(identity, &mut self.0, cancel)
    }
}

pub(super) fn rational_bytes(value: &Rational) -> usize {
    usize::try_from(
        value
            .numerator()
            .magnitude_bits()
            .saturating_add(value.denominator().magnitude_bits())
            .div_ceil(8),
    )
    .unwrap_or(usize::MAX)
}

pub(super) struct CandidateBudget<'a> {
    pub(super) meter: filament_exact::Meter,
    pub(super) retained: u64,
    storage_bound: u64,
    pub(super) identity: filament_semantic_value::identity_limits::IdentityLimits,
    pub(super) cancel: &'a Cancel,
    work: &'a WorkScope,
}
impl<'a> CandidateBudget<'a> {
    #[implements("FR-203-AC-29")]
    pub(super) fn new(
        limits: ProbabilityDocumentLimits,
        work: &'a WorkScope,
        cancel: &'a Cancel,
    ) -> Self {
        Self {
            meter: work.meter().with_cancel(cancel.clone()),
            retained: 0,
            storage_bound: limits.storage_bytes,
            identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
            cancel,
            work,
        }
    }
    pub(super) fn work_scope(&self) -> &WorkScope {
        self.work
    }
    #[implements("FR-203-AC-29", "FR-204-AC-45")]
    pub(super) fn admission(&mut self) -> NativeProbabilityAdmission<'_> {
        NativeProbabilityAdmission::new(ProbabilityKeyAdmission::new(
            &mut self.meter,
            &mut self.retained,
            self.storage_bound,
            self.cancel,
        ))
    }
    pub(super) fn reserve(&mut self, bytes: usize) -> Result<(), ProbabilityDocumentError> {
        let mut admission = self.admission();
        filament_exact::Reservation::reserve(&mut admission, bytes)
            .map_err(|_| admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied))
    }
    pub(super) fn key(
        &mut self,
        binding: Option<&ObjectReference>,
        raw: &[u8],
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        let identity = self.identity;
        let cancel = self.cancel;
        let mut admission = self.admission();
        keys::model_state_key_with_budget(binding, raw, identity, &mut admission, cancel)
            .map_err(|error| admission.refusal(error))
    }
    pub(super) fn retain_row(
        &mut self,
        row: &ExactProbabilityValue,
    ) -> Result<(), ProbabilityDocumentError> {
        self.reserve(
            std::mem::size_of::<ExactProbabilityValue>()
                .saturating_add(row.state.as_bytes().len())
                .saturating_add(rational_bytes(&row.value)),
        )?;
        let mut admission = self.admission();
        filament_exact::IntegerDecimalBudget::work(
            &mut admission,
            u64::try_from(
                row.state
                    .as_bytes()
                    .len()
                    .saturating_add(rational_bytes(&row.value)),
            )
            .unwrap_or(u64::MAX),
        )
        .map_err(|_| admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied))
    }
}

#[implements("FR-203-AC-29", "FR-201-AC-44", "FSpec-FR-412-AC-45")]
pub(super) fn values(
    product: &ProbProduct,
    bindings: &[fsl_replay::ClaimBinding],
    values: &[ExtRational],
    budget: &mut CandidateBudget<'_>,
) -> Result<ExactProbabilityCertificate, ProbabilityDocumentError> {
    if product.states.len() != values.len() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    budget.reserve(
        values
            .len()
            .saturating_mul(std::mem::size_of::<ExactProbabilityValue>()),
    )?;
    let mut rows = Vec::with_capacity(values.len().saturating_mul(bindings.len().max(1)));
    if bindings.is_empty() {
        for (state, value) in product.states.iter().zip(values) {
            let ExtRational::Finite(value) = value else {
                continue;
            };
            budget.reserve(rational_bytes(value))?;
            rows.push(ExactProbabilityValue {
                state: budget.key(None, &state.model)?,
                value: value.clone(),
            });
        }
    } else {
        let mut root_positions = BTreeMap::<u32, usize>::new();
        let mut roots_by_binding = vec![Vec::new(); bindings.len()];
        for (ordinal, _, initial) in &product.initial {
            // `explore` emits roots in initial-state then binding order. The
            // ordinal is retained in `product.initial` independently of the
            // ModelInstance representation used by the evaluator/checker.
            let position = root_positions.entry(*ordinal).or_default();
            let binding_index = *position;
            *position += 1;
            if binding_index < roots_by_binding.len() {
                roots_by_binding[binding_index].push(*initial);
            }
        }
        for (binding_index, binding) in bindings.iter().enumerate() {
            let mut reached = BTreeSet::new();
            let mut pending = VecDeque::new();
            for initial in &roots_by_binding[binding_index] {
                if reached.insert(initial.index()) {
                    pending.push_back(*initial);
                }
            }
            while let Some(state) = pending.pop_front() {
                for edge in product.outgoing(state) {
                    if reached.insert(edge.to.index()) {
                        pending.push_back(edge.to);
                    }
                }
            }
            for (index, (state, value)) in product.states.iter().zip(values).enumerate() {
                if !reached.contains(&index) {
                    continue;
                }
                let ExtRational::Finite(value) = value else {
                    continue;
                };
                budget.reserve(rational_bytes(value))?;
                rows.push(ExactProbabilityValue {
                    state: budget.key(Some(&binding.reference), &state.model)?,
                    value: value.clone(),
                });
            }
        }
    }
    sort(
        &mut rows,
        |row| &row.state,
        &mut budget.meter,
        budget.cancel,
    )?;
    let mut unique = Vec::with_capacity(rows.len());
    for row in rows {
        if let Some(previous) = unique.last() {
            let previous: &ExactProbabilityValue = previous;
            if previous.state == row.state {
                if previous.value != row.value {
                    return Err(ProbabilityDocumentError::Malformed);
                }
                continue;
            }
        }
        unique.push(row);
    }
    Ok(ExactProbabilityCertificate { values: unique })
}

/// Build the complete keys for all product states whose exact value is
/// positive infinity, preserving each admitted binding's reachable graph.
pub(super) fn positive_infinity_values(
    product: &ProbProduct,
    bindings: &[fsl_replay::ClaimBinding],
    values: &[ExtRational],
    budget: &mut CandidateBudget<'_>,
) -> Result<Vec<fsl_replay::ProbabilityProductKey>, ProbabilityDocumentError> {
    if product.states.len() != values.len() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let mut keys = Vec::new();
    if bindings.is_empty() {
        for (state, value) in product.states.iter().zip(values) {
            if matches!(value, ExtRational::PlusInfinity) {
                keys.push(budget.key(None, &state.model)?);
            }
        }
    } else {
        let mut root_positions = BTreeMap::<u32, usize>::new();
        let mut roots_by_binding = vec![Vec::new(); bindings.len()];
        for (ordinal, _, initial) in &product.initial {
            let position = root_positions.entry(*ordinal).or_default();
            let binding_index = *position;
            *position += 1;
            if binding_index < roots_by_binding.len() {
                roots_by_binding[binding_index].push(*initial);
            }
        }
        for (binding_index, binding) in bindings.iter().enumerate() {
            let mut reached = BTreeSet::new();
            let mut pending = VecDeque::new();
            for initial in &roots_by_binding[binding_index] {
                if reached.insert(initial.index()) {
                    pending.push_back(*initial);
                }
            }
            while let Some(state) = pending.pop_front() {
                for edge in product.outgoing(state) {
                    if reached.insert(edge.to.index()) {
                        pending.push_back(edge.to);
                    }
                }
            }
            for (index, (state, value)) in product.states.iter().zip(values).enumerate() {
                if reached.contains(&index) && matches!(value, ExtRational::PlusInfinity) {
                    keys.push(budget.key(Some(&binding.reference), &state.model)?);
                }
            }
        }
    }
    sort(&mut keys, |key| key, &mut budget.meter, budget.cancel)?;
    keys.dedup();
    Ok(keys)
}

pub(super) fn values_for_reference(
    product: &ProbProduct,
    binding: Option<&ObjectReference>,
    solved: &[ExtRational],
    budget: &mut CandidateBudget<'_>,
) -> Result<ExactProbabilityCertificate, ProbabilityDocumentError> {
    let bindings = match binding {
        None => Vec::new(),
        Some(reference) => {
            let instance = product
                .initial
                .iter()
                .find_map(|(_, instance, _)| instance.clone())
                .ok_or(ProbabilityDocumentError::Malformed)?;
            vec![fsl_replay::ClaimBinding {
                instance,
                reference: reference.clone(),
            }]
        }
    };
    values(product, &bindings, solved, budget)
}

// Heapsort keeps comparison work logarithmic per item without temporary rows.
#[implements("FR-203-AC-29")]
pub(super) fn sort<T>(
    rows: &mut [T],
    key: impl Fn(&T) -> &ProbabilityProductKey,
    meter: &mut filament_exact::Meter,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    let len = rows.len();
    for root in (0..len / 2).rev() {
        sift_down(rows, root, len, &key, meter, cancel)?;
    }
    for end in (1..len).rev() {
        rows.swap(0, end);
        sift_down(rows, 0, end, &key, meter, cancel)?;
    }
    Ok(())
}

#[implements("FR-203-AC-29")]
fn sift_down<T>(
    rows: &mut [T],
    mut root: usize,
    end: usize,
    key: &impl Fn(&T) -> &ProbabilityProductKey,
    meter: &mut filament_exact::Meter,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    loop {
        let left = root.saturating_mul(2).saturating_add(1);
        if left >= end {
            return Ok(());
        }
        let right = left.saturating_add(1);
        let child = if right < end
            && compare_rows(rows, left, right, key, meter, cancel)? == std::cmp::Ordering::Less
        {
            right
        } else {
            left
        };
        if compare_rows(rows, root, child, key, meter, cancel)? != std::cmp::Ordering::Less {
            return Ok(());
        }
        rows.swap(root, child);
        root = child;
    }
}

#[implements("FR-203-AC-29")]
fn compare_rows<T>(
    rows: &[T],
    left: usize,
    right: usize,
    key: &impl Fn(&T) -> &ProbabilityProductKey,
    meter: &mut filament_exact::Meter,
    cancel: &Cancel,
) -> Result<std::cmp::Ordering, ProbabilityDocumentError> {
    if let Some(cause) = cancel.tripped() {
        return Err(ProbabilityDocumentError::Cancelled(cause));
    }
    let left_key = key(&rows[left]);
    let right_key = key(&rows[right]);
    let left_bytes = left_key.as_bytes();
    let right_bytes = right_key.as_bytes();
    let mut compared = 0_usize;
    let mut ordering = None;
    for (left, right) in left_bytes.iter().zip(right_bytes) {
        compared = compared.saturating_add(1);
        match left.cmp(right) {
            std::cmp::Ordering::Equal => {}
            different => {
                ordering = Some(different);
                break;
            }
        }
    }
    let ordering = ordering.unwrap_or_else(|| left_bytes.len().cmp(&right_bytes.len()));
    meter
        .charge(
            filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge).work(
                filament_exact::Integer::from(u64::try_from(compared).unwrap_or(u64::MAX)),
            ),
        )
        .map_err(|error| match cancel.tripped() {
            Some(cause) => ProbabilityDocumentError::Cancelled(cause),
            None => ProbabilityDocumentError::Accounting(Box::new(error)),
        })?;
    Ok(ordering)
}

#[implements("FR-920-AC-8", "FR-920-AC-11")]
pub(super) fn ranks(
    product: &ProbProduct,
    policy: &[Option<usize>],
    committed: &[bool],
    candidate: &mut CandidateBudget<'_>,
) -> Result<Vec<Option<u64>>, ProbabilityDocumentError> {
    ranks_where(product, policy, committed, |_| true, candidate)
}

/// Positive-support ranks within a caller-established state domain. Excluded
/// zero-probability event states supply no shortcut to positive event progress.
#[implements("FR-196-AC-15", "FR-920-AC-8", "FR-920-AC-11")]
pub(super) fn ranks_where(
    product: &ProbProduct,
    policy: &[Option<usize>],
    committed: &[bool],
    included: impl Fn(ProbStateId) -> bool,
    candidate: &mut CandidateBudget<'_>,
) -> Result<Vec<Option<u64>>, ProbabilityDocumentError> {
    let count = product.states.len();
    if committed.len() != count {
        return Err(ProbabilityDocumentError::Malformed);
    }
    candidate.reserve(count.saturating_mul(
        std::mem::size_of::<Vec<usize>>()
            + std::mem::size_of::<Option<u64>>()
            + std::mem::size_of::<usize>(),
    ))?;
    let mut reverse = vec![Vec::new(); count];
    let mut rank: Vec<Option<u64>> = vec![None; count];
    let mut queue = VecDeque::new();
    queue.try_reserve_exact(count).map_err(|_| {
        ProbabilityDocumentError::KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
            requested: count.saturating_mul(std::mem::size_of::<usize>()),
        })
    })?;
    for state in product.ids() {
        tick(candidate)?;
        if !included(state) {
            continue;
        }
        if committed[state.index()]
            || product
                .decided
                .iter()
                .any(|(terminal, _)| *terminal == state)
        {
            rank[state.index()] = Some(0);
            queue.push_back(state.index());
            continue;
        }
        let choice =
            policy_action(product, state, policy).ok_or(ProbabilityDocumentError::Malformed)?;
        for step in
            action_steps(product, state, &choice).ok_or(ProbabilityDocumentError::Malformed)?
        {
            tick(candidate)?;
            if step.probability > Rational::from_integer(filament_exact::Integer::from(0_u64))
                && included(step.to)
            {
                let targets = &mut reverse[step.to.index()];
                if targets.len() == targets.capacity() {
                    let capacity = targets.capacity().saturating_mul(2).max(1);
                    let requested = capacity
                        .checked_mul(std::mem::size_of::<usize>())
                        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
                    candidate.reserve(requested)?;
                    targets
                        .try_reserve_exact(capacity - targets.len())
                        .map_err(|_| {
                            ProbabilityDocumentError::KeyEncoding(
                                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                            )
                        })?;
                }
                reverse[step.to.index()].push(state.index());
            }
        }
    }
    while let Some(next) = queue.pop_front() {
        tick(candidate)?;
        let following = rank[next]
            .ok_or(ProbabilityDocumentError::Malformed)?
            .checked_add(1)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        for previous in &reverse[next] {
            tick(candidate)?;
            if rank[*previous].is_none() {
                rank[*previous] = Some(following);
                queue.push_back(*previous);
            }
        }
    }
    for state in product.ids() {
        tick(candidate)?;
        if included(state) && rank[state.index()].is_none() {
            return Err(ProbabilityDocumentError::Malformed);
        }
    }
    Ok(rank)
}

#[implements("FR-203-AC-29", "FR-204-AC-45")]
fn tick(candidate: &mut CandidateBudget<'_>) -> Result<(), ProbabilityDocumentError> {
    let mut admission = candidate.admission();
    filament_exact::IntegerDecimalBudget::work(&mut admission, 1)
        .map_err(|_| admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied))
}

#[implements("FR-203-AC-29", "FR-204-AC-45")]
pub(super) fn build_product(
    cx: &ProductCx<'_>,
    mut request: ProductRequest<'_>,
    candidate_budget: Option<&mut candidate::CandidateBudget<'_>>,
    accounting: &mut accounting::Capture,
) -> Step<(ProbBuild, Option<PropertyMonitor>)> {
    let claim = cx.claim;
    let limits = cx.limits;
    let cancel = cx.cancel;
    let work = &cx.work;
    let simulation = &cx.simulation;
    let subject = cx.subject();
    let built = if let Some(budget) = candidate_budget {
        use crate::exact_probabilistic::{
            build_retaining_monitor_with_key_budget_and_policy, BudgetedProductError,
        };
        record_work_checkpoint(ExactWorkPhase::ProofOnlyBuild, work, false);
        let identity = budget.identity;
        let mut admission = budget.admission();
        let proof_bounds = std::mem::take(&mut request.subject.proof_bounds);
        match build_retaining_monitor_with_key_budget_and_policy(
            accounting::product(accounting, request),
            identity,
            &mut admission,
            work.clone(),
            cancel,
            accounting.policy(),
            candidate::NativeProbabilityOperations,
        ) {
            Ok(built) => built,
            Err(BudgetedProductError::Product(error)) => {
                return stop(build_refusal(error, subject))
            }
            Err(BudgetedProductError::Key(error)) => {
                return stop(document_failure_at_claim(
                    admission.refusal(error),
                    subject,
                    claim,
                ));
            }
            Err(BudgetedProductError::Undefined(_)) => {
                record_work_checkpoint(ExactWorkPhase::ProofOnlyBuild, work, true);
                // The proof-only budgeted builder does not retain a failing path.
                // Re-explore only that case under the same finite state, edge,
                // expansion and evaluation limits; keys are bounded by the
                // model identity owner, then admitted again by native replay.
                let undefined_request = ProductRequest {
                    subject: fsl_eval::model_subject::ModelSubject {
                        simulation: simulation.clone(),
                        proof_bounds,
                    },
                    claim,
                    limits,
                };
                record_work_checkpoint(ExactWorkPhase::UndefinedReexploration, work, false);
                let result = build_retaining_monitor_with_policy(
                    accounting::product(accounting, undefined_request),
                    work.clone(),
                    cancel,
                    accounting.policy(),
                    None,
                    candidate::NativeProbabilityOperations,
                );
                record_work_checkpoint(
                    ExactWorkPhase::UndefinedReexploration,
                    work,
                    result.is_ok(),
                );
                match result {
                    Ok(built) => built,
                    Err(error) => return stop(build_refusal(error, subject)),
                }
            }
        }
    } else {
        match build_retaining_monitor_with_policy(
            accounting::product(accounting, request),
            work.clone(),
            cancel,
            accounting.policy(),
            None,
            candidate::NativeProbabilityOperations,
        ) {
            Ok(built) => built,
            Err(error) => return stop(build_refusal(error, subject)),
        }
    };
    Ok(built)
}
