// SPDX-License-Identifier: AGPL-3.0-or-later
//! General queries of the existing independent original-source lock owner.

use super::*;
use crate::probability_certificate::region_key::NativeRegionKey;
use ix_trace_rs::implements;

impl Context<'_, '_, '_> {
    pub(super) fn source_timed_failure(
        &self,
        error: fsl_eval::simulation::model::TimedStop,
    ) -> Error {
        use fsl_eval::simulation::model::TimedStop;
        match error {
            TimedStop::Expansion(_)
            | TimedStop::PredicateAccounting(_)
            | TimedStop::PredicateAllocation { .. }
            | TimedStop::MaxClocks { .. } => {
                crate::probability_certificate::document::reset_long_run::timed_stop(error)
            }
            TimedStop::Undefined(_)
            | TimedStop::Undecided(_)
            | TimedStop::PredicateReadingRefused(_)
            | TimedStop::UnplacedElement { .. } => Error::Unsupported,
        }
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_vector<T>(&mut self, capacity: usize) -> Result<Vec<T>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let result = {
            let scope = crate::probability_certificate::ModelKeyScope::new(
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                self.cancel,
            );
            scope.vector(capacity)
        };
        result.map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_caps(&mut self) -> Result<Vec<u64>, Error> {
        let len = self
            .caps
            .len()
            .checked_add(1)
            .ok_or(Error::KeySizeOverflow)?;
        self.retain(
            len.checked_mul(std::mem::size_of::<u64>())
                .ok_or(Error::KeySizeOverflow)?,
        )?;
        let mut caps = Vec::with_capacity(len);
        caps.extend_from_slice(&self.caps);
        caps.push(2);
        Ok(caps)
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_rational_copy(&mut self, value: &Rational) -> Result<Rational, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        self.system
            .clone_rational_with_budget(
                value,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                self.cancel,
            )
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_values_copy(
        &mut self,
        values: &[Rational],
    ) -> Result<Vec<Rational>, Error> {
        self.work(values.len())?;
        self.retain(
            values
                .len()
                .checked_mul(std::mem::size_of::<Rational>())
                .ok_or(Error::KeySizeOverflow)?,
        )?;
        let mut copied = Vec::new();
        copied.try_reserve_exact(values.len()).map_err(|_| {
            Error::KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: values.len().saturating_mul(std::mem::size_of::<Rational>()),
            })
        })?;
        for value in values {
            copied.push(self.source_rational_copy(value)?);
        }
        Ok(copied)
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_delay_staging(
        &mut self,
        values: &[Rational],
        delay: &Rational,
    ) -> Result<(), Error> {
        self.retain(
            values
                .len()
                .checked_mul(std::mem::size_of::<Rational>())
                .ok_or(Error::KeySizeOverflow)?,
        )?;
        for value in values {
            self.work(1)?;
            let bits = value
                .numerator()
                .magnitude_bits()
                .checked_add(delay.denominator().magnitude_bits())
                .zip(
                    delay
                        .numerator()
                        .magnitude_bits()
                        .checked_add(value.denominator().magnitude_bits()),
                )
                .and_then(|(left, right)| left.max(right).checked_add(1))
                .zip(
                    value
                        .denominator()
                        .magnitude_bits()
                        .checked_add(delay.denominator().magnitude_bits()),
                )
                .and_then(|(numerator, denominator)| {
                    numerator.div_ceil(64).checked_add(denominator.div_ceil(64))
                })
                .and_then(|words| words.checked_mul(8))
                .and_then(|bytes| usize::try_from(bytes).ok())
                .ok_or(Error::KeySizeOverflow)?;
            self.retain(bits)?;
        }
        Ok(())
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_initial(&mut self) -> Result<Vec<TimedState>, Error> {
        let timed = self.timed;
        for (_, field) in timed.model().clock_fields() {
            self.work(field.path().len().saturating_add(1))?;
            if field.path().iter().any(|part| {
                matches!(
                    part,
                    filament_checked::model::timed::ClockPlaceStep::Slot(_)
                )
            }) {
                return Err(Error::Unsupported);
            }
        }
        let system = self.system;
        let [initial] = system.initial_states()? else {
            return Err(Error::Unsupported);
        };
        self.fixed(initial)?;
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        self.timed
            .initial_with_budget(
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                self.cancel,
            )
            .map_err(|error| admission.expansion_refusal(error))
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_model_copy(
        &mut self,
        state: &ModelSimState,
    ) -> Result<ModelSimState, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        self.system
            .clone_state_with_budget(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                self.cancel,
            )
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_zero_region(&mut self) -> Result<CheckerRegion, Error> {
        let caps = self.source_caps()?;
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        CheckerRegion::zero_with_budget(&caps, &mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))?
            .ok_or(Error::Unsupported)
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_position(&mut self, position: &Position) -> Result<Position, Error> {
        if !position.pending.is_empty() {
            return Err(Error::Unsupported);
        }
        let state = self.source_model_copy(&position.state)?;
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let region = position
            .region
            .clone_with_budget(&mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))?;
        Ok(Position {
            state,
            region,
            phase: position.phase,
            tail: position.tail,
            pending: Vec::new(),
        })
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_representative(
        &mut self,
        region: &CheckerRegion,
    ) -> Result<Vec<Rational>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        region
            .representative_with_budget(self.scale, &mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))?
            .ok_or(Error::Unsupported)
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_delay(
        &mut self,
        region: &CheckerRegion,
    ) -> Result<Option<Rational>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        region
            .representative_delay_with_budget(self.scale, &mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_reset(
        &mut self,
        region: &CheckerRegion,
        index: usize,
        value: u64,
    ) -> Result<CheckerRegion, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        region
            .reset_with_budget(index, value, &mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))?
            .ok_or(Error::Unsupported)
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_successor(
        &mut self,
        region: &CheckerRegion,
    ) -> Result<CheckerRegion, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        region
            .successor_with_budget(&mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_post_region(
        &mut self,
        region: &CheckerRegion,
        step: &fsl_eval::simulation::model::GuardedStep,
    ) -> Result<CheckerRegion, Error> {
        if !step.carries().is_empty() {
            return Err(Error::Unsupported);
        }
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let mut next = region
            .clone_with_budget(&mut admission, self.cancel)
            .map_err(|error| admission.refusal(error))?;
        for (index, value) in step.resets() {
            self.work(1)?;
            if value.numerator().magnitude_bits() > 64 || value.denominator().magnitude_bits() > 64
            {
                return Err(Error::Unsupported);
            }
            let numerator = value
                .numerator()
                .to_u64()
                .map(u128::from)
                .and_then(|value| value.checked_mul(u128::from(self.scale)))
                .ok_or(Error::Unsupported)?;
            let denominator = value
                .denominator()
                .to_u64()
                .filter(|value| *value != 0)
                .map(u128::from)
                .ok_or(Error::Unsupported)?;
            if numerator % denominator != 0 {
                return Err(Error::Unsupported);
            }
            let ticks = u64::try_from(numerator / denominator).map_err(|_| Error::Unsupported)?;
            next = self.source_reset(&next, *index, ticks)?;
        }
        Ok(next)
    }

    /// Encode source geometry through the same ordinary native metadata owner.
    #[implements("FR-196-AC-6", "FR-204-AC-45", "FR-921-AC-33")]
    pub(super) fn source_region_key(
        &mut self,
        position: &Position,
        private_clock: bool,
    ) -> Result<ProbabilityProductKey, Error> {
        if !position.pending.is_empty() || self.source_clock_identities.len() != self.caps.len() {
            return Err(Error::Unsupported);
        }
        let projected;
        let region = if private_clock {
            &position.region
        } else {
            let mut admission = crate::ProbabilityKeyAdmission::new(
                self.meter,
                self.storage,
                self.limits.storage_bytes,
                self.cancel,
            );
            projected = position
                .region
                .project_prefix_with_budget(&self.caps, false, &mut admission, self.cancel)
                .map_err(|error| admission.refusal(error))?
                .ok_or(Error::Unsupported)?;
            &projected
        };
        self.retain(
            self.caps
                .len()
                .checked_mul(std::mem::size_of::<RegionClock>())
                .ok_or(Error::KeySizeOverflow)?,
        )?;
        self.work(self.caps.len())?;
        let mut clocks = Vec::with_capacity(self.caps.len());
        for (index, cap) in self.caps.iter().enumerate() {
            clocks.push(RegionClock {
                identity: JsonValue::Null,
                cap: *cap,
                place: region.place(index).ok_or(Error::Unsupported)?,
            });
        }
        let claim_clocks = if private_clock {
            self.retain(std::mem::size_of::<ClaimClock>())?;
            vec![ClaimClock::Deadline {
                limit: 1,
                place: region.place(self.caps.len()).ok_or(Error::Unsupported)?,
            }]
        } else {
            Vec::new()
        };
        let geometry = RegionKey {
            binding: None,
            discrete: JsonValue::Null,
            unit: JsonValue::Null,
            scale: self.scale,
            clocks,
            claim_clocks,
            tail: if position.tail {
                DigitalTail::IdleEntry
            } else {
                DigitalTail::Running
            },
            monitor: None,
            accumulator: None,
            pending: None,
            corner: None,
        };
        let model = self.state_bytes(&position.state)?;
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        geometry
            .encode_from_canonical_with_budget(
                &model,
                &self.source_clock_identities,
                None,
                self.timed.source().unit_node(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                self.cancel,
            )
            .map_err(|error| admission.refusal(error))
    }

    /// Preserve the legacy source kernel; qualify its equality with the timed
    /// kernel before any General continuation fact can be consumed.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    pub(super) fn source_actions(
        &mut self,
        state: &ModelSimState,
        timed: bool,
    ) -> Result<Vec<fsl_eval::simulation::model::Action>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let actions = if timed {
            self.timed.actions_with_budget_and_findings(
                state,
                identity,
                &mut admission,
                self.cancel,
            )
        } else {
            self.system.actions_with_budget_and_findings(
                state,
                identity,
                &mut admission,
                self.cancel,
            )
        };
        let (actions, findings) = actions.map_err(|error| admission.expansion_refusal(error))?;
        for finding in &findings {
            if matches!(
                finding.refused_evaluation(),
                Some(fsl_eval::simulation::model::ClauseOutcome::Incomplete(_))
            ) {
                return Err(
                    crate::probability_certificate::document::reset_long_run::refused_finding(
                        finding,
                        self.cancel,
                    ),
                );
            }
        }
        if !findings.is_empty() {
            return Err(Error::Unsupported);
        }
        actions.ok_or(Error::Unsupported)
    }

    pub(super) fn state_bytes(&mut self, state: &ModelSimState) -> Result<Vec<u8>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        self.system
            .state_key_bytes_with_budget(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                self.cancel,
            )
            .map_err(|error| admission.refusal(error))
    }

    fn pending_bytes(
        &mut self,
        identity: &fsl_eval::simulation::model::ScheduledIdentity,
        random: &[filament_exact::Value],
    ) -> Result<Vec<u8>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        self.system
            .pending_key_bytes_with_budget(
                identity,
                random,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                self.cancel,
            )
            .map_err(|error| admission.refusal(error))
    }

    fn transition_bytes(
        &mut self,
        transition: &impl filament_canonical::Encode,
    ) -> Result<Vec<u8>, Error> {
        let mut admission = crate::ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        admission
            .encode_identity(
                transition,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|error| admission.refusal(error))
    }

    #[implements("FR-204-AC-45", "FR-921-AC-33")]
    fn same_reward(
        &mut self,
        left: &filament_exact::Value,
        right: &filament_exact::Value,
    ) -> Result<bool, Error> {
        use filament_exact::Value;
        match (left, right) {
            (Value::Integer(left), Value::Integer(right)) => {
                self.work(
                    usize::try_from(left.magnitude_bits().saturating_add(right.magnitude_bits()))
                        .unwrap_or(usize::MAX)
                        .saturating_add(1),
                )?;
                Ok(left == right)
            }
            (Value::Quantity(left), Value::Quantity(right)) => {
                self.scalar(left.magnitude())?;
                self.scalar(right.magnitude())?;
                let bits = left
                    .magnitude()
                    .numerator()
                    .magnitude_bits()
                    .saturating_add(left.magnitude().denominator().magnitude_bits())
                    .saturating_add(right.magnitude().numerator().magnitude_bits())
                    .saturating_add(right.magnitude().denominator().magnitude_bits());
                self.work(
                    usize::try_from(bits)
                        .unwrap_or(usize::MAX)
                        .saturating_add(1),
                )?;
                Ok(left.unit() == right.unit() && left.magnitude() == right.magnitude())
            }
            _ => Ok(false),
        }
    }

    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
    fn same_kernel(&mut self, state: &ModelSimState) -> Result<bool, Error> {
        let legacy = self.source_actions(state, false)?;
        let native = self.source_actions(state, true)?;
        self.work(legacy.len().saturating_add(native.len()))?;
        if legacy.len() != native.len() {
            return Ok(false);
        }
        for (left, right) in legacy.iter().zip(&native) {
            if self.pending_bytes(&left.identity, &[])?
                != self.pending_bytes(&right.identity, &[])?
                || left.draws.len() != right.draws.len()
            {
                return Ok(false);
            }
            let legacy_identity = &left.identity;
            let native_identity = &right.identity;
            for (left, right) in left.draws.iter().zip(&right.draws) {
                self.work(
                    left.random
                        .len()
                        .saturating_add(left.rewards.len())
                        .saturating_add(left.successors.len())
                        .saturating_add(1),
                )?;
                if self.transition_bytes(&left.transition)?
                    != self.transition_bytes(&right.transition)?
                    || left.probability != right.probability
                    || self.pending_bytes(legacy_identity, &left.random)?
                        != self.pending_bytes(native_identity, &right.random)?
                    || left.rewards.len() != right.rewards.len()
                    || left.successors.len() != right.successors.len()
                {
                    return Ok(false);
                }
                for ((ln, lv), (rn, rv)) in left.rewards.iter().zip(&right.rewards) {
                    self.work(1)?;
                    if ln != rn || !self.same_reward(lv, rv)? {
                        return Ok(false);
                    }
                }
                for ((lt, lp), (rt, rp)) in left.successors.iter().zip(&right.successors) {
                    if self.transition_bytes(lt)? != self.transition_bytes(rt)?
                        || self.state_bytes(lp)? != self.state_bytes(rp)?
                    {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }
}

/// A whole refined native cell has one region on the same source grid. Caps
/// may forget distinctions only above source constants; no corner is read.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn project(
    region: &CheckerRegion,
    native_caps: &[u64],
    source_caps: &[u64],
    scale: u64,
    budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Option<CheckerRegion>, fsl_eval::simulation::model::ModelKeyError> {
    if scale == 0 || region.caps() != native_caps || native_caps.len() != source_caps.len() {
        return Ok(None);
    }
    region.project_prefix_with_budget(source_caps, true, budget, cancel)
}

/// Rebuild the original model-only Network on the caller's exact grid, then
/// answer only authenticated source memberships at a freshly reset private z.
/// Unknown source premises return None; quota/cancellation refusals propagate.
#[implements("FR-877-AC-12", "FR-877-AC-17", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[allow(
    clippy::too_many_arguments,
    reason = "original source inputs and caller accounting remain distinct"
)]
pub(super) fn memberships(
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    scale: u64,
    native_caps: &[u64],
    queries: &[(&ModelSimState, &CheckerRegion)],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<Option<Vec<bool>>, Error> {
    let result = (|| {
        if scale == 0
            || timed.carries_clocks()
            || timed.is_free_delay()
            || timed.tick_period().is_some()
            || *timed.source().source() != filament_checked::model::temporal::TimeSourceKind::Dense
            || !matches!(
                claim.scheduler(),
                filament_checked::model::probabilistic::ProbScheduler::Every
            )
            || super::super::super::admission::delays_of(timed.system(), claim)?
                != fsl_eval::simulation::model::DelayClass::Free
        {
            return Ok(None);
        }
        let caps = crate::probability_certificate::document::timed::place_caps_with_admission(
            timed,
            scale,
            &mut |work, bytes| {
                crate::probability_certificate::document::timed::charge_work(
                    meter,
                    cancel,
                    u64::try_from(work).unwrap_or(u64::MAX),
                )?;
                reserve_storage(storage, bytes, limits)
            },
        )?;
        if caps.len() != native_caps.len()
            || caps
                .iter()
                .zip(native_caps)
                .any(|(source, native)| source > native)
        {
            return Ok(None);
        }
        reserve_storage(
            storage,
            timed
                .places()
                .len()
                .checked_mul(std::mem::size_of::<Vec<u8>>())
                .ok_or(Error::KeySizeOverflow)?,
            limits,
        )?;
        let mut source_clock_identities = Vec::<Vec<u8>>::with_capacity(timed.places().len());
        for index in 0..timed.places().len() {
            let mut admission =
                crate::ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
            let bytes = timed
                .ordinary_clock_place_identity_bytes_with_budget(
                    index,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &mut admission,
                    cancel,
                )
                .map_err(|error| admission.refusal(error))?;
            source_clock_identities.push(bytes);
        }
        let mut ctx = Context {
            system: timed.system(),
            timed,
            query: None,
            claim,
            binding: None,
            scale,
            route: TimedProbabilityRoute::Region,
            delays: fsl_eval::simulation::model::DelayClass::Free,
            caps,
            window: 0,
            threshold: 0,
            threshold_negative: false,
            limits,
            cancel,
            meter,
            storage,
            edges: 0,
            source_clock_identities,
        };
        let source = ctx.enumerate(true, &BTreeSet::new())?;
        // A mismatch at any reached data state prevents induction from the
        // original roots; no facts are obtained from an incomplete kernel.
        let mut checked = BTreeSet::new();
        for position in &source.positions {
            ctx.work(1)?;
            let key = ctx.state_bytes(&position.state)?;
            if checked.contains(&key) {
                continue;
            }
            if !ctx.same_kernel(&position.state)? {
                return Ok(None);
            }
            ctx.retain(std::mem::size_of::<Vec<u8>>().saturating_add(128))?;
            checked.insert(key);
        }
        let edges = source
            .actions
            .iter()
            .flatten()
            .map(|action| action.edges.len())
            .sum::<usize>();
        // Existing source SCC and predecessor passes allocate index sets and
        // reverse adjacency. Admit their staging from the same original meter.
        ctx.retain(
            source
                .positions
                .len()
                .saturating_mul(1024)
                .saturating_add(edges.saturating_mul(64)),
        )?;
        let locks = super::source_locks(&mut ctx, &source)?;

        ctx.retain(
            source
                .keys
                .len()
                .saturating_mul(128)
                .saturating_add(queries.len()),
        )?;
        let reached = source.keys.iter().collect::<BTreeSet<_>>();
        let mut facts = Vec::with_capacity(queries.len());
        for (state, native) in queries {
            ctx.work(native_caps.len().saturating_add(1))?;
            ctx.fixed(state)?;
            let region = {
                let mut admission = crate::ProbabilityKeyAdmission::new(
                    ctx.meter,
                    ctx.storage,
                    ctx.limits.storage_bytes,
                    ctx.cancel,
                );
                project(
                    native,
                    native_caps,
                    &ctx.caps,
                    scale,
                    &mut admission,
                    cancel,
                )
                .map_err(|error| admission.refusal(error))?
            };
            let Some(region) = region else {
                return Ok(None);
            };
            let state = ctx.source_model_copy(state)?;
            let position = Position {
                state,
                region,
                phase: Measure::Inactive,
                tail: false,
                pending: Vec::new(),
            };
            let key = ctx.key(&position, true)?;
            if !reached.contains(&key) {
                return Ok(None);
            }
            let projection = ctx.model_projection(&position)?;
            facts.push(locks.contains(&projection));
        }
        Ok(Some(facts))
    })();
    match result {
        Err(Error::Unsupported) => Ok(None),
        other => other,
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-16", "FR-204-AC-45")]
    #[test]
    fn source_lock_projection_retains_open_cells_and_refuses_inadequate_caps() {
        let native = CheckerRegion::from_places(
            &[4, 4],
            &[
                ClockPlace::Open {
                    integer: 0,
                    class: 2,
                },
                ClockPlace::Open {
                    integer: 1,
                    class: 1,
                },
            ],
        )
        .unwrap();
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut admission = crate::ProbabilityKeyAdmission::new(
            meter,
            &mut storage,
            limits.storage_bytes,
            &cancel,
        );
        let projected = project(&native, &[4, 4], &[4, 2], 2, &mut admission, &cancel)
            .unwrap()
            .unwrap();
        assert_eq!(
            projected.places(),
            vec![
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
                ClockPlace::Saturated,
                ClockPlace::Integer(0),
            ]
        );
        assert!(
            project(&native, &[4, 4], &[5, 2], 2, &mut admission, &cancel)
                .unwrap()
                .is_none()
        );
        assert!(
            project(&native, &[4, 3], &[4, 2], 2, &mut admission, &cancel)
                .unwrap()
                .is_none()
        );
        let clone = native.clone_with_budget(&mut admission, &cancel).unwrap();
        assert_eq!(clone, native);
        assert_eq!(
            native
                .representative_with_budget(2, &mut admission, &cancel)
                .unwrap(),
            native.representative(2)
        );
        assert_eq!(
            native
                .successor_with_budget(&mut admission, &cancel)
                .unwrap(),
            native.successor()
        );
        assert_eq!(
            native
                .reset_with_budget(0, 0, &mut admission, &cancel)
                .unwrap(),
            Some(native.reset(0, 0))
        );
        drop(admission);
        let before = storage;
        let mut denied =
            crate::ProbabilityKeyAdmission::new(meter, &mut storage, before, &cancel);
        let error = project(&native, &[4, 4], &[4, 2], 2, &mut denied, &cancel).unwrap_err();
        assert!(
            matches!(denied.refusal(error), Error::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound, .. } if bound == before)
        );
        assert_eq!(
            storage, before,
            "denied coordinate vectors are not allocated or charged after the fact"
        );
    }

    pub(in super::super) fn original_source(
        bounded: bool,
        predicate: bool,
        check: impl FnOnce(
            &TimedSystem<'_, '_>,
            &CheckedProbabilisticClaim,
            ProbabilityDocumentLimits,
            &Cancel,
            &ProbabilityCheck<'_>,
            &mut u64,
        ),
    ) {
        let package = crate::timed_world::document(&["x"], &[("tick", &["phase"])]);
        let invariant = if bounded {
            "time invariant Bound when { true } { self.x <= 1 ms }"
        } else {
            ""
        };
        let body = format!(
            "{}\n\
            pre Tick using v on M::Call::tick {{ true }}\n\
            post Ticked using v on M::Call::tick {{ self.phase = 0 }}\n\
            {invariant}\n\
            probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
            {{ long_run_fraction holds({predicate}) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&package, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let original = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Upper")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, original.subject()).unwrap();
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        check(&timed, original, limits, &cancel, meter, &mut storage);
    }

    #[trace("FR-877-AC-12", "FR-877-AC-17", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn original_source_bound_proves_lock_and_divergent_exit_prevents_it() {
        for bounded in [true, false] {
            original_source(
                bounded,
                true,
                |timed, original, limits, cancel, meter, storage| {
                    let initial = timed
                        .initial()
                        .expect("the fixture initial domain constructs")
                        .pop()
                        .unwrap();
                    let caps = place_caps(timed, 1).unwrap();
                    let region =
                        CheckerRegion::from_valuation(initial.clocks().values(), &caps, 1).unwrap();
                    let facts = memberships(
                        timed,
                        original,
                        1,
                        &caps,
                        &[(initial.discrete(), &region)],
                        limits,
                        cancel,
                        meter,
                        storage,
                    )
                    .unwrap();
                    assert_eq!(
                        facts,
                        Some(vec![bounded]),
                        "only the bounded original support has no time-divergent continuation"
                    );
                    let foreign =
                        CheckerRegion::from_places(&caps, &vec![ClockPlace::Saturated; caps.len()])
                            .unwrap();
                    if bounded {
                        assert!(
                            memberships(
                                timed,
                                original,
                                1,
                                &caps,
                                &[(initial.discrete(), &foreign)],
                                limits,
                                cancel,
                                meter,
                                storage
                            )
                            .unwrap()
                            .is_none(),
                            "a structurally valid but unreachable source region supplies no fact"
                        );
                    }
                },
            );
        }
    }
    #[trace("FR-877-AC-12", "FR-877-AC-17", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn probability_zero_divergence_in_original_support_prevents_source_lock() {
        let mut package: JsonValue = serde_json::from_slice(&crate::timed_world::document(
            &["x"],
            &[("tick", &["phase", "x"]), ("stop", &["phase"])],
        ))
        .unwrap();
        package["types"][1]["operations"][0]["params"] = json!([{
            "identity": crate::timed_world::ident("Call/tick/b"), "name":"b", "typeRef":crate::timed_world::ident("Phase"),
            "presence":"required", "nullable":false, "defaultKind":"none",
            "multiplicity":{"lower":1,"upper":1,"ordered":false,"unique":true},
            "origin":{"generated":{"generatorIdentity":crate::timed_world::ident("Call/tick/b"),
                "generatorVersion":"1.0.0", "inputIdentities":[crate::timed_world::ident("Call/tick/b")]}}
        }]);
        let body = format!(
            "{}\n\
            pre Tick using v on M::Call::tick {{ self.phase = 0 }}\n\
            post Ticked using v on M::Call::tick {{ self.phase = b and self.x = 0 ms }}\n\
            random Call::tick(b) ~ {{ 0: 1, 1: 1 }};\n\
            pre Stop using v on M::Call::stop {{ self.phase = 1 }}\n\
            post Stopped using v on M::Call::stop {{ self.phase = 1 }}\n\
            time invariant Bound when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
            probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
            {{ long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        );
        let bytes = serde_json::to_vec(&package).unwrap();
        let world = crate::timed_world::world(&bytes, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let original = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Upper")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, original.subject()).unwrap();
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let initial = timed
            .initial()
            .expect("the fixture initial domain constructs")
            .pop()
            .unwrap();
        let caps = place_caps(&timed, 1).unwrap();
        let region = CheckerRegion::from_valuation(initial.clocks().values(), &caps, 1).unwrap();
        assert_eq!(memberships(&timed, original, 1, &caps, &[(initial.discrete(), &region)], limits, &cancel, meter, &mut storage).unwrap(), Some(vec![false]),
            "the infinite positive-delay retry path has probability zero but stays in the complete source support");
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33")]
    #[test]
    fn source_lock_rebuild_preserves_original_storage_denial() {
        original_source(
            true,
            true,
            |timed, original, mut limits, cancel, meter, storage| {
                let initial = timed
                    .initial()
                    .expect("the fixture initial domain constructs")
                    .pop()
                    .unwrap();
                let caps = place_caps(timed, 1).unwrap();
                let region =
                    CheckerRegion::from_valuation(initial.clocks().values(), &caps, 1).unwrap();
                limits.storage_bytes = *storage;
                assert!(
                    matches!(
                        memberships(
                            timed,
                            original,
                            1,
                            &caps,
                            &[(initial.discrete(), &region)],
                            limits,
                            cancel,
                            meter,
                            storage
                        ),
                        Err(Error::Limit {
                            limit: ProbabilityDocumentLimit::StorageBytes,
                            ..
                        })
                    ),
                    "caller denial is not converted to unknown source membership or a zero payoff"
                );
            },
        );
    }
}
