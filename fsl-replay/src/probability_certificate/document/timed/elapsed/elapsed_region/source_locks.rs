// SPDX-License-Identifier: AGPL-3.0-or-later
//! General queries of the existing independent original-source lock owner.

use super::*;
use ix_trace_rs::implements;

impl Context<'_, '_, '_> {
    pub(super) fn source_timed_failure(
        &self,
        error: fsl_eval::simulation::model::TimedStop,
    ) -> Error {
        use fsl_eval::simulation::model::TimedStop;
        match error {
            TimedStop::Expansion(_) | TimedStop::MaxClocks { .. } => {
                crate::probability_certificate::document::reset_long_run::timed_stop(error)
            }
            TimedStop::Undefined(_)
            | TimedStop::Undecided(_)
            | TimedStop::UnplacedElement { .. } => Error::Unsupported,
        }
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
        transition: &impl quire_canonical::Encode,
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

    fn same_reward(
        &mut self,
        left: &filament_exact::Value,
        right: &filament_exact::Value,
    ) -> Result<bool, Error> {
        use filament_exact::Value;
        match (left, right) {
            (Value::Integer(left), Value::Integer(right)) => {
                self.work(
                    usize::try_from(left.as_big().bits().saturating_add(right.as_big().bits()))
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
                    .as_big()
                    .bits()
                    .saturating_add(left.magnitude().denominator().as_big().bits())
                    .saturating_add(right.magnitude().numerator().as_big().bits())
                    .saturating_add(right.magnitude().denominator().as_big().bits());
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
) -> Option<CheckerRegion> {
    if native_caps.len() != source_caps.len()
        || native_caps
            .iter()
            .zip(source_caps)
            .any(|(native, source)| native < source)
        || CheckerRegion::from_places(native_caps, &region.places()).as_ref() != Some(region)
    {
        return None;
    }
    // All valuations in this cell have the same capped integer/fraction data.
    // The existing region owner compacts ranks after saturated slots disappear.
    let mut values = region.representative(scale)?;
    values.push(zero());
    let mut caps = source_caps.to_vec();
    caps.push(2);
    CheckerRegion::from_valuation(&values, &caps, scale)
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
    meter: &mut filament_exact::Meter,
    storage: &mut u64,
) -> Result<Option<Vec<bool>>, Error> {
    let result = (|| {
        if scale == 0
            || timed.carries_clocks()
            || timed.is_free_delay()
            || timed.tick_period().is_some()
            || timed.source().source != fsl_semantics::check::TimeSourceKind::Dense
            || !matches!(claim.scheduler, fsl_semantics::check::ProbScheduler::Every)
            || super::super::super::admission::delays_of(timed.system(), claim)?
                != fsl_eval::simulation::model::DelayClass::Free
        {
            return Ok(None);
        }
        let caps = place_caps(timed, scale)?;
        if caps.len() != native_caps.len()
            || caps
                .iter()
                .zip(native_caps)
                .any(|(source, native)| source > native)
        {
            return Ok(None);
        }
        let mut ctx = Context {
            system: timed.system(),
            timed,
            query: None,
            claim,
            binding: None,
            scale,
            route: TimedProbabilityRoute::Region,
            given: false,
            caps,
            window: 0,
            threshold: 0,
            threshold_negative: false,
            limits,
            cancel,
            meter,
            storage,
            edges: 0,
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
        ctx.retain(locks.iter().map(|key| key.len().saturating_add(128)).sum())?;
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
            let Some(region) = project(native, native_caps, &ctx.caps, scale) else {
                return Ok(None);
            };
            let position = Position {
                state: (*state).clone(),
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
            ctx.retain(projection.len())?;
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

    #[trace("FR-921-AC-33", "FSpec-FR-725-AC-16")]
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
        let projected = project(&native, &[4, 4], &[4, 2], 2).unwrap();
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
        assert!(project(&native, &[4, 4], &[5, 2], 2).is_none());
        assert!(project(&native, &[4, 3], &[4, 2], 2).is_none());
    }

    pub(in super::super) fn original_source(
        bounded: bool,
        predicate: bool,
        check: impl FnOnce(
            &TimedSystem<'_, '_>,
            &CheckedProbabilisticClaim,
            ProbabilityDocumentLimits,
            &Cancel,
            &mut filament_exact::Meter,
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
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Upper")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &original.subject).unwrap();
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        check(&timed, original, limits, &cancel, &mut meter, &mut storage);
    }

    #[trace("FR-877-AC-12", "FR-877-AC-17", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    #[test]
    fn original_source_bound_proves_lock_and_divergent_exit_prevents_it() {
        for bounded in [true, false] {
            original_source(
                bounded,
                true,
                |timed, original, limits, cancel, meter, storage| {
                    let initial = timed.initial().pop().unwrap();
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
            .graph()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name == "Upper")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &original.subject).unwrap();
        let cancel = Cancel::new();
        let limits = ProbabilityDocumentLimits::for_exact(
            &crate::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = limits.accounting_meter(&cancel);
        let mut storage = 0;
        let initial = timed.initial().pop().unwrap();
        let caps = place_caps(&timed, 1).unwrap();
        let region = CheckerRegion::from_valuation(initial.clocks().values(), &caps, 1).unwrap();
        assert_eq!(memberships(&timed, original, 1, &caps, &[(initial.discrete(), &region)], limits, &cancel, &mut meter, &mut storage).unwrap(), Some(vec![false]),
            "the infinite positive-delay retry path has probability zero but stays in the complete source support");
    }

    #[trace("FR-204-AC-45", "FR-921-AC-33")]
    #[test]
    fn source_lock_rebuild_preserves_original_storage_denial() {
        original_source(
            true,
            true,
            |timed, original, mut limits, cancel, meter, storage| {
                let initial = timed.initial().pop().unwrap();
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
