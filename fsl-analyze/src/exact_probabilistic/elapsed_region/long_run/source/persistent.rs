// SPDX-License-Identifier: AGPL-3.0-or-later
//! A preserved original clock with a finite bound excludes divergent time.

use super::*;
use filament_checked::model::task::ClockOp;

impl Source {
    /// From each original position, a live clock bounded and preserved across
    /// every reachable frame/post grows by exactly elapsed time. Reverse
    /// reachability from independently bad clock premises restricts this
    /// sufficient theorem to each suffix; unrelated idle branches do not
    /// invalidate a bounded source. The finite source supplies a uniform bound.
    /// Other clocks may be created, removed or carried. No abstract elapsed
    /// edge, numerical policy, fairness condition or predicate value is used.
    #[implements("FR-204-AC-44", "FR-921-AC-33")]
    #[implements("FR-204-AC-45")]
    pub(crate) fn mark_ready_persistent_locks(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        admission: &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<bool, Error> {
        let count = timed.places().len();
        let states = self.positions.len();
        let mut proved = Vec::new();
        reserve_capacity(admission, &mut proved, states)?;
        collection_work(admission, Some(states))?;
        proved.resize(states, false);
        for place in 0..count {
            let mut bad = Vec::new();
            reserve_capacity(admission, &mut bad, states)?;
            collection_work(admission, Some(states))?;
            bad.resize(states, false);
            for (at, position) in self.positions.iter().enumerate() {
                admission
                    .work(
                        u64::try_from(position.geometry.live.len().saturating_add(1))
                            .unwrap_or(u64::MAX),
                    )
                    .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
                admission
                    .work(u64::try_from(self.dead.len()).unwrap_or(u64::MAX))
                    .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
                if self.dead.contains(&ProbStateId(at)) {
                    bad[at] = true;
                    continue;
                }
                let invariants = admitted_invariants(timed, &position.model, admission)?;
                admission
                    .work(u64::try_from(invariants.len()).unwrap_or(u64::MAX))
                    .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
                if !position.geometry.live.contains(&place)
                    || !invariants.iter().any(|bound| {
                        bound.place() == place
                            && matches!(
                                bound.op(),
                                ClockOp::Less | ClockOp::LessOrEqual | ClockOp::Equal
                            )
                    })
                {
                    bad[at] = true;
                    continue;
                }
                let cancel = admission.cancel();
                let expansion = timed
                    .guarded_expansion_with_budget(
                        &position.model,
                        IdentityLimits::default(),
                        admission,
                        cancel,
                    )
                    .map_err(|error| Error::Document(admission.refusal(error)))??;
                if let Some(finding) = expansion.undefined {
                    return Err(Error::Timed(timed.undefined_stop(finding)));
                }
                if let Some(finding) = expansion.refused {
                    return Err(Error::Timed(timed.refused_stop(finding)));
                }
                // With no operation to take, a strict bound is only approached:
                // its flow ends at no attained endpoint (FR-204-AC-44).
                if expansion.steps.is_empty()
                    && !invariants.iter().any(|bound| {
                        bound.place() == place
                            && matches!(bound.op(), ClockOp::LessOrEqual | ClockOp::Equal)
                    })
                {
                    bad[at] = true;
                    continue;
                }
                for step in &expansion.steps {
                    admission
                        .work(
                            u64::try_from(
                                step.resets()
                                    .len()
                                    .saturating_add(step.carries().len())
                                    .saturating_add(1),
                            )
                            .unwrap_or(u64::MAX),
                        )
                        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
                    if !step.task_releases().is_empty()
                        || !admitted_live(timed, &timed.places()[place], step.post(), admission)?
                        || step.resets().iter().any(|(to, _)| *to == place)
                        || step
                            .carries()
                            .iter()
                            .any(|(to, from)| *to == place && to != from)
                    {
                        bad[at] = true;
                        break;
                    }
                }
            }
            let bad = support_predecessors(&self.product, bad, |_| true, admission)?;
            for (at, bad) in bad.into_iter().enumerate() {
                admission
                    .work(1)
                    .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
                proved[at] |= !bad;
            }
        }
        let mut changed = false;
        for (at, position) in self.positions.iter().enumerate() {
            admission
                .work(
                    u64::try_from(self.physical_locks.len())
                        .unwrap_or(u64::MAX)
                        .saturating_add(1),
                )
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            let state = ProbStateId(at);
            if !proved[at]
                || !matches!(
                    position.control,
                    GeneralLongRunControl::Ready { .. } | GeneralLongRunControl::Tied { .. }
                )
                || position.tail != DigitalTail::Running
                || position.selected.is_some()
                || position.pending.is_some()
                || self.physical_locks.contains(&state)
            {
                continue;
            }
            reserve_capacity(admission, &mut self.physical_locks, 1)?;
            self.physical_locks.push(state);
            admission
                .work(
                    u64::try_from(self.product.decided.len())
                        .unwrap_or(u64::MAX)
                        .saturating_add(1),
                )
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            if !self.product.decided.iter().any(|(old, _)| *old == state) {
                reserve_capacity(admission, &mut self.product.decided, 1)?;
                self.product
                    .decided
                    .push((state, fsl_eval::probabilistic::MonitorVerdict::Reject));
            }
            changed = true;
        }
        if changed {
            let decided = &self.product.decided;
            admission
                .work(
                    u64::try_from(self.dead.len())
                        .unwrap_or(u64::MAX)
                        .saturating_mul(
                            u64::try_from(decided.len())
                                .unwrap_or(u64::MAX)
                                .saturating_add(1),
                        ),
                )
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            self.dead
                .retain(|state| !decided.iter().any(|(known, _)| known == state));
        }
        Ok(changed)
    }
}
