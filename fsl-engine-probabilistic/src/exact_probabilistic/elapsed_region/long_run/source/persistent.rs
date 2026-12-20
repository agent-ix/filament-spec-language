// SPDX-License-Identifier: AGPL-3.0-or-later
//! A preserved original clock with a finite bound excludes divergent time.

use super::*;
use crate::exact_probabilistic::route::ProbabilityFunding;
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
    pub fn mark_ready_persistent_locks<'fund>(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        admission: &mut impl ProbabilityFunding<'fund>,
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
                    .poll()
                    .map_err(|_| admission.denied())?;
                admission
                    .poll()
                    .map_err(|_| admission.denied())?;
                if self.dead.contains(&ProbStateId(at)) {
                    bad[at] = true;
                    continue;
                }
                let invariants = admitted_invariants(timed, &position.model, admission)?;
                admission
                    .poll()
                    .map_err(|_| admission.denied())?;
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
                let item = admission.item();
                let expansion = timed.guarded_expansion_with_budget(
                    &position.model,
                    IdentityLimits::default(),
                    &mut item.ctx_mut(),
                );
                let expansion =
                    expansion.map_err(|error| Error::Document(admission.refusal(error)))??;
                if let Some(finding) = expansion.undefined {
                    let stop = timed.undefined_stop(finding, &item.ctx());
                    return Err(Error::Timed(stop));
                }
                if let Some(finding) = expansion.refused {
                    return Err(Error::Timed(timed.refused_stop(finding)));
                }
                // With no operation to take, the tightest bound of every clock
                // decides where time stops; a strict one is only approached, so
                // its flow ends at no attained endpoint (FR-204-AC-44).
                if expansion.steps.is_empty() {
                    let attained = TimedSystem::upper_bounds_attained(&invariants, &item.ctx());
                    if !item.kernel(attained)? {
                        bad[at] = true;
                        continue;
                    }
                }
                for step in &expansion.steps {
                    admission
                        .poll()
                        .map_err(|_| admission.denied())?;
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
                    .poll()
                    .map_err(|_| admission.denied())?;
                proved[at] |= !bad;
            }
        }
        let mut changed = false;
        for (at, position) in self.positions.iter().enumerate() {
            admission
                .poll()
                .map_err(|_| admission.denied())?;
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
                .poll()
                .map_err(|_| admission.denied())?;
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
                .poll()
                .map_err(|_| admission.denied())?;
            self.dead
                .retain(|state| !decided.iter().any(|(known, _)| known == state));
        }
        Ok(changed)
    }
}
