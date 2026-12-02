// SPDX-License-Identifier: AGPL-3.0-or-later
//! A preserved original clock with a finite bound excludes divergent time.

use super::*;
use filament_checked::model::task::ClockOp;

impl Source {
    /// A clock that is live and bounded in every original source frame, and
    /// preserved by every original guarded post, grows by exactly elapsed time.
    /// The finite source therefore supplies a uniform finite upper bound.
    /// Other clocks may be created, removed or carried. No abstract elapsed
    /// edge, numerical policy, fairness condition or predicate value is used.
    #[implements("FR-204-AC-44", "FR-921-AC-33")]
    pub(super) fn mark_ready_persistent_locks(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        needed: &[bool],
        admission: &mut ProbabilityKeyAdmission<'_>,
    ) -> Result<bool, Error> {
        let count = timed.places().len();
        admission
            .reserve(count)
            .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
        let mut persistent = vec![true; count];
        for position in &self.positions {
            admission
                .work(u64::try_from(count).unwrap_or(u64::MAX))
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            let invariants = timed.invariants(&position.model)?;
            for (place, eligible) in persistent.iter_mut().enumerate() {
                admission
                    .work(
                        u64::try_from(
                            position
                                .geometry
                                .live
                                .len()
                                .saturating_add(invariants.len())
                                .saturating_add(1),
                        )
                        .unwrap_or(u64::MAX),
                    )
                    .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
                *eligible &= position.geometry.live.contains(&place)
                    && invariants.iter().any(|bound| {
                        bound.place() == place
                            && matches!(
                                bound.op(),
                                ClockOp::Less | ClockOp::LessOrEqual | ClockOp::Equal
                            )
                    });
            }
            if !persistent.iter().any(|eligible| *eligible) {
                return Ok(false);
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
            for step in &expansion.steps {
                for (place, eligible) in persistent.iter_mut().enumerate() {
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
                    *eligible &= step.task_releases().is_empty()
                        && timed.live(&timed.places()[place], step.post())
                        && !step.resets().iter().any(|(to, _)| *to == place)
                        && !step
                            .carries()
                            .iter()
                            .any(|(to, from)| *to == place && to != from);
                }
            }
        }
        if !persistent.iter().any(|eligible| *eligible) {
            return Ok(false);
        }
        let mut changed = false;
        for (at, position) in self.positions.iter().enumerate() {
            admission
                .work(
                    u64::try_from(self.product.decided.len())
                        .unwrap_or(u64::MAX)
                        .saturating_add(1),
                )
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            if !needed[at]
                || !matches!(position.control, GeneralLongRunControl::Ready { .. })
                || position.tail != DigitalTail::Running
                || position.selected.is_some()
                || position.pending.is_some()
                || self
                    .product
                    .decided
                    .iter()
                    .any(|(state, _)| state.index() == at)
            {
                continue;
            }
            admission
                .reserve(std::mem::size_of::<(
                    ProbStateId,
                    fsl_eval::probabilistic::MonitorVerdict,
                )>())
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            self.product.decided.push((
                ProbStateId(at),
                fsl_eval::probabilistic::MonitorVerdict::Reject,
            ));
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
