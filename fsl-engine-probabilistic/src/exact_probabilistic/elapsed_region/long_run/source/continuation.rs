// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original model-source locks attached only to actual Ready positions.

use super::*;
use crate::exact_probabilistic::item::ItemExec;
use crate::exact_probabilistic::route::ProbabilityOperations;

impl Source {
    /// Fill a missing continuation domain with independently established model
    /// source locks. `needed` only selects work; it proves no lock. The full
    /// model-source graph keeps every original positive-support alternative.
    /// Existing causal Free-prefix qualification and all source edges remain
    /// unchanged. In particular an expired mandatory Free plan is never made
    /// legal by a lock of its earlier Ready position.
    #[allow(
        clippy::too_many_arguments,
        reason = "Borrow the existing physical source, grid and original caller accounting owners."
    )]
    #[implements("FR-204-AC-44", "FR-204-AC-45", "FR-921-AC-33")]
    pub fn mark_ready_source_locks<'i, N: ProbabilityOperations>(
        &mut self,
        timed: &TimedSystem<'_, '_>,
        claim: fsl_semantics::source::ClaimRef<'_>,
        grid: &super::super::Grid,
        needed: &[bool],
        limits: &crate::exact_probabilistic::ExactProbLimits,
        item: &'i ItemExec<'i>,
        storage: &mut u64,
        storage_bound: u64,
        operations: N,
    ) -> Result<bool, Error> {
        if needed.len() != self.positions.len() {
            return Err(ProbabilityDocumentError::MalformedMember("state").into());
        }
        {
            let mut admission = operations.admission(
                item,
                storage,
                storage_bound.min(limits.document.storage_bytes),
            );
            admission
                .poll()
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
        }
        let ready = |at: usize| {
            needed[at]
                && matches!(
                    self.positions[at].control,
                    GeneralLongRunControl::Ready { .. }
                )
                && self.positions[at].tail == DigitalTail::Running
                && self.positions[at].selected.is_none()
                && self.positions[at].pending.is_none()
                && !self.physical_locks.iter().any(|state| state.index() == at)
        };
        if !(0..self.positions.len()).any(ready) {
            return Ok(false);
        }
        let source = match self.continuation.take() {
            Some(source) => source,
            None => match super::super::super::SourceGraph::build_admitted(
                timed.system(),
                claim,
                limits,
                item,
                storage,
                storage_bound,
                operations,
            ) {
                Ok(source) => source,
                Err(ProductRefusal::TimedFormShape { .. }) => {
                    let mut admission = operations.admission(
                        item,
                        storage,
                        storage_bound.min(limits.document.storage_bytes),
                    );
                    return self.mark_ready_persistent_locks(timed, &mut admission);
                }
                Err(error) => return Err(Error::Product(Box::new(error))),
            },
        };
        let source = &*self.continuation.insert(source);
        let mut admission = operations.admission(
            item,
            storage,
            storage_bound.min(limits.document.storage_bytes),
        );
        let mut changed = false;
        for at in 0..self.positions.len() {
            admission
                .poll()
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            let position = &self.positions[at];
            if !needed[at]
                || !matches!(position.control, GeneralLongRunControl::Ready { .. })
                || position.tail != DigitalTail::Running
                || position.selected.is_some()
                || position.pending.is_some()
                || self.physical_locks.iter().any(|state| state.index() == at)
            {
                continue;
            }
            if source
                .is_locked_region_admitted(
                    timed,
                    &position.model,
                    grid,
                    &position.geometry.region,
                    &position.geometry.live,
                    &mut admission,
                )
                .map_err(|error| Error::Product(Box::new(error)))?
                != Some(true)
            {
                continue;
            }
            reserve_capacity(&mut admission, &mut self.physical_locks, 1)?;
            self.physical_locks.push(ProbStateId(at));
            if !self
                .product
                .decided
                .iter()
                .any(|(old, _)| old.index() == at)
            {
                reserve_capacity(&mut admission, &mut self.product.decided, 1)?;
                self.product.decided.push((
                    ProbStateId(at),
                    fsl_eval::probabilistic::MonitorVerdict::Reject,
                ));
            }
            changed = true;
        }
        if changed {
            admission
                .poll()
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            let decided = &self.product.decided;
            self.dead
                .retain(|state| !decided.iter().any(|(known, _)| known == state));
        }
        if changed {
            Ok(true)
        } else {
            self.mark_ready_persistent_locks(timed, &mut admission)
        }
    }
}

#[cfg(feature = "test-support")]
#[path = "continuation_tests.rs"]
mod tests;

#[cfg(feature = "test-support")]
pub(super) fn run_scenario<
    'model,
    S: crate::exact_probabilistic::private_scenarios::Scenario<'model>,
>(
    name: &str,
    scenario: &mut S,
) -> bool {
    tests::run_scenario(name, scenario)
}
