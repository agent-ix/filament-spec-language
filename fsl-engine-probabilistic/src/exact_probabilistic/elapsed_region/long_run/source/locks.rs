// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source lock suffixes established by exact original zero-duration race laws.

use super::*;
use crate::exact_probabilistic::region::Region;
use fsl_replay_base::probability_certificate::region_key::types::ClockPlace;
use ix_trace_rs::implements;

#[implements("FR-204-AC-45")]
fn lock_places<'fund>(
    region: &Region,
    admission: &mut impl ProbabilityFunding<'fund>,
) -> Result<Vec<ClockPlace>, ProbabilityDocumentError> {
    region.places_with(
        admission,
        |admission, count, seed| {
            let mut places = Vec::new();
            reserve_capacity(admission, &mut places, count)?;
            collection_work(admission, Some(count))?;
            places.resize(count, seed);
            Ok(places)
        },
        |admission| collection_work(admission, Some(1)),
    )
}

impl<'b, 's, 'm, 'a, A, K> Builder<'b, 's, 'm, A, K>
where
    A: FundedProbability<'a>,
    K: FnMut(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
{
    /// Every original completed race outside `bad` has EXACT elapsed zero:
    /// COMMIT belongs to the strict lawful pre-fire region, not its rounded
    /// corner. Finite tied dispatch creates no delay. An infinite physical
    /// wait requires qualified idle, or an unestablished continuation; both
    /// block this proof. Known operation-free terminal residences are finite.
    /// No fairness, truth bit, chosen policy or numerical SCC is inspected.
    #[implements("FR-204-AC-44", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    #[implements("FR-204-AC-45")]
    pub(super) fn mark_zero_time_locks(&mut self) -> Result<(), Error> {
        if !self.source.dead.is_empty() {
            return Ok(());
        }
        let count = self.source.positions.len();
        let mut bad = Vec::new();
        Self::reserve_capacity(&mut self.admission, &mut bad, count)?;
        Self::collection_work(&mut self.admission, Some(count))?;
        bad.resize(count, false);
        for at in 0..count {
            self.visit()?;
            if matches!(
                self.source.positions[at].control,
                GeneralLongRunControl::Fire { .. }
            ) {
                let position = &self.source.positions[at];
                let places = lock_places(&position.geometry.region, &mut self.admission)?;
                bad[at] = places.len() != position.geometry.live.len().saturating_add(1)
                    || places.last() != Some(&fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(0));
            }
        }
        for index in 0..self.source.product.edges.len() {
            self.visit()?;
            let edge = &self.source.product.edges[index];
            if is_positive(&edge.probability) && matches!(edge.choice, ProductAction::IdleObserve) {
                bad[edge.from.index()] = true;
            }
        }
        let bad = support_predecessors(&self.source.product, bad, |_| true, &mut self.admission)?;
        for (at, &is_bad) in bad[..count].iter().enumerate() {
            self.visit()?;
            let state = ProbStateId(at);
            if !is_bad
                && !self
                    .source
                    .product
                    .decided
                    .iter()
                    .any(|(old, _)| *old == state)
            {
                Self::reserve_capacity(&mut self.admission, &mut self.source.product.decided, 1)?;
                self.source
                    .product
                    .decided
                    .push((state, fsl_eval::probabilistic::MonitorVerdict::Reject));
            }
        }
        Ok(())
    }
}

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

#[cfg(feature = "test-support")]
#[path = "locks_tests.rs"]
mod tests;
