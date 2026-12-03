// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source lock suffixes established by exact original zero-duration race laws.

use super::*;

impl<'b, 's, 'm, 'a, K> Builder<'b, 's, 'm, 'a, K>
where
    K: FnMut(
        &Position,
        &mut ProbabilityKeyAdmission<'a>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>,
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
            self.work(1)?;
            if matches!(
                self.source.positions[at].control,
                GeneralLongRunControl::Fire { .. }
            ) {
                self.reserve(
                    self.source.positions[at]
                        .geometry
                        .region
                        .caps()
                        .len()
                        .saturating_mul(std::mem::size_of::<fsl_replay::ClockPlace>()),
                )?;
                let position = &self.source.positions[at];
                let places = position.geometry.region.places();
                bad[at] = places.len() != position.geometry.live.len().saturating_add(1)
                    || places.last() != Some(&fsl_replay::ClockPlace::Integer(0));
            }
        }
        for index in 0..self.source.product.edges.len() {
            self.work(1)?;
            let edge = &self.source.product.edges[index];
            if edge.probability > zero() && matches!(edge.choice, ProductAction::IdleObserve) {
                bad[edge.from.index()] = true;
            }
        }
        let bad = support_predecessors(&self.source.product, bad, |_| true, &mut self.admission)?;
        for at in 0..count {
            self.work(1)?;
            let state = ProbStateId(at);
            if !bad[at]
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
