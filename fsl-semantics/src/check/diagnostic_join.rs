// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original local function authority for the native diagnostic join runner.

use ix_trace_rs::implements;

use super::SourceCheckedGraph;
use filament_exact::NodeKey;

impl SourceCheckedGraph {
    /// Borrow the original body while admitting the two original identity
    /// lookups: this source index and its evaluation-visible projection.
    /// evaluator_functions is constructed from these SAME checked functions,
    /// in the same order, with the same first-identity policy. No identity,
    /// checked body, descriptor or function table is copied/reconstructed.
    ///
    /// # Errors
    /// The caller's original work/comparison denial, before native lookup.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn diagnostic_join_function_with_work<E>(
        &self,
        identity: &NodeKey,
        work: &mut impl FnMut(u64) -> Result<(), E>,
        comparison: &mut impl FnMut(&NodeKey, &NodeKey) -> Result<(), E>,
    ) -> Result<Option<filament_checked::CheckedNode<'_>>, E> {
        work(1)?;
        let mut keys = self.functions.by_identity.keys();
        loop {
            work(1)?;
            let Some(held) = keys.next() else { break };
            comparison(held, identity)?;
            comparison(held, identity)?;
        }
        Ok(self
            .functions
            .by_identity
            .get(identity)
            .and_then(|index| self.functions.get(*index))
            .map(|(_, function)| function.body().root()))
    }
}
