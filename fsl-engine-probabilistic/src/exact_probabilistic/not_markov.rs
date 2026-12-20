// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5's refusal of a subject whose draws are not Markov, with the
//! transition written under the invocation's reference ledger.

use fsl_eval::simulation::model::ModelSystem;
use ix_trace_rs::implements;

use super::item::ItemExec;
use super::ProductRefusal;
use crate::engine_kernel::reference_system::with_system;

#[implements("FR-940-AC-61", "FR-187-AC-3")]
pub(super) fn not_markov(
    system: &ModelSystem<'_>,
    cause: Box<fsl_eval::simulation::model::NotMarkov>,
    item: &ItemExec<'_>,
) -> ProductRefusal {
    match with_system(system, item.bounds(), item.storage(), |scope| {
        scope.retain_transition(&cause.drawn_transition)
    }) {
        Ok(Some(output)) => ProductRefusal::NotMarkovOutput(cause, Box::new(output)),
        Ok(None) => ProductRefusal::NotMarkov(cause),
        Err(cause) => ProductRefusal::ReferenceOutput(Box::new(cause)),
    }
}
