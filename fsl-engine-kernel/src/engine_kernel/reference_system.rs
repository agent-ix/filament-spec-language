// SPDX-License-Identifier: AGPL-3.0-or-later
//! Backend output borrows the actual runtime and original invocation ledger.

use filament_exact::{Bounds, StorageBudget};
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay_base::reference_codec::{ReferenceCodecError, ReferenceOutputError, ReferenceScope};
use ix_trace_rs::implements;

/// Borrow the shared output context and return the writer's value when admission succeeds.
pub fn with_system_context<T>(
    system: &ModelSystem<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
    action: impl FnOnce(&mut ReferenceScope<'_, '_, '_, '_>) -> T,
) -> Result<Option<T>, ReferenceOutputError> {
    fsl_replay_base::reference_codec::with_model_output_context(system, bounds, storage, action)
}

/// Borrow the shared output context and convert the writer's codec refusal.
#[implements("FR-940-AC-61", "FR-277-AC-14")]
pub fn with_system<T>(
    system: &ModelSystem<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
    action: impl FnOnce(&mut ReferenceScope<'_, '_, '_, '_>) -> Result<T, ReferenceCodecError>,
) -> Result<Option<T>, ReferenceOutputError> {
    with_system_context(system, bounds, storage, action)?
        .transpose()
        .map_err(ReferenceOutputError::Codec)
}
