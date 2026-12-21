// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: a native row phase opens the caller's ledger once at its entry.

use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::Stop;

use crate::NativeRowError;

/// Keep a stop observed while opening the ledger of the package-level phase
/// named `form`.
pub(crate) fn stopped(form: &'static str) -> impl FnOnce(Stop) -> NativeRowError {
    move |stop| {
        NativeRowError::stopped(
            stop,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form,
            },
        )
    }
}
