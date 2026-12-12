// SPDX-License-Identifier: AGPL-3.0-or-later
//! Number policy of the recording read that has ordinary items.

use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::Cancel;
use fsl_eval::simulation::model::ReferenceBudget;
use serde_json::Value;
use std::sync::{Arc, Mutex};

pub(crate) const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::AdapterRow(0),
    form: "mixed_recording_result_read",
};

pub(crate) fn original_budget(work: u64, storage: u64) -> ReferenceBudget {
    (
        Arc::new(Mutex::new(fsl_package::NativeJoinBudget::new(
            work, storage,
        ))),
        filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: 1_000_000,
        },
    )
}

pub(crate) fn ordinary(original: &ReferenceBudget, bytes: &[u8], output: &Value) -> Value {
    crate::materialize_recording_read_json_with_ordinary_items(
        original,
        &Cancel::new(),
        bytes,
        1_000_000,
        output,
        &|position| position == 0,
        LOCUS,
    )
    .expect("ordinary scalar leaves retain their original policy")
}
