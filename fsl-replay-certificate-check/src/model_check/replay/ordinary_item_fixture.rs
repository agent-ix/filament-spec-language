// SPDX-License-Identifier: AGPL-3.0-or-later
//! Number policy of the recording read that has ordinary items.

use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_eval::simulation::model::ReferenceBudget;
use serde_json::Value;
use std::sync::{Arc, Mutex};

pub(crate) const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::AdapterRow(0),
    form: "mixed_recording_result_read",
};

/// The original request's visit ledger and identity policy. Work and storage
/// are no longer charged to it: they come from the evaluation context.
pub(crate) fn original_budget(visits: u64) -> ReferenceBudget {
    (
        Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
            &Bounds::new(
                ValueLimits {
                    integer_bits: u64::MAX,
                    decimal_digits: u64::MAX,
                    scale_expansion: u64::MAX,
                    text_input_bytes: u64::MAX,
                    text_scalars: u64::MAX,
                    normalized_scalars: u64::MAX,
                    unit_edges: u64::MAX,
                    value_occurrences: visits,
                },
                Cancel::new(),
            ),
            &StorageBudget::new(StorageClass::Builder, u64::MAX),
        )),
        filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: 1_000_000,
        },
    )
}

/// Run `body` under a route context with `storage` live bytes and `cancel`.
pub(crate) fn with_context<T>(
    storage: u64,
    cancel: &Cancel,
    body: impl FnOnce(&EvalContext<'_>) -> T,
) -> T {
    let bounds = Bounds::new(
        ValueLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
        },
        cancel.clone(),
    );
    let ctx = EvalContext::route_root(
        &bounds,
        StorageLimits {
            pending_bytes: storage,
            builder_bytes: storage,
        },
        StorageSettings {
            builder: "test.storage_bytes",
            pending: "test.storage_bytes",
        },
    );
    body(&ctx)
}

pub(crate) fn ordinary_under(
    original: &ReferenceBudget,
    storage: u64,
    cancel: &Cancel,
    bytes: &[u8],
    output: &Value,
    ordinary_item: &dyn Fn(usize) -> bool,
) -> Result<Value, fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal>
{
    with_context(storage, cancel, |ctx| {
        fsl_replay_certificate_check::model_check::replay::materialize_recording_read_json_with_ordinary_items(
            original,
            ctx,
            bytes,
            1_000_000,
            output,
            ordinary_item,
            LOCUS,
        )
    })
}

pub(crate) fn ordinary(
    original: &ReferenceBudget,
    bytes: &[u8],
    output: &Value,
) -> Result<Value, fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal>
{
    ordinary_under(
        original,
        u64::MAX,
        &Cancel::new(),
        bytes,
        output,
        &|position| position == 0,
    )
}
