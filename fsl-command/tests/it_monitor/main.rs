// SPDX-License-Identifier: AGPL-3.0-or-later
//! Runtime monitor acceptance tests.

#[path = "../../../fsl-analyze/tests/support/counter.rs"]
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod counter;
#[path = "../../../fsl-analyze/tests/support/letters.rs"]
mod letters;
#[path = "../../../fsl-analyze/tests/support/units.rs"]
mod units;
use fsl_replay::spine::default_accounting as units_default_accounting;
#[path = "../../../fsl-analyze/tests/support/world.rs"]
mod shared_world;

#[path = "../../../fsl-analyze/tests/it/litmus.rs"]
mod litmus;
#[path = "../../../tests/support/published_fspec.rs"]
mod published_fspec;

mod monitor;
mod monitor_aggregate_rendering;
mod monitor_incremental;
mod monitor_inputs;
mod monitor_plan_vectors;
mod monitor_protocol_stream;
#[path = "../it/negotiation.rs"]
mod negotiation;

/// Read package documents under a fresh bounded fixture context.
pub(crate) fn fixture_package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<
    fsl_model_intake::ModelPackageInput,
    fsl_semantics::model::intake::ReadFailure<fsl_semantics::model::intake::ModelRefusal>,
> {
    let context = fsl_replay_base::test_support::FixtureContext::new();
    fsl_model_intake::package_input(documents, context.bounds(), context.storage())
}
