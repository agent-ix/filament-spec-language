// SPDX-License-Identifier: AGPL-3.0-or-later
//! Command admission and diagnosis for a checked-handoff operation frame.

use filament_contract_model::NativeJoinBudget;
use filament_exact::Cancel;
use fsl_package::BarePackage;
use fsl_replay_clause::spine::clause::{ClauseRunReport, PackageFrameFailure, PackageFrameRun};
use fsl_semantics::model::observation::Provisions;
use ix_trace_rs::implements;

use super::{unsupported_over_package, ClauseInputs, Result, StateSelection, StateWork};

#[implements("FR-1039-AC-19")]
pub(super) fn execute(
    bare: &BarePackage<'_>,
    inputs: ClauseInputs<'_, '_>,
    budget: &mut NativeJoinBudget,
    value_limits: filament_exact::ValueLimits,
    work: &StateWork,
    cancel: &Cancel,
) -> Result<ClauseRunReport> {
    let StateSelection::Frame {
        operation,
        invocation,
    } = &work.selection
    else {
        unreachable!("the frame adapter is selected only for a frame")
    };
    fsl_replay::spine::run_package_frame(
        &PackageFrameRun {
            package: bare,
            packages: inputs.packages,
            model_limits: inputs.model_limits,
            operation,
            invocation,
            provisions: Provisions {
                snapshots: &work.snapshots,
                invocations: &work.invocations,
            },
            observation_limits: work.observation_limits,
            accounting: value_limits,
            sources: inputs.sources,
            cancel,
        },
        budget,
    )
    .map_err(|failure| match failure {
        PackageFrameFailure::Model(failure) => {
            let bounds = fsl_replay_spine::route::route_bounds(value_limits, cancel);
            let ctx = fsl_replay_spine::route::route_ctx(
                &bounds,
                filament_eval::StorageLimits::default(),
            );
            super::super::analyze::package_input_refusal(
                *failure,
                bare.package().name(),
                &ctx,
            )
        }
        missing @ PackageFrameFailure::MissingContract { .. } => unsupported_over_package(
            "/request/clause/selection",
            "frame-operation-contract",
            &format!("{operation}: {missing}"),
        ),
    })
}
