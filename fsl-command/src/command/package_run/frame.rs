// SPDX-License-Identifier: AGPL-3.0-or-later
//! Command admission and diagnosis for a checked-handoff operation frame.

use filament_contract_model::NativeJoinBudget;
use filament_exact::Cancel;
use fsl_package::{BarePackage, ImportedClauseFailure, ReadIdentityRows};
use fsl_replay::spine::{ClauseRunReport, PackageFrameFailure, PackageFrameRun};
use fsl_semantics::model::observation::Provisions;
use ix_trace_rs::implements;

use super::{invalid, unsupported_over_package, ClauseInputs, Result, StateSelection, StateWork};

#[implements("FR-1039-AC-19")]
pub(super) fn execute(
    bare: &BarePackage<'_>,
    inputs: ClauseInputs<'_, '_>,
    identities: &ReadIdentityRows,
    budget: &mut NativeJoinBudget,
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
            model_identity: identities.model_for_alias(&operation.model),
            invocation,
            provisions: Provisions {
                snapshots: &work.snapshots,
                invocations: &work.invocations,
            },
            observation_limits: work.observation_limits,
            accounting: work.accounting,
            sources: inputs.sources,
            cancel,
        },
        budget,
    )
    .map_err(|failure| match failure {
        PackageFrameFailure::Model(failure) => {
            super::super::analyze::package_input_refusal(*failure, bare.package().name())
        }
        PackageFrameFailure::Selection(failure) => match *failure {
            ImportedClauseFailure::Preparation(failure) => {
                super::super::analyze::preparation_cause(failure)
            }
            other => invalid("clause.selection", other.to_string()),
        },
        missing @ PackageFrameFailure::MissingContract { .. } => unsupported_over_package(
            "/request/clause/selection",
            "frame-operation-contract",
            &format!("{operation}: {missing}"),
        ),
    })
}
