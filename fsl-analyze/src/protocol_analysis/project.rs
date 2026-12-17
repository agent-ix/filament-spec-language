// SPDX-License-Identifier: AGPL-3.0-or-later
//! The established observational projection facade.

use filament_exact::Cancel;
use fsl_engine_protocol::protocol_analysis::project::{ProjectionOutcome, ProjectionRefusal};
use fsl_replay_base::proof_result::protocol_key::ProtocolPremises;
use fsl_replay_base::protocol_analysis::request::ProjectionRequest;
use fsl_replay_base::protocol_analysis::vocabulary::PremiseRefusal;
use ix_trace_rs::implements;

/// Project the selected protocol after analyzer-owned premise preparation.
#[implements("FR-276-AC-7")]
pub fn project(
    package: &filament_contract_model::CheckedPackageV2,
    request: ProjectionRequest,
    cancel: &Cancel,
) -> Result<ProjectionOutcome, ProjectionRefusal> {
    let premises: Result<ProtocolPremises, PremiseRefusal> =
        fsl_replay::spine::protocol_premises_from_view(package, &request.protocol);
    fsl_engine_protocol::protocol_analysis::project::project(package, request, premises, cancel)
}
