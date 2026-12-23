// SPDX-License-Identifier: AGPL-3.0-or-later

use super::{AnalysisView, AnalyzeDocumentError, BarePackage, PackageRunError};
use ix_trace_rs::implements;

#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
pub(super) fn recording_activation(
    view: &BarePackage<'_>,
    name: &str,
) -> Result<Option<bool>, PackageRunError> {
    let fault = || PackageRunError::from(AnalyzeDocumentError::FaultAt(file!(), line!()));
    let Some(protocol) = view.protocol_execution_named(name).map_err(|_| fault())? else {
        return Ok(None);
    };
    let clause = view
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &node.node_id == protocol.protocol.clause())
        .ok_or_else(fault)?;
    fsl_package::protocol_view::clause_activation(clause)
        .map(|activation| Some(activation == fsl_package::protocol_view::ClauseActivation::Each))
        .map_err(|_| fault())
}
