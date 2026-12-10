// SPDX-License-Identifier: AGPL-3.0-or-later

use super::{AnalysisView, CheckedNodeId, PendingFamily};

/// Refine only the pending diagnostic of an already resolved declaration.
pub(super) fn declaration_pending_family(
    view: &dyn AnalysisView,
    node: &CheckedNodeId,
) -> PendingFamily {
    if matches!(
        view.package().node_kind(node),
        Some(filament_contract_model::CheckedNodeKind::Correspondence(
            filament_contract_model::CorrespondenceForm::ComponentComposition
        ))
    ) {
        PendingFamily::CompositionOwningWorkPermission
    } else {
        PendingFamily::Declaration
    }
}

/// The protocol name of `name` when it names one of the package protocol's
/// memory-governed parallel controls (`Protocol::path`).
pub(super) fn protocol_parallel_name(view: &dyn AnalysisView, name: &str) -> Option<String> {
    let (protocol, path) = name.split_once("::")?;
    let form = view.protocol_execution_named(protocol).ok().flatten()?;
    form.controls
        .iter()
        .any(|control| {
            control.operation == fsl_package::protocol_view::ControlOperation::Parallel
                && control.path.join("::") == path
        })
        .then(|| protocol.to_owned())
}
