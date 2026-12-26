// SPDX-License-Identifier: AGPL-3.0-or-later

use fsl_replay_base::test_support::FixtureContext;

/// Read package documents under a fresh bounded fixture context.
pub(crate) fn fixture_package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<fsl_model_intake::ModelPackageInput, fsl_semantics::model::normalize::ModelRefusal> {
    let context = FixtureContext::new();
    match fsl_model_intake::package_input(documents, context.bounds(), context.storage()) {
        Ok(packages) => Ok(packages),
        Err(fsl_model_intake::ReadFailure::Refused(refusal)) => Err(refusal),
        Err(fsl_model_intake::ReadFailure::Stopped(stop)) => std::panic::panic_any(stop),
    }
}

/// Read a wire graph under the fixture bounds for tests that inspect checked
/// package identities.
pub(crate) fn read_wire_graph(bytes: &[u8]) -> fsl_replay::WireGraph {
    let context = FixtureContext::new();
    match fsl_replay::WireGraph::read_package_bytes_bounded(
        bytes,
        context.bounds(),
        context.storage(),
    ) {
        Ok(graph) => graph,
        Err(fsl_package::wire_id::BoundedWireGraphError::Stop(stop)) => {
            std::panic::panic_any(stop)
        }
        Err(fsl_package::wire_id::BoundedWireGraphError::Graph(error)) => {
            panic!("the package wire graph is admitted under the fixture bounds: {error:?}")
        }
    }
}
