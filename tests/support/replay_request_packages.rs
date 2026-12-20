// SPDX-License-Identifier: AGPL-3.0-or-later
// Replay request package input used by Engine's replay controls.

use fsl_replay_certificate_check::request::ReplayRequest;

include!("replay_package_input.rs");

pub(crate) fn package_input_for_request(
    request: &ReplayRequest,
) -> fsl_semantics::model::intake::ModelPackageInput {
    let documents: Vec<_> = request.byte_provision().package_documents().collect();
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    fsl_model_intake::package_input_from_documents(
        documents.iter().map(|document| document.as_slice()),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("fixture domain-package documents admit")
}
