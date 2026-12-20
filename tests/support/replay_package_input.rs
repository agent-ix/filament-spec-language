// SPDX-License-Identifier: AGPL-3.0-or-later
// Package input shared by native replay fixture owners.

use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;

pub(crate) fn package_input_for_wire(
    wire: &ReplayRequestWire,
) -> fsl_semantics::model::intake::ModelPackageInput {
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    fsl_model_intake::package_input_from_documents(
        wire.documents.iter().map(Vec::as_slice),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("fixture domain-package documents admit")
}
