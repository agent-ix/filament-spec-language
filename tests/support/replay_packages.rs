// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private package inputs and replay jobs shared by replay-owner unit tests.
#![cfg(test)]

use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::request::{ReplayRequest, ReplayRequestExt as _};
use fsl_replay_base::result::ReplayResult;
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;

pub(crate) fn package_input_for_wire(
    wire: &ReplayRequestWire,
) -> fsl_semantics::model::intake::ModelPackageInput {
    fsl_model_intake::package_input_from_documents(wire.documents.iter().map(Vec::as_slice))
        .expect("fixture domain-package documents admit")
}

pub(crate) fn package_input_for_request(
    request: &ReplayRequest,
) -> fsl_semantics::model::intake::ModelPackageInput {
    let documents: Vec<_> = request.byte_provision().package_documents().collect();
    fsl_model_intake::package_input_from_documents(
        documents.iter().map(|document| document.as_slice()),
    )
    .expect("fixture domain-package documents admit")
}

pub(crate) fn replay_with_fixture_packages(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    let packages = package_input_for_wire(&wire);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: wire.accounting_limits.work_units,
            output_bytes: u64::MAX,
        },
    );
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, limits);
    fsl_replay_engine::execute::replay(fsl_replay_engine::execute::ReplayJob::new(
        request,
        &packages,
        limits,
        &mut output_owner,
    ))
}
