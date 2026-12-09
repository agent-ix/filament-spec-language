// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures of the component_certificate tests that other binaries use. A binary that does not hold those tests loads this file as `crate::component_certificate`.

use crate::certificate_rejection_support::written_cause;
use crate::provider_schema_support::assert_valid;
use crate::provider_schema_support::provider_definition;
use fsl_replay::TerminalValue;
use serde_json::json;

/// `value` is written as a `certificate-rejected` cause under `rule` at
/// exactly `at`, which FSpec FR-331 admits as the locus form `locus` and in
/// that pair.
pub(crate) fn assert_written_rejection(
    value: TerminalValue,
    rule: &str,
    locus: &str,
    at: &serde_json::Value,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    let cause = written_cause(value, output_owner);
    assert_eq!(
        cause,
        json!({"type": "certificate-rejected", "rule": rule, "at": at})
    );
    assert_valid(&provider_definition(locus), &cause["at"], locus);
    assert_valid(
        &provider_definition("CertificateRejected"),
        &cause,
        "the certificate-rejected cause",
    );
}
