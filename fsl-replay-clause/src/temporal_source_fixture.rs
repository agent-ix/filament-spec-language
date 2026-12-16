// SPDX-License-Identifier: AGPL-3.0-or-later
// Shared source identity for clause request fixtures.

pub(crate) fn source() -> fsl_foundation::SourceIdentity {
    fsl_foundation::SourceIdentity::new("agent-ix", "clause-run-fixture")
}
