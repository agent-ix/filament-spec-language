// SPDX-License-Identifier: AGPL-3.0-or-later
/// The JCS bytes of `value` under the identity limits.
pub(super) fn jcs(value: &impl filament_canonical::Encode) -> Result<Vec<u8>, ProtocolRefusal> {
    crate::simulation::key::canonical_bytes(value, super::identity_limits())
        .map_err(|_| ProtocolRefusal::fault("a-protocol-identity-encodes"))
}

/// Canonical protocol identity bytes under the operation's representation allowance.
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub(super) fn jcs_with_identity(
    value: &impl filament_canonical::Encode,
    identity: IdentityLimits,
) -> Result<Vec<u8>, fsl_foundation::diagnostic::EncodingRefusal> {
    crate::simulation::key::canonical_bytes(value, identity)
}

pub(super) fn default_expansion_stop(error: ModelKeyExpansionError) -> ExpansionFailure {
    match error {
        ModelKeyExpansionError::Expansion(stop) => stop,
        ModelKeyExpansionError::Key(_) => super::broken(),
    }
}
