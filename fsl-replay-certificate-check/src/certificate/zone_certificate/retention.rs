// SPDX-License-Identifier: AGPL-3.0-or-later
//! The reference scope's writer of a zone certificate.

use fsl_replay_base::reference_codec::ReferenceScopeExt as _;
use ix_trace_rs::implements;
use serde_json::Value;

use super::ZoneCertificate;
use crate::reference_codec::{ReferenceOutput, ReferenceOutputError, ReferenceScope};

/// The reference scope's writer of a zone certificate, written beside the
/// checker that owns the certificate type.
pub trait ZoneCertificateScope {
    /// Retain the existing typed certificate writer's complete output, using
    /// its original timed-source authority and this scope for every nested arm.
    ///
    /// # Errors
    /// Preserves native certificate shape, codec and resource refusals.
    fn retain_zone_certificate<O>(
        &mut self,
        certificate: &ZoneCertificate<O>,
        identity: Value,
        source: Option<(
            &fsl_eval::simulation::model::TimedSystem<'_, '_>,
            &fsl_eval::context::EvalContext<'_>,
        )>,
    ) -> Result<ReferenceOutput, ReferenceOutputError>;
}

impl ZoneCertificateScope for ReferenceScope<'_, '_, '_, '_> {
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    fn retain_zone_certificate<O>(
        &mut self,
        certificate: &ZoneCertificate<O>,
        identity: Value,
        source: Option<(
            &fsl_eval::simulation::model::TimedSystem<'_, '_>,
            &fsl_eval::context::EvalContext<'_>,
        )>,
    ) -> Result<ReferenceOutput, ReferenceOutputError> {
        self.retain_carrier(
            #[expect(clippy::result_large_err, reason = "FR-277-AC-13 forbids allocation after a denied scalar reservation or checked overflow; preserve the inline ZoneCertificateReferenceError, including nested TaskProduct reference denials.")]
            |scope| super::wire::write_references(certificate, identity, source, scope),
        )
            .map_err(Into::into)
    }
}
