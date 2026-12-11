// SPDX-License-Identifier: AGPL-3.0-or-later
//! The reference scope's writer of a zone certificate.

use ix_trace_rs::implements;
use serde_json::Value;

use super::{ZoneCertificate, ZoneCertificateWire};
use crate::reference_codec::{ReferenceOutput, ReferenceOutputError, ReferenceScope};

impl ReferenceScope<'_, '_, '_, '_> {
    /// Retain the existing typed certificate writer's complete output, using
    /// its original timed-source authority and this scope for every nested arm.
    ///
    /// # Errors
    /// Preserves native certificate shape, codec and resource refusals.
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    pub fn retain_zone_certificate<O>(
        &mut self,
        certificate: &ZoneCertificate<O>,
        identity: Value,
        source: Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>>,
    ) -> Result<ReferenceOutput, ReferenceOutputError> {
        let value = certificate.to_wire_with_references(identity, source, self)?;
        self.retain_value(value).map_err(Into::into)
    }
}
