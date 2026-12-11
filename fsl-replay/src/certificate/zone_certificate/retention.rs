// SPDX-License-Identifier: AGPL-3.0-or-later
//! The zone certificate's side of the envelope and the reference scope that
//! hold it: both are declared below the checker, which owns this type.

use std::any::Any;

use fsl_route::deadlock::ItemObligation;
use ix_trace_rs::implements;
use serde_json::Value;

use super::{CertEdge, CertNode, ZoneCertificate};
use crate::model_check::state_graph::{GraphEvidenceEnvelope, RetainedZoneCertificate};
use crate::reference_codec::{ReferenceOutput, ReferenceOutputError, ReferenceScope};

impl RetainedZoneCertificate for ZoneCertificate<ItemObligation<()>> {
    fn retained_bytes(&self) -> usize {
        self.nodes.len() * std::mem::size_of::<CertNode>()
            + self.edges.len() * std::mem::size_of::<CertEdge>()
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn equals_retained(&self, other: &dyn Any) -> bool {
        other.downcast_ref::<Self>() == Some(self)
    }

    fn clone_retained(&self) -> Box<dyn RetainedZoneCertificate> {
        Box::new(self.clone())
    }
}

impl GraphEvidenceEnvelope {
    /// Attach FR-712's replayed timed-zone certificate.
    #[must_use]
    pub fn with_zone_certificate(
        mut self,
        certificate: ZoneCertificate<ItemObligation<()>>,
    ) -> Self {
        self.retain_certificate(Box::new(certificate));
        self
    }

    /// The timed-zone certificate, when this is a timed state-graph item.
    pub fn zone_certificate(&self) -> Option<&ZoneCertificate<ItemObligation<()>>> {
        self.retained_certificate()
            .and_then(|certificate| certificate.as_any().downcast_ref())
    }
}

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
        source: Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>>,
    ) -> Result<ReferenceOutput, ReferenceOutputError>;
}

impl ZoneCertificateScope for ReferenceScope<'_, '_, '_, '_> {
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    fn retain_zone_certificate<O>(
        &mut self,
        certificate: &ZoneCertificate<O>,
        identity: Value,
        source: Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>>,
    ) -> Result<ReferenceOutput, ReferenceOutputError> {
        let value = certificate.to_wire_with_references(identity, source, self)?;
        self.retain_value(value).map_err(Into::into)
    }
}
