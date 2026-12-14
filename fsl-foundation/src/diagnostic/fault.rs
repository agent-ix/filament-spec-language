// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-owned internal-fault context around SV's stable fault identity.

use alloc::sync::Arc;
use core::fmt;
use core::hash::{Hash, Hasher};
use filament_semantic_value::catalog::InternalFault as FaultIdentity;
use ix_trace_rs::implements;

/// An FSL internal-fault identity with an optional retained source error.
///
/// The identity remains SV's [`FaultIdentity`]. The source is diagnostic
/// context only: it does not affect equality, catalog classification, or any
/// wire projection.
#[derive(Clone, Debug)]
pub struct FaultEnvelope {
    identity: FaultIdentity,
    source: Option<Arc<dyn core::error::Error + Send + Sync + 'static>>,
}

impl FaultEnvelope {
    /// Wraps an existing SV fault identity without changing its identifiers.
    #[must_use]
    pub fn new(identity: FaultIdentity) -> Self {
        Self {
            identity,
            source: None,
        }
    }

    /// Wraps an SV fault identity and retains the concrete error that caused it.
    #[must_use]
    #[implements("FR-090-AC-28")]
    pub fn with_source<E>(identity: FaultIdentity, source: E) -> Self
    where
        E: core::error::Error + Send + Sync + 'static,
    {
        Self {
            identity,
            source: Some(Arc::new(source)),
        }
    }

    /// The unchanged SV fault identity.
    pub const fn identity(&self) -> &FaultIdentity {
        &self.identity
    }

    /// The stage of the underlying SV identity.
    pub const fn stage(&self) -> &'static str {
        self.identity.stage()
    }

    /// The invariant of the underlying SV identity.
    pub const fn invariant(&self) -> &'static str {
        self.identity.invariant()
    }

    /// The catalog code of the underlying SV identity.
    pub fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        self.identity.catalog_code()
    }

    /// The category of the underlying SV identity.
    pub fn category(&self) -> filament_semantic_value::catalog::Category {
        self.identity.category()
    }

    /// The optional kernel cause carried by the underlying SV identity.
    pub const fn kernel_cause(&self) -> Option<filament_exact::CheckedInvariantCause> {
        self.identity.kernel_cause()
    }

    /// The retained source error, when the raising path had one.
    pub fn source_error(&self) -> Option<&(dyn core::error::Error + Send + Sync + 'static)> {
        self.source.as_deref()
    }
}

impl From<FaultIdentity> for FaultEnvelope {
    fn from(identity: FaultIdentity) -> Self {
        Self::new(identity)
    }
}

impl fmt::Display for FaultEnvelope {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "internal fault at {}: {}",
            self.identity.stage(),
            self.identity.invariant()
        )
    }
}

impl core::error::Error for FaultEnvelope {
    #[implements("FR-090-AC-28")]
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        self.source_error()
            .map(|source| source as &(dyn core::error::Error + 'static))
    }
}

impl PartialEq for FaultEnvelope {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
    }
}

impl Eq for FaultEnvelope {}

impl Hash for FaultEnvelope {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.identity.hash(state);
    }
}

#[cfg(test)]
mod tests {
    use super::FaultEnvelope;
    use alloc::string::ToString;
    use filament_semantic_value::catalog::InternalFault;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-090-AC-28")]
    fn source_chain_retains_original_error_and_identity() {
        let original = std::io::Error::new(std::io::ErrorKind::InvalidData, "bad scalar");
        let fault = FaultEnvelope::with_source(
            InternalFault::new("S6a", "checked-program-invariant"),
            original,
        );

        assert_eq!(fault.identity().stage(), "S6a");
        assert_eq!(fault.identity().invariant(), "checked-program-invariant");
        let source = std::error::Error::source(&fault).expect("source retained");
        assert_eq!(source.to_string(), "bad scalar");
        assert!(source.source().is_none());
    }

    #[test]
    #[trace("FR-090-AC-28")]
    fn source_context_does_not_change_fault_identity_equality() {
        let identity = InternalFault::new("S6a", "checked-program-invariant");
        let without_source = FaultEnvelope::new(identity.clone());
        let with_source = FaultEnvelope::with_source(identity, std::io::Error::other("context"));

        assert_eq!(without_source, with_source);
    }
}
