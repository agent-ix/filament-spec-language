// SPDX-License-Identifier: AGPL-3.0-or-later
//! Base-owned emission limits and the canonical wire bytes carrier.

use alloc::{sync::Arc, vec::Vec};
#[cfg(feature = "std")]
use fsl_foundation::budget::AccountingPolicy;
use ix_trace_rs::implements;
/// The caller-owned ceiling of one `filament.checked-package/v2` emission
/// (FR-255 `emit.output_bytes`, FR-264 Behavior 5). It has no `Default`: the
/// outer configuration (`PackageEmissionLimits`) states the published default.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EmitLimits {
    /// Inclusive canonical byte count of one package (`emit.output_bytes`),
    /// used as given, including zero.
    pub output_bytes: u64,
    /// Work for one consuming-use metadata construction, across all roots.
    pub use_location_work_units: u64,
    /// Logical ownership for that producer's rows, copies and scratch data.
    pub use_location_storage: u64,
    /// The caller's I2 read limits for a read-back of this emission
    /// (`i2.*`), when the caller states them; `None` reads back under the
    /// bounded defaults.
    read: Option<crate::V2ReadLimits>,
}

#[cfg(feature = "std")]
impl EmitLimits {
    /// Limits of `output_bytes` canonical bytes.
    #[must_use]
    pub const fn new(output_bytes: u64) -> Self {
        Self {
            output_bytes,
            use_location_work_units: fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_WORK_UNITS,
            use_location_storage: fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_STORAGE,
            read: None,
        }
    }

    /// These limits carrying the caller's I2 read limits for any read-back
    /// of this emission (`i2.*`, FR-255): the clause-root lookup of a model
    /// check reads its own emission back under them, not under a fixed
    /// 16 MiB input bound.
    #[must_use]
    pub const fn with_read(mut self, read: crate::V2ReadLimits) -> Self {
        self.read = Some(read);
        self
    }

    /// The I2 read limits a read-back of this emission takes: the caller's,
    /// else the bounded defaults with no native-join storage.
    #[must_use]
    pub fn read_limits(self) -> crate::V2ReadLimits {
        self.read.unwrap_or_else(|| crate::V2ReadLimits::bounded(0))
    }

    /// These limits with `emit.output_bytes` set to `bound`.
    #[must_use]
    pub const fn with_output_bytes(mut self, bound: u64) -> Self {
        self.output_bytes = bound;
        self
    }

    /// State the original caller's independent producer allowances.
    #[must_use]
    #[implements("FR-255-AC-50")]
    pub const fn with_use_location_limits(mut self, work_units: u64, storage: u64) -> Self {
        self.use_location_work_units = work_units;
        self.use_location_storage = storage;
        self
    }

    /// An explicit finite ceiling of 2^32 bytes for a fixture. Public only
    /// under `test-support` (and in this crate's tests); a production entry
    /// states its own ceiling.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub const fn fixture() -> Self {
        Self::new(1 << 32)
    }

    /// The canonical encoder's byte ceiling for this emission.
    pub(crate) const fn canonical(self) -> filament_canonical::Limits {
        filament_canonical::Limits::new(self.output_bytes)
    }
}

/// FR-255: the `emit.output_bytes` setting.
#[cfg(feature = "std")]
impl fsl_foundation::SettingLimits for EmitLimits {
    fn bounds(&self) -> Vec<(fsl_foundation::Setting, u64)> {
        vec![
            (fsl_foundation::Setting::EmitOutputBytes, self.output_bytes),
            (
                fsl_foundation::Setting::EmitUseLocationWorkUnits,
                self.use_location_work_units,
            ),
            (
                fsl_foundation::Setting::EmitUseLocationStorage,
                self.use_location_storage,
            ),
        ]
    }

    fn set_bound(&mut self, setting: fsl_foundation::Setting, bound: u64) -> bool {
        match setting {
            fsl_foundation::Setting::EmitOutputBytes => self.output_bytes = bound,
            fsl_foundation::Setting::EmitUseLocationWorkUnits => {
                self.use_location_work_units = bound
            }
            fsl_foundation::Setting::EmitUseLocationStorage => self.use_location_storage = bound,
            _ => return false,
        }
        true
    }
}

/// S4 wire output (ADR-013 T-1): canonical checked-package bytes, their
/// manifest identity and their bound accounting policy.
///
/// A caller cannot supply a forged identity, binding or bytes: the fields
/// are private, and this type's own constructor is crate-local.
/// naming this struct's private fields directly from outside `fsl-package-base`
/// (ADR-013 O-02) does not compile:
/// ```compile_fail,E0451
/// use fsl_package::EmittedPackage;
/// let forged = EmittedPackage {
///     bytes: Vec::new(),
///     identity: todo!(),
///     accounting_policy: todo!(),
/// };
/// ```
///
/// filament:canonical
#[cfg(feature = "std")]
#[derive(Clone, Eq, PartialEq)]
pub struct EmittedPackage {
    bytes: Arc<Vec<u8>>,
    identity: filament_contract_model::ContractSourceV1,
    accounting_policy: AccountingPolicy,
}

#[cfg(feature = "std")]
impl core::fmt::Debug for EmittedPackage {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let mut record = formatter.debug_struct("EmittedPackage");
        record
            .field("bytes", &self.bytes)
            .field("identity", &self.identity);
        if self.accounting_policy != AccountingPolicy::V1 {
            record.field("accounting_policy", &self.accounting_policy);
        }
        record.finish()
    }
}

#[cfg(feature = "std")]
impl EmittedPackage {
    /// The writer's crate-local constructor (ADR-011 T-8, M-4).
    /// The encoder writes canonical bytes under `name` with the same lock
    /// and policy. An encoding refusal is returned as `E`.
    pub(crate) fn new<E>(
        name: &str,
        lock: &filament_contract_model::CheckedPackageLockV2,
        accounting_policy: AccountingPolicy,
        encode: impl FnOnce(&str) -> Result<Vec<u8>, E>,
    ) -> Result<Self, E> {
        let mut bytes = encode(name)?;
        // The encoder grows its buffer; the package keeps only the bytes.
        bytes.shrink_to_fit();
        Ok(Self {
            bytes: Arc::new(bytes),
            identity: filament_contract_model::ContractSourceV1 {
                name: name.into(),
                lock: lock.clone(),
            },
            accounting_policy,
        })
    }

    /// Whether these handles share the exact same encoded bytes allocation.
    #[implements("FR-282-AC-20")]
    pub fn same_output(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.bytes, &other.bytes)
    }

    /// The emitted checked-package bytes.
    pub fn bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// The accounting definition selected by these bytes.
    pub fn accounting_policy(&self) -> AccountingPolicy {
        self.accounting_policy
    }

    /// The package name these bytes declare.
    pub fn name(&self) -> &str {
        &self.identity.name
    }

    /// The `{name, lock}` identity these bytes declare.
    #[ix_trace_rs::implements("FR-267-AC-38")]
    pub fn identity(&self) -> &filament_contract_model::ContractSourceV1 {
        &self.identity
    }
}
