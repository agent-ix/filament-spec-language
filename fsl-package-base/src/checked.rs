// SPDX-License-Identifier: AGPL-3.0-or-later
//! Base-owned emission limits and the canonical wire bytes carrier.

use alloc::{sync::Arc, vec::Vec};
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
    /// Projected nodes one request's checked authoring output admits
    /// (`output.projected_nodes`), used as given, including zero.
    pub projected_nodes: u64,
    /// Work for one consuming-use metadata construction, across all roots.
    pub use_location_steps: u64,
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
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            use_location_steps: fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_WORK_UNITS,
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

    /// These limits with `output.projected_nodes` set to `bound`.
    #[must_use]
    pub const fn with_projected_nodes(mut self, bound: u64) -> Self {
        self.projected_nodes = bound;
        self
    }

    /// State the original caller's independent producer allowances.
    #[must_use]
    #[implements("FR-255-AC-50")]
    pub const fn with_use_location_limits(mut self, steps: u64, storage: u64) -> Self {
        self.use_location_steps = steps;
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

/// FR-255: the `emit.output_bytes` and `output.projected_nodes` settings.
#[cfg(feature = "std")]
impl fsl_foundation::SettingLimits for EmitLimits {
    fn bounds(&self) -> Vec<(fsl_foundation::Setting, u64)> {
        vec![
            (fsl_foundation::Setting::EmitOutputBytes, self.output_bytes),
            (
                fsl_foundation::Setting::OutputProjectedNodes,
                self.projected_nodes,
            ),
            (
                fsl_foundation::Setting::EmitUseLocationSteps,
                self.use_location_steps,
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
            fsl_foundation::Setting::OutputProjectedNodes => self.projected_nodes = bound,
            fsl_foundation::Setting::EmitUseLocationSteps => {
                self.use_location_steps = bound
            }
            fsl_foundation::Setting::EmitUseLocationStorage => self.use_location_storage = bound,
            _ => return false,
        }
        true
    }
}

/// S4 wire output (ADR-013 T-1): canonical checked-package/v2 bytes and
/// the manifest package name (FR-087-AC-8/TC-247: the only `EmittedPackage`).
///
/// A caller cannot supply a forged name or bytes: both fields are private,
/// and this type's own (`pub(super)`) constructor is crate-local --
/// naming this struct's private fields directly from outside `fsl-package-base`
/// (ADR-013 O-02) does not compile:
/// ```compile_fail,E0451
/// use fsl_package::EmittedPackage;
/// let forged = EmittedPackage {
///     bytes: Vec::new(),
///     name: todo!(),
/// };
/// ```
///
/// filament:canonical
#[cfg(feature = "std")]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EmittedPackage {
    bytes: Arc<Vec<u8>>,
    identity: filament_contract_model::ContractSourceV1,
}

#[cfg(feature = "std")]
impl EmittedPackage {
    /// The v2 writer's crate-local constructor (ADR-011 T-8, M-4).
    /// The encoder writes canonical bytes under `name`, locked by `lock`; an
    /// encoding refusal is returned as `E`. External callers cannot construct this type.
    pub(crate) fn new<E>(
        name: &str,
        lock: &filament_contract_model::CheckedPackageLockV2,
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
        })
    }

    /// Whether these handles share the exact same encoded bytes allocation.
    #[implements("FR-282-AC-20")]
    pub fn same_output(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.bytes, &other.bytes)
    }

    /// The emitted `filament.checked-package/v2` bytes.
    pub fn bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// Share the exact encoded allocation with a consumer that retains the bytes.
    pub fn shared_bytes(&self) -> Arc<Vec<u8>> {
        Arc::clone(&self.bytes)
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
