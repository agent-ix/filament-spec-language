// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared read and emission limits.

use filament_contract_model::CheckedPackageReadLimits;
use fsl_foundation::{
    diagnostic::LimitExceeded, Setting, SettingLimits, DEFAULT_I2_READ_STORAGE_BYTES,
};
use ix_trace_rs::implements;

/// Every ceiling of one `read_checked_package_v2` call (see the module
/// doc's "Ceilings" section). Each field is used exactly as the caller
/// supplies it: an implementation ceiling is not a domain bound (NFR-001).
/// There is no depth ceiling (FR-264). Every field is named by its `i2.*`
/// setting (FR-255). The type has no `Default`: the
/// native-join storage ceiling is the caller's to state (FR-531, FR-358), so
/// [`Self::bounded`] takes it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct V2ReadLimits {
    /// Offered bytes, checked here and handed to IR as its `bytes`
    /// (`i2.input_bytes`). Defaults to 16 MiB.
    pub artifact_bytes: usize,
    /// IR's semantic-graph node ceiling (`i2.nodes`).
    pub nodes: u64,
    /// IR's graph dependency-edge ceiling (`i2.edges`).
    pub edges: u64,
    /// IR's combined semantic-occurrence and source-map-entry ceiling
    /// (`i2.occurrences`).
    pub occurrences: u64,
    /// IR's diagnostic-entry ceiling (`i2.diagnostics`).
    pub diagnostics: u64,
    /// IR's semantic-term validation-visit ceiling (`i2.work_units`). The
    /// native identity joins of one pass share this as their work ceiling.
    pub work: u64,
    /// The logical-storage ceiling the native identity joins of one pass
    /// share (FR-358): owned containers, rows, keys, handles and copied
    /// bytes, not allocator bytes and not [`Self::artifact_bytes`]. It is
    /// required and raised by `i2.native_join_storage`.
    pub storage: u64,
    /// Heap bytes requested by strict V2 reads (`i2.read_storage_bytes`).
    /// Defaults to the published 16 MiB when an outer caller uses
    /// [`Self::bounded`].
    pub read_storage_bytes: u64,
}

/// FR-255: the one mapping from each field to its setting.
impl SettingLimits for V2ReadLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![
            (
                Setting::I2InputBytes,
                u64::try_from(self.artifact_bytes).unwrap_or(u64::MAX),
            ),
            (Setting::I2Nodes, self.nodes),
            (Setting::I2Edges, self.edges),
            (Setting::I2Occurrences, self.occurrences),
            (Setting::I2Diagnostics, self.diagnostics),
            (Setting::I2WorkUnits, self.work),
            (Setting::I2NativeJoinStorage, self.storage),
            (Setting::I2ReadStorageBytes, self.read_storage_bytes),
        ]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        match setting {
            Setting::I2InputBytes => {
                self.artifact_bytes = usize::try_from(bound).unwrap_or(usize::MAX)
            }
            Setting::I2Nodes => self.nodes = bound,
            Setting::I2Edges => self.edges = bound,
            Setting::I2Occurrences => self.occurrences = bound,
            Setting::I2Diagnostics => self.diagnostics = bound,
            Setting::I2WorkUnits => self.work = bound,
            Setting::I2NativeJoinStorage => self.storage = bound,
            Setting::I2ReadStorageBytes => self.read_storage_bytes = bound,
            _ => return false,
        }
        true
    }
}

/// The finite work and logical-storage ceilings of one pass of native
/// identity joins (FR-358), for an outer entry that owns no reader limits.
/// The type has no `Default`: every constructor states both ceilings.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeJoinLimits {
    /// Native inspection and validation steps.
    pub work: u64,
    /// Logical ownership units: containers, rows, keys, handles and copied
    /// bytes.
    pub storage: u64,
}

impl NativeJoinLimits {
    /// The original configured ceilings of the caller's budget, including
    /// charges admitted before the current join.
    #[must_use]
    pub fn from_budget(budget: &filament_contract_model::NativeJoinBudget) -> Self {
        Self::new(budget.visit_limit(), budget.storage().bound())
    }

    /// Map an exhausted native join using this pass's original ceilings and
    /// the stop the owner refusal retains.
    /// Returns `None` for a non-budget error. `native` must come from this pass.
    pub fn refusal(
        self,
        native: impl Into<crate::NativeJoinFailure>,
        budget: &filament_contract_model::NativeJoinBudget,
    ) -> Option<crate::NativeJoinLimitError> {
        let native = native.into();
        let limit = self.project_refusal(&native, budget)?;
        Some(crate::NativeJoinLimitError { native, limit })
    }

    /// Derive the stage diagnostic from the original native refusal and the
    /// ceilings of the same caller budget.
    #[implements("FR-531-AC-30")]
    pub(crate) fn project_refusal(
        self,
        native: &crate::NativeJoinFailure,
        budget: &filament_contract_model::NativeJoinBudget,
    ) -> Option<LimitExceeded> {
        let setting = native.setting()?;
        if let Some(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::WorkspaceLimit {
                bound, requested, ..
            },
        )) = native.stop()
        {
            return Some(LimitExceeded::new(
                setting,
                *bound,
                crate::native_join_failure::needed_amount(*requested),
            ));
        }
        let visits = budget.visits();
        let attempted = budget.visit_denial().map_or(1, |denial| denial.visits);
        Some(LimitExceeded::new(
            setting,
            self.work,
            u128::from(visits).saturating_add(attempted),
        ))
    }

    /// Limits of `work` steps and `storage` units.
    #[must_use]
    pub const fn new(work: u64, storage: u64) -> Self {
        Self { work, storage }
    }

    /// A new budget of these limits for one pass. The pass entry calls this
    /// once and threads the same budget through every join (FR-358).
    #[must_use]
    pub fn budget(self) -> filament_contract_model::NativeJoinBudget {
        filament_contract_model::NativeJoinBudget::new(self.work, self.storage)
    }
}

impl V2ReadLimits {
    /// The reader's published FSL work allowance, IR's bounded graph ceilings
    /// and 16 MiB of input, with the caller's native-join `storage` ceiling.
    #[must_use]
    #[implements("FR-255-AC-15")]
    pub fn bounded(storage: u64) -> Self {
        let ir = CheckedPackageReadLimits::bounded();
        Self {
            artifact_bytes: 16_777_216,
            nodes: ir.nodes,
            edges: ir.edges,
            occurrences: ir.occurrences,
            diagnostics: ir.diagnostics,
            work: Setting::I2WorkUnits
                .default_bound()
                .expect("i2.work_units has a published default"),
            storage,
            read_storage_bytes: DEFAULT_I2_READ_STORAGE_BYTES,
        }
    }

    /// Explicit finite limits for a fixture: the bounded reader ceilings and a
    /// native-join storage ceiling of 2^24 logical units. Public only under
    /// `test-support` (and in this crate's tests); a production entry states
    /// its own ceilings through [`Self::bounded`].
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    #[implements("FR-255-AC-15")]
    pub fn fixture() -> Self {
        Self::bounded(1 << 24)
    }

    /// The native-join limits of a pass over a package read under these
    /// limits: [`Self::work`] and [`Self::storage`] (FR-358).
    #[must_use]
    pub const fn native_join_limits(&self) -> NativeJoinLimits {
        NativeJoinLimits::new(self.work, self.storage)
    }

    /// The value bounds and live storage owner of one read and its projection.
    pub fn execution_resources(
        &self,
        cancel: &filament_exact::Cancel,
    ) -> (filament_exact::Bounds, filament_exact::StorageBudget) {
        let bounds = filament_exact::Bounds::new(self.value_limits(), cancel.clone());
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Workspace,
            self.storage.saturating_add(self.read_storage_bytes),
        );
        (bounds, storage)
    }

    /// The native-join and strict-read budget of a pass over a package read
    /// under these limits; every join and read charge shares this value. Its
    /// value bounds are [`Self::value_limits`], so a pass over an admitted
    /// package holds every value the read admitted. Its execution bounds are
    /// the caller's, including its cancellation handle.
    #[must_use]
    #[implements("FR-255-AC-51")]
    pub fn native_join_budget(
        &self,
        bounds: &filament_exact::Bounds,
    ) -> filament_contract_model::NativeJoinBudget {
        let budget = filament_contract_model::NativeJoinBudget::new(
            self.work,
            self.storage.saturating_add(self.read_storage_bytes),
        );
        let storage = budget.storage().clone();
        budget.with_execution(bounds, &storage)
    }

    /// The value bounds IR's strict read derives from [`Self::for_ir`]:
    /// text, digit and scalar limits of `i2.input_bytes`, integer bits four
    /// times that, unit edges of `i2.edges` and value occurrences of
    /// `i2.occurrences`.
    #[must_use]
    #[implements("FR-255-AC-1")]
    pub fn value_limits(&self) -> filament_exact::ValueLimits {
        let ir = self.for_ir();
        filament_exact::ValueLimits {
            integer_bits: ir.bytes.saturating_mul(4),
            decimal_digits: ir.bytes,
            scale_expansion: ir.bytes,
            text_input_bytes: ir.bytes,
            text_scalars: ir.bytes,
            normalized_scalars: ir.bytes,
            unit_edges: ir.edges,
            value_occurrences: ir.occurrences,
        }
    }

    /// These limits with the native-join storage ceiling set to `bound`.
    #[must_use]
    pub const fn with_storage(mut self, bound: u64) -> Self {
        self.storage = bound;
        self
    }

    /// These limits with `i2.read_storage_bytes` set to `bound`.
    #[implements("FR-255-AC-51")]
    #[must_use]
    pub const fn with_read_storage_bytes(mut self, bound: u64) -> Self {
        self.read_storage_bytes = bound;
        self
    }

    /// These limits with `i2.input_bytes` set to `bound`.
    #[must_use]
    pub const fn with_artifact_bytes(mut self, bound: usize) -> Self {
        self.artifact_bytes = bound;
        self
    }

    /// These limits with `i2.nodes` set to `bound`.
    #[must_use]
    pub const fn with_nodes(mut self, bound: u64) -> Self {
        self.nodes = bound;
        self
    }

    /// These limits with `i2.edges` set to `bound`.
    #[must_use]
    pub const fn with_edges(mut self, bound: u64) -> Self {
        self.edges = bound;
        self
    }

    /// These limits with `i2.occurrences` set to `bound`.
    #[must_use]
    pub const fn with_occurrences(mut self, bound: u64) -> Self {
        self.occurrences = bound;
        self
    }

    /// These limits with `i2.diagnostics` set to `bound`.
    #[must_use]
    pub const fn with_diagnostics(mut self, bound: u64) -> Self {
        self.diagnostics = bound;
        self
    }

    /// These limits with `i2.work_units` set to `bound`.
    #[must_use]
    pub const fn with_work(mut self, bound: u64) -> Self {
        self.work = bound;
        self
    }

    /// The ceilings IR's reader receives: every field passed through
    /// unchanged.
    #[must_use]
    pub fn for_ir(self) -> CheckedPackageReadLimits {
        CheckedPackageReadLimits {
            bytes: u64::try_from(self.artifact_bytes).unwrap_or(u64::MAX),
            nodes: self.nodes,
            edges: self.edges,
            occurrences: self.occurrences,
            diagnostics: self.diagnostics,
            work: self.work,
        }
    }
}
