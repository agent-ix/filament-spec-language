// SPDX-License-Identifier: AGPL-3.0-or-later
use filament_contract_model::{CheckedSemanticNodeV2, CheckedSourceMapEntry};

/// Materialize the selected source-enum rows for an integration-test
/// assertion without exposing the writer's producer helper in normal builds.
pub fn selected_source_enum_rows(
    emission: &fsl_package_base::Emission,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<filament_contract_model::SelectedSourceEnumRow>, crate::NativeRowError> {
    let mut ledger = fsl_package_base::NativeLedger::new(bounds, storage).map_err(|stop| {
        crate::NativeRowError::stopped(
            stop,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "test-selected-rows",
            },
        )
    })?;
    crate::read::selected_rows::selected_source_enum_rows(emission, &mut ledger)
}

/// Materialize selected model-enum shapes for an integration-test
/// assertion without exposing the writer's producer helper in normal builds.
pub fn selected_ir_model_enum_shape_rows(
    emission: &fsl_package_base::Emission,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<filament_contract_model::SelectedModelEnumShapeRow>, crate::NativeRowError> {
    let mut ledger = fsl_package_base::NativeLedger::new(bounds, storage).map_err(|stop| {
        crate::NativeRowError::stopped(
            stop,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "test-selected-rows",
            },
        )
    })?;
    crate::read::selected_rows::selected_ir_model_enum_shape_rows(emission, &mut ledger)
}

/// One explicit observer supplied for one emission. Production entrypoints
/// use a no-op observer; test-support callers own accumulated state.
#[allow(missing_docs)]
pub trait EmitProbe {
    fn repeated_operand_rewrite(&self) -> bool {
        false
    }
    fn repeated_read_index_rewrite(&self) -> bool {
        false
    }
    fn repeated_compile_index_rewrites(&self) -> bool {
        false
    }
    #[cfg(test)]
    fn override_consuming_source_map(
        &mut self,
        _keys: &[filament_exact::NodeKey],
        _excluded_keys: &std::collections::BTreeSet<filament_exact::NodeKey>,
        _rows: &[filament_contract_model::CheckedSourceMapEntry],
    ) -> Option<(
        Vec<filament_exact::NodeKey>,
        Vec<filament_contract_model::CheckedSourceMapEntry>,
    )> {
        None
    }
    fn event(&mut self, event: EmitProbeEvent<'_>);
}

/// The S4 emission phase reported to an observer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(missing_docs)]
pub enum S4Phase {
    PreLockGraphTemporal,
    Lock,
    Inspection,
    Index,
    ProducerTemporalClaimTerm,
    SourceRequirementOperand,
    FinalEncode,
    RetainedPostEncode,
    RetainedSummary,
    RetainedDisposition,
    RetainedEmissionAssembly,
    RetainedIdentitySelection,
}

/// Test-only write-index rewrite work report.
#[derive(Clone, Copy, Debug, Default)]
pub struct WriteIndexDiagnostics {
    /// Linear mapping build, one-pass slot visits/lookups and sidecars.
    pub linear_steps: usize,
    /// Slot visits and path allowances for repeated replacement scans.
    pub repeated_scan_steps: usize,
    /// ID slots visited by one pass over document nodes.
    pub one_pass_id_slots: usize,
    /// Number of structural ID rewrites collected.
    pub changed_ids: usize,
    /// Structural-key lookups in the linear mapping and sidecar passes.
    pub structural_key_lookups: usize,
}

/// Test-only work report for document-node operand restoration.
#[derive(Clone, Copy, Debug, Default)]
pub struct DocumentNodeDiagnostics {
    /// Linear slot visits, path inspections, and operand-row lookups.
    pub linear_steps: usize,
    /// Slot visits and path allowances for repeated replacement scans.
    pub repeated_scan_steps: usize,
    /// ID slots visited by one pass over document nodes.
    pub one_pass_id_slots: usize,
    /// Number of structural ID replacements collected.
    pub changed_ids: usize,
    /// Operand-row lookups performed while restoring index segments.
    pub operand_row_lookups: usize,
}

/// Retained-path counts for interpreting S4 subphase timings.
#[derive(Clone, Copy, Debug, Default)]
pub struct S4RetainedCounts {
    /// Number of nodes in the typed semantic graph before disposition.
    pub graph_node_count: usize,
    /// Selected exact declaration rows.
    pub exact_declaration_count: usize,
    /// Selected exact field rows.
    pub exact_field_count: usize,
    /// Whether the caller requested typed nodes to be retained.
    pub keep_nodes: bool,
    /// Number of document nodes produced after disposition.
    pub document_node_count: usize,
}

/// One event emitted while constructing a checked package.
#[derive(Clone, Copy)]
#[allow(missing_docs)]
pub enum EmitProbeEvent<'a> {
    NodeIdSlotVisited,
    ReadIndexWork(usize),
    WriteIndexDiagnostics(WriteIndexDiagnostics),
    DocumentNodeDiagnostics(DocumentNodeDiagnostics),
    PhaseStarted(S4Phase),
    PhaseFinished(S4Phase),
    RetainedCounts(S4RetainedCounts),
    TypedGraph(&'a [CheckedSemanticNodeV2], &'a [CheckedSourceMapEntry]),
    OperandNodeBuffer(usize),
    ResetRegionIndex {
        ordered: bool,
        source_regions: usize,
        merged_regions: usize,
    },
}

/// How many strict `filament.checked-package/v2` reads the calling thread
/// has started; a test takes the difference across one operation.
pub fn strict_read_count() -> usize {
    crate::read::strict_read_count()
}
/// Timings for major S4 emission subphases, in microseconds.
#[derive(Clone, Copy, Debug, Default)]
pub struct S4PhaseTimes {
    /// Graph/node and temporal setup before lock assembly.
    pub pre_lock_graph_temporal_us: u128,
    /// Lock assembly.
    pub lock_us: u128,
    /// Inspection source-map construction.
    pub inspection_us: u128,
    /// Node and sidecar index rewriting.
    pub index_us: u128,
    /// Producer, temporal, claim and term rows.
    pub producer_temporal_claim_term_us: u128,
    /// Source, requirement and operand rows.
    pub source_requirement_operand_us: u128,
    /// Final canonical package encoding.
    pub final_encode_us: u128,
    /// Retained-node and post-encode construction.
    pub retained_post_encode_us: u128,
    /// Retained-node summary construction.
    pub retained_summary_us: u128,
    /// Exact-row selection and typed-graph conversion/drop.
    pub retained_disposition_us: u128,
    /// Emission value assembly.
    pub retained_emission_assembly_us: u128,
    /// Exact identity-row membership selection.
    pub retained_identity_selection_us: u128,
}

/// Configuration and event forwarding for one emission. The observer
/// closure belongs to the caller, which owns all counters and timing.
pub struct EmissionProbe<'a> {
    repeated_operand_rewrite: bool,
    repeated_read_index_rewrite: bool,
    repeated_compile_index_rewrites: bool,
    observer: &'a mut (dyn for<'event> FnMut(EmitProbeEvent<'event>) + 'a),
    #[cfg(test)]
    source_map_override: Option<
        fn(
            &[filament_exact::NodeKey],
            &std::collections::BTreeSet<filament_exact::NodeKey>,
            &[filament_contract_model::CheckedSourceMapEntry],
        ) -> Option<(
            Vec<filament_exact::NodeKey>,
            Vec<filament_contract_model::CheckedSourceMapEntry>,
        )>,
    >,
}

impl<'a> EmissionProbe<'a> {
    pub fn new(observer: &'a mut (dyn for<'event> FnMut(EmitProbeEvent<'event>) + 'a)) -> Self {
        Self {
            repeated_operand_rewrite: false,
            repeated_read_index_rewrite: false,
            repeated_compile_index_rewrites: false,
            observer,
            #[cfg(test)]
            source_map_override: None,
        }
    }
    pub fn force_repeated_operand_rewrite(&mut self) {
        self.repeated_operand_rewrite = true;
    }
    pub fn force_repeated_read_index_rewrite(&mut self) {
        self.repeated_read_index_rewrite = true;
    }
    pub fn force_repeated_compile_index_rewrites(&mut self) {
        self.repeated_compile_index_rewrites = true;
    }
    #[cfg(test)]
    pub fn with_source_map_override(
        mut self,
        override_rows: fn(
            &[filament_exact::NodeKey],
            &std::collections::BTreeSet<filament_exact::NodeKey>,
            &[filament_contract_model::CheckedSourceMapEntry],
        ) -> Option<(
            Vec<filament_exact::NodeKey>,
            Vec<filament_contract_model::CheckedSourceMapEntry>,
        )>,
    ) -> Self {
        self.source_map_override = Some(override_rows);
        self
    }
}

impl EmitProbe for EmissionProbe<'_> {
    fn repeated_operand_rewrite(&self) -> bool {
        self.repeated_operand_rewrite
    }
    fn repeated_read_index_rewrite(&self) -> bool {
        self.repeated_read_index_rewrite
    }
    fn repeated_compile_index_rewrites(&self) -> bool {
        self.repeated_compile_index_rewrites
    }
    #[cfg(test)]
    fn override_consuming_source_map(
        &mut self,
        keys: &[filament_exact::NodeKey],
        excluded_keys: &std::collections::BTreeSet<filament_exact::NodeKey>,
        rows: &[filament_contract_model::CheckedSourceMapEntry],
    ) -> Option<(
        Vec<filament_exact::NodeKey>,
        Vec<filament_contract_model::CheckedSourceMapEntry>,
    )> {
        self.source_map_override
            .and_then(|override_rows| override_rows(keys, excluded_keys, rows))
    }
    fn event(&mut self, event: EmitProbeEvent<'_>) {
        (self.observer)(event);
    }
}

/// Create an isolated copy of the published FSpec proposal files for emitter tests.
#[cfg(test)]
pub(crate) fn fspec_directory() -> tempfile::TempDir {
    let directory = tempfile::tempdir().expect("a temporary FSpec view is available");
    for (path, bytes) in filament_specification::published_files("proposals/") {
        let target = directory.path().join(path);
        std::fs::create_dir_all(target.parent().expect("published file has a parent"))
            .expect("temporary FSpec directories are writable");
        std::fs::write(target, bytes).expect("temporary FSpec files are writable");
    }
    directory
}

#[cfg(test)]
pub(crate) fn source_use_owner_for_test(
    package: &fsl_package_base::CheckedPackage,
) -> Option<&std::sync::Arc<std::sync::Mutex<fsl_package_base::UseEmissionBudgetState>>> {
    fsl_package_base::internal::checked_package::source_use_owner(package)
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SourceUseTestSupportError {
    Poisoned,
}

#[cfg(test)]
pub(crate) fn source_use_cancel_for_test(
    owner: &std::sync::Arc<std::sync::Mutex<fsl_package_base::UseEmissionBudgetState>>,
) -> Result<filament_exact::Cancel, SourceUseTestSupportError> {
    owner
        .lock()
        .map(|state| state.bounds.cancel().clone())
        .map_err(|_| SourceUseTestSupportError::Poisoned)
}
