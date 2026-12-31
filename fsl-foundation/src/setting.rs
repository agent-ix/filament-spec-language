// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255: the one stable setting name of every configurable resource limit.
//!
//! [`Setting`] is the closed set of names FSL accepts at every entry point:
//! a limits type's builder, a replay request's `stage_limits` entry and the
//! settings operation behind the driver's `--limit <name>=<value>`. Each
//! setting fixes its dotted name, the stage that owns it and the
//! [`LimitKind`] its outcome reports, so a producer of a limit outcome names
//! the setting and gets its kind from the same row.
//!
//! A limits type reports its fields through [`SettingLimits`]: each field has
//! exactly one setting, and [`SettingLimits::set_bound`] changes that field
//! and nothing else. Every bound is used as given, with no ceiling.

use crate::diagnostic::LimitKind;
use alloc::{borrow::ToOwned, string::String, vec::Vec};
use filament_exact::ValueLimits;
use ix_trace_rs::implements;

/// The shared proof-pass and certificate-check work default (FR-239, FR-255).
pub const DEFAULT_ZONE_CHECK_MAX_CHECK_WORK: u64 = 10_000_000;

/// The published task-product search work allowance (FR-255).
pub const DEFAULT_TASK_PRODUCT_MAX_WORK: u64 = 100_000;

/// The published consuming-use emission work allowance (FR-255).
pub const DEFAULT_EMIT_USE_LOCATION_WORK_UNITS: u64 = 16_777_216;
/// The published consuming-use emission storage allowance (FR-255).
pub const DEFAULT_EMIT_USE_LOCATION_STORAGE: u64 = 16_777_216;
/// The published per-request projected-node allowance of checked authoring
/// output admission (FR-255).
pub const DEFAULT_OUTPUT_PROJECTED_NODES: u64 = 1_048_576;
/// The published byte ceiling of one observation document (FR-106, FR-255).
pub const DEFAULT_OBSERVATION_INPUT_BYTES: u64 = 2_097_152;
/// The published checked-package byte ceiling of every package read (FR-255).
pub const DEFAULT_I2_INPUT_BYTES: u64 = 16_777_216;
/// The published strict I2 read heap-byte allowance (FR-255).
pub const DEFAULT_I2_READ_STORAGE_BYTES: u64 = 268_435_456;

/// The published live-occurrence ceiling of an independent session.
pub const DEFAULT_LIVE_OCCURRENCES: u64 = match Setting::EvaluationLiveOccurrences.default_bound() {
    Some(bound) => bound,
    None => panic!("the live-occurrence setting has a finite default"),
};

/// How a setting's counter accumulates: what a denied charge's count is.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CountKind {
    /// Each charge adds to a running total; a denied charge would have
    /// reached `consumed + next_steps`.
    Cumulative,
    /// The counter keeps the largest size admitted; a charge states the size
    /// the step reaches, so a denied charge would have reached `next_steps`.
    HighWater,
}

/// Declares [`Setting`] and its table from one list, so a name, its stage, its
/// limit kind and its published default are written once.
macro_rules! settings {
    ($($variant:ident => $name:literal, $stage:literal, $kind:ident, $default:expr;)+) => {
        /// A configurable resource limit's stable setting name (FR-255).
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
        pub enum Setting {
            $(
                #[doc = concat!("`", $name, "`.")]
                $variant,
            )+
        }

        impl Setting {
            /// Every setting, in FR-255's table order.
            pub const ALL: &'static [Setting] = &[$(Self::$variant),+];

            /// The setting's dotted name, such as `s3.nodes`.
            #[must_use]
            pub const fn name(self) -> &'static str {
                match self {
                    $(Self::$variant => $name,)+
                }
            }

            /// The stage that owns the limit, as FR-255's table spells it.
            #[must_use]
            pub const fn stage(self) -> &'static str {
                match self {
                    $(Self::$variant => $stage,)+
                }
            }

            /// The limit kind an outcome for this setting reports.
            #[must_use]
            pub const fn kind(self) -> LimitKind {
                match self {
                    $(Self::$variant => LimitKind::$kind,)+
                }
            }

            /// The published default FR-255's tables give the setting, or
            /// `None` when the setting has no published numeric default.
            #[must_use]
            #[implements("FR-255-AC-6", "FR-255-AC-15", "FR-255-AC-27", "FR-255-AC-73")]
            pub const fn default_bound(self) -> Option<u64> {
                match self {
                    $(Self::$variant => $default,)+
                }
            }
        }
    };
}

settings! {
    ValueIntegerBits => "value.integer_bits", "S6a", RationalBits, Some(65_536);
    ValueDecimalDigits => "value.decimal_digits", "S6a", NodeCount, Some(16_384);
    ValueScaleExpansion => "value.scale_expansion", "S6a", NodeCount, Some(4096);
    ValueTextInputBytes => "value.text_input_bytes", "S6a", InputBytes, Some(1_048_576);
    ValueTextScalars => "value.text_scalars", "S6a", NodeCount, Some(1_048_576);
    ValueNormalizedScalars => "value.normalized_scalars", "S6a", NodeCount, Some(4_194_304);
    ValueUnitEdges => "value.unit_edges", "S6a", EdgeCount, Some(1024);
    ValueValueOccurrences => "value.value_occurrences", "S6a", OccurrenceCount, Some(1_048_576);
    ExtractionSourceBytes => "extraction.source_bytes", "S0", InputBytes, Some(1_048_576);
    ExtractionLines => "extraction.lines", "S0", LineCount, Some(4096);
    S1InputBytes => "s1.input_bytes", "S1", InputBytes, Some(1_048_576);
    S1Tokens => "s1.tokens", "S1", TokenCount, Some(100_000);
    S1Nodes => "s1.nodes", "S1", NodeCount, Some(50_000);
    S1WorkUnits => "s1.work_units", "S1", StepBudget, Some(288);
    S1Diagnostics => "s1.diagnostics", "S1", DiagnosticCount, Some(100);
    S3Nodes => "s3.nodes", "S3", NodeCount, Some(100_000);
    S3InputBytes => "s3.input_bytes", "S3", InputBytes, Some(16_777_216);
    S3Steps => "s3.steps", "S3", StepBudget, Some(16_777_216);
    S3RationalBits => "s3.rational_bits", "S3", RationalBits, Some(65_536);
    S3DecimalScale => "s3.decimal_scale", "S3 assembly", StepBudget, Some(4096);
    S3DecimalLiteralScale => "s3.decimal_literal_scale", "S3", StepBudget, Some(65_535);
    S3DecimalLiteralScaleTotal => "s3.decimal_literal_scale_total", "S3", StepBudget, Some(1_048_576);
    EnvironmentAncestorSteps => "environment.ancestor_steps", "S3 type-environment admission", EdgeCount, Some(16_777_216);
    EnvironmentSteps => "environment.steps", "S3 type-environment admission", StepBudget, Some(16_777_216);
    ModelDeclarationRecords => "model.declaration_records", "model normalization", NodeCount, Some(100_000);
    ModelSequenceMaximum => "model.sequence_maximum", "model intake", NodeCount, Some(10_000);
    ModelDerivationFacts => "model.derivation_facts", "model normalization", NodeCount, Some(1_600_000);
    ModelEffectiveDeclarations => "model.effective_declarations", "model normalization", NodeCount, Some(1_600_000);
    ModelDispatchCandidates => "model.dispatch_candidates", "model normalization", NodeCount, Some(1_600_000);
    ModelSteps => "model.steps", "model normalization", StepBudget, Some(16_777_216);
    ModelAncestorSteps => "model.ancestor_steps", "model normalization", EdgeCount, Some(16_777_216);
    ModelFamilySteps => "model.family_steps", "model normalization", EdgeCount, Some(16_777_216);
    TemporalEvidenceFormulaNodes => "temporal_evidence.formula_nodes", "temporal evidence call", NodeCount, Some(100_000);
    TemporalEvidenceInstances => "temporal_evidence.instances", "temporal evidence call", NodeCount, Some(10_000);
    TemporalEvidencePositions => "temporal_evidence.positions", "temporal evidence call", NodeCount, Some(1_000_000);
    TemporalEvidenceValuations => "temporal_evidence.valuations", "temporal evidence call", NodeCount, Some(1_000_000);
    TemporalEvidenceCaptures => "temporal_evidence.captures", "temporal evidence call", NodeCount, Some(100_000);
    TemporalEvidenceSupport => "temporal_evidence.support", "temporal evidence call", NodeCount, Some(1_000_000);
    TemporalEvidenceHistorySpan => "temporal_evidence.history_span", "temporal evidence call", TickCount, Some(1_048_576);
    TemporalEvidenceEvaluationSteps => "temporal_evidence.evaluation_steps", "temporal evidence call", StepBudget, Some(1_000_000);
    TemporalEvidenceLineage => "temporal_evidence.lineage", "temporal evidence call", NodeCount, Some(1024);
    TemporalEvidenceVisited => "temporal_evidence.visited", "temporal evidence call", StepBudget, Some(2_000_000);
    TemporalEvidenceRequestBytes => "temporal_evidence.request_bytes", "temporal evidence call", InputBytes, Some(8_388_608);
    TemporalEvidenceResultBytes => "temporal_evidence.result_bytes", "temporal evidence call", InputBytes, Some(8_388_608);
    TemporalEvidenceMemberBytes => "temporal_evidence.member_bytes", "temporal evidence call", InputBytes, Some(1_048_576);
    AdmissionPopulationMembers => "admission.population_members", "population admission", NodeCount, Some(100_000);
    AdmissionSteps => "admission.steps", "population admission", StepBudget, Some(16_777_216);
    AdmissionAncestorSteps => "admission.ancestor_steps", "population admission", EdgeCount, Some(16_777_216);
    ObservationInputBytes => "observation.input_bytes", "observation admission", InputBytes, Some(DEFAULT_OBSERVATION_INPUT_BYTES);
    ObservationObjects => "observation.objects", "observation admission", NodeCount, Some(10_000);
    ObservationValues => "observation.values", "observation admission", NodeCount, Some(100_000);
    DependencyLibraries => "dependency.libraries", "S4 source resolution", NodeCount, Some(4096);
    DependencyImportEdges => "dependency.import_edges", "S4 source resolution", EdgeCount, Some(16_384);
    DependencySourceBytes => "dependency.source_bytes", "S4 source resolution", InputBytes, Some(16_777_216);
    LibraryDefinitions => "library.definitions", "library resolution", NodeCount, Some(4096);
    LibraryDependencyEdges => "library.dependency_edges", "library resolution", EdgeCount, Some(16_384);
    LibraryArtifactBytes => "library.artifact_bytes", "library resolution", InputBytes, Some(16_777_216);
    LibrarySingleArtifactBytes => "library.single_artifact_bytes", "library resolution", InputBytes, Some(1_048_576);
    IntakeInputBytes => "intake.input_bytes", "I1 semantic-IR intake", InputBytes, Some(67_108_864);
    IdentityInputBytes => "identity.input_bytes", "identity encoding", InputBytes, Some(16_777_216);
    ReplayInputBytes => "replay.input_bytes", "replay envelope readers", InputBytes, Some(67_108_864);
    EvaluationLiveOccurrences => "evaluation.live_occurrences", "evaluation session", OccurrenceCount, Some(1_048_576);
    EvaluationDeadlineMs => "evaluation.deadline_ms", "lifecycle", StepBudget, Some(600_000);
    FormatOutputBytes => "format.output_bytes", "format", InputBytes, Some(1_048_576);
    RenderOutputBytes => "render.output_bytes", "render", InputBytes, Some(16_777_216);
    PrepareCompileSteps => "prepare.compile_steps", "execution-backend prepare", StepBudget, Some(16_777_216);
    PrepareCodeBytes => "prepare.code_bytes", "execution-backend prepare", InputBytes, Some(67_108_864);
    I2InputBytes => "i2.input_bytes", "I2 v2 reader", InputBytes, Some(DEFAULT_I2_INPUT_BYTES);
    I2Nodes => "i2.nodes", "I2 v2 reader", NodeCount, Some(10_000);
    I2Edges => "i2.edges", "I2 v2 reader", EdgeCount, Some(100_000);
    I2Occurrences => "i2.occurrences", "I2 v2 reader", OccurrenceCount, Some(100_000);
    I2Diagnostics => "i2.diagnostics", "I2 v2 reader", DiagnosticCount, Some(10_000);
    I2NativeJoinStorage => "i2.native_join_storage", "I2 v2 reader native identity join", LogicalStorage, Some(16_777_216);
    I2ReadStorageBytes => "i2.read_storage_bytes", "I2 v2 strict read", InputBytes, Some(DEFAULT_I2_READ_STORAGE_BYTES);
    EmitOutputBytes => "emit.output_bytes", "E4 emit", InputBytes, Some(67_108_864);
    OutputProjectedNodes => "output.projected_nodes", "checked authoring output admission", NodeCount, Some(DEFAULT_OUTPUT_PROJECTED_NODES);
    EmitUseLocationSteps => "emit.use_location_steps", "E4 consuming-use metadata", StepBudget, Some(DEFAULT_EMIT_USE_LOCATION_WORK_UNITS);
    EmitUseLocationStorage => "emit.use_location_storage", "E4 consuming-use metadata", LogicalStorage, Some(DEFAULT_EMIT_USE_LOCATION_STORAGE);
    ExportOutputBytes => "export.output_bytes", "export", InputBytes, Some(16_777_216);
    ExportNodes => "export.nodes", "export", NodeCount, Some(100_000);
    ExportSteps => "export.steps", "export", StepBudget, Some(16_777_216);
    GenerateOutputBytes => "generate.output_bytes", "generate artifact output", InputBytes, Some(16_777_216);
    GenerateSteps => "generate.steps", "generate item-target dispatch", StepBudget, Some(16_777_216);
    ExportEvidenceMaxWallTime => "export_evidence.max_wall_time", "export_evidence", ElapsedTime, Some(120);
    ExportEvidenceMaxMemory => "export_evidence.max_memory", "export_evidence", InputBytes, Some(2_147_483_648);
    ExportEvidenceMaxOutput => "export_evidence.max_output", "export_evidence", InputBytes, Some(4_194_304);
    ExportEvidenceMaxArtifact => "export_evidence.max_artifact", "export_evidence", InputBytes, Some(16_777_216);
    ExploreStates => "explore.states", "exploration", NodeCount, Some(10_000_000);
    ExploreTransitions => "explore.transitions", "exploration", EdgeCount, Some(100_000_000);
    ModelCheckMaxStates => "model_check.max_states", "EN-1 model checker", NodeCount, Some(10_000_000);
    ModelCheckMaxTransitions => "model_check.max_transitions", "EN-1 model checker", EdgeCount, Some(100_000_000);
    ModelCheckNativePrepareWorkUnits => "model_check.native_prepare_work_units", "EN-1 native model preparation", StepBudget, Some(16_777_216);
    ModelCheckNativePrepareCodeBytes => "model_check.native_prepare_code_bytes", "EN-1 native model preparation", LogicalStorage, Some(67_108_864);
    ModelCheckNativeExecutionCandidateTileRows => "model_check.native_execution_candidate_tile_rows", "EN-1 native candidate tile", NodeCount, Some(4_096);
    ModelCheckNativeExecutionCandidateTileBytes => "model_check.native_execution_candidate_tile_bytes", "EN-1 native candidate tile", LogicalStorage, Some(268_435_456);
    ModelCheckNativeExecutionStagedOutputSlots => "model_check.native_execution_staged_output_slots", "EN-1 native staged output", NodeCount, Some(1_024);
    ModelCheckNativeExecutionStagedOutputBytes => "model_check.native_execution_staged_output_bytes", "EN-1 native staged output", LogicalStorage, Some(268_435_456);
    ModelCheckNativeExecutionMergeWorkspaceBytes => "model_check.native_execution_merge_workspace_bytes", "EN-1 native ordered merge", LogicalStorage, Some(67_108_864);
    ModelCheckNativeExecutionParentTaskDescriptors => "model_check.native_execution_parent_task_descriptors", "EN-1 native parent and task descriptors", NodeCount, Some(512);
    ModelCheckMaxAutomatonStates => "model_check.max_automaton_states", "EN-1 model checker", NodeCount, Some(1_048_576);
    ModelCheckWitnessSamples => "model_check.witness_samples", "EN-1 phase 0", NodeCount, Some(64);
    ModelCheckMaxWalkSteps => "model_check.max_walk_steps", "EN-1 phase 0", EdgeCount, Some(4096);
    ModelCheckMaxWitnessSet => "model_check.max_witness_set", "EN-1 hyper runs", NodeCount, Some(65_536);
    ModelCheckMaxRelationTuples => "model_check.max_relation_tuples", "EN-1 hyper runs", NodeCount, Some(16_777_216);
    ModelCheckMaxLiveInstances => "model_check.max_live_instances", "EN-1 protocol subjects", NodeCount, Some(3);
    ModelCheckMaxStoreBuffer => "model_check.max_store_buffer", "EN-1 weak memory", NodeCount, Some(4);
    ModelCheckMaxMessages => "model_check.max_messages", "EN-1 weak memory", NodeCount, Some(4);
    ModelCheckSpillMemoryCeilingBytes => "model_check.spill_memory_ceiling_bytes", "EN-1 resident frontier and seen-set memory ceiling", InputBytes, None;
    ExpansionMaxCandidates => "expansion.max_candidates", "model-subject expansion", NodeCount, Some(200_000);
    MonitorMaxWindowValues => "monitor.max_window_values", "monitor window aggregates", NodeCount, Some(1_048_576);
    MonitorRetainedPositions => "monitor.retained_positions", "monitor evidence retention", NodeCount, Some(1_048_576);
    MonitorRetainedIdentities => "monitor.retained_identities", "monitor evidence retention", NodeCount, Some(4_096);
    MonitorMaxActivations => "monitor.max_activations", "timed monitor plan", NodeCount, None;
    MonitorPreparationSteps => "monitor.preparation_steps", "monitor plan preparation", StepBudget, None;
    MonitorPreparationStorage => "monitor.preparation_storage", "monitor plan read storage", LogicalStorage, None;
    InspectMaxViewEntries => "inspect.max_view_entries", "typed view construction", NodeCount, Some(10_000_000);
    ProgressCoveredPositions => "progress.covered_positions", "progress ledger", NodeCount, Some(1_000_000);
    SimulationMaxSteps => "simulation.max_steps", "simulation and model-based test traces", NodeCount, Some(16_777_216);
    ExactProbMaxStates => "exact_prob.max_states", "EN-5 product", NodeCount, Some(10_000_000);
    ExactProbMaxTransitions => "exact_prob.max_transitions", "EN-5 product", EdgeCount, Some(100_000_000);
    ExactProbMaxAutomatonStates => "exact_prob.max_automaton_states", "EN-5 product", NodeCount, Some(1_048_576);
    ExactProbMaxIterations => "exact_prob.max_iterations", "EN-5", StepBudget, Some(1_000_000);
    ExactProbPrecisionBits => "exact_prob.precision_bits", "EN-5", RationalBits, Some(64);
    ExactProbMaxPrecisionBits => "exact_prob.max_precision_bits", "EN-5", RationalBits, Some(4096);
    ExactProbMaxRationalBits => "exact_prob.max_rational_bits", "EN-5", RationalBits, Some(65_536);
    ExactProbMaxPolicyIterations => "exact_prob.max_policy_iterations", "EN-5", StepBudget, Some(10_000);
    ExactProbMaxWitnessPaths => "exact_prob.max_witness_paths", "EN-5", NodeCount, Some(1024);
    ExactProbMaxStateEdgeVisits => "exact_prob.max_state_edge_visits", "EN-5", StepBudget, Some(1_000_000_000);
    ExactProbMaxClocks => "exact_prob.max_clocks", "EN-5 timed regions", NodeCount, Some(10);
    ExactProbMaxClockScale => "exact_prob.max_clock_scale", "EN-5 timed regions", NodeCount, Some(1_048_576);
    ExactProbMaxClockCap => "exact_prob.max_clock_cap", "EN-5 timed regions", NodeCount, Some(1_048_576);
    StatisticalMaxSamples => "statistical.max_samples", "EN-4", NodeCount, Some(16_777_216);
    StatisticalMaxDraws => "statistical.max_draws", "EN-4", NodeCount, Some(67_108_864);
    StatisticalMaxCycleSteps => "statistical.max_cycle_steps", "EN-4", EdgeCount, Some(16_777_216);
    StatisticalMaxSampleSteps => "statistical.max_sample_steps", "EN-4 timed sampling", EdgeCount, Some(16_777_216);
    ZoneCheckMaxSymbolicStates => "zone_check.max_symbolic_states", "EN-6 zone search", NodeCount, Some(1_048_576);
    ZoneCheckMaxSymbolicTransitions => "zone_check.max_symbolic_transitions", "EN-6 zone search", EdgeCount, Some(16_777_216);
    ZoneCheckMaxAutomatonStates => "zone_check.max_automaton_states", "EN-6 zone search", NodeCount, Some(1_048_576);
    ZoneCheckMaxZoneBytes => "zone_check.max_zone_bytes", "EN-6 zone search", InputBytes, Some(1_073_741_824);
    ZoneCheckMaxCheckWork => "zone_check.max_check_work", "EN-6 task-product search pass, liveness product when explicitly supplied, and certificate checker", StepBudget, Some(DEFAULT_ZONE_CHECK_MAX_CHECK_WORK);
    TaskProductMaxWork => "task_product.max_steps", "EN-6 timed task-product search", StepBudget, Some(DEFAULT_TASK_PRODUCT_MAX_WORK);
    AnalysisRetainedBytes => "analysis.retained_bytes", "analysis item retained exploration state", LogicalStorage, Some(4_294_967_296);
    AnalysisPackingWorkspaceBytes => "analysis.packing_workspace_bytes", "typed model product packing workspace", LogicalStorage, None;
    StorageCheckerBytes => "storage.checker_bytes", "certificate checking", LogicalStorage, Some(1_073_741_824);
    StorageCacheBytes => "storage.cache_bytes", "evaluation caches", LogicalStorage, Some(268_435_456);
    StorageSessionBytes => "storage.session_bytes", "S6a suspended evaluation", LogicalStorage, Some(268_435_456);
    StorageBuilderBytes => "storage.builder_bytes", "S6a collection formation", LogicalStorage, Some(1_073_741_824);
    CertificateCheckMaxCertificateEdges => "certificate_check.max_certificate_edges", "certificate checkers", EdgeCount, Some(16_777_216);
    CertificateCheckMaxCertificateBytes => "certificate_check.max_certificate_bytes", "certificate checkers", InputBytes, Some(1_073_741_824);
    CertificateCheckMaxWorkingBytes => "certificate_check.max_working_bytes", "probability document writer/reader", InputBytes, Some(1_073_741_824);
    CertificateCheckMaxRank => "certificate_check.max_rank", "exact reachability document writer", NodeCount, Some(9_007_199_254_740_991);
    ScheduleMaxDemandPoints => "schedule.max_demand_points", "schedulability analysis", NodeCount, Some(1_048_576);
    HybridMaxSolverSteps => "hybrid.max_solver_steps", "hybrid provider", StepBudget, Some(1_000_000);
    HybridMaxSolverTime => "hybrid.max_solver_time", "hybrid provider", ElapsedTime, Some(60);
    SmtEncodingMaxConstants => "smt_encoding.max_constants", "SMT proof-query encoding", NodeCount, Some(1_048_576);
    SmtEncodingMaxApplications => "smt_encoding.max_applications", "SMT proof-query encoding", NodeCount, Some(65_536);
    SmtEncodingMaxMonitorAtoms => "smt_encoding.max_monitor_atoms", "SMT proof-query encoding", NodeCount, Some(8);
    SmtEncodingMaxMonitorStates => "smt_encoding.max_monitor_states", "SMT proof-query encoding", NodeCount, Some(64);
    SmtEncodingMaxCandidates => "smt_encoding.max_candidates", "SMT proof-query encoding", NodeCount, Some(65_536);
    SmtEncodingMaxScriptBytes => "smt_encoding.max_script_bytes", "SMT proof-query encoding", InputBytes, Some(268_435_456);
    SmtMaxSolverSteps => "smt.max_solver_steps", "SMT backend", StepBudget, Some(100_000_000);
    SmtMaxSolverTime => "smt.max_solver_time", "SMT backend", ElapsedTime, Some(60);
    PlanSearchMaxStates => "plan_search.max_states", "plan search", NodeCount, Some(10_000_000);
    PlanSearchMaxCertificateEntries => "plan_search.max_certificate_entries", "plan search", NodeCount, Some(16_777_216);
    PlanSearchMaxStateKeyBytes => "plan_search.max_state_key_bytes", "plan search", InputBytes, Some(1_048_576);
}

impl Setting {
    /// Whether this setting belongs to the independent E4 emission limits.
    #[implements("FR-255-AC-50")]
    pub const fn is_emission_limit(self) -> bool {
        matches!(
            self,
            Self::EmitOutputBytes | Self::EmitUseLocationSteps | Self::EmitUseLocationStorage
        )
    }

    /// How many settings there are.
    pub const COUNT: usize = Self::ALL.len();

    /// How a charge to this setting's counter accumulates (FR-255 Behavior 1,
    /// "count"): the counters of model normalization that hold the largest
    /// size reached, and the admitted population size, are high-water; every
    /// other counter is cumulative.
    #[must_use]
    #[implements("FR-255-AC-46")]
    pub const fn count_kind(self) -> CountKind {
        match self {
            Self::ModelDeclarationRecords
            | Self::ModelDerivationFacts
            | Self::ModelEffectiveDeclarations
            | Self::ModelDispatchCandidates
            | Self::AdmissionPopulationMembers => CountKind::HighWater,
            _ => CountKind::Cumulative,
        }
    }

    /// The setting's position in [`Self::ALL`], below [`Self::COUNT`].
    #[must_use]
    pub const fn index(self) -> usize {
        self as usize
    }

    /// The largest bound this setting takes: the width of the quantity it
    /// bounds (FR-255 "Setting names"). Every limit over a `u64` count takes
    /// `u64::MAX`; `model.sequence_maximum`, over a declared collection
    /// maximum that is a `u32`, takes `u32::MAX` (FR-506).
    #[must_use]
    pub const fn greatest_bound(self) -> u64 {
        match self {
            Self::ModelSequenceMaximum => u32::MAX as u64,
            _ => u64::MAX,
        }
    }

    /// Whether the settings operation requires a positive count for this
    /// setting. Zero is valid for packing capacity and native resident bounds.
    #[must_use]
    #[implements("FR-255-AC-12")]
    #[implements("FR-255-AC-82")]
    pub const fn is_positive_count(self) -> bool {
        match self {
            Self::ModelCheckWitnessSamples
            | Self::ExactProbMaxWitnessPaths
            | Self::ExactProbMaxStateEdgeVisits
            | Self::AnalysisPackingWorkspaceBytes
            | Self::ModelCheckNativeExecutionCandidateTileRows
            | Self::ModelCheckNativeExecutionCandidateTileBytes
            | Self::ModelCheckNativeExecutionStagedOutputSlots
            | Self::ModelCheckNativeExecutionStagedOutputBytes
            | Self::ModelCheckNativeExecutionMergeWorkspaceBytes
            | Self::ModelCheckNativeExecutionParentTaskDescriptors => false,
            Self::ModelCheckMaxStates
            | Self::ModelCheckMaxTransitions
            | Self::ModelCheckMaxAutomatonStates
            | Self::ModelCheckMaxWalkSteps
            | Self::ModelCheckMaxWitnessSet
            | Self::ModelCheckMaxRelationTuples
            | Self::ModelCheckMaxLiveInstances
            | Self::ModelCheckMaxStoreBuffer
            | Self::ModelCheckMaxMessages
            | Self::ModelCheckSpillMemoryCeilingBytes
            | Self::ExpansionMaxCandidates
            | Self::SimulationMaxSteps => true,
            _ => self.is_item_engine_setting(),
        }
    }

    /// Whether the setting bounds an analysis item engine that FSL's replay
    /// never executes: the engine rows beyond `model_check.*` and
    /// `expansion.max_candidates`. A replay request refuses it (FR-255 "Lifecycle
    /// caller-limit coverage").
    #[must_use]
    #[implements("FR-255-AC-24")]
    #[implements("FR-255-AC-82")]
    pub const fn is_item_engine_setting(self) -> bool {
        matches!(
            self,
            Self::ExactProbMaxStates
                | Self::ExactProbMaxTransitions
                | Self::ExactProbMaxAutomatonStates
                | Self::ExactProbMaxIterations
                | Self::ExactProbPrecisionBits
                | Self::ExactProbMaxPrecisionBits
                | Self::ExactProbMaxRationalBits
                | Self::ExactProbMaxPolicyIterations
                | Self::ExactProbMaxWitnessPaths
                | Self::ExactProbMaxStateEdgeVisits
                | Self::ExactProbMaxClocks
                | Self::ExactProbMaxClockScale
                | Self::ExactProbMaxClockCap
                | Self::StatisticalMaxSamples
                | Self::StatisticalMaxDraws
                | Self::StatisticalMaxCycleSteps
                | Self::StatisticalMaxSampleSteps
                | Self::ZoneCheckMaxSymbolicStates
                | Self::ZoneCheckMaxSymbolicTransitions
                | Self::ZoneCheckMaxAutomatonStates
                | Self::ZoneCheckMaxZoneBytes
                | Self::ZoneCheckMaxCheckWork
                | Self::TaskProductMaxWork
                | Self::AnalysisRetainedBytes
                | Self::AnalysisPackingWorkspaceBytes
                | Self::ModelCheckNativePrepareWorkUnits
                | Self::ModelCheckNativePrepareCodeBytes
                | Self::ModelCheckNativeExecutionCandidateTileRows
                | Self::ModelCheckNativeExecutionCandidateTileBytes
                | Self::ModelCheckNativeExecutionStagedOutputSlots
                | Self::ModelCheckNativeExecutionStagedOutputBytes
                | Self::ModelCheckNativeExecutionMergeWorkspaceBytes
                | Self::ModelCheckNativeExecutionParentTaskDescriptors
                | Self::CertificateCheckMaxCertificateEdges
                | Self::CertificateCheckMaxCertificateBytes
                | Self::CertificateCheckMaxWorkingBytes
                | Self::CertificateCheckMaxRank
                | Self::ScheduleMaxDemandPoints
                | Self::HybridMaxSolverSteps
                | Self::HybridMaxSolverTime
                | Self::SmtEncodingMaxConstants
                | Self::SmtEncodingMaxApplications
                | Self::SmtEncodingMaxMonitorAtoms
                | Self::SmtEncodingMaxMonitorStates
                | Self::SmtEncodingMaxCandidates
                | Self::SmtEncodingMaxScriptBytes
                | Self::SmtMaxSolverSteps
                | Self::SmtMaxSolverTime
                | Self::PlanSearchMaxStates
                | Self::PlanSearchMaxCertificateEntries
                | Self::PlanSearchMaxStateKeyBytes
        )
    }

    /// The setting named `name`, or `None` when no setting has that name.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL
            .iter()
            .copied()
            .find(|setting| setting.name() == name)
    }
}

impl core::fmt::Display for Setting {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter.write_str(self.name())
    }
}

/// The eight single-value size settings, in the kernel's [`ValueLimits`] field
/// order.
pub const VALUE_SETTINGS: [Setting; 8] = [
    Setting::ValueIntegerBits,
    Setting::ValueDecimalDigits,
    Setting::ValueScaleExpansion,
    Setting::ValueTextInputBytes,
    Setting::ValueTextScalars,
    Setting::ValueNormalizedScalars,
    Setting::ValueUnitEdges,
    Setting::ValueValueOccurrences,
];

/// The kernel's value limits with each field read from the `value.*` setting
/// that names it. The one place the eight settings map to the kernel type.
#[must_use]
pub fn value_limits(bound_of: impl Fn(Setting) -> u64) -> ValueLimits {
    ValueLimits {
        integer_bits: bound_of(Setting::ValueIntegerBits),
        decimal_digits: bound_of(Setting::ValueDecimalDigits),
        scale_expansion: bound_of(Setting::ValueScaleExpansion),
        text_input_bytes: bound_of(Setting::ValueTextInputBytes),
        text_scalars: bound_of(Setting::ValueTextScalars),
        normalized_scalars: bound_of(Setting::ValueNormalizedScalars),
        unit_edges: bound_of(Setting::ValueUnitEdges),
        value_occurrences: bound_of(Setting::ValueValueOccurrences),
    }
}

/// The kernel's value limits at the published `value.*` defaults.
#[must_use]
pub fn default_value_limits() -> ValueLimits {
    value_limits(|setting| setting.default_bound().unwrap_or(0))
}

/// The field of `limits` that the `value.*` setting `setting` bounds, or
/// `None` when `setting` is not one of [`VALUE_SETTINGS`].
pub fn value_limit_field(limits: &mut ValueLimits, setting: Setting) -> Option<&mut u64> {
    Some(match setting {
        Setting::ValueIntegerBits => &mut limits.integer_bits,
        Setting::ValueDecimalDigits => &mut limits.decimal_digits,
        Setting::ValueScaleExpansion => &mut limits.scale_expansion,
        Setting::ValueTextInputBytes => &mut limits.text_input_bytes,
        Setting::ValueTextScalars => &mut limits.text_scalars,
        Setting::ValueNormalizedScalars => &mut limits.normalized_scalars,
        Setting::ValueUnitEdges => &mut limits.unit_edges,
        Setting::ValueValueOccurrences => &mut limits.value_occurrences,
        _ => return None,
    })
}

/// A limits type: the settings its fields carry, and the one place that maps
/// each field to its setting (FR-255 Behavior 2).
pub trait SettingLimits {
    /// Every field of this type with its setting and its current bound. Each
    /// setting appears at most once, and no two types report the same one.
    fn bounds(&self) -> Vec<(Setting, u64)>;

    /// Set the bound of the field `setting` names and change nothing else.
    /// Returns `false`, changing nothing, when this type has no such field.
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool;
}

/// Why a `<name>=<value>` operand of the settings operation was refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UsageCause {
    /// The operand has no `=`.
    NotAnAssignment,
    /// The name is not a setting of FR-255's table.
    UnknownSetting,
    /// The setting is in FR-255's table but the limits type asked to hold it
    /// has no field for it.
    UnavailableSetting,
    /// The value is not a non-negative decimal integer that fits a bound.
    NotAnInteger,
    /// A worker count is zero; worker settings require a positive integer.
    InvalidWorkerValue,
    /// The setting was given more than once.
    Repeated,
}

/// The settings operation's usage refusal: it names the offending operand and
/// no stage runs (FR-255 Behavior 6).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UsageRefusal {
    /// The operand as the caller wrote it.
    pub operand: String,
    /// Why it was refused.
    pub cause: UsageCause,
}

impl core::fmt::Display for UsageRefusal {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            formatter,
            "usage: {:?} in `--limit {}`",
            self.cause, self.operand
        )?;
        if self.cause == UsageCause::UnknownSetting {
            formatter.write_str("; accepted settings:")?;
            for setting in Setting::ALL {
                write!(formatter, " {}", setting.name())?;
            }
        }
        Ok(())
    }
}

impl core::error::Error for UsageRefusal {}

/// Parse the `<name>=<value>` operands of the settings operation (a name of
/// FR-255's table) into settings and bounds, in operand order.
///
/// # Errors
///
/// [`UsageRefusal`] naming the first operand that is not `<name>=<value>`,
/// names no setting, holds a value that is not a non-negative decimal integer
/// of at most `u64::MAX`, or names a setting an earlier operand named.
#[implements("FR-255-AC-27", "FR-255-AC-80")]
pub fn parse_operands<'a>(
    operands: impl IntoIterator<Item = &'a str>,
) -> Result<Vec<(Setting, u64)>, UsageRefusal> {
    let mut parsed: Vec<(Setting, u64)> = Vec::new();
    for operand in operands {
        let refuse = |cause| UsageRefusal {
            operand: operand.to_owned(),
            cause,
        };
        let (name, value) = operand
            .split_once('=')
            .ok_or_else(|| refuse(UsageCause::NotAnAssignment))?;
        let setting = Setting::from_name(name).ok_or_else(|| refuse(UsageCause::UnknownSetting))?;
        let bound = if !value.is_empty() && value.bytes().all(|byte| byte.is_ascii_digit()) {
            value
                .parse::<u64>()
                .ok()
                .filter(|bound| {
                    *bound <= setting.greatest_bound()
                        && (*bound != 0 || !setting.is_positive_count())
                })
                .ok_or_else(|| refuse(UsageCause::NotAnInteger))?
        } else {
            return Err(refuse(UsageCause::NotAnInteger));
        };
        if parsed.iter().any(|(earlier, _)| *earlier == setting) {
            return Err(refuse(UsageCause::Repeated));
        }
        parsed.push((setting, bound));
    }
    Ok(parsed)
}

#[cfg(test)]
mod tests {
    use super::{
        default_value_limits, parse_operands, value_limit_field, value_limits, Setting, UsageCause,
        VALUE_SETTINGS,
    };
    use alloc::vec;
    use ix_trace_rs::trace;

    #[test]
    fn names_are_distinct_and_round_trip() {
        for (index, setting) in Setting::ALL.iter().enumerate() {
            assert_eq!(Setting::from_name(setting.name()), Some(*setting));
            assert!(
                Setting::ALL[index + 1..]
                    .iter()
                    .all(|other| other.name() != setting.name()),
                "{setting}"
            );
        }
    }

    #[trace("FR-255-AC-7")]
    #[test]
    fn the_eight_value_settings_default_to_the_ruled_table_and_build_the_kernel_limits() {
        let ruled = [
            ("value.integer_bits", 65_536),
            ("value.decimal_digits", 16_384),
            ("value.scale_expansion", 4_096),
            ("value.text_input_bytes", 1_048_576),
            ("value.text_scalars", 1_048_576),
            ("value.normalized_scalars", 4_194_304),
            ("value.unit_edges", 1_024),
            ("value.value_occurrences", 1_048_576),
        ];
        for (setting, (name, default)) in VALUE_SETTINGS.into_iter().zip(ruled) {
            assert_eq!(setting.name(), name);
            assert_eq!(setting.default_bound(), Some(default), "{name}");
        }
        let limits = default_value_limits();
        assert_eq!(limits.integer_bits, 65_536);
        assert_eq!(limits.value_occurrences, 1_048_576);
        for setting in VALUE_SETTINGS {
            let mut changed = default_value_limits();
            *value_limit_field(&mut changed, setting).expect("a value setting has a field") = 7;
            let read = value_limits(|each| {
                if each == setting {
                    7
                } else {
                    each.default_bound().unwrap()
                }
            });
            assert_eq!(read, changed, "{setting}");
            assert_ne!(changed, limits, "{setting}");
        }
        assert!(value_limit_field(&mut default_value_limits(), Setting::S3Nodes).is_none());
    }

    #[test]
    fn no_setting_defaults_to_u64_max() {
        for setting in Setting::ALL {
            assert_ne!(setting.default_bound(), Some(u64::MAX), "{setting}");
        }
    }

    #[trace("FR-255-AC-6", "FR-255-AC-15")]
    #[trace("TC-3312", "FR-255-AC-73")]
    #[test]
    fn every_row_defaults_to_the_value_fr_255_tabulates() {
        const TABLE: &[(&str, Option<u64>)] = &[
            ("value.integer_bits", Some(65536)),
            ("value.decimal_digits", Some(16384)),
            ("value.scale_expansion", Some(4096)),
            ("value.text_input_bytes", Some(1048576)),
            ("value.text_scalars", Some(1048576)),
            ("value.normalized_scalars", Some(4194304)),
            ("value.unit_edges", Some(1024)),
            ("value.value_occurrences", Some(1048576)),
            ("extraction.source_bytes", Some(1048576)),
            ("extraction.lines", Some(4096)),
            ("s1.input_bytes", Some(1048576)),
            ("s1.tokens", Some(100000)),
            ("s1.nodes", Some(50000)),
            ("s1.work_units", Some(288)),
            ("s1.diagnostics", Some(100)),
            ("s3.nodes", Some(100000)),
            ("s3.input_bytes", Some(16777216)),
            ("s3.steps", Some(16777216)),
            ("s3.rational_bits", Some(65536)),
            ("s3.decimal_scale", Some(4096)),
            ("s3.decimal_literal_scale", Some(65535)),
            ("s3.decimal_literal_scale_total", Some(1048576)),
            ("environment.ancestor_steps", Some(16777216)),
            ("environment.steps", Some(16777216)),
            ("model.declaration_records", Some(100000)),
            ("model.sequence_maximum", Some(10000)),
            ("model.derivation_facts", Some(1600000)),
            ("model.effective_declarations", Some(1600000)),
            ("model.dispatch_candidates", Some(1600000)),
            ("model.steps", Some(16777216)),
            ("model.ancestor_steps", Some(16777216)),
            ("model.family_steps", Some(16777216)),
            ("temporal_evidence.formula_nodes", Some(100000)),
            ("temporal_evidence.instances", Some(10000)),
            ("temporal_evidence.positions", Some(1000000)),
            ("temporal_evidence.valuations", Some(1000000)),
            ("temporal_evidence.captures", Some(100000)),
            ("temporal_evidence.support", Some(1000000)),
            ("temporal_evidence.history_span", Some(1048576)),
            ("temporal_evidence.evaluation_steps", Some(1000000)),
            ("temporal_evidence.lineage", Some(1024)),
            ("temporal_evidence.visited", Some(2000000)),
            ("temporal_evidence.request_bytes", Some(8388608)),
            ("temporal_evidence.result_bytes", Some(8388608)),
            ("temporal_evidence.member_bytes", Some(1048576)),
            ("admission.population_members", Some(100000)),
            ("admission.steps", Some(16777216)),
            ("admission.ancestor_steps", Some(16777216)),
            ("observation.input_bytes", Some(2097152)),
            ("observation.objects", Some(10000)),
            ("observation.values", Some(100000)),
            ("dependency.libraries", Some(4096)),
            ("dependency.import_edges", Some(16384)),
            ("dependency.source_bytes", Some(16777216)),
            ("library.definitions", Some(4096)),
            ("library.dependency_edges", Some(16384)),
            ("library.artifact_bytes", Some(16777216)),
            ("library.single_artifact_bytes", Some(1048576)),
            ("intake.input_bytes", Some(67108864)),
            ("identity.input_bytes", Some(16777216)),
            ("replay.input_bytes", Some(67108864)),
            ("evaluation.live_occurrences", Some(1048576)),
            ("evaluation.deadline_ms", Some(600000)),
            ("format.output_bytes", Some(1048576)),
            ("render.output_bytes", Some(16777216)),
            ("generate.output_bytes", Some(16777216)),
            ("generate.steps", Some(16777216)),
            ("prepare.compile_steps", Some(16777216)),
            ("prepare.code_bytes", Some(67108864)),
            ("i2.input_bytes", Some(16777216)),
            ("i2.nodes", Some(10000)),
            ("i2.edges", Some(100000)),
            ("i2.occurrences", Some(100000)),
            ("i2.diagnostics", Some(10000)),
            ("i2.native_join_storage", Some(16777216)),
            ("i2.read_storage_bytes", Some(268435456)),
            ("emit.output_bytes", Some(67108864)),
            ("output.projected_nodes", Some(1048576)),
            ("emit.use_location_steps", Some(16777216)),
            ("emit.use_location_storage", Some(16777216)),
            ("export.output_bytes", Some(16777216)),
            ("export.nodes", Some(100000)),
            ("export.steps", Some(16777216)),
            ("export_evidence.max_wall_time", Some(120)),
            ("export_evidence.max_memory", Some(2147483648)),
            ("export_evidence.max_output", Some(4194304)),
            ("export_evidence.max_artifact", Some(16777216)),
            ("explore.states", Some(10000000)),
            ("explore.transitions", Some(100000000)),
            ("model_check.max_states", Some(10000000)),
            ("model_check.max_transitions", Some(100000000)),
            ("model_check.native_prepare_work_units", Some(16777216)),
            ("model_check.native_prepare_code_bytes", Some(67108864)),
            (
                "model_check.native_execution_candidate_tile_rows",
                Some(4096),
            ),
            (
                "model_check.native_execution_candidate_tile_bytes",
                Some(268435456),
            ),
            (
                "model_check.native_execution_staged_output_slots",
                Some(1024),
            ),
            (
                "model_check.native_execution_staged_output_bytes",
                Some(268435456),
            ),
            (
                "model_check.native_execution_merge_workspace_bytes",
                Some(67108864),
            ),
            (
                "model_check.native_execution_parent_task_descriptors",
                Some(512),
            ),
            ("model_check.max_automaton_states", Some(1048576)),
            ("model_check.witness_samples", Some(64)),
            ("model_check.max_walk_steps", Some(4096)),
            ("model_check.max_witness_set", Some(65536)),
            ("model_check.max_relation_tuples", Some(16777216)),
            ("model_check.max_live_instances", Some(3)),
            ("model_check.max_store_buffer", Some(4)),
            ("model_check.max_messages", Some(4)),
            ("model_check.spill_memory_ceiling_bytes", None),
            ("expansion.max_candidates", Some(200000)),
            ("monitor.max_window_values", Some(1048576)),
            ("monitor.retained_positions", Some(1048576)),
            ("monitor.retained_identities", Some(4096)),
            ("monitor.max_activations", None),
            ("monitor.preparation_steps", None),
            ("monitor.preparation_storage", None),
            ("inspect.max_view_entries", Some(10000000)),
            ("progress.covered_positions", Some(1000000)),
            ("simulation.max_steps", Some(16777216)),
            ("exact_prob.max_states", Some(10000000)),
            ("exact_prob.max_transitions", Some(100000000)),
            ("exact_prob.max_automaton_states", Some(1048576)),
            ("exact_prob.max_iterations", Some(1000000)),
            ("exact_prob.precision_bits", Some(64)),
            ("exact_prob.max_precision_bits", Some(4096)),
            ("exact_prob.max_rational_bits", Some(65536)),
            ("exact_prob.max_policy_iterations", Some(10000)),
            ("exact_prob.max_witness_paths", Some(1024)),
            ("exact_prob.max_state_edge_visits", Some(1000000000)),
            ("exact_prob.max_clocks", Some(10)),
            ("exact_prob.max_clock_scale", Some(1048576)),
            ("exact_prob.max_clock_cap", Some(1048576)),
            ("statistical.max_samples", Some(16777216)),
            ("statistical.max_draws", Some(67108864)),
            ("statistical.max_cycle_steps", Some(16777216)),
            ("statistical.max_sample_steps", Some(16777216)),
            ("zone_check.max_symbolic_states", Some(1048576)),
            ("zone_check.max_symbolic_transitions", Some(16777216)),
            ("zone_check.max_automaton_states", Some(1048576)),
            ("zone_check.max_zone_bytes", Some(1073741824)),
            ("zone_check.max_check_work", Some(10000000)),
            ("task_product.max_steps", Some(100000)),
            ("analysis.retained_bytes", Some(4294967296)),
            ("analysis.packing_workspace_bytes", None),
            ("storage.checker_bytes", Some(1073741824)),
            ("storage.cache_bytes", Some(268435456)),
            ("storage.session_bytes", Some(268435456)),
            ("storage.builder_bytes", Some(1073741824)),
            ("certificate_check.max_certificate_edges", Some(16777216)),
            ("certificate_check.max_certificate_bytes", Some(1073741824)),
            ("certificate_check.max_working_bytes", Some(1073741824)),
            ("certificate_check.max_rank", Some(9007199254740991)),
            ("schedule.max_demand_points", Some(1048576)),
            ("hybrid.max_solver_steps", Some(1000000)),
            ("hybrid.max_solver_time", Some(60)),
            ("smt_encoding.max_constants", Some(1048576)),
            ("smt_encoding.max_applications", Some(65536)),
            ("smt_encoding.max_monitor_atoms", Some(8)),
            ("smt_encoding.max_monitor_states", Some(64)),
            ("smt_encoding.max_candidates", Some(65536)),
            ("smt_encoding.max_script_bytes", Some(268435456)),
            ("smt.max_solver_steps", Some(100000000)),
            ("smt.max_solver_time", Some(60)),
            ("plan_search.max_states", Some(10000000)),
            ("plan_search.max_certificate_entries", Some(16777216)),
            ("plan_search.max_state_key_bytes", Some(1048576)),
        ];
        assert_eq!(TABLE.len(), Setting::COUNT);
        for (name, default) in TABLE {
            let setting = Setting::from_name(name).expect("a table row names a setting");
            assert_eq!(setting.default_bound(), *default, "{name}");
            assert_eq!(Setting::ALL[setting.index()], setting, "{name}");
        }
    }

    #[test]
    fn operands_parse_in_order_and_refuse_the_first_bad_one() {
        assert_eq!(
            parse_operands(["s3.nodes=5", "s1.tokens=0"]),
            Ok(vec![(Setting::S3Nodes, 5), (Setting::S1Tokens, 0)])
        );
        for (operand, cause) in [
            ("s9.nodes=1", UsageCause::UnknownSetting),
            ("s3.nodes=ten", UsageCause::NotAnInteger),
            ("s3.nodes=-1", UsageCause::NotAnInteger),
            ("s3.nodes=+1", UsageCause::NotAnInteger),
            ("s3.nodes=", UsageCause::NotAnInteger),
            ("s3.nodes=18446744073709551616", UsageCause::NotAnInteger),
            ("s3.nodes", UsageCause::NotAnAssignment),
        ] {
            let refusal = parse_operands([operand]).unwrap_err();
            assert_eq!((refusal.operand.as_str(), refusal.cause), (operand, cause));
        }
        let repeated = parse_operands(["s3.nodes=5", "s3.nodes=6"]).unwrap_err();
        assert_eq!(repeated.operand, "s3.nodes=6");
        assert_eq!(repeated.cause, UsageCause::Repeated);
    }
}
