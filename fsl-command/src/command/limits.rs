// SPDX-License-Identifier: AGPL-3.0-or-later
//! The caller limits of the `analyze`, `monitor` and `replay` entry points
//! (FR-255 "Lifecycle caller-limit coverage").
//!
//! [`CommandLimits`] is one operation's caller-limit object. It exposes
//! exactly the settings that operation consumes, through the shared
//! [`SettingLimits`] interface the driver applies `--limit` operands with:
//! [`SettingLimits::bounds`] lists the exposed settings and
//! [`SettingLimits::set_bound`] refuses, changing nothing, a setting the
//! operation does not expose. A setting the caller never sets leaves the
//! bound the request document or the published default gives it.

use std::collections::BTreeMap;

use fsl_analyze::analyze::{AnalyzeLimits, ENGINE_SETTINGS};
use fsl_analyze::monitor::{
    MonitorLimits, DEFAULT_MAX_WINDOW_VALUES, DEFAULT_RETAINED_IDENTITIES,
    DEFAULT_RETAINED_POSITIONS,
};
use fsl_foundation::diagnostic::{LimitExceeded, Locus};
use fsl_foundation::native_execution_limits::NativeExecutionLimit;
use fsl_foundation::{value_limit_field, Setting, SettingLimits, VALUE_SETTINGS};
use fsl_replay::spine::SpineLimits;
use fsl_replay::CallerLimits;
use ix_trace_rs::implements;

/// The command entry point a [`CommandLimits`] configures.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LimitedOperation {
    /// `analyze`: the request's program or package and its items.
    Analyze,
    /// `prove`: the request's program or package and its claim items.
    Prove,
    /// `generate`: a native-generate/1 request and its item targets.
    Generate,
    /// `monitor`: the request's program, its trace and its clauses.
    Monitor,
    /// `replay`: the `native-replay/1` request.
    Replay,
}

impl LimitedOperation {
    /// The operation's verb, as a refusal names it.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Analyze => "analyze",
            Self::Prove => "prove",
            Self::Generate => "generate",
            Self::Monitor => "monitor",
            Self::Replay => "replay",
        }
    }
}

/// A recognized setting the operation does not expose, refused before any
/// work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SettingUnavailable {
    /// The operation that does not expose the setting.
    pub operation: LimitedOperation,
    /// The setting the caller named.
    pub setting: Setting,
}

impl std::fmt::Display for SettingUnavailable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "setting `{}` is unavailable for the `{}` operation",
            self.setting.name(),
            self.operation.name()
        )
    }
}

impl std::error::Error for SettingUnavailable {}

/// A [`CommandLimits`] built for one operation, handed to another entry point
/// (FR-255 "Lifecycle caller-limit coverage": each operation exposes its own
/// settings). The entry point refuses it before any work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OperationMismatch {
    /// The operation whose entry point was called.
    pub entry: LimitedOperation,
    /// The operation the limits were built for.
    pub given: LimitedOperation,
}

impl std::fmt::Display for OperationMismatch {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "the `{}` operation was given the limits of the `{}` operation",
            self.entry.name(),
            self.given.name()
        )
    }
}

impl std::error::Error for OperationMismatch {}

/// Which monitor plan preparation allowance a refusal reached.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PreparationBound {
    /// `monitor.preparation_steps`, [`MonitorPreparationLimits::work`].
    Work,
    /// `monitor.preparation_storage`, [`MonitorPreparationLimits::storage`].
    Storage,
}

impl PreparationBound {
    /// The setting that raises this allowance.
    #[must_use]
    pub const fn setting(self) -> Setting {
        match self {
            Self::Work => Setting::MonitorPreparationSteps,
            Self::Storage => Setting::MonitorPreparationStorage,
        }
    }
}

/// The caller's visit and shared read-storage allowances for monitor plan
/// preparation. FSL carries the caller's values to the driver's handoff.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MonitorPreparationLimits {
    /// `monitor.preparation_steps`: preparation visit count.
    pub work: u64,
    /// `monitor.preparation_storage`: bytes of read storage.
    pub storage: u64,
}

impl MonitorPreparationLimits {
    /// The refusal for a preparation that reached `bound`, whose counter
    /// would have reached `actual`. It names the setting and says how to
    /// raise it.
    #[must_use]
    pub fn refusal(&self, bound: PreparationBound, actual: u128) -> PreparationRefusal {
        let configured = match bound {
            PreparationBound::Work => self.work,
            PreparationBound::Storage => self.storage,
        };
        PreparationRefusal {
            exceeded: LimitExceeded::new(bound.setting(), configured, actual),
        }
    }
}

impl SettingLimits for MonitorPreparationLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![
            (Setting::MonitorPreparationSteps, self.work),
            (Setting::MonitorPreparationStorage, self.storage),
        ]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        match setting {
            Setting::MonitorPreparationSteps => self.work = bound,
            Setting::MonitorPreparationStorage => self.storage = bound,
            _ => return false,
        }
        true
    }
}

/// A monitor plan preparation that reached one of its allowances.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PreparationRefusal {
    exceeded: LimitExceeded,
}

impl PreparationRefusal {
    /// Retain the locus of the refused monitor preparation.
    #[must_use]
    pub fn at(mut self, locus: Locus) -> Self {
        self.exceeded = self.exceeded.at(Some(locus));
        self
    }

    /// FSL's typed limit outcome: the setting, its kind, the configured bound
    /// and the count the refused step would have reached.
    #[must_use]
    pub fn exceeded(&self) -> &LimitExceeded {
        &self.exceeded
    }
}

impl std::fmt::Display for PreparationRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let setting = self.exceeded.setting().name();
        write!(
            formatter,
            "monitor preparation reached `{setting}` (bound {}, needed {})",
            self.exceeded.configured_bound(),
            self.exceeded.actual()
        )?;
        if let Some(locus) = self.exceeded.locus() {
            write!(formatter, " at {locus}")?;
        }
        write!(formatter, "; raise it with `--limit {setting}=<n>`")
    }
}

impl std::error::Error for PreparationRefusal {}

/// The source, package, normalization, identity, I2-read, dependency and
/// observation settings `analyze`, `monitor` and `replay` all consume
/// (FR-255 "Lifecycle caller-limit coverage").
const COMMON: &[Setting] = &[
    Setting::EvaluationLiveOccurrences,
    Setting::S1InputBytes,
    Setting::S1Tokens,
    Setting::S1Nodes,
    Setting::S1WorkUnits,
    Setting::S1Diagnostics,
    Setting::S3Nodes,
    Setting::S3InputBytes,
    Setting::S3RationalBits,
    Setting::S3DecimalScale,
    Setting::S3DecimalLiteralScale,
    Setting::S3DecimalLiteralScaleTotal,
    Setting::EnvironmentAncestorSteps,
    Setting::ModelDeclarationRecords,
    Setting::ModelSequenceMaximum,
    Setting::ModelDerivationFacts,
    Setting::ModelEffectiveDeclarations,
    Setting::ModelDispatchCandidates,
    Setting::ModelAncestorSteps,
    Setting::ModelFamilySteps,
    Setting::ObservationInputBytes,
    Setting::ObservationObjects,
    Setting::ObservationValues,
    Setting::IdentityInputBytes,
    Setting::I2InputBytes,
    Setting::I2Nodes,
    Setting::I2Edges,
    Setting::I2Occurrences,
    Setting::I2Diagnostics,
    Setting::I2NativeJoinStorage,
    Setting::I2ReadStorageBytes,
    Setting::DependencyLibraries,
    Setting::DependencyImportEdges,
    Setting::DependencySourceBytes,
    Setting::IntakeInputBytes,
    Setting::AdmissionPopulationMembers,
    Setting::AdmissionAncestorSteps,
    Setting::LibraryDefinitions,
    Setting::LibraryDependencyEdges,
    Setting::LibraryArtifactBytes,
    Setting::LibrarySingleArtifactBytes,
];

/// What `analyze` consumes beyond [`COMMON`]: the replay read bound and the
/// package emission bound.
const ANALYZE_ONLY: &[Setting] = &[
    Setting::ReplayInputBytes,
    Setting::EmitOutputBytes,
    Setting::EmitUseLocationStorage,
];

/// What `monitor` consumes beyond [`COMMON`].
const MONITOR_ONLY: &[Setting] = &[
    Setting::MonitorMaxWindowValues,
    Setting::MonitorRetainedPositions,
    Setting::MonitorRetainedIdentities,
    Setting::ProgressCoveredPositions,
    Setting::MonitorMaxActivations,
    Setting::MonitorPreparationSteps,
    Setting::MonitorPreparationStorage,
];

/// What `replay` executes beyond [`COMMON`]: the reader bound, the package
/// emission bound of its recompile and the three model-check bounds graph
/// replay consumes.
const REPLAY_ONLY: &[Setting] = &[
    Setting::ReplayInputBytes,
    Setting::EmitOutputBytes,
    Setting::EmitUseLocationStorage,
    Setting::ModelCheckMaxStates,
    Setting::ModelCheckMaxTransitions,
    Setting::ModelCheckMaxAutomatonStates,
];

/// The step counters of the removed work-budget interface. The replay wire
/// still names them, but no command lists or accepts them.
const REMOVED_COUNTERS: &[Setting] = &[
    Setting::S3Steps,
    Setting::EnvironmentSteps,
    Setting::ModelSteps,
    Setting::AdmissionSteps,
    Setting::EmitUseLocationSteps,
];

/// What `generate` consumes beyond the shared request and package settings.
const GENERATE_ONLY: &[Setting] = &[Setting::GenerateOutputBytes];

/// One command entry point's caller limits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CommandLimits {
    operation: LimitedOperation,
    /// Test-only receiver enumeration bound for default protocol selection.
    #[cfg(feature = "test-support")]
    pub protocol_selection_bound: Option<u64>,
    stage: BTreeMap<Setting, u64>,
    value: BTreeMap<Setting, u64>,
    preparation: MonitorPreparationLimits,
}

impl CommandLimits {
    fn new(operation: LimitedOperation, preparation: MonitorPreparationLimits) -> Self {
        Self {
            operation,
            #[cfg(feature = "test-support")]
            protocol_selection_bound: None,
            stage: BTreeMap::new(),
            value: BTreeMap::new(),
            preparation,
        }
    }

    /// The `analyze` limits with every setting at the request's or the
    /// published bound.
    #[must_use]
    pub fn analyze() -> Self {
        Self::new(LimitedOperation::Analyze, Self::unused_preparation())
    }

    /// The `prove` limits with every setting at the request's or the
    /// published bound.
    #[must_use]
    pub fn prove() -> Self {
        Self::new(LimitedOperation::Prove, Self::unused_preparation())
    }

    /// The `generate` limits with every setting at the request's or published bound.
    #[must_use]
    #[implements("FR-255-AC-60")]
    pub fn generate() -> Self {
        Self::new(LimitedOperation::Generate, Self::unused_preparation())
    }

    /// The `replay` limits with every setting at the request's or the
    /// published bound.
    #[must_use]
    pub fn replay() -> Self {
        Self::new(LimitedOperation::Replay, Self::unused_preparation())
    }

    /// The `monitor` limits with every setting at the request's or the
    /// published bound, and plan preparation at `preparation`, the values the
    /// caller publishes as its defaults.
    #[must_use]
    pub fn monitor(preparation: MonitorPreparationLimits) -> Self {
        Self::new(LimitedOperation::Monitor, preparation)
    }

    /// The preparation bounds of an operation that prepares no monitor plan.
    const fn unused_preparation() -> MonitorPreparationLimits {
        MonitorPreparationLimits {
            work: u64::MAX,
            storage: u64::MAX,
        }
    }

    /// The operation these limits configure.
    #[must_use]
    pub const fn operation(&self) -> LimitedOperation {
        self.operation
    }

    /// Whether these limits belong to the `entry` operation.
    ///
    /// # Errors
    ///
    /// [`OperationMismatch`] when they were built for another operation.
    pub fn require(&self, entry: LimitedOperation) -> Result<(), OperationMismatch> {
        if self.operation == entry {
            Ok(())
        } else {
            Err(OperationMismatch {
                entry,
                given: self.operation,
            })
        }
    }

    /// Whether the operation exposes the stage `setting`.
    #[must_use]
    #[implements("FR-255-AC-24")]
    #[implements("FR-255-AC-62")]
    #[implements("FR-255-AC-59")]
    pub fn exposes(&self, setting: Setting) -> bool {
        Self::operation_exposes(self.operation, setting)
    }

    #[implements("FR-255-AC-24", "FR-255-AC-59", "FR-255-AC-62")]
    #[implements("FR-255-AC-49")]
    #[implements("FR-255-AC-82")]
    #[implements("FR-255-AC-83")]
    pub(super) fn operation_exposes(operation: LimitedOperation, setting: Setting) -> bool {
        // These counters belong to the removed work-budget interface. Keep
        // them out even when an underlying engine or emission catalog still
        // lists them; callers cannot configure or discover them here.
        if REMOVED_COUNTERS.contains(&setting) {
            return false;
        }
        if matches!(
            setting,
            Setting::SmtMaxSolverSteps | Setting::SmtMaxSolverTime
        ) {
            return operation == LimitedOperation::Analyze;
        }
        setting == Setting::EvaluationDeadlineMs
            || COMMON.contains(&setting)
            || match operation {
                LimitedOperation::Analyze => {
                    ANALYZE_ONLY.contains(&setting) || ENGINE_SETTINGS.contains(&setting)
                }
                LimitedOperation::Prove => {
                    ANALYZE_ONLY.contains(&setting)
                        || (ENGINE_SETTINGS.contains(&setting)
                            && !NativeExecutionLimit::SETTINGS.contains(&setting))
                }
                LimitedOperation::Monitor => {
                    MONITOR_ONLY.contains(&setting)
                        || (ENGINE_SETTINGS.contains(&setting)
                            && !NativeExecutionLimit::SETTINGS.contains(&setting))
                        || setting.is_emission_limit()
                }
                LimitedOperation::Replay => REPLAY_ONLY.contains(&setting),
                LimitedOperation::Generate => GENERATE_ONLY.contains(&setting),
            }
    }

    /// The inherited finite deadline, measured at command intake.
    pub fn deadline_ms(&self) -> u64 {
        self.stage
            .get(&Setting::EvaluationDeadlineMs)
            .copied()
            .unwrap_or(super::analyze::deadline::DEFAULT_DEADLINE_MS)
    }

    /// The generation-specific output bound.
    #[must_use]
    #[implements("FR-255-AC-60")]
    pub fn generate_limits(&self) -> super::generate::GenerateLimits {
        let bound = |setting, default| self.stage.get(&setting).copied().unwrap_or(default);
        super::generate::GenerateLimits {
            output_bytes: bound(Setting::GenerateOutputBytes, 16_777_216),
        }
    }

    /// Whether the caller explicitly supplied this stage limit, so a
    /// request-level limit can be rejected on duplicate specification.
    pub(super) fn has_stage_limit(&self, setting: Setting) -> bool {
        self.stage.contains_key(&setting)
    }

    /// Set the bound `name` names. Every value limit is exposed by every
    /// operation; `steps`, `retained_bytes` and `projection_bytes` bound
    /// no value and are exposed by none.
    ///
    /// # Errors
    ///
    /// [`SettingUnavailable`] when the operation does not expose the
    /// setting; nothing changes.
    pub fn set(&mut self, setting: Setting, bound: u64) -> Result<(), SettingUnavailable> {
        if fsl_foundation::VALUE_SETTINGS.contains(&setting) {
            self.value.insert(setting, bound);
            Ok(())
        } else if self.set_bound(setting, bound) {
            Ok(())
        } else {
            Err(SettingUnavailable {
                operation: self.operation,
                setting,
            })
        }
    }

    /// The settings the caller set that a monitor run accepts only beside
    /// provider-routed `items` (FR-255 "Lifecycle caller-limit coverage"):
    /// the engine settings and `emit.output_bytes`. A monitor request without
    /// `items` refuses the first of them before any work.
    ///
    /// # Errors
    ///
    /// [`SettingUnavailable`] naming the first such setting.
    pub fn require_no_routed_only(&self) -> Result<(), SettingUnavailable> {
        self.require_no_routed_only_with_target(false, false)
    }

    /// As [`Self::require_no_routed_only`], permitting activation capacity
    /// only when a monitor request carries `target`, and the emission limits
    /// only when its trace kind `authenticates` against an emitted package.
    #[implements("FR-255-AC-49")]
    pub(super) fn require_no_routed_only_with_target(
        &self,
        has_target: bool,
        authenticates: bool,
    ) -> Result<(), SettingUnavailable> {
        for setting in self.stage.keys() {
            if ENGINE_SETTINGS.contains(setting)
                || (setting.is_emission_limit() && !authenticates)
                || (*setting == Setting::MonitorMaxActivations && !has_target)
            {
                return Err(SettingUnavailable {
                    operation: self.operation,
                    setting: *setting,
                });
            }
        }
        Ok(())
    }

    /// The monitor plan preparation allowances, including any stage-setting
    /// overrides.
    #[must_use]
    pub fn preparation(&self) -> MonitorPreparationLimits {
        let mut preparation = self.preparation;
        for (setting, bound) in &self.stage {
            preparation.set_bound(*setting, *bound);
        }
        preparation
    }

    /// The caller's required activation capacity for a request carrying a
    /// timed monitor target.
    #[must_use]
    pub(super) fn monitor_max_activations(&self) -> Option<u64> {
        self.stage.get(&Setting::MonitorMaxActivations).copied()
    }

    /// The bound on each replay read: `replay.input_bytes` when set. It
    /// reaches the reader as an argument and is never a request member.
    #[must_use]
    pub fn replay_input_bytes(&self) -> u64 {
        self.resolved().replay.input_bytes
    }

    /// The caller's canonical output ceiling for replay materialization.
    #[must_use]
    pub fn emit_output_bytes(&self) -> u64 {
        self.stage
            .get(&Setting::EmitOutputBytes)
            .copied()
            .unwrap_or_else(|| fsl_replay::spine::PackageEmissionLimits::default().output_bytes)
    }

    /// The compile limits: the published defaults with each set stage
    /// setting.
    #[implements("FR-255-AC-51")]
    #[must_use]
    pub fn spine(&self) -> SpineLimits {
        self.resolved().spine
    }

    /// `limits` with each set setting it carries replaced.
    #[implements("FR-281-AC-26")]
    #[implements("FR-224-AC-9")]
    #[implements("FR-255-AC-49")]
    #[implements("FR-255-AC-82")]
    pub(super) fn apply_to_analyze(&self, limits: &mut AnalyzeLimits) {
        #[cfg(feature = "test-support")]
        {
            limits.protocol_selection_bound = self.protocol_selection_bound;
        }
        let mut caller = CallerLimits {
            value: limits.value,
            live_occurrences: limits.evaluation.live_occurrences,
            observation: limits.subject.observation,
            replay: limits.replay,
            ..CallerLimits::default()
        };
        caller.spine.model = limits.subject.normalization;
        caller.spine.imports = limits.read;
        caller.engines.analysis_packing_workspace_bytes = limits.engines.packing_workspace_bytes();
        self.apply(&mut caller);
        limits.value = caller.value;
        limits.evaluation.live_occurrences = caller.live_occurrences;
        limits.subject.observation = caller.observation;
        limits.subject.normalization = caller.spine.model;
        limits.replay = caller.replay;
        limits.read = caller.spine.imports;
        for (setting, bound) in &self.stage {
            if setting.is_emission_limit() {
                limits.subject.emit.set_bound(*setting, *bound);
            }
        }
        // The model-check clause-root read-back runs under the caller's
        // `i2.*` bounds, carried beside `emit.output_bytes` (FR-255-AC-24).
        limits.subject.emit = limits.subject.emit.with_read(limits.read);
        if let Some(bytes) = caller.engines.analysis_packing_workspace_bytes {
            limits
                .engines
                .set(Setting::AnalysisPackingWorkspaceBytes, bytes);
        }
        for (setting, bound) in &self.stage {
            if *setting == Setting::AnalysisPackingWorkspaceBytes {
                continue;
            }
            limits.engines.set(*setting, *bound);
            match setting {
                Setting::ExpansionMaxCandidates => limits.subject.expansion.max_candidates = *bound,
                Setting::SimulationMaxSteps => limits.simulation.max_steps = *bound,
                _ => {}
            }
        }
    }

    /// The monitor run's limits: the published defaults with each set
    /// setting.
    #[implements("FR-255-AC-62")]
    pub(super) fn monitor_limits(&self) -> MonitorLimits {
        let caller = self.resolved();
        let bound = |setting, default| self.stage.get(&setting).copied().unwrap_or(default);
        MonitorLimits {
            clause: fsl_replay::spine::CarriedClauseLimits {
                observation: caller.observation,
                model: caller.spine.model,
                max_window_values: bound(
                    Setting::MonitorMaxWindowValues,
                    DEFAULT_MAX_WINDOW_VALUES,
                ),
                covered_positions: caller.spine.progress.covered_positions,
            },
            retained_positions: bound(
                Setting::MonitorRetainedPositions,
                DEFAULT_RETAINED_POSITIONS,
            ),
            retained_identities: bound(
                Setting::MonitorRetainedIdentities,
                DEFAULT_RETAINED_IDENTITIES,
            ),
            spine: caller.spine,
        }
    }

    /// The replay request's `stage_limits` and value limits with each set
    /// setting replacing the request's entry for it.
    #[implements("FR-255-AC-82")]
    #[implements("FR-255-AC-83")]
    pub(super) fn apply_to_replay(
        &self,
        stage_limits: &mut BTreeMap<String, u64>,
        value: &mut filament_exact::ValueLimits,
    ) {
        for (setting, bound) in &self.stage {
            // The reader and deadline are route arguments. Packing applies
            // to the producing search only.
            if !matches!(
                setting,
                Setting::ReplayInputBytes
                    | Setting::EvaluationDeadlineMs
                    | Setting::AnalysisPackingWorkspaceBytes
            ) && !NativeExecutionLimit::SETTINGS.contains(setting)
            {
                stage_limits.insert(setting.name().to_owned(), *bound);
            }
        }
        for (setting, bound) in &self.value {
            if let Some(field) = value_limit_field(value, *setting) {
                *field = *bound;
            }
        }
    }

    /// The value limits the caller set, as `(setting, bound)`.
    pub(super) fn value_entries(&self) -> impl Iterator<Item = (Setting, u64)> + '_ {
        self.value.iter().map(|(setting, bound)| (*setting, *bound))
    }

    fn apply(&self, caller: &mut CallerLimits) {
        for (setting, bound) in &self.stage {
            caller.set_bound(*setting, *bound);
        }
        for (setting, bound) in &self.value {
            if let Some(field) = value_limit_field(&mut caller.value, *setting) {
                *field = *bound;
            }
        }
    }

    pub(super) fn resolved(&self) -> CallerLimits {
        let mut caller = CallerLimits::default();
        self.apply(&mut caller);
        caller
    }
}

impl SettingLimits for CommandLimits {
    #[implements("FR-255-AC-49")]
    fn bounds(&self) -> Vec<(Setting, u64)> {
        let mut bounds: Vec<_> = self
            .resolved()
            .bounds()
            .into_iter()
            .filter(|(setting, _)| {
                self.exposes(*setting)
                    && (*setting != Setting::MonitorMaxActivations
                        || self.stage.contains_key(&Setting::MonitorMaxActivations))
            })
            .collect();
        bounds.push((Setting::EvaluationDeadlineMs, self.deadline_ms()));
        // `expansion.max_candidates` has no value until set, so the listing
        // names it at its published default, in one place either way.
        bounds.retain(|(setting, _)| *setting != Setting::ExpansionMaxCandidates);
        let candidates = self
            .stage
            .get(&Setting::ExpansionMaxCandidates)
            .copied()
            .or_else(|| Setting::ExpansionMaxCandidates.default_bound());
        if self.exposes(Setting::ExpansionMaxCandidates) {
            if let Some(bound) = candidates {
                bounds.push((Setting::ExpansionMaxCandidates, bound));
            }
        }
        if self.operation == LimitedOperation::Monitor {
            let monitor = self.monitor_limits();
            bounds.extend([
                (
                    Setting::MonitorMaxWindowValues,
                    monitor.clause.max_window_values,
                ),
                (
                    Setting::MonitorRetainedPositions,
                    monitor.retained_positions,
                ),
                (
                    Setting::MonitorRetainedIdentities,
                    monitor.retained_identities,
                ),
            ]);
            bounds.extend(self.preparation().bounds());
            if let Some(bound) = self.stage.get(&Setting::MonitorMaxActivations) {
                bounds.push((Setting::MonitorMaxActivations, *bound));
            }
        }
        if self.operation == LimitedOperation::Generate {
            bounds.push((
                Setting::GenerateOutputBytes,
                self.generate_limits().output_bytes,
            ));
        }
        bounds
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        if !self.exposes(setting) {
            return false;
        }
        self.stage.insert(setting, bound);
        true
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    const SOURCE_PACKAGE: &[&str] = &[
        "evaluation.deadline_ms",
        "evaluation.live_occurrences",
        "s1.input_bytes",
        "s1.tokens",
        "s1.nodes",
        "s1.work_units",
        "s1.diagnostics",
        "s3.nodes",
        "s3.input_bytes",
        "s3.rational_bits",
        "s3.decimal_scale",
        "s3.decimal_literal_scale",
        "s3.decimal_literal_scale_total",
        "environment.ancestor_steps",
        "model.declaration_records",
        "model.sequence_maximum",
        "model.derivation_facts",
        "model.effective_declarations",
        "model.dispatch_candidates",
        "model.ancestor_steps",
        "model.family_steps",
        "observation.input_bytes",
        "observation.objects",
        "observation.values",
        "identity.input_bytes",
        "i2.input_bytes",
        "i2.nodes",
        "i2.edges",
        "i2.occurrences",
        "i2.diagnostics",
        "i2.native_join_storage",
        "i2.read_storage_bytes",
        "dependency.libraries",
        "dependency.import_edges",
        "dependency.source_bytes",
        "intake.input_bytes",
        "admission.population_members",
        "admission.ancestor_steps",
        "library.definitions",
        "library.dependency_edges",
        "library.artifact_bytes",
        "library.single_artifact_bytes",
    ];

    fn names(limits: &CommandLimits) -> Vec<&'static str> {
        let mut names: Vec<_> = limits
            .bounds()
            .into_iter()
            .map(|(setting, _)| setting.name())
            .collect();
        names.sort_unstable();
        names
    }

    /// Only engine settings with a published default appear in fresh bounds.
    fn default_engine_names() -> Vec<&'static str> {
        ENGINE_SETTINGS
            .iter()
            .filter(|setting| setting.default_bound().is_some())
            .map(|setting| setting.name())
            .collect()
    }

    fn expected(extra: &[&'static str]) -> Vec<&'static str> {
        let mut names: Vec<_> = SOURCE_PACKAGE.iter().chain(extra).copied().collect();
        names.sort_unstable();
        // The literal common group and engine group overlap; expect their union.
        // The actual list retains multiplicity, so duplicate bindings still fail.
        names.dedup();
        names
    }

    fn monitor() -> CommandLimits {
        CommandLimits::monitor(MonitorPreparationLimits {
            work: 16_777_216,
            storage: 268_435_456,
        })
    }

    /// TC-721 step 11, for the settings exposed today: each operation exposes exactly its settings.
    #[trace(
        "TC-721",
        "FR-255-AC-24",
        "FR-255-AC-50",
        "FR-255-AC-60",
        "FR-255-AC-62"
    )]
    #[test]
    fn each_operation_exposes_the_settings_accepted_today() {
        let mut analyze = vec![
            "replay.input_bytes",
            "emit.output_bytes",
            "emit.use_location_storage",
        ];
        analyze.extend(default_engine_names());
        assert_eq!(names(&CommandLimits::analyze()), expected(&analyze));
        assert_eq!(
            names(&CommandLimits::generate()),
            expected(&["generate.output_bytes"])
        );
        assert_eq!(names(&monitor()), {
            let mut monitor = vec![
                "monitor.max_window_values",
                "monitor.retained_positions",
                "monitor.retained_identities",
                "progress.covered_positions",
                "monitor.preparation_steps",
                "monitor.preparation_storage",
                "emit.output_bytes",
                "emit.use_location_storage",
            ];
            monitor.extend(
                default_engine_names().into_iter().filter(|name| {
                    !matches!(
                        *name,
                        "smt.max_solver_steps"
                            | "smt.max_solver_time"
                            | "model_check.native_execution_candidate_tile_rows"
                            | "model_check.native_execution_candidate_tile_bytes"
                            | "model_check.native_execution_staged_output_slots"
                            | "model_check.native_execution_staged_output_bytes"
                            | "model_check.native_execution_merge_workspace_bytes"
                            | "model_check.native_execution_parent_task_descriptors"
                    )
                }),
            );
            expected(&monitor)
        });
        assert_eq!(
            names(&CommandLimits::replay()),
            expected(&[
                "replay.input_bytes",
                "emit.output_bytes",
                "emit.use_location_storage",
                "model_check.max_states",
                "model_check.max_transitions",
                "model_check.max_automaton_states",
            ])
        );
    }

    #[test]
    #[trace("FR-255-AC-62")]
    fn monitor_accepts_the_shared_progress_position_bound() {
        let mut limits = monitor();
        assert!(limits.set_bound(Setting::ProgressCoveredPositions, 2));
    }

    #[test]
    #[trace("FR-255-AC-83")]
    fn native_execution_limits_are_exposed_only_to_analyze() {
        use crate::command::{accepted_settings, RunRoute};

        for (route, caller, exposed) in [
            (RunRoute::Analyze, CommandLimits::analyze(), true),
            (RunRoute::Monitor, monitor(), false),
            (RunRoute::Replay, CommandLimits::replay(), false),
        ] {
            let listed = accepted_settings(route);
            for setting in NativeExecutionLimit::SETTINGS {
                let mut caller = caller.clone();
                assert_eq!(listed.contains(&setting), exposed);
                if exposed {
                    assert!(caller.set_bound(setting, 0));
                } else {
                    let unavailable = caller.set(setting, 0).unwrap_err();
                    assert_eq!(unavailable.operation, caller.operation);
                    assert_eq!(unavailable.setting, setting);
                }
            }
        }
    }

    #[test]
    #[trace("FR-255-AC-83")]
    fn native_execution_limits_are_available_to_direct_analysis_bounds_callers() {
        use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};

        let published = AnalyzeLimits::published(DeadlineSupply::Unbounded).engines;
        let mut bounds = published;
        for setting in NativeExecutionLimit::SETTINGS {
            assert!(bounds.set(setting, 0), "{setting}");
            assert!(bounds.set_bound(setting, 1), "{setting}");
            assert_eq!(bounds.get(setting), Some(1));
        }
        assert_ne!(bounds, published);
    }

    #[test]
    #[trace("FR-255-AC-83")]
    fn native_execution_limits_settings_are_unavailable_in_replay() {
        use fsl_replay_base::limits::spine_limits::StageLimitsExt;

        for setting in NativeExecutionLimit::SETTINGS {
            let rejected = <fsl_replay::StageLimits as StageLimitsExt>::decode(
                BTreeMap::from([(setting.name().to_owned(), 0)]),
                false,
            )
            .unwrap_err();
            assert_eq!(rejected.name, setting.name());
        }
    }

    #[trace("FR-255-AC-83")]
    #[test]
    fn native_execution_limits_settings_are_independent_and_replay_never_applies_them() {
        use fsl_foundation::native_execution_limits::NativeExecutionLimitsV1;
        use fsl_replay::ReplayLimits;
        use fsl_replay_base::limits::CallerLimitsExt;

        let defaults = CallerLimits::from_operands([]).unwrap();
        let published = NativeExecutionLimitsV1 {
            candidate_tile_rows: 4096,
            candidate_tile_bytes: 268435456,
            staged_output_slots: 1024,
            staged_output_bytes: 268435456,
            merge_workspace_bytes: 67108864,
            parent_task_descriptors: 512,
        };
        assert_eq!(defaults.engines.native_execution, published);
        for (setting, overridden) in [
            (
                Setting::ModelCheckNativeExecutionCandidateTileRows,
                NativeExecutionLimitsV1 {
                    candidate_tile_rows: 0,
                    ..published
                },
            ),
            (
                Setting::ModelCheckNativeExecutionCandidateTileBytes,
                NativeExecutionLimitsV1 {
                    candidate_tile_bytes: 0,
                    ..published
                },
            ),
            (
                Setting::ModelCheckNativeExecutionStagedOutputSlots,
                NativeExecutionLimitsV1 {
                    staged_output_slots: 0,
                    ..published
                },
            ),
            (
                Setting::ModelCheckNativeExecutionStagedOutputBytes,
                NativeExecutionLimitsV1 {
                    staged_output_bytes: 0,
                    ..published
                },
            ),
            (
                Setting::ModelCheckNativeExecutionMergeWorkspaceBytes,
                NativeExecutionLimitsV1 {
                    merge_workspace_bytes: 0,
                    ..published
                },
            ),
            (
                Setting::ModelCheckNativeExecutionParentTaskDescriptors,
                NativeExecutionLimitsV1 {
                    parent_task_descriptors: 0,
                    ..published
                },
            ),
        ] {
            let operand = format!("{}=0", setting.name());
            let resolved = CallerLimits::from_operands([operand.as_str()]).unwrap();
            let mut expected = defaults;
            expected.engines.native_execution = overridden;
            assert_eq!(resolved, expected, "{setting}");
            assert!(fsl_replay::StageLimits::default()
                .with_named(setting.name(), 0)
                .is_err());
            let raw_stages = [(setting, 0)].into_iter().collect();
            let replay = CallerLimits::for_request(
                &raw_stages,
                fsl_foundation::default_value_limits(),
                ReplayLimits::default(),
            );
            assert_eq!(replay.engines.native_execution, published);
        }
    }

    #[test]
    #[trace("FR-255-AC-62")]
    fn monitor_forwards_the_resolved_progress_position_bound() {
        let mut limits = monitor();
        assert_eq!(
            limits.monitor_limits().clause.covered_positions,
            Setting::ProgressCoveredPositions.default_bound().unwrap()
        );
        assert!(limits.set_bound(Setting::ProgressCoveredPositions, 2));
        assert_eq!(limits.monitor_limits().clause.covered_positions, 2);
    }

    /// FR-255-AC-24: the `replay` command takes exactly the stage settings a
    /// replay request's `stage_limits` takes, and `replay.input_bytes`, which
    /// reaches the reader and is no request member.
    #[trace("TC-721", "FR-255-AC-24", "FR-255-AC-60")]
    #[test]
    fn the_replay_command_and_request_take_the_same_stage_settings() {
        use fsl_replay_base::limits::spine_limits::StageLimitsExt;
        let replay = CommandLimits::replay();
        let mut mismatched = Vec::new();
        for &setting in Setting::ALL {
            if REMOVED_COUNTERS.contains(&setting) {
                continue;
            }
            let on_request_stage = <fsl_replay::StageLimits as StageLimitsExt>::decode(
                BTreeMap::from([(setting.name().to_owned(), 1)]),
                false,
            )
            .is_ok()
                && !VALUE_SETTINGS.contains(&setting);
            let expected = on_request_stage
                || matches!(
                    setting,
                    Setting::ReplayInputBytes | Setting::EvaluationDeadlineMs
                );
            if replay.exposes(setting) != expected {
                mismatched.push(setting.name());
            }
        }
        assert!(mismatched.is_empty(), "{mismatched:?}");
    }

    /// FR-281-AC-26: a caller's candidate bound replaces that one limit of
    /// the analysis, and reaches the items that read an engine bound.
    #[trace("FR-281-AC-26")]
    #[test]
    fn a_caller_candidate_bound_replaces_that_one_analysis_limit() {
        use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};

        let published = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut limits = published;
        let mut caller = CommandLimits::analyze();
        caller
            .set(Setting::ExpansionMaxCandidates, 7)
            .expect("analyze takes the setting");
        caller.apply_to_analyze(&mut limits);
        assert_eq!(limits.subject.expansion.max_candidates, 7);
        assert_eq!(limits.engines.get(Setting::ExpansionMaxCandidates), Some(7));
        assert_eq!(limits.simulation, published.simulation);
        assert_eq!(limits.position_limit, published.position_limit);
        assert_eq!(limits.value, published.value);
    }

    #[trace("FR-255-AC-49")]
    #[test]
    fn spill_ceiling_overrides_only_the_effective_search_option() {
        use fsl_analyze::analyze::DeadlineSupply;

        let ceiling = Setting::ModelCheckSpillMemoryCeilingBytes;
        for mut caller in [CommandLimits::analyze(), monitor(), CommandLimits::prove()] {
            let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
            caller.apply_to_analyze(&mut limits);
            assert_eq!(
                limits
                    .effective_model_check_search()
                    .spill_memory_ceiling_bytes,
                None
            );
            limits.model_check_search.spill_memory_ceiling_bytes = Some(777);
            caller.apply_to_analyze(&mut limits);
            assert_eq!(
                limits
                    .effective_model_check_search()
                    .spill_memory_ceiling_bytes,
                Some(777)
            );
            assert!(caller.set_bound(ceiling, 1024));
            caller.apply_to_analyze(&mut limits);
            assert_eq!(limits.engines.get(ceiling), Some(1024));
            assert_eq!(
                limits
                    .effective_model_check_search()
                    .spill_memory_ceiling_bytes,
                Some(1024)
            );
            assert_eq!(
                limits.model_check_search.spill_memory_ceiling_bytes,
                Some(777)
            );
        }
    }

    #[trace("TC-721", "FR-255-AC-82")]
    #[test]
    fn packing_workspace_reaches_analysis_and_stays_out_of_replay_overrides() {
        use fsl_analyze::analyze::DeadlineSupply;

        let packing = Setting::AnalysisPackingWorkspaceBytes;
        for mut caller in [CommandLimits::analyze(), monitor()] {
            let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
            let other_search_options = limits.effective_model_check_search();
            assert_eq!(limits.engines.packing_workspace_bytes(), None);
            for bytes in [0, 4096, u64::MAX] {
                caller
                    .set(packing, bytes)
                    .expect("analysis accepts packing");
                caller.apply_to_analyze(&mut limits);
                limits
                    .engines
                    .admit_bounds()
                    .expect("the capacity is not a search count");
                assert_eq!(limits.engines.packing_workspace_bytes(), Some(bytes));
                assert_eq!(limits.effective_model_check_search(), other_search_options);
                let mut replay_limits = BTreeMap::new();
                let mut value = fsl_replay_base::limits::default_value_limits();
                caller.apply_to_replay(&mut replay_limits, &mut value);
                assert!(replay_limits.is_empty());
            }
        }
        assert!(CommandLimits::replay().set(packing, 4096).is_err());
        assert!(CommandLimits::generate().set(packing, 4096).is_err());
        let mut ordinary_monitor = monitor();
        ordinary_monitor.set(packing, 4096).unwrap();
        assert!(ordinary_monitor.require_no_routed_only().is_err());
    }

    /// FR-255-AC-49: the accepted setting names include optional engine bounds.
    #[trace("TC-721", "FR-255-AC-49")]
    #[test]
    fn analyze_lists_every_engine_setting_it_accepts() {
        for route in [
            crate::command::RunRoute::Analyze,
            crate::command::RunRoute::Monitor,
        ] {
            let listed: Vec<_> = crate::command::accepted_settings(route)
                .into_iter()
                .map(|setting| setting.name())
                .collect();
            for name in [
                "expansion.max_candidates",
                "model_check.max_states",
                "model_check.max_transitions",
                "model_check.max_automaton_states",
                "model_check.witness_samples",
                "model_check.max_walk_steps",
                "model_check.max_witness_set",
                "model_check.max_relation_tuples",
                "model_check.max_live_instances",
                "model_check.max_store_buffer",
                "model_check.max_messages",
                "model_check.spill_memory_ceiling_bytes",
                "hybrid.max_solver_steps",
                "hybrid.max_solver_time",
                "certificate_check.max_certificate_edges",
                "certificate_check.max_certificate_bytes",
                "certificate_check.max_working_bytes",
                "smt_encoding.max_constants",
                "smt_encoding.max_applications",
                "smt_encoding.max_monitor_atoms",
                "smt_encoding.max_monitor_states",
                "smt_encoding.max_candidates",
                "smt_encoding.max_script_bytes",
            ] {
                assert!(listed.contains(&name), "{name}");
            }
        }
    }

    /// TC-721 step 11, for the settings exposed today: each accepted setting changes only its own bound.
    #[trace("TC-721", "FR-255-AC-16", "FR-255-AC-51")]
    #[test]
    fn each_accepted_setting_changes_only_its_bound() {
        for fresh in [CommandLimits::analyze(), monitor(), CommandLimits::replay()] {
            let before = fresh.bounds();
            for (setting, _) in &before {
                let mut limits = fresh.clone();
                assert!(limits.set_bound(*setting, 4242), "{setting}");
                for ((other, was), (_, now)) in before.iter().zip(limits.bounds()) {
                    let want = if other == setting { 4242 } else { *was };
                    assert_eq!(now, want, "{other} after setting {setting}");
                }
            }
        }
    }

    #[trace("TC-721", "FR-255-AC-51")]
    #[test]
    fn strict_read_storage_setting_reaches_spine_limits() {
        let mut limits = CommandLimits::analyze();
        assert!(limits.set_bound(Setting::I2ReadStorageBytes, 0));

        let spine = limits.spine();
        let default_storage = SpineLimits::default().imports.storage;
        assert_eq!(spine.imports.read_storage_bytes, 0);
        assert_eq!(spine.imports.storage, default_storage);
    }

    /// TC-721 step 11, for the settings exposed today: a recognized setting the operation does not execute is
    /// refused with its exact text and changes nothing.
    #[trace("TC-721")]
    #[test]
    fn an_unavailable_setting_is_refused_without_changing_a_bound() {
        let cases = [
            (
                CommandLimits::analyze(),
                Setting::RenderOutputBytes,
                "setting `render.output_bytes` is unavailable for the `analyze` operation",
            ),
            (
                CommandLimits::analyze(),
                Setting::MonitorPreparationStorage,
                "setting `monitor.preparation_storage` is unavailable for the `analyze` operation",
            ),
            (
                monitor(),
                Setting::ReplayInputBytes,
                "setting `replay.input_bytes` is unavailable for the `monitor` operation",
            ),
            (
                CommandLimits::replay(),
                Setting::ModelCheckWitnessSamples,
                "setting `model_check.witness_samples` is unavailable for the `replay` operation",
            ),
            (
                CommandLimits::replay(),
                Setting::MonitorRetainedPositions,
                "setting `monitor.retained_positions` is unavailable for the `replay` operation",
            ),
        ];
        for (mut limits, setting, text) in cases {
            let before = limits.bounds();
            let refused = limits.set(setting, 7).unwrap_err();
            assert_eq!(refused.to_string(), text);
            assert!(!limits.set_bound(setting, 7));
            assert_eq!(limits.bounds(), before);
        }
    }

    /// FR-255-AC-24/FR-644-AC-16: activation capacity is caller-owned and
    /// available only when the monitor request supplies a target.
    #[trace("TC-721", "FR-255-AC-24", "FR-644-AC-16")]
    #[test]
    fn monitor_activation_setting_depends_on_target_presence() {
        let mut limits = monitor();
        limits
            .set(Setting::MonitorMaxActivations, 8)
            .expect("monitor exposes activation capacity");
        assert_eq!(limits.monitor_max_activations(), Some(8));
        assert!(limits
            .bounds()
            .iter()
            .any(|(setting, bound)| *setting == Setting::MonitorMaxActivations && *bound == 8));
        assert!(limits.require_no_routed_only().is_err());
        assert!(limits
            .require_no_routed_only_with_target(true, false)
            .is_ok());

        let without = monitor();
        assert_eq!(without.monitor_max_activations(), None);
        assert!(!without
            .bounds()
            .iter()
            .any(|(setting, _)| *setting == Setting::MonitorMaxActivations));
    }

    /// TC-721 step 11, for the value settings exposed today: every operation takes each value bound, and a
    /// setting changes only its own bound.
    #[trace("TC-721")]
    #[test]
    fn every_operation_takes_each_value_bound() {
        for fresh in [CommandLimits::analyze(), monitor(), CommandLimits::replay()] {
            for setting in VALUE_SETTINGS {
                let mut limits = fresh.clone();
                limits.set(setting, 99).unwrap();
                let mut value = fsl_replay_base::limits::default_value_limits();
                let mut stage = BTreeMap::new();
                limits.apply_to_replay(&mut stage, &mut value);
                let mut expected = fsl_replay_base::limits::default_value_limits();
                *value_limit_field(&mut expected, setting).expect("value setting") = 99;
                assert_eq!(value, expected, "{setting}");
                assert!(stage.is_empty());
            }
        }
    }

    /// TC-721 step 11: monitor preparation work and storage bounds are
    /// independently caller-owned and name their setting when reached.
    #[trace("TC-721")]
    #[test]
    fn monitor_preparation_work_and_storage_are_independent() {
        let mut limits = monitor();
        assert_eq!(
            limits.preparation(),
            MonitorPreparationLimits {
                work: 16_777_216,
                storage: 268_435_456
            }
        );
        let before = limits.monitor_limits();
        assert!(limits.set_bound(Setting::MonitorPreparationStorage, 125_611_543));
        assert_eq!(
            limits.preparation(),
            MonitorPreparationLimits {
                work: 16_777_216,
                storage: 125_611_543
            }
        );
        assert!(limits.set_bound(Setting::MonitorPreparationSteps, 5));
        assert_eq!(
            limits.preparation(),
            MonitorPreparationLimits {
                work: 5,
                storage: 125_611_543
            }
        );
        let after = limits.monitor_limits();
        assert_eq!(
            (
                after.clause.max_window_values,
                after.retained_positions,
                after.retained_identities
            ),
            (
                before.clause.max_window_values,
                before.retained_positions,
                before.retained_identities
            )
        );
        let refusal = limits
            .preparation()
            .refusal(PreparationBound::Storage, 125_611_544);
        assert_eq!(
            refusal.to_string(),
            "monitor preparation reached `monitor.preparation_storage` (bound 125611543, needed 125611544); raise it with `--limit monitor.preparation_storage=<n>`"
        );
        assert_eq!(
            limits
                .preparation()
                .refusal(PreparationBound::Work, 6)
                .to_string(),
            "monitor preparation reached `monitor.preparation_steps` (bound 5, needed 6); raise it with `--limit monitor.preparation_steps=<n>`"
        );
    }

    /// TC-721 step 11, for the settings exposed today: `replay.input_bytes` reaches the reader argument and is
    /// never a `stage_limits` member; every other set setting replaces the
    /// request's entry.
    #[trace("TC-721")]
    #[test]
    fn replay_input_bytes_reaches_the_reader_and_not_stage_limits() {
        let mut limits = CommandLimits::replay();
        assert!(limits.set_bound(Setting::ReplayInputBytes, 1234));
        assert!(limits.set_bound(Setting::ModelCheckMaxStates, 9));
        assert_eq!(limits.replay_input_bytes(), 1234);
        let mut stage = BTreeMap::from([
            ("model_check.max_states".to_owned(), 1),
            ("s1.tokens".to_owned(), 2),
        ]);
        let mut value = fsl_replay_base::limits::default_value_limits();
        limits.apply_to_replay(&mut stage, &mut value);
        assert_eq!(
            stage,
            BTreeMap::from([
                ("model_check.max_states".to_owned(), 9),
                ("s1.tokens".to_owned(), 2)
            ])
        );
        assert!(fsl_replay::StageLimits::default()
            .with_named("replay.input_bytes", 1)
            .is_err());
        assert!(fsl_replay::StageLimits::default()
            .with_named("monitor.retained_positions", 1)
            .is_err());
    }
}
