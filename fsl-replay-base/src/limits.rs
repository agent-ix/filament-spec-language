// SPDX-License-Identifier: AGPL-3.0-or-later
//! The caller limits and FR-255's settings operation.
//!
//! [`CallerLimits`] holds every limits type of the stages FSL runs, each at
//! its published default. [`CallerLimits::from_operands`] is the settings
//! operation the driver CLI calls with its `--limit <name>=<value>`
//! operands, and a replay request's `stage_limits` entries are applied by the
//! same [`SettingLimits::set_bound`], so one name raises one limit at every
//! entry point.

use filament_exact::{LimitKind as Counter, ValueLimits};
use fsl_eval::execution::PrepareLimits;
use fsl_eval::simulation::model::ExpansionLimits;
use fsl_eval::simulation::ExplorationLimits as ExploreLimits;
use fsl_eval::temporal::evidence::TemporalEvidenceLimits;
use fsl_foundation::native_execution_limits::{NativeExecutionLimit, NativeExecutionLimitsV1};
use fsl_foundation::{
    value_limit_field, Setting, SettingLimits, UsageCause, UsageRefusal, VALUE_SETTINGS,
};
use fsl_semantics::library::bundle::ResolvedPackageLimits as LibraryLimits;
use fsl_semantics::model::observation::ObservationLimits;
use fsl_semantics::model::population::PopulationAdmissionLimits;
use ix_trace_rs::implements;
use std::collections::BTreeSet;

pub mod model_check_limits;
pub mod plan_search;
pub mod spine_limits;
pub mod statistical_limits;
mod zone_check;

pub use zone_check::ZoneCheckLimits;

use crate::bounds::ReplayLimits;
use fsl_eval::smt::SmtEncodingLimits;
use model_check_limits::{ExactProbLimits, ModelCheckLimits};
use spine_limits::SpineLimits;
use statistical_limits::{StatisticalLimits, TimedSampling};

pub use fsl_foundation::default_value_limits;

/// Step counters the settings operation does not take: an operand naming one is
/// refused as unavailable rather than accepted without effect on a check.
const REMOVED_COUNTERS: [Setting; 3] = [
    Setting::S3Steps,
    Setting::EnvironmentSteps,
    Setting::EmitUseLocationSteps,
];

/// The setting that raises `kind`'s bound (FR-255), or `None` for the
/// evaluation-session live-frame dimension, which `evaluation.live_occurrences`
/// names and which is no value setting.
#[must_use]
pub fn value_setting_of(kind: Counter) -> Option<Setting> {
    Setting::from_name(value_setting_name(kind)).filter(|setting| VALUE_SETTINGS.contains(setting))
}

/// The public setting name for a stop at `kind`, including the
/// evaluation-session limit that is no value setting.
#[must_use]
pub fn value_setting_name(kind: Counter) -> &'static str {
    fsl_foundation::stop_record::limit_setting(kind)
}

/// Operations on the foreign [`ValueLimits`] used by the replay layers.
#[doc(hidden)]
pub trait ValueLimitsExt: Sized {
    /// Every dimension with its setting and current bound, in the value
    /// table's order.
    fn bounds(&self) -> Vec<(Setting, u64)>;

    /// Set the bound of the dimension `setting` names and change nothing else.
    /// Returns `false`, changing nothing, for a non-value setting.
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool;

    /// The value limits a replay's call runs under (FR-255 Behavior 10):
    /// `base`, the request's own value limits, with each dimension an entry
    /// names at the entry's bound.
    fn with_entries(
        base: ValueLimits,
        entries: impl IntoIterator<Item = (Setting, u64)>,
    ) -> ValueLimits;
}

impl ValueLimitsExt for ValueLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        let mut limits = *self;
        VALUE_SETTINGS
            .into_iter()
            .filter_map(|setting| {
                value_limit_field(&mut limits, setting).map(|field| (setting, *field))
            })
            .collect()
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        value_limit_field(self, setting)
            .map(|field| *field = bound)
            .is_some()
    }

    fn with_entries(
        base: ValueLimits,
        entries: impl IntoIterator<Item = (Setting, u64)>,
    ) -> ValueLimits {
        let mut limits = base;
        for (setting, bound) in entries {
            let _ = limits.set_bound(setting, bound);
        }
        limits
    }
}
/// FR-298: the output-byte budget of `render`, the FR-255 setting
/// `render.output_bytes`. The default is 16777216 bytes (FSpec FR-461
/// rule 2); the bound is used as given, including zero.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RenderLimits {
    /// Inclusive count of every byte `render` returns, newlines included.
    pub output_bytes: usize,
}

impl Default for RenderLimits {
    fn default() -> Self {
        Self {
            output_bytes: 16_777_216,
        }
    }
}

impl SettingLimits for RenderLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![(
            Setting::RenderOutputBytes,
            u64::try_from(self.output_bytes).unwrap_or(u64::MAX),
        )]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        if setting != Setting::RenderOutputBytes {
            return false;
        }
        self.output_bytes = usize::try_from(bound).unwrap_or(usize::MAX);
        true
    }
}

/// Caller-selected bounds on one SMT solver run (FR-315).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SmtRunLimits {
    /// Maximum solver steps, in work units.
    pub max_solver_steps: u64,
    /// Maximum solver wall-clock time, in whole seconds.
    pub max_solver_time: u64,
}

impl Default for SmtRunLimits {
    #[implements("FR-255-AC-14")]
    fn default() -> Self {
        Self {
            max_solver_steps: 100_000_000,
            max_solver_time: 60,
        }
    }
}

impl SettingLimits for SmtRunLimits {
    #[implements("FR-255-AC-3")]
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![
            (Setting::SmtMaxSolverSteps, self.max_solver_steps),
            (Setting::SmtMaxSolverTime, self.max_solver_time),
        ]
    }

    #[implements("FR-255-AC-3")]
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        match setting {
            Setting::SmtMaxSolverSteps => self.max_solver_steps = bound,
            Setting::SmtMaxSolverTime => self.max_solver_time = bound,
            _ => return false,
        }
        true
    }
}

/// FR-255 "Engine limit setting names" defaults of the `plan_search.*` rows
/// (FR-1011).
const PLAN_SEARCH_DEFAULTS: [u64; 3] = [10_000_000, 16_777_216, 1_048_576];

/// The storage owners' settings, in [`EngineLimits::storage`] order.
const STORAGE_SETTINGS: [Setting; 4] = [
    Setting::StorageCheckerBytes,
    Setting::StorageCacheBytes,
    Setting::StorageSessionBytes,
    Setting::StorageBuilderBytes,
];

/// The default of `certificate_check.max_rank` (FR-255): the closed
/// profile's Count representability ceiling.
pub(crate) const DEFAULT_CERTIFICATE_MAX_RANK: u64 = 9_007_199_254_740_991;

/// The FR-255 engine-table limits accepted by the settings operation.
/// Expansion, the EN-1 spill ceiling and the packing capacity are absent
/// until supplied by the caller. Other limits start at their published defaults.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EngineLimits {
    /// EN-1's search and product budgets.
    pub model_check: ModelCheckLimits,
    /// EN-1's native resident capacities, consumed only by native execution.
    pub native_execution: NativeExecutionLimitsV1,
    /// FR-120's caller-supplied candidate bound, absent by default.
    pub expansion: Option<ExpansionLimits>,
    /// EN-1's protocol-subject live-instance bound.
    pub max_live_instances: u64,
    /// EN-1's weak-memory TSO store-buffer bound.
    pub max_store_buffer: u64,
    /// EN-1's weak-memory RA live-message bound.
    pub max_messages: u64,
    /// Optional EN-1 ceiling for resident frontier and seen-set storage.
    pub(crate) spill_memory_ceiling_bytes: Option<u64>,
    /// `simulation.max_steps`: the trace positions of a simulation item.
    pub simulation_max_steps: u64,
    /// EN-5's `exact_prob.*` limits, including its document ceilings.
    pub exact_prob: ExactProbLimits,
    /// EN-4's `statistical.*` limits.
    pub statistical: StatisticalLimits,
    /// `statistical.max_sample_steps` (FR-254).
    pub statistical_max_sample_steps: u64,
    /// The zone search's resolved `zone_check.*` bounds (FR-239).
    pub zone_check: ZoneCheckLimits,
    /// The certificate checkers' limits (FR-245): edges and bytes.
    pub certificate: CertificateCheckLimits,
    /// `certificate_check.max_rank` (FR-201).
    pub certificate_max_rank: u64,
    /// `task_product.max_steps` (FR-249): the EN-6 concrete search's
    /// expansions.
    pub task_product_max_steps: u64,
    /// `analysis.retained_bytes` (FR-255).
    pub analysis_retained_bytes: u64,
    /// Optional workspace for packing typed product states (FR-101).
    pub analysis_packing_workspace_bytes: Option<u64>,
    /// `schedule.max_demand_points` (FR-247).
    pub schedule_max_demand_points: u64,
    /// `hybrid.max_solver_steps` and `hybrid.max_solver_time` (FR-250).
    pub hybrid: [u64; 2],
    /// `smt_encoding.*` (FR-315).
    pub smt_encoding: SmtEncodingLimits,
    /// `smt.max_solver_steps` and `smt.max_solver_time` (FR-315).
    pub smt: SmtRunLimits,
    /// `plan_search.max_states`, `.max_certificate_entries` and
    /// `.max_state_key_bytes` (FR-1011), in that order.
    pub plan_search: [u64; 3],
    /// `storage.checker_bytes`, `storage.cache_bytes`, `storage.session_bytes`
    /// and `storage.builder_bytes` (FR-255-AC-73), in that order: the byte
    /// bounds of the checker, cache, session and builder storage owners.
    pub storage: [u64; 4],
}

impl Default for EngineLimits {
    #[implements("FR-255-AC-12")]
    fn default() -> Self {
        Self {
            model_check: ModelCheckLimits::default(),
            native_execution: NativeExecutionLimitsV1::default(),
            expansion: None,
            max_live_instances: 3,
            max_store_buffer: 4,
            max_messages: 4,
            spill_memory_ceiling_bytes: None,
            simulation_max_steps: 16_777_216,
            exact_prob: ExactProbLimits::default(),
            statistical: StatisticalLimits::default(),
            statistical_max_sample_steps: TimedSampling::default().max_sample_steps,
            zone_check: ZoneCheckLimits::default(),
            certificate: CertificateCheckLimits::default(),
            certificate_max_rank: DEFAULT_CERTIFICATE_MAX_RANK,
            task_product_max_steps: fsl_foundation::DEFAULT_TASK_PRODUCT_MAX_WORK,
            analysis_retained_bytes: const {
                Setting::AnalysisRetainedBytes
                    .default_bound()
                    .expect("FR-255 tabulates a default")
            },
            analysis_packing_workspace_bytes: None,
            schedule_max_demand_points: 1_048_576,
            hybrid: [1_000_000, 60],
            smt_encoding: SmtEncodingLimits::default(),
            smt: SmtRunLimits::default(),
            plan_search: PLAN_SEARCH_DEFAULTS,
            storage: STORAGE_SETTINGS.map(|setting| {
                setting
                    .default_bound()
                    .expect("FR-255 tabulates every storage owner default")
            }),
        }
    }
}

fn widen(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}

fn narrow(bound: u64) -> usize {
    usize::try_from(bound).unwrap_or(usize::MAX)
}

fn narrow32(bound: u64) -> u32 {
    u32::try_from(bound).unwrap_or(u32::MAX)
}

impl SettingLimits for EngineLimits {
    #[implements("FR-255-AC-3", "FR-255-AC-82")]
    fn bounds(&self) -> Vec<(Setting, u64)> {
        let model = &self.model_check;
        let exact = &self.exact_prob;
        let smt = &self.smt_encoding;
        let mut bounds = vec![
            (Setting::ModelCheckMaxStates, widen(model.limits.max_states)),
            (
                Setting::ModelCheckMaxTransitions,
                widen(model.limits.max_transitions),
            ),
            (
                Setting::ModelCheckMaxAutomatonStates,
                model.max_automaton_states,
            ),
            (Setting::ModelCheckWitnessSamples, model.witness_samples),
            (Setting::ModelCheckMaxWalkSteps, model.max_walk_steps),
            (Setting::ModelCheckMaxWitnessSet, model.max_witness_set),
            (
                Setting::ModelCheckMaxRelationTuples,
                model.max_relation_tuples,
            ),
            (Setting::ModelCheckMaxLiveInstances, self.max_live_instances),
            (Setting::ModelCheckMaxStoreBuffer, self.max_store_buffer),
            (Setting::ModelCheckMaxMessages, self.max_messages),
            (Setting::SimulationMaxSteps, self.simulation_max_steps),
            (
                Setting::ExactProbMaxStates,
                widen(exact.model.limits.max_states),
            ),
            (
                Setting::ExactProbMaxTransitions,
                widen(exact.model.limits.max_transitions),
            ),
            (
                Setting::ExactProbMaxAutomatonStates,
                exact.model.max_automaton_states,
            ),
            (Setting::ExactProbMaxIterations, exact.max_iterations),
            (
                Setting::ExactProbPrecisionBits,
                u64::from(exact.precision_bits),
            ),
            (
                Setting::ExactProbMaxPrecisionBits,
                u64::from(exact.max_precision_bits),
            ),
            (Setting::ExactProbMaxRationalBits, exact.max_rational_bits),
            (
                Setting::ExactProbMaxPolicyIterations,
                exact.max_policy_iterations,
            ),
            (Setting::ExactProbMaxWitnessPaths, exact.max_witness_paths),
            (Setting::ExactProbMaxClocks, exact.max_clocks),
            (Setting::ExactProbMaxClockScale, exact.max_clock_scale),
            (Setting::ExactProbMaxClockCap, exact.max_clock_cap),
            (
                Setting::ExactProbMaxStateEdgeVisits,
                exact.max_state_edge_visits,
            ),
            (Setting::StatisticalMaxSamples, self.statistical.max_samples),
            (Setting::StatisticalMaxDraws, self.statistical.max_draws),
            (
                Setting::StatisticalMaxCycleSteps,
                self.statistical.max_cycle_steps,
            ),
            (
                Setting::StatisticalMaxSampleSteps,
                self.statistical_max_sample_steps,
            ),
        ];
        bounds.extend(self.zone_check.bounds());
        bounds.extend([
            (
                Setting::ZoneCheckMaxCheckWork,
                self.certificate.max_check_work,
            ),
            (Setting::TaskProductMaxWork, self.task_product_max_steps),
            (Setting::AnalysisRetainedBytes, self.analysis_retained_bytes),
            (
                Setting::CertificateCheckMaxCertificateEdges,
                self.certificate.max_certificate_edges,
            ),
            (
                Setting::CertificateCheckMaxCertificateBytes,
                self.certificate.max_certificate_bytes,
            ),
            (
                Setting::CertificateCheckMaxWorkingBytes,
                exact.document.storage_bytes,
            ),
            (Setting::CertificateCheckMaxRank, self.certificate_max_rank),
            (
                Setting::ScheduleMaxDemandPoints,
                self.schedule_max_demand_points,
            ),
            (Setting::HybridMaxSolverSteps, self.hybrid[0]),
            (Setting::HybridMaxSolverTime, self.hybrid[1]),
            (Setting::SmtEncodingMaxConstants, smt.max_constants),
            (Setting::SmtEncodingMaxApplications, smt.max_applications),
            (Setting::SmtEncodingMaxMonitorAtoms, smt.max_monitor_atoms),
            (Setting::SmtEncodingMaxMonitorStates, smt.max_monitor_states),
            (Setting::SmtEncodingMaxCandidates, smt.max_candidates),
            (Setting::SmtEncodingMaxScriptBytes, smt.max_script_bytes),
            (Setting::SmtMaxSolverSteps, self.smt.max_solver_steps),
            (Setting::SmtMaxSolverTime, self.smt.max_solver_time),
            (Setting::PlanSearchMaxStates, self.plan_search[0]),
            (
                Setting::PlanSearchMaxCertificateEntries,
                self.plan_search[1],
            ),
            (Setting::PlanSearchMaxStateKeyBytes, self.plan_search[2]),
        ]);
        bounds.extend(STORAGE_SETTINGS.into_iter().zip(self.storage));
        bounds.extend(self.native_execution.bounds());
        if let Some(bytes) = self.spill_memory_ceiling_bytes {
            bounds.push((Setting::ModelCheckSpillMemoryCeilingBytes, bytes));
        }
        if let Some(bytes) = self.analysis_packing_workspace_bytes {
            bounds.push((Setting::AnalysisPackingWorkspaceBytes, bytes));
        }
        if let Some(expansion) = self.expansion {
            bounds.push((Setting::ExpansionMaxCandidates, expansion.max_candidates));
        }
        bounds
    }

    #[implements("FR-255-AC-3", "FR-255-AC-82")]
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let model = &mut self.model_check;
        let exact = &mut self.exact_prob;
        let smt = &mut self.smt_encoding;
        match setting {
            Setting::ModelCheckMaxStates => model.limits.max_states = narrow(bound),
            Setting::ModelCheckMaxTransitions => model.limits.max_transitions = narrow(bound),
            Setting::ModelCheckMaxAutomatonStates => model.max_automaton_states = bound,
            Setting::ModelCheckWitnessSamples => model.witness_samples = bound,
            Setting::ModelCheckMaxWalkSteps => model.max_walk_steps = bound,
            Setting::ModelCheckMaxWitnessSet => model.max_witness_set = bound,
            Setting::ModelCheckMaxRelationTuples => model.max_relation_tuples = bound,
            Setting::ModelCheckMaxLiveInstances => self.max_live_instances = bound,
            Setting::ModelCheckMaxStoreBuffer => self.max_store_buffer = bound,
            Setting::ModelCheckMaxMessages => self.max_messages = bound,
            Setting::ModelCheckSpillMemoryCeilingBytes => {
                self.spill_memory_ceiling_bytes = Some(bound)
            }
            Setting::ExpansionMaxCandidates => {
                self.expansion = Some(ExpansionLimits {
                    max_candidates: bound,
                });
            }
            Setting::SimulationMaxSteps => self.simulation_max_steps = bound,
            Setting::ExactProbMaxStates => exact.model.limits.max_states = narrow(bound),
            Setting::ExactProbMaxTransitions => exact.model.limits.max_transitions = narrow(bound),
            Setting::ExactProbMaxAutomatonStates => exact.model.max_automaton_states = bound,
            Setting::ExactProbMaxIterations => exact.max_iterations = bound,
            Setting::ExactProbPrecisionBits => exact.precision_bits = narrow32(bound),
            Setting::ExactProbMaxPrecisionBits => exact.max_precision_bits = narrow32(bound),
            Setting::ExactProbMaxRationalBits => exact.max_rational_bits = bound,
            Setting::ExactProbMaxPolicyIterations => exact.max_policy_iterations = bound,
            Setting::ExactProbMaxWitnessPaths => exact.max_witness_paths = bound,
            Setting::ExactProbMaxClocks => exact.max_clocks = bound,
            Setting::ExactProbMaxClockScale => exact.max_clock_scale = bound,
            Setting::ExactProbMaxClockCap => exact.max_clock_cap = bound,
            Setting::ExactProbMaxStateEdgeVisits => exact.max_state_edge_visits = bound,
            Setting::StatisticalMaxSamples => self.statistical.max_samples = bound,
            Setting::StatisticalMaxDraws => self.statistical.max_draws = bound,
            Setting::StatisticalMaxCycleSteps => self.statistical.max_cycle_steps = bound,
            Setting::StatisticalMaxSampleSteps => self.statistical_max_sample_steps = bound,
            Setting::ZoneCheckMaxSymbolicStates
            | Setting::ZoneCheckMaxSymbolicTransitions
            | Setting::ZoneCheckMaxAutomatonStates
            | Setting::ZoneCheckMaxZoneBytes => return self.zone_check.set_bound(setting, bound),
            Setting::ZoneCheckMaxCheckWork => self.certificate.max_check_work = bound,
            Setting::TaskProductMaxWork => self.task_product_max_steps = bound,
            Setting::AnalysisRetainedBytes => self.analysis_retained_bytes = bound,
            Setting::AnalysisPackingWorkspaceBytes => {
                self.analysis_packing_workspace_bytes = Some(bound);
            }
            Setting::CertificateCheckMaxCertificateEdges => {
                self.certificate.max_certificate_edges = bound;
            }
            Setting::CertificateCheckMaxCertificateBytes => {
                self.certificate.max_certificate_bytes = bound;
                exact.document.bytes = bound;
            }
            Setting::CertificateCheckMaxWorkingBytes => exact.document.storage_bytes = bound,
            Setting::CertificateCheckMaxRank => self.certificate_max_rank = bound,
            Setting::ScheduleMaxDemandPoints => self.schedule_max_demand_points = bound,
            Setting::HybridMaxSolverSteps => self.hybrid[0] = bound,
            Setting::HybridMaxSolverTime => self.hybrid[1] = bound,
            Setting::SmtEncodingMaxConstants => smt.max_constants = bound,
            Setting::SmtEncodingMaxApplications => smt.max_applications = bound,
            Setting::SmtEncodingMaxMonitorAtoms => smt.max_monitor_atoms = bound,
            Setting::SmtEncodingMaxMonitorStates => smt.max_monitor_states = bound,
            Setting::SmtEncodingMaxCandidates => smt.max_candidates = bound,
            Setting::SmtEncodingMaxScriptBytes => smt.max_script_bytes = bound,
            Setting::SmtMaxSolverSteps => self.smt.max_solver_steps = bound,
            Setting::SmtMaxSolverTime => self.smt.max_solver_time = bound,
            Setting::PlanSearchMaxStates => self.plan_search[0] = bound,
            Setting::PlanSearchMaxCertificateEntries => self.plan_search[1] = bound,
            Setting::PlanSearchMaxStateKeyBytes => self.plan_search[2] = bound,
            Setting::StorageCheckerBytes => self.storage[0] = bound,
            Setting::StorageCacheBytes => self.storage[1] = bound,
            Setting::StorageSessionBytes => self.storage[2] = bound,
            Setting::StorageBuilderBytes => self.storage[3] = bound,
            _ => return self.native_execution.set_bound(setting, bound),
        }
        true
    }
}

/// The three caller-selected worker counts, which are request settings rather
/// than engine limits (FR-255 "Worker count setting names").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WorkerCounts {
    /// `explore.workers`.
    pub explore: u64,
    /// `model_check.workers`.
    pub model_check: u64,
    /// `statistical.workers`.
    pub statistical: u64,
}

impl Default for WorkerCounts {
    fn default() -> Self {
        Self {
            explore: 1,
            model_check: 1,
            statistical: 1,
        }
    }
}

impl WorkerCounts {
    #[ix_trace_rs::string_edge]
    fn set(&mut self, name: &str, value: u64) -> bool {
        let field = match name {
            "explore.workers" => &mut self.explore,
            "model_check.workers" => &mut self.model_check,
            "statistical.workers" => &mut self.statistical,
            _ => return false,
        };
        *field = value;
        true
    }
}

/// Every limit type a caller can configure, one field per stage or engine.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CallerLimits {
    /// S1, I1, S3, type-environment admission and the I2 read.
    pub spine: SpineLimits,
    /// Library resolution.
    pub library: LibraryLimits,
    /// Population admission.
    pub admission: PopulationAdmissionLimits,
    /// Observation admission.
    pub observation: ObservationLimits,
    /// Exploration.
    pub explore: ExploreLimits,
    /// The replay request and envelope readers.
    pub replay: ReplayLimits,
    /// Formatter output bytes, configured independently of replay stages.
    pub format: fsl_cst::format::FormatLimits,
    /// Rendered output bytes (FR-298).
    pub render: RenderLimits,
    /// Execution-backend prepare (FR-294).
    pub prepare: PrepareLimits,
    /// FR-255's analysis-engine limits.
    pub engines: EngineLimits,
    /// The thirteen counters of one temporal evidence call (FR-523).
    pub temporal_evidence: TemporalEvidenceLimits,
    /// The typed-view entry limit consumed by `fsl-inspect`.
    pub inspect_max_view_entries: u64,
    /// The call's value limits (`filament.value.limits/v1`).
    pub value: ValueLimits,
    /// The live-occurrence bound inherited by evaluation sessions.
    pub live_occurrences: u64,
    /// Caller-selected worker counts, separate from resource limits.
    pub workers: WorkerCounts,
}

impl Default for CallerLimits {
    fn default() -> Self {
        Self {
            spine: SpineLimits::default(),
            library: LibraryLimits::default(),
            admission: PopulationAdmissionLimits::default(),
            observation: ObservationLimits::default(),
            explore: ExploreLimits::default(),
            replay: ReplayLimits::default(),
            format: fsl_cst::format::FormatLimits::default(),
            render: RenderLimits::default(),
            prepare: PrepareLimits::default(),
            engines: EngineLimits::default(),
            temporal_evidence: TemporalEvidenceLimits::default(),
            inspect_max_view_entries: 10_000_000,
            value: default_value_limits(),
            live_occurrences: fsl_foundation::setting::DEFAULT_LIVE_OCCURRENCES,
            workers: WorkerCounts::default(),
        }
    }
}

impl CallerLimits {
    /// The settings operation (FR-255 Behavior 6): the limits with each
    /// `<name>=<value>` operand's setting at its value, and every other
    /// limit at its default.
    ///
    /// # Errors
    ///
    /// [`UsageRefusal`] naming the first operand that is not
    /// `<name>=<value>`, names no setting, holds a value that is not a
    /// non-negative decimal integer, or repeats a name. Nothing runs.
    pub fn from_operands<'a>(
        operands: impl IntoIterator<Item = &'a str>,
    ) -> Result<Self, UsageRefusal> {
        let mut limits = Self::default();
        let mut seen = BTreeSet::new();
        for operand in operands {
            let (name, value) = operand.split_once('=').ok_or_else(|| UsageRefusal {
                operand: operand.to_owned(),
                cause: UsageCause::NotAnAssignment,
            })?;
            if !seen.insert(name.to_owned()) {
                return Err(UsageRefusal {
                    operand: operand.to_owned(),
                    cause: UsageCause::Repeated,
                });
            }
            if matches!(
                name,
                "explore.workers" | "model_check.workers" | "statistical.workers"
            ) {
                let value = if !value.is_empty() && value.bytes().all(|byte| byte.is_ascii_digit())
                {
                    value.parse::<u64>().ok()
                } else {
                    None
                }
                .ok_or_else(|| UsageRefusal {
                    operand: operand.to_owned(),
                    cause: UsageCause::NotAnInteger,
                })?;
                if value == 0 {
                    return Err(UsageRefusal {
                        operand: operand.to_owned(),
                        cause: UsageCause::InvalidWorkerValue,
                    });
                }
                let _ = limits.workers.set(name, value);
                continue;
            }
            let (setting, bound) = fsl_foundation::setting::parse_operands([operand])?
                .into_iter()
                .next()
                .expect("one operand yields one setting");
            if REMOVED_COUNTERS.contains(&setting) || !limits.set_bound(setting, bound) {
                return Err(UsageRefusal {
                    operand: format!("{}={bound}", setting.name()),
                    cause: fsl_foundation::UsageCause::UnavailableSetting,
                });
            }
        }
        Ok(limits)
    }

    #[implements("FR-255-AC-3", "FR-255-AC-59")]
    fn parts(&self) -> [&dyn SettingLimits; 12] {
        [
            &self.spine,
            &self.spine.evidence,
            &self.library,
            &self.admission,
            &self.observation,
            &self.explore,
            &self.replay,
            &self.format,
            &self.render,
            &self.prepare,
            &self.engines,
            &self.temporal_evidence,
        ]
    }
}

/// Internal operations on [`CallerLimits`] used by higher replay layers.
#[doc(hidden)]
pub trait CallerLimitsExt: Sized {
    /// The limits as the replay of a request with `stage_limits` runs them:
    /// `replay.input_bytes` from the library entry's own limit (a
    /// `stage_limits` entry for it is ignored, whichever way the map was
    /// built), and every other setting at the request's entry or its
    /// default. `value` is the request's own value limits; the
    /// result's [`Self::value`] is those with each counter a
    /// `stage_limits` entry names replaced (FR-255 Behavior 10).
    fn for_request(
        stage_limits: &spine_limits::StageLimits,
        value: ValueLimits,
        replay: ReplayLimits,
    ) -> Self;
}

impl CallerLimitsExt for CallerLimits {
    #[implements("FR-255-AC-82")]
    fn for_request(
        stage_limits: &spine_limits::StageLimits,
        value: ValueLimits,
        replay: ReplayLimits,
    ) -> Self {
        let mut limits = Self {
            replay,
            value,
            ..Self::default()
        };
        for (setting, bound) in stage_limits.iter() {
            // Replay requests have separate envelope limits and omit
            // formatter and producer-only packing settings.
            if !matches!(
                setting,
                Setting::ReplayInputBytes
                    | Setting::FormatOutputBytes
                    | Setting::AnalysisPackingWorkspaceBytes
            ) && !NativeExecutionLimit::SETTINGS.contains(&setting)
            {
                limits.set_bound(setting, bound);
            }
        }
        limits
    }
}

impl SettingLimits for CallerLimits {
    #[implements("FR-255-AC-3", "FR-255-AC-59")]
    fn bounds(&self) -> Vec<(Setting, u64)> {
        let mut bounds: Vec<_> = self.parts().iter().flat_map(|part| part.bounds()).collect();
        bounds.extend(self.value.bounds());
        bounds.push((Setting::EvaluationLiveOccurrences, self.live_occurrences));
        bounds.push((
            Setting::InspectMaxViewEntries,
            self.inspect_max_view_entries,
        ));
        bounds
    }

    #[implements("FR-255-AC-59")]
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        if self.value.set_bound(setting, bound) {
            return true;
        }
        // Evidence is stored alongside the spine for callers, but it is
        // never a compile-stage setting.
        if self.spine.evidence.set_bound(setting, bound) {
            return true;
        }
        let parts: [&mut dyn SettingLimits; 11] = [
            &mut self.spine,
            &mut self.library,
            &mut self.admission,
            &mut self.observation,
            &mut self.explore,
            &mut self.replay,
            &mut self.format,
            &mut self.render,
            &mut self.prepare,
            &mut self.engines,
            &mut self.temporal_evidence,
        ];
        if setting == Setting::EvaluationLiveOccurrences {
            self.live_occurrences = bound;
            return true;
        }
        if setting == Setting::InspectMaxViewEntries {
            self.inspect_max_view_entries = bound;
            return true;
        }
        parts.into_iter().any(|part| part.set_bound(setting, bound))
    }
}

#[cfg(test)]
mod tests {
    use fsl_foundation::UsageCause;
    use ix_trace_rs::trace;

    use super::spine_limits::StageLimits;
    use super::*;

    const OUTSIDE_CALLER_LIMITS: [Setting; 14] = [
        Setting::EvaluationDeadlineMs,
        Setting::S3Steps,
        Setting::EnvironmentSteps,
        Setting::ExtractionSourceBytes,
        Setting::ExtractionLines,
        Setting::GenerateOutputBytes,
        Setting::GenerateSteps,
        Setting::EmitUseLocationSteps,
        Setting::MonitorMaxWindowValues,
        Setting::MonitorRetainedPositions,
        Setting::MonitorRetainedIdentities,
        Setting::MonitorMaxActivations,
        Setting::MonitorPreparationSteps,
        Setting::MonitorPreparationStorage,
    ];

    /// FR-255-AC-3: the session occurrence counter is deliberately not a
    /// value setting and therefore has no `value.*` row.
    #[trace("FR-255-AC-3")]
    #[test]
    fn live_occurrences_has_no_value_setting() {
        assert_eq!(value_setting_of(Counter::LiveOccurrences), None);
        assert_eq!(
            value_setting_name(Counter::LiveOccurrences),
            "evaluation.live_occurrences"
        );
    }
    fn bound_of(limits: &CallerLimits, setting: Setting) -> u64 {
        limits
            .bounds()
            .into_iter()
            .find(|(reported, _)| *reported == setting)
            .map(|(_, bound)| bound)
            .unwrap_or_else(|| panic!("no limits type reports {setting}"))
    }

    #[trace("FR-255-AC-27")]
    #[test]
    fn the_settings_operation_returns_published_defaults_and_refuses_zero() {
        let limits = CallerLimits::from_operands([]).unwrap();
        for (setting, bound) in [
            (Setting::S1Tokens, 100_000),
            (Setting::EmitOutputBytes, 67_108_864),
            (Setting::EmitUseLocationStorage, 16_777_216),
            (Setting::ZoneCheckMaxSymbolicStates, 1_048_576),
            (Setting::ZoneCheckMaxCheckWork, 10_000_000),
            (Setting::AnalysisRetainedBytes, 4_294_967_296),
        ] {
            assert_eq!(bound_of(&limits, setting), bound, "{setting}");
        }
        for operand in ["analysis.retained_bytes=0", "zone_check.max_check_work=0"] {
            let refusal = CallerLimits::from_operands([operand]).unwrap_err();
            assert_eq!(refusal.operand, operand);
        }
    }

    #[trace("TC-3312", "FR-255-AC-73")]
    #[test]
    fn the_settings_operation_lists_each_storage_owner_and_overrides_only_its_own() {
        let defaults = CallerLimits::from_operands([]).unwrap();
        let published = [
            (Setting::StorageCheckerBytes, 1_073_741_824),
            (Setting::StorageCacheBytes, 268_435_456),
            (Setting::StorageSessionBytes, 268_435_456),
            (Setting::StorageBuilderBytes, 1_073_741_824),
        ];
        for (setting, bound) in published {
            assert_eq!(bound_of(&defaults, setting), bound, "{setting}");
        }
        for (setting, _) in published {
            let operand = format!("{}=7", setting.name());
            let limits = CallerLimits::from_operands([operand.as_str()]).unwrap();
            for (other, bound) in published {
                let expected = if other == setting { 7 } else { bound };
                assert_eq!(bound_of(&limits, other), expected, "{operand}: {other}");
            }
            let changed: Vec<_> = defaults
                .bounds()
                .into_iter()
                .zip(limits.bounds())
                .filter(|(before, after)| before != after)
                .map(|(before, _)| before.0)
                .collect();
            assert_eq!(changed, [setting]);
        }
    }

    /// The builders and the settings mapping are one: each builder sets the
    /// field its setting names.
    #[trace("TC-720", "FR-255-AC-3")]
    #[test]
    fn builders_set_the_field_their_setting_names() {
        let by_builder = |limits: CallerLimits| limits.bounds();
        let mut mapped = CallerLimits::default();
        mapped.set_bound(Setting::ObservationInputBytes, 11);
        mapped.set_bound(Setting::ObservationObjects, 12);
        mapped.set_bound(Setting::ObservationValues, 13);
        mapped.set_bound(Setting::LibraryDefinitions, 14);
        mapped.set_bound(Setting::LibraryDependencyEdges, 15);
        mapped.set_bound(Setting::LibraryArtifactBytes, 16);
        mapped.set_bound(Setting::LibrarySingleArtifactBytes, 17);
        mapped.set_bound(Setting::ReplayInputBytes, 18);
        mapped.set_bound(Setting::I2InputBytes, 19);
        mapped.set_bound(Setting::I2Nodes, 20);
        mapped.set_bound(Setting::I2Edges, 21);
        mapped.set_bound(Setting::I2Occurrences, 22);
        mapped.set_bound(Setting::I2Diagnostics, 23);
        mapped.set_bound(Setting::I2NativeJoinStorage, 43);
        mapped.set_bound(Setting::ExploreStates, 25);
        mapped.set_bound(Setting::ExploreTransitions, 26);
        mapped.set_bound(Setting::IdentityInputBytes, 27);
        mapped.set_bound(Setting::S1InputBytes, 28);
        mapped.set_bound(Setting::S1Tokens, 29);
        mapped.set_bound(Setting::S1Nodes, 30);
        mapped.set_bound(Setting::S3Nodes, 32);
        mapped.set_bound(Setting::S3InputBytes, 33);
        mapped.set_bound(Setting::S3RationalBits, 37);
        mapped.set_bound(Setting::IntakeInputBytes, 35);
        mapped.set_bound(Setting::FormatOutputBytes, 36);
        mapped.set_bound(Setting::RenderOutputBytes, 38);
        mapped.set_bound(Setting::InspectMaxViewEntries, 41);
        mapped.set_bound(Setting::ProgressCoveredPositions, 42);
        mapped.set_bound(Setting::PrepareCodeBytes, 40);
        mapped.set_bound(Setting::EmitOutputBytes, 44);
        let built = CallerLimits {
            spine: SpineLimits {
                source: fsl_cst::SyntaxLimits::default()
                    .with_source_bytes(28)
                    .with_tokens(29)
                    .with_nodes(30),
                checking: filament_semantic_value::checking::CheckingLimits::default()
                    .with_nodes(32)
                    .with_input_bytes(33)
                    .with_rational_bits(37),
                assembly: fsl_semantics::check::AssemblyLimits {
                    identity: filament_semantic_value::identity_limits::IdentityLimits::default()
                        .with_input_bytes(27),
                    ..fsl_semantics::check::AssemblyLimits::default()
                },
                imports: fsl_package_base::V2ReadLimits::fixture()
                    .with_artifact_bytes(19)
                    .with_nodes(20)
                    .with_edges(21)
                    .with_occurrences(22)
                    .with_diagnostics(23)
                    .with_storage(43),
                model: fsl_semantics::model::accounting::ModelNormalizationLimits {
                    intake: fsl_foundation::IntakeLimits::default().with_input_bytes(35),
                    ..SpineLimits::default().model
                },
                progress: crate::limits::spine_limits::ProgressLimits {
                    covered_positions: 42,
                },
                package: crate::limits::spine_limits::PackageEmissionLimits::default()
                    .with_output_bytes(44),
                ..SpineLimits::default()
            },
            library: LibraryLimits::default()
                .with_definitions(14)
                .with_dependency_edges(15)
                .with_artifact_bytes(16)
                .with_single_artifact_bytes(17),
            observation: ObservationLimits::default()
                .with_document_bytes(11)
                .with_objects_per_document(12)
                .with_values_per_document(13),
            explore: ExploreLimits::default()
                .with_max_states(25)
                .with_max_transitions(26),
            replay: ReplayLimits::default().with_input_bytes(18),
            format: fsl_cst::format::FormatLimits::default().with_output_bytes(36),
            render: RenderLimits { output_bytes: 38 },
            inspect_max_view_entries: 41,
            prepare: PrepareLimits {
                code_bytes: 40,
                ..PrepareLimits::default()
            },
            ..CallerLimits::default()
        };
        assert_eq!(by_builder(built), mapped.bounds());
    }

    /// `for_request` applies every entry a request can carry but
    /// `evaluation.deadline_ms`, which no stage reads: it shortens the replay
    /// route's one deadline at intake.
    #[trace("TC-721", "FR-255-AC-24")]
    #[test]
    fn every_setting_the_replay_wire_carries_is_applied() {
        for setting in Setting::ALL {
            if !spine_limits::is_replay_wire_stage_setting(*setting)
                || *setting == Setting::EvaluationDeadlineMs
            {
                continue;
            }
            assert!(
                CallerLimits::default().set_bound(*setting, 7),
                "{setting} is admitted and then dropped"
            );
        }
    }

    /// FR-255-AC-4's entry points: the settings operation takes every
    /// setting of the table, and a replay request's `stage_limits` entry
    /// takes each setting but `replay.input_bytes` and `format.output_bytes`,
    /// which a request does not carry and which `for_request` leaves at their
    /// defaults however the entries were built. The stage-driven half, an input that reached
    /// a limit and passes once it is raised, is
    /// `a_reached_limit_is_raised_by_the_settings_operation_and_by_a_request`.
    #[trace("TC-721", "FR-255-AC-4", "FR-255-AC-12", "FR-255-AC-13")]
    #[test]
    fn the_settings_operation_and_a_request_take_every_setting() {
        for setting in Setting::ALL {
            if *setting == Setting::AnalysisPackingWorkspaceBytes {
                continue;
            }
            // S0 extraction belongs to the library's CheckLimits. Monitor
            // and generate own their respective command settings.
            if OUTSIDE_CALLER_LIMITS.contains(setting) {
                let operand = format!("{}=123456789", setting.name());
                let refusal = CallerLimits::from_operands([operand.as_str()]).unwrap_err();
                assert_eq!(refusal.cause, UsageCause::UnavailableSetting);
                assert_eq!(
                    refusal.to_string(),
                    format!("usage: UnavailableSetting in `--limit {operand}`")
                );
                continue;
            }
            let operand = format!("{}=123456789", setting.name());
            let limits = CallerLimits::from_operands([operand.as_str()]).unwrap();
            assert_eq!(bound_of(&limits, *setting), 123_456_789, "{setting}");
            let entries: StageLimits = [(*setting, 987_654_321)].into_iter().collect();
            let replay = ReplayLimits::default();
            let requested = CallerLimits::for_request(&entries, default_value_limits(), replay);
            let expected = if matches!(
                setting,
                Setting::ReplayInputBytes | Setting::FormatOutputBytes
            ) {
                bound_of(&CallerLimits::default(), *setting)
            } else {
                987_654_321
            };
            assert_eq!(bound_of(&requested, *setting), expected, "{setting}");
        }
    }

    #[trace("TC-721", "FR-255-AC-82")]
    #[test]
    fn packing_workspace_setting_accepts_zero_but_is_unavailable_to_replay() {
        let setting = Setting::AnalysisPackingWorkspaceBytes;
        let name = "analysis.packing_workspace_bytes";
        assert_eq!(Setting::from_name(name), Some(setting));
        let defaults = CallerLimits::from_operands([]).expect("published defaults");
        assert_eq!(defaults.engines.analysis_packing_workspace_bytes, None);
        for bytes in [0, 4096, u64::MAX] {
            let operand = format!("{name}={bytes}");
            let resolved = CallerLimits::from_operands([operand.as_str()])
                .expect("a workspace capacity is a u64");
            let mut expected = defaults;
            expected.engines.analysis_packing_workspace_bytes = Some(bytes);
            assert_eq!(resolved, expected);
            assert_eq!(bound_of(&resolved, setting), bytes);
        }
        assert_eq!(
            StageLimits::default().with_named(name, 4096),
            Err(super::spine_limits::StageLimitNameRefusal {
                name: name.to_owned(),
            })
        );
        let stages = [(setting, 4096)].into_iter().collect();
        let resolved =
            CallerLimits::for_request(&stages, default_value_limits(), ReplayLimits::default());
        assert_eq!(resolved.engines.analysis_packing_workspace_bytes, None);
    }

    #[trace("FR-255-AC-83")]
    #[test]
    fn native_execution_limits_settings_are_independent_and_replay_never_applies_them() {
        let defaults = CallerLimits::from_operands([]).unwrap();
        for (setting, published) in NativeExecutionLimit::SETTINGS
            .into_iter()
            .zip([4096, 268435456, 1024, 268435456, 67108864, 512])
        {
            assert_eq!(bound_of(&defaults, setting), published);
            let operand = format!("{}=0", setting.name());
            let resolved = CallerLimits::from_operands([operand.as_str()]).unwrap();
            let differing: Vec<_> = defaults
                .bounds()
                .into_iter()
                .zip(resolved.bounds())
                .filter(|(before, after)| before != after)
                .map(|(_, after)| after)
                .collect();
            assert_eq!(differing, [(setting, 0)]);
            assert!(StageLimits::default()
                .with_named(setting.name(), 0)
                .is_err());
            let raw_stages = [(setting, 0)].into_iter().collect();
            let replay = CallerLimits::for_request(
                &raw_stages,
                default_value_limits(),
                ReplayLimits::default(),
            );
            assert_eq!(
                replay.engines.native_execution,
                defaults.engines.native_execution
            );
        }
    }

    /// FR-255-AC-14: the settings operation returns the SMT run values and
    /// keeps every encoding and solver bound at its published default.
    #[trace("FR-255-AC-14", "TC-1250")]
    #[test]
    fn smt_run_settings_are_typed_and_independent_from_encoding_settings() {
        let limits = CallerLimits::from_operands([
            "smt.max_solver_steps=1000",
            "smt.max_solver_time=5",
            "smt_encoding.max_constants=8",
        ])
        .expect("the SMT settings are accepted");
        assert_eq!(
            limits.engines.smt,
            SmtRunLimits {
                max_solver_steps: 1000,
                max_solver_time: 5,
            }
        );
        assert_eq!(
            limits.engines.smt_encoding,
            SmtEncodingLimits {
                max_constants: 8,
                ..SmtEncodingLimits::default()
            }
        );
        // A replay encodes no SMT query: a request refuses the entry.
        assert_eq!(
            StageLimits::default().with_named("smt_encoding.max_constants", 8),
            Err(super::spine_limits::StageLimitNameRefusal {
                name: "smt_encoding.max_constants".to_owned()
            })
        );
        let defaults = CallerLimits::from_operands([]).expect("defaults are available");
        assert_eq!(defaults.engines.smt, SmtRunLimits::default());
        assert_eq!(defaults.engines.smt_encoding, SmtEncodingLimits::default());
        let time_zero = CallerLimits::from_operands(["smt.max_solver_time=0"])
            .expect_err("solver time zero refuses");
        assert_eq!(time_zero.operand, "smt.max_solver_time=0");
        let encoding_zero = CallerLimits::from_operands(["smt_encoding.max_monitor_states=0"])
            .expect_err("positive encoding state limit zero refuses");
        assert_eq!(encoding_zero.operand, "smt_encoding.max_monitor_states=0");
    }

    /// FR-255-AC-21: worker settings are returned independently, default to
    /// one, and remain outside the engine limit table.
    #[trace("FR-255-AC-21", "TC-720")]
    #[test]
    fn worker_settings_are_positive_request_settings_not_engine_limits() {
        let limits = CallerLimits::from_operands([
            "explore.workers=4",
            "model_check.workers=2",
            "statistical.workers=8",
        ])
        .expect("worker settings are accepted");
        assert_eq!(
            limits.workers,
            WorkerCounts {
                explore: 4,
                model_check: 2,
                statistical: 8,
            }
        );
        assert_eq!(limits.explore.max_states, 10_000_000);
        assert_eq!(CallerLimits::default().workers, WorkerCounts::default());
        for (operand, expected) in [
            (
                "explore.workers=4",
                WorkerCounts {
                    explore: 4,
                    ..WorkerCounts::default()
                },
            ),
            (
                "model_check.workers=2",
                WorkerCounts {
                    model_check: 2,
                    ..WorkerCounts::default()
                },
            ),
            (
                "statistical.workers=8",
                WorkerCounts {
                    statistical: 8,
                    ..WorkerCounts::default()
                },
            ),
        ] {
            let one = CallerLimits::from_operands([operand]).expect("worker setting is accepted");
            assert_eq!(one.workers, expected, "{operand}");
            let expected_limits = CallerLimits {
                workers: expected,
                ..CallerLimits::default()
            };
            assert_eq!(one, expected_limits, "other limits changed for {operand}");
        }
        assert_eq!(Setting::from_name("explore.workers"), None);
        assert_eq!(Setting::from_name("model_check.workers"), None);
        assert_eq!(Setting::from_name("statistical.workers"), None);
        assert!(limits
            .engines
            .bounds()
            .iter()
            .all(|(setting, _)| !setting.name().ends_with(".workers")));
        let zero = CallerLimits::from_operands(["explore.workers=0"])
            .expect_err("worker count zero refuses");
        assert_eq!(zero.operand, "explore.workers=0");
        assert_eq!(zero.cause, UsageCause::InvalidWorkerValue);
        let unknown = CallerLimits::from_operands(["explore.threads=4"])
            .expect_err("unregistered worker name refuses");
        assert_eq!(unknown.operand, "explore.threads=4");
        assert_eq!(unknown.cause, UsageCause::UnknownSetting);
    }

    /// FR-255-AC-20: `emit.output_bytes` changes only the output-byte bound of
    /// the compile lifecycle's E4 limits, through the library builder, the
    /// settings operation and a request's `stage_limits` entry; the outer
    /// configuration supplies 67108864; zero and `u64::MAX` are accepted.
    #[trace("TC-721", "FR-255-AC-20")]
    #[test]
    fn the_emit_output_setting_changes_only_the_output_byte_bound() {
        let defaults = CallerLimits::default();
        assert_eq!(bound_of(&defaults, Setting::EmitOutputBytes), 67_108_864);
        assert_eq!(defaults.spine.package.output_bytes, 67_108_864);
        for bound in [0, 1_234_567, u64::MAX] {
            let operand = format!("emit.output_bytes={bound}");
            let by_operand = CallerLimits::from_operands([operand.as_str()]).unwrap();
            let entries: StageLimits = [(Setting::EmitOutputBytes, bound)].into_iter().collect();
            let by_request = CallerLimits::for_request(
                &entries,
                default_value_limits(),
                ReplayLimits::default(),
            );
            let by_builder = CallerLimits {
                spine: SpineLimits {
                    package: crate::limits::spine_limits::PackageEmissionLimits::default()
                        .with_output_bytes(bound),
                    ..SpineLimits::default()
                },
                ..CallerLimits::default()
            };
            for limits in [by_operand, by_request, by_builder] {
                assert_eq!(limits.spine.package.emit().output_bytes, bound);
                assert_eq!(bound_of(&limits, Setting::EmitOutputBytes), bound);
            }
        }
    }

    /// FR-506-AC-7 and AC-8 (TC-1301 rows 14 and 15): `model.sequence_maximum`
    /// reaches model intake through the library builder, a request's
    /// `stage_limits` entry and the settings operand, each refusing a
    /// declared maximum 4 at the limit 3 and admitting 3; the limit takes
    /// `u32::MAX`, and the operand 4294967296 is a usage refusal that
    /// changes no limit.
    #[trace("FR-506-AC-7", "FR-506-AC-8", "TC-1301")]
    #[test]
    fn the_sequence_maximum_reaches_intake_through_every_entry_point() {
        let package = |maximum: u64| {
            let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
                "../../tests/fixtures/spine-model.semantic-ir.json"
            ))
            .expect("the model fixture is JSON");
            document["types"][0]["fields"][0]["multiplicity"] = serde_json::json!({
                "lower": 0, "upper": maximum, "ordered": false, "unique": true,
            });
            serde_json::to_vec(&document).expect("the model fixture encodes")
        };
        let by_builder = fsl_foundation::IntakeLimits::default().with_sequence_maximum(3);
        let by_operand = CallerLimits::from_operands(["model.sequence_maximum=3"])
            .unwrap()
            .spine
            .model
            .intake;
        let entries: StageLimits = [(Setting::ModelSequenceMaximum, 3)].into_iter().collect();
        let by_request =
            CallerLimits::for_request(&entries, default_value_limits(), ReplayLimits::default())
                .spine
                .model
                .intake;
        let (bounds, storage) = crate::shared_wire::serde_context();
        let parse =
            |bytes: &[u8], intake| fsl_model_intake::parse_document(bytes, intake, bounds, storage);
        for intake in [by_builder, by_operand, by_request] {
            assert_eq!(intake.sequence_maximum, 3);
            let Err(fsl_model_intake::ReadFailure::Refused(refusal)) = parse(&package(4), intake)
            else {
                panic!("a declared maximum above the limit refuses");
            };
            let record = refusal.cause.stop_record().unwrap();
            assert_eq!(record.setting, Some("model.sequence_maximum"));
            assert_eq!(record.bound, Some(3));
            assert_eq!(
                record.needed.map(|needed| needed.amount),
                Some(filament_exact::Needed::Exact(4))
            );
            assert!(parse(&package(3), intake).is_ok());
        }
        let widest = CallerLimits::from_operands(["model.sequence_maximum=4294967295"]).unwrap();
        assert_eq!(widest.spine.model.intake.sequence_maximum, u32::MAX);
        assert!(parse(&package(u64::from(u32::MAX)), widest.spine.model.intake).is_ok());
        let refusal =
            CallerLimits::from_operands(["model.sequence_maximum=4294967296"]).unwrap_err();
        assert_eq!(refusal.operand, "model.sequence_maximum=4294967296");
        assert_eq!(refusal.cause, UsageCause::NotAnInteger);
    }

    /// FR-255-AC-5: a malformed operand is a usage refusal naming it.
    #[trace("TC-721", "FR-255-AC-5")]
    #[test]
    fn a_malformed_operand_is_a_usage_refusal_naming_it() {
        for (operands, operand, cause) in [
            (vec!["s9.nodes=1"], "s9.nodes=1", UsageCause::UnknownSetting),
            (
                vec!["s3.nodes=ten"],
                "s3.nodes=ten",
                UsageCause::NotAnInteger,
            ),
            (vec!["s3.nodes=-1"], "s3.nodes=-1", UsageCause::NotAnInteger),
            (
                vec!["s3.nodes=5", "s3.nodes=6"],
                "s3.nodes=6",
                UsageCause::Repeated,
            ),
        ] {
            let refusal = CallerLimits::from_operands(operands).unwrap_err();
            assert_eq!(refusal.operand, operand);
            assert_eq!(refusal.cause, cause);
        }
    }

    /// FR-523-AC-1: for each of the thirteen counters the setting
    /// `temporal_evidence.<counter>` is accepted by the settings operation,
    /// sets that counter's ceiling and no other, and the defaults are
    /// FR-255's.
    #[trace("TC-1318", "FR-523-AC-1")]
    #[test]
    fn each_temporal_evidence_setting_sets_its_counter_alone() {
        use fsl_eval::temporal::evidence::EvidenceCounter;
        let defaults = TemporalEvidenceLimits::default();
        assert_eq!(
            CallerLimits::from_operands([]).unwrap().temporal_evidence,
            defaults
        );
        assert_eq!(EvidenceCounter::ALL.len(), 13);
        for counter in EvidenceCounter::ALL {
            let operand = format!("temporal_evidence.{}=123456789", counter.name());
            let set = CallerLimits::from_operands([operand.as_str()])
                .unwrap()
                .temporal_evidence;
            for other in EvidenceCounter::ALL {
                let expected = if other == counter {
                    123_456_789
                } else {
                    defaults.ceiling(other)
                };
                assert_eq!(set.ceiling(other), expected, "{operand}: {}", other.name());
            }
            assert_eq!(
                counter.setting().name(),
                format!("temporal_evidence.{}", counter.name())
            );
        }
    }

    /// FR-523-AC-2: `temporal_evidence.formula_depth`,
    /// `temporal_evidence.depth`, a bare counter name and a value that is not
    /// a non-negative integer are each refused as unknown or non-numeric
    /// settings.
    #[trace("TC-1318", "FR-523-AC-2")]
    #[test]
    fn retired_and_malformed_temporal_evidence_settings_are_refused() {
        for (operand, cause) in [
            (
                "temporal_evidence.formula_depth=5",
                UsageCause::UnknownSetting,
            ),
            ("temporal_evidence.depth=5", UsageCause::UnknownSetting),
            ("temporal_evidence.json_depth=5", UsageCause::UnknownSetting),
            ("formula_nodes=5", UsageCause::UnknownSetting),
            ("positions=5", UsageCause::UnknownSetting),
            ("temporal_evidence.positions=ten", UsageCause::NotAnInteger),
            ("temporal_evidence.positions=-1", UsageCause::NotAnInteger),
            ("temporal_evidence.positions=1.5", UsageCause::NotAnInteger),
            ("temporal_evidence.positions=", UsageCause::NotAnInteger),
        ] {
            let refusal = CallerLimits::from_operands([operand]).unwrap_err();
            assert_eq!(refusal.operand, operand);
            assert_eq!(refusal.cause, cause, "{operand}");
        }
    }

    /// FR-255-AC-8: each value setting sets its counter alone, no operand
    /// gives the defaults, and `u64::MAX` is a bound. Counters are set
    /// independently and zero stays effective.
    #[trace("TC-921", "FR-255-AC-8", "NFR-009-AC-1")]
    #[test]
    fn each_value_setting_sets_its_counter_alone() {
        let defaults = CallerLimits::from_operands([]).unwrap().value;
        assert_eq!(defaults, default_value_limits());
        for (setting, _) in defaults.bounds() {
            for bound in [0, 123_456_789] {
                let operand = format!("{}={bound}", setting.name());
                let set = CallerLimits::from_operands([operand.as_str()])
                    .unwrap()
                    .value;
                for ((other, expected), (_, actual)) in
                    defaults.bounds().into_iter().zip(set.bounds())
                {
                    let expected = if other == setting { bound } else { expected };
                    assert_eq!(actual, expected, "{operand}: {other:?}");
                }
            }
        }
        let max = CallerLimits::from_operands(["value.integer_bits=18446744073709551615"]).unwrap();
        assert_eq!(max.value.integer_bits, u64::MAX);
    }

    /// FR-255-AC-9: the grammar, duplicate and overflow rules of the stage
    /// settings hold for the value names.
    #[trace("TC-921", "FR-255-AC-9")]
    #[test]
    fn a_malformed_value_operand_is_a_usage_refusal_naming_it() {
        for (operands, operand, cause) in [
            (vec!["depth=1"], "depth=1", UsageCause::UnknownSetting),
            (
                vec!["integer_bits=1"],
                "integer_bits=1",
                UsageCause::UnknownSetting,
            ),
            (vec!["value=1"], "value=1", UsageCause::UnknownSetting),
            (
                vec!["value.integer_bits=ten"],
                "value.integer_bits=ten",
                UsageCause::NotAnInteger,
            ),
            (
                vec!["value.integer_bits=-1"],
                "value.integer_bits=-1",
                UsageCause::NotAnInteger,
            ),
            (
                vec!["value.integer_bits=18446744073709551616"],
                "value.integer_bits=18446744073709551616",
                UsageCause::NotAnInteger,
            ),
            (
                vec!["value.integer_bits=5", "value.integer_bits=6"],
                "value.integer_bits=6",
                UsageCause::Repeated,
            ),
        ] {
            let refusal = CallerLimits::from_operands(operands).unwrap_err();
            assert_eq!(refusal.operand, operand);
            assert_eq!(refusal.cause, cause);
        }
    }

    /// FR-255-AC-10: a `stage_limits` counter entry replaces that counter of
    /// the request's value limits and no other.
    #[trace("TC-921", "FR-255-AC-10")]
    #[test]
    fn a_stage_limits_counter_replaces_only_that_value_counter() {
        let base = ValueLimits {
            integer_bits: 77,
            ..default_value_limits()
        };
        let stage_limits = StageLimits::default()
            .with_named("value.text_scalars", 5)
            .unwrap();
        let effective =
            CallerLimits::for_request(&stage_limits, base, ReplayLimits::default()).value;
        assert_eq!(
            effective,
            ValueLimits {
                text_scalars: 5,
                ..base
            }
        );
    }
}

/// FR-245's budgets.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CertificateCheckLimits {
    /// The most certificate edges a check reads.
    pub max_certificate_edges: u64,
    /// The most certificate bytes a check reads.
    pub max_certificate_bytes: u64,
    /// The most states of the claim automaton the checker rebuilds itself
    /// (ADR-018 LA-5): reaching it stops the check as EN-6's own
    /// `max_automaton_states` stops the search (SR-1647001 FND-002).
    pub max_automaton_states: u64,
    /// `zone_check.max_check_work`: the work units of a liveness or
    /// task-product certificate check (default 10000000).
    pub max_check_work: u64,
}

impl Default for CertificateCheckLimits {
    #[implements("FR-239-AC-7", "FR-255-AC-27")]
    fn default() -> Self {
        Self {
            max_certificate_edges: 1 << 24,
            max_certificate_bytes: 1 << 30,
            max_automaton_states: model_check_limits::DEFAULT_MAX_AUTOMATON_STATES,
            max_check_work: fsl_foundation::setting::DEFAULT_ZONE_CHECK_MAX_CHECK_WORK,
        }
    }
}

/// Limits supplied by the independent plan certificate checker.
#[doc(hidden)]
pub struct PlanCheckerBounds {
    pub max_states: u64,
    pub max_certificate_entries: u64,
    pub max_state_key_bytes: std::num::NonZeroU64,
}

impl From<PlanCheckerBounds> for plan_search::PlanSearchLimits {
    fn from(bounds: PlanCheckerBounds) -> Self {
        Self {
            max_states: bounds.max_states,
            max_certificate_entries: bounds.max_certificate_entries,
            max_state_key_bytes: bounds.max_state_key_bytes.get(),
        }
    }
}
