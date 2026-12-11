// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126 (ADR-018 IV-6, LA-5): EN-1's run limits and the limit a stopped
//! run names.

use filament_exact::{LimitKind, ScalarLimits};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::ExplorationLimits;
use fsl_foundation::setting::{Setting, SettingLimits};
use ix_trace_rs::implements;

use crate::limits::statistical_limits::StatisticalLimit;

/// FR-126's published default for `max_automaton_states`: 2^20.
pub const DEFAULT_MAX_AUTOMATON_STATES: u64 = 1_048_576;

/// FR-184's published default for `max_witness_set`: 2^16 members of one
/// HP-3 witness set.
pub const DEFAULT_MAX_WITNESS_SET: u64 = 65_536;

/// FR-184's published default for `max_relation_tuples`: 2^24 tuples of one
/// HP-1 run.
pub const DEFAULT_MAX_RELATION_TUPLES: u64 = 16_777_216;

/// FR-166's published default for `witness_samples`: 64 phase 0 walks per
/// initial state (FSpec FR-392).
pub const DEFAULT_WITNESS_SAMPLES: u64 = 64;

/// FR-166's published default for `max_walk_steps`: 4,096 steps per phase 0
/// walk (ADR-022 GE-2).
pub const DEFAULT_MAX_WALK_STEPS: u64 = 4_096;

/// FR-203's published defaults for the non-model members of EN-5's limits.
pub const DEFAULT_EXACT_PROB_MAX_ITERATIONS: u64 = 1_000_000;
/// FR-203's published initial dyadic precision.
pub const DEFAULT_EXACT_PROB_PRECISION_BITS: u32 = 64;
/// FR-203's published maximum dyadic precision.
pub const DEFAULT_EXACT_PROB_MAX_PRECISION_BITS: u32 = 4_096;
/// FR-203's published exact rational bit budget.
pub const DEFAULT_EXACT_PROB_MAX_RATIONAL_BITS: u64 = 65_536;
/// FR-203's published policy iteration budget.
pub const DEFAULT_EXACT_PROB_MAX_POLICY_ITERATIONS: u64 = 10_000;
/// FR-203's published finite witness path budget.
pub const DEFAULT_EXACT_PROB_MAX_WITNESS_PATHS: u64 = 1_024;
/// FR-922's published region clock-count bound: the model clocks plus the
/// claim clock.
pub const DEFAULT_EXACT_PROB_MAX_CLOCKS: u64 = 10;
/// FR-922's published bound on the plain LCD scale of the constraint
/// constants, in ticks per base unit.
pub const DEFAULT_EXACT_PROB_MAX_CLOCK_SCALE: u64 = 1_048_576;
/// FR-922's published bound on the largest constraint constant, in ticks.
pub const DEFAULT_EXACT_PROB_MAX_CLOCK_CAP: u64 = 1_048_576;

/// FR-166's published default seed, which a request that names none runs
/// under (FSpec FR-392, ADR-022 QS-7).
pub const DEFAULT_WITNESS_SEED: u64 = 0;

/// The caller-raisable ADR-014 B-5 budgets of one EN-1 run. The search
/// horizon `max_depth` is a request member beside these, never one of them.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ModelCheckLimits {
    /// Canonical representation bytes per identity, independent of search bounds.
    pub identity: IdentityLimits,
    /// FR-101's `max_states` and `max_transitions`.
    pub limits: ExplorationLimits,
    /// The most distinct automaton states the run materializes.
    pub max_automaton_states: u64,
    /// The phase 0 walks drawn per initial state for a `possible` item
    /// (FR-166); 0 turns phase 0 off.
    pub witness_samples: u64,
    /// The most steps one phase 0 walk takes (FR-166).
    pub max_walk_steps: u64,
    /// The most members one HP-3 witness set may reach (FR-184).
    pub max_witness_set: u64,
    /// The most tuples one HP-1 run may evaluate (FR-184).
    pub max_relation_tuples: u64,
}

impl Default for ModelCheckLimits {
    /// FR-101's `ExplorationLimits::default()`, `max_automaton_states` 1,048,576,
    /// `witness_samples` 64, `max_walk_steps` 4,096, `max_witness_set` 65,536
    /// and `max_relation_tuples` 16,777,216.
    #[implements("FR-259-AC-6")]
    fn default() -> Self {
        Self {
            identity: IdentityLimits::default(),
            limits: ExplorationLimits::default(),
            max_automaton_states: DEFAULT_MAX_AUTOMATON_STATES,
            witness_samples: DEFAULT_WITNESS_SAMPLES,
            max_walk_steps: DEFAULT_MAX_WALK_STEPS,
            max_witness_set: DEFAULT_MAX_WITNESS_SET,
            max_relation_tuples: DEFAULT_MAX_RELATION_TUPLES,
        }
    }
}

/// The complete caller-raisable limits for one EN-5 exact probabilistic run
/// (FR-203, ADR-028 LM-1 to LM-3).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExactProbLimits {
    /// Certificate transport byte and working-storage ceilings (FR-201, FR-282).
    pub document: crate::model_check::limits::ProbabilityDocumentIoLimits,
    /// The product state, transition and automaton limits.
    pub model: ModelCheckLimits,
    /// Maximum interval-iteration sweeps.
    pub max_iterations: u64,
    /// Initial dyadic precision.
    pub precision_bits: u32,
    /// Maximum dyadic precision.
    pub max_precision_bits: u32,
    /// Maximum exact rational numerator or denominator bit length.
    pub max_rational_bits: u64,
    /// Maximum policy-iteration count.
    pub max_policy_iterations: u64,
    /// Maximum emitted finite witness paths.
    pub max_witness_paths: u64,
    /// Maximum clock count of a region product: model clocks plus the claim
    /// clock (FR-922, `exact_prob.max_clocks`).
    pub max_clocks: u64,
    /// Maximum plain LCD scale of a region product's constraint constants
    /// (FR-922, `exact_prob.max_clock_scale`).
    pub max_clock_scale: u64,
    /// Maximum constraint constant of a region product, in ticks (FR-922,
    /// `exact_prob.max_clock_cap`).
    pub max_clock_cap: u64,
}

impl Default for ExactProbLimits {
    fn default() -> Self {
        Self {
            document: crate::model_check::limits::ProbabilityDocumentIoLimits::default(),
            model: ModelCheckLimits::default(),
            max_iterations: DEFAULT_EXACT_PROB_MAX_ITERATIONS,
            precision_bits: DEFAULT_EXACT_PROB_PRECISION_BITS,
            max_precision_bits: DEFAULT_EXACT_PROB_MAX_PRECISION_BITS,
            max_rational_bits: DEFAULT_EXACT_PROB_MAX_RATIONAL_BITS,
            max_policy_iterations: DEFAULT_EXACT_PROB_MAX_POLICY_ITERATIONS,
            max_witness_paths: DEFAULT_EXACT_PROB_MAX_WITNESS_PATHS,
            max_clocks: DEFAULT_EXACT_PROB_MAX_CLOCKS,
            max_clock_scale: DEFAULT_EXACT_PROB_MAX_CLOCK_SCALE,
            max_clock_cap: DEFAULT_EXACT_PROB_MAX_CLOCK_CAP,
        }
    }
}

impl ExactProbLimits {
    /// Create a meter under the caller's ordinary accounting ceilings.
    pub fn accounting_meter(&self, limits: filament_exact::ScalarLimits) -> filament_exact::Meter {
        filament_exact::Meter::new(limits)
    }

    /// The configured value for a limit owned by this EN-5 request. ExplorationLimits
    /// owned by the subject or by operation context have no value here.
    pub fn value_of(&self, limit: ExactProbLimit) -> Option<u64> {
        match limit {
            ExactProbLimit::MaxStates => {
                Some(u64::try_from(self.model.limits.max_states).unwrap_or(u64::MAX))
            }
            ExactProbLimit::MaxTransitions => {
                Some(u64::try_from(self.model.limits.max_transitions).unwrap_or(u64::MAX))
            }
            ExactProbLimit::MaxAutomatonStates => Some(self.model.max_automaton_states),
            ExactProbLimit::MaxIterations => Some(self.max_iterations),
            ExactProbLimit::MaxPrecisionBits => Some(u64::from(self.max_precision_bits)),
            ExactProbLimit::MaxRationalBits => Some(self.max_rational_bits),
            ExactProbLimit::MaxPolicyIterations => Some(self.max_policy_iterations),
            ExactProbLimit::Time
            | ExactProbLimit::ClauseMeter
            | ExactProbLimit::MaxCandidates
            | ExactProbLimit::Cancelled => None,
        }
    }
}

impl SettingLimits for ExactProbLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![
            (
                Setting::ExactProbMaxStates,
                u64::try_from(self.model.limits.max_states).unwrap_or(u64::MAX),
            ),
            (
                Setting::ExactProbMaxTransitions,
                u64::try_from(self.model.limits.max_transitions).unwrap_or(u64::MAX),
            ),
            (
                Setting::ExactProbMaxAutomatonStates,
                self.model.max_automaton_states,
            ),
            (Setting::ExactProbMaxRationalBits, self.max_rational_bits),
            (
                Setting::ExactProbMaxPolicyIterations,
                self.max_policy_iterations,
            ),
        ]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        match setting {
            Setting::ExactProbMaxStates => {
                self.model.limits.max_states = usize::try_from(bound).unwrap_or(usize::MAX);
            }
            Setting::ExactProbMaxTransitions => {
                self.model.limits.max_transitions = usize::try_from(bound).unwrap_or(usize::MAX);
            }
            Setting::ExactProbMaxAutomatonStates => {
                self.model.max_automaton_states = bound;
            }
            Setting::ExactProbMaxRationalBits => self.max_rational_bits = bound,
            Setting::ExactProbMaxPolicyIterations => self.max_policy_iterations = bound,
            _ => return false,
        }
        true
    }
}

/// The exhausted cause of one EN-5 run (FR-203).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ExactProbLimit {
    /// Product states, from `exact_prob.max_states`.
    MaxStates,
    /// Product transitions, from `exact_prob.max_transitions`.
    MaxTransitions,
    /// Monitor states, from `exact_prob.max_automaton_states`.
    MaxAutomatonStates,
    /// Interval-iteration sweeps.
    MaxIterations,
    /// Dyadic precision.
    MaxPrecisionBits,
    /// Exact rational numerator or denominator bits.
    MaxRationalBits,
    /// Policy-iteration steps.
    MaxPolicyIterations,
    /// Operation deadline.
    Time,
    /// A typed clause accounting meter.
    ClauseMeter,
    /// Candidate expansion bound.
    MaxCandidates,
    /// Cancellation.
    Cancelled,
}

impl ModelCheckLimits {
    /// Each limit of [`ModelCheckLimits`] with the value the run used, in
    /// member order: what every terminal record of an EN-1 item states
    /// (FR-127).
    pub fn used(&self) -> [(ModelCheckLimit, u64); 3] {
        let widen = |value: usize| u64::try_from(value).unwrap_or(u64::MAX);
        [
            (ModelCheckLimit::MaxStates, widen(self.limits.max_states)),
            (
                ModelCheckLimit::MaxTransitions,
                widen(self.limits.max_transitions),
            ),
            (
                ModelCheckLimit::MaxAutomatonStates,
                self.max_automaton_states,
            ),
        ]
    }
}

/// The limit a stopped EN-1, EN-2, EN-3 or EN-5 run reached, by the request
/// member that raises it: a member of [`ModelCheckLimits`], or a run-specific
/// solver or encoding setting.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[implements("FR-127-AC-19")]
pub enum ModelCheckLimit {
    /// `ModelCheckLimits::limits.max_states`.
    MaxStates,
    /// `ModelCheckLimits::limits.max_transitions`.
    MaxTransitions,
    /// `ModelCheckLimits::max_automaton_states`.
    MaxAutomatonStates,
    /// FR-126: resident frontier/seen-set memory ceiling.
    SpillMemoryBytes,
    /// EN-5's product bound `max_states` (FR-203), read from the exact
    /// run's `ModelCheckLimits::limits.max_states`: limit name `max_states`,
    /// setting `exact_prob.max_states`.
    ExactProbMaxStates,
    /// EN-5's product bound `max_transitions`, read from
    /// `ModelCheckLimits::limits.max_transitions`; setting
    /// `exact_prob.max_transitions`.
    ExactProbMaxTransitions,
    /// EN-5's product bound `max_automaton_states`, read from
    /// `ModelCheckLimits::max_automaton_states`; setting
    /// `exact_prob.max_automaton_states`.
    ExactProbMaxAutomatonStates,
    /// EN-5 interval iteration sweeps.
    ExactProbMaxIterations,
    /// EN-5 dyadic refinement precision.
    ExactProbMaxPrecisionBits,
    /// EN-5 exact rational numerator or denominator size.
    ExactProbMaxRationalBits,
    /// EN-5 policy-iteration steps.
    ExactProbMaxPolicyIterations,
    /// EN-5 finite witness path count.
    ExactProbMaxWitnessPaths,
    /// EN-5 region product clock count; setting `exact_prob.max_clocks`.
    ExactProbMaxClocks,
    /// EN-5 region product LCD scale; setting `exact_prob.max_clock_scale`.
    ExactProbMaxClockScale,
    /// EN-5 region product constraint constant; setting
    /// `exact_prob.max_clock_cap`.
    ExactProbMaxClockCap,
    /// The subject's evaluation meter budget.
    EvaluationMeter {
        /// The denied accounting counter.
        counter: LimitKind,
    },
    /// The subject's `ExpansionLimits::max_candidates`.
    MaxCandidates,
    /// FR-250: a hybrid solver's step budget.
    SolverSteps,
    /// FR-315: the maximum solver steps in one SMT query.
    SmtMaxSolverSteps,
    /// FR-315: the maximum solver time in one SMT query.
    SmtMaxSolverTime,
    /// FR-315: maximum constants in one SMT encoding.
    SmtEncodingMaxConstants,
    /// FR-315: maximum applications in one SMT encoding.
    SmtEncodingMaxApplications,
    /// FR-315: maximum monitor atoms in one SMT encoding.
    SmtEncodingMaxMonitorAtoms,
    /// FR-315: maximum monitor states in one SMT encoding.
    SmtEncodingMaxMonitorStates,
    /// FR-315: maximum candidates in one SMT encoding.
    SmtEncodingMaxCandidates,
    /// FR-315: maximum script bytes in one SMT encoding.
    SmtEncodingMaxScriptBytes,
    /// `ModelCheckLimits::witness_samples` (FR-166).
    WitnessSamples,
    /// `ModelCheckLimits::max_walk_steps` (FR-166).
    MaxWalkSteps,
    /// `ModelCheckLimits::max_witness_set` (FR-184).
    MaxWitnessSet,
    /// `ModelCheckLimits::max_relation_tuples` (FR-184).
    MaxRelationTuples,
    /// FR-636's per-channel `temporal.limits.max_messages` bound.
    ProtocolMaxMessages,
    /// FSpec FR-059's recording compensation definition bound.
    CompensationMaxDefinitions,
    /// FSpec FR-059's recording compensation registry bound.
    CompensationMaxRegistrations,
    /// FSpec FR-059's authored compensation causal-order node bound.
    CompensationMaxOrderNodes,
    /// FSpec FR-059's authored compensation causal-order edge bound.
    CompensationMaxOrderEdges,
    /// FSpec FR-059's per-registration compensation-attempt bound.
    CompensationMaxAttempts,
    /// FSpec FR-059's offered protocol-identity byte bound.
    CompensationMaxIdentityBytes,
    /// FR-194: the values a window aggregate of a required clause may hold
    /// (FR-941); setting `monitor.max_window_values`.
    MaxWindowValues,
    /// An EN-4 budget (FR-191, FR-192).
    Statistical(StatisticalLimit),
    /// EN-6's `max_symbolic_states` (FR-239); setting
    /// `zone_check.max_symbolic_states`.
    ZoneMaxSymbolicStates,
    /// EN-6's `max_symbolic_transitions`; setting
    /// `zone_check.max_symbolic_transitions`.
    ZoneMaxSymbolicTransitions,
    /// EN-6's `max_automaton_states`; setting
    /// `zone_check.max_automaton_states`.
    ZoneMaxAutomatonStates,
    /// EN-6's `max_zone_bytes`; setting `zone_check.max_zone_bytes`.
    ZoneMaxZoneBytes,
    /// FSpec FR-418's checker work limit `max_check_work`; setting
    /// `zone_check.max_check_work`.
    ZoneMaxCheckWork,
    /// The retained-byte allowance of one analysis item; setting
    /// `analysis.retained_bytes`.
    AnalysisRetainedBytes,
    /// FSpec FR-415's `max_task_product_work`: product nodes a bounded
    /// task-product search expands; setting `temporal.limits.max_task_product_work`.
    TaskProductWork,
    /// FSpec FR-415's bound on the live clocks of a timed state; setting
    /// `model_check.max_clocks`.
    MaxClocks,
    /// FR-259: canonical model/product identity bytes; setting `identity.input_bytes`.
    IdentityInputBytes,
    /// FR-245: the edges a zone certificate check reads.
    CertificateMaxEdges,
    /// FR-245: the bytes a zone certificate check reads.
    CertificateMaxBytes,
    /// FR-201: working storage reserved while reading certificate JSON.
    CertificateMaxWorkingBytes,
    /// FR-201: the closed profile's maximum representable progress rank.
    CertificateMaxRank,
    /// FSpec FR-483: the value-validity check arm's case budget; limit
    /// `max_cases`, setting `value_check.max_cases`.
    ValueCheckMaxCases,
    /// FSpec FR-483: the operation-contract check arm's case budget; limit
    /// `max_cases`, setting `contract_check.max_cases`.
    ContractCheckMaxCases,
    /// FR-247: EN-7's EDF demand-point budget; setting
    /// `schedule.max_demand_points`.
    ScheduleMaxDemandPoints,
    /// FR-255: the I2 reader's artifact byte ceiling reached by a read-back of the checked package; setting
    /// `i2.input_bytes`.
    I2InputBytes,
    /// FR-255: the I2 reader's node ceiling reached by a read-back of the checked package; setting
    /// `i2.nodes`.
    I2Nodes,
    /// FR-255: the I2 reader's edge ceiling reached by a read-back of the checked package; setting
    /// `i2.edges`.
    I2Edges,
    /// FR-255: the I2 reader's occurrence ceiling reached by a read-back of the checked package; setting
    /// `i2.occurrences`.
    I2Occurrences,
    /// FR-255: the I2 reader's diagnostic ceiling reached by a read-back of the checked package; setting
    /// `i2.diagnostics`.
    I2Diagnostics,
    /// FR-255: the I2 reader's work ceiling reached by a read-back of the checked package; setting
    /// `i2.work_units`.
    I2WorkUnits,
}

impl ModelCheckLimit {
    /// The limit's name, snake_case per FR-255-AC-12
    /// (`^[a-z][a-z0-9_]*$`): the FR-331 member name for a model-check limit,
    /// or the FR-315 solver and encoding setting name.
    #[implements("FSpec-FR-059-AC-11")]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::MaxStates => "max_states",
            Self::ExactProbMaxStates => "max_states",
            Self::MaxTransitions => "max_transitions",
            Self::ExactProbMaxTransitions => "max_transitions",
            Self::MaxAutomatonStates => "max_automaton_states",
            Self::SpillMemoryBytes => "spill_memory_bytes",
            Self::ExactProbMaxAutomatonStates => "max_automaton_states",
            Self::ExactProbMaxIterations => "max_iterations",
            Self::ExactProbMaxPrecisionBits => "max_precision_bits",
            Self::ExactProbMaxRationalBits => "max_rational_bits",
            Self::ExactProbMaxPolicyIterations => "max_policy_iterations",
            Self::ExactProbMaxWitnessPaths => "max_witness_paths",
            Self::ExactProbMaxClocks => "max_clocks",
            Self::ExactProbMaxClockScale => "max_clock_scale",
            Self::ExactProbMaxClockCap => "max_clock_cap",
            Self::EvaluationMeter { counter } => match counter {
                LimitKind::IntegerBits => "integer_bits",
                LimitKind::DecimalDigits => "decimal_digits",
                LimitKind::ScaleExpansion => "scale_expansion",
                LimitKind::TextInputBytes => "text_input_bytes",
                LimitKind::TextScalars => "text_scalars",
                LimitKind::NormalizedScalars => "normalized_scalars",
                LimitKind::UnitEdges => "unit_edges",
                LimitKind::ValueOccurrences => "value_occurrences",
                LimitKind::WorkUnits => "work_units",
                LimitKind::ResultUnits => "result_units",
                LimitKind::ProjectionBytes => "projection_bytes",
                LimitKind::LiveOccurrences => "live_occurrences",
            },
            Self::MaxCandidates => "max_candidates",
            Self::SolverSteps => "max_solver_steps",
            Self::SmtMaxSolverSteps => "max_solver_steps",
            Self::SmtMaxSolverTime => "max_solver_time",
            Self::SmtEncodingMaxConstants => "max_constants",
            Self::SmtEncodingMaxApplications => "max_applications",
            Self::SmtEncodingMaxMonitorAtoms => "max_monitor_atoms",
            Self::SmtEncodingMaxMonitorStates => "max_monitor_states",
            Self::SmtEncodingMaxCandidates => "max_candidates",
            Self::SmtEncodingMaxScriptBytes => "max_script_bytes",
            Self::WitnessSamples => "witness_samples",
            Self::MaxWalkSteps => "max_walk_steps",
            Self::MaxWitnessSet => "max_witness_set",
            Self::MaxRelationTuples => "max_relation_tuples",
            Self::ProtocolMaxMessages => "max_messages",
            Self::CompensationMaxDefinitions => "max_compensation_definitions",
            Self::CompensationMaxRegistrations => "max_compensation_registrations",
            Self::CompensationMaxOrderNodes => "max_compensation_order_nodes",
            Self::CompensationMaxOrderEdges => "max_compensation_order_edges",
            Self::CompensationMaxAttempts => "max_compensation_attempts",
            Self::CompensationMaxIdentityBytes => "max_compensation_identity_bytes",
            Self::MaxWindowValues => "max_window_values",
            Self::Statistical(limit) => limit.as_str(),
            Self::ZoneMaxSymbolicStates => "max_symbolic_states",
            Self::ZoneMaxSymbolicTransitions => "max_symbolic_transitions",
            Self::ZoneMaxAutomatonStates => "max_automaton_states",
            Self::ZoneMaxZoneBytes => "max_zone_bytes",
            Self::ZoneMaxCheckWork => "max_check_work",
            Self::AnalysisRetainedBytes => "retained_bytes",
            Self::TaskProductWork => "max_task_product_work",
            Self::MaxClocks => "max_clocks",
            Self::IdentityInputBytes => "input_bytes",
            Self::CertificateMaxEdges => "max_certificate_edges",
            Self::CertificateMaxBytes => "max_certificate_bytes",
            Self::CertificateMaxWorkingBytes => "max_working_bytes",
            Self::CertificateMaxRank => "max_rank",
            Self::ValueCheckMaxCases | Self::ContractCheckMaxCases => "max_cases",
            Self::ScheduleMaxDemandPoints => "max_demand_points",
            Self::I2InputBytes => "input_bytes",
            Self::I2Nodes => "nodes",
            Self::I2Edges => "edges",
            Self::I2Occurrences => "occurrences",
            Self::I2Diagnostics => "diagnostics",
            Self::I2WorkUnits => "work_units",
        }
    }

    /// The limit a run reports for a reached EN-6 or retained-state
    /// `setting`, or `None` for a setting of another engine or stage.
    #[must_use]
    pub const fn from_setting(setting: fsl_foundation::Setting) -> Option<Self> {
        use fsl_foundation::Setting as S;
        match setting {
            S::ZoneCheckMaxSymbolicStates => Some(Self::ZoneMaxSymbolicStates),
            S::ZoneCheckMaxSymbolicTransitions => Some(Self::ZoneMaxSymbolicTransitions),
            S::ZoneCheckMaxAutomatonStates => Some(Self::ZoneMaxAutomatonStates),
            S::ZoneCheckMaxZoneBytes => Some(Self::ZoneMaxZoneBytes),
            S::ZoneCheckMaxCheckWork => Some(Self::ZoneMaxCheckWork),
            S::AnalysisRetainedBytes => Some(Self::AnalysisRetainedBytes),
            S::I2InputBytes => Some(Self::I2InputBytes),
            S::I2Nodes => Some(Self::I2Nodes),
            S::I2Edges => Some(Self::I2Edges),
            S::I2Occurrences => Some(Self::I2Occurrences),
            S::I2Diagnostics => Some(Self::I2Diagnostics),
            S::I2WorkUnits => Some(Self::I2WorkUnits),
            _ => None,
        }
    }

    /// The request setting name for this limit: `model_check.*`,
    /// `expansion.max_candidates`, solver/encoding settings, `accounting.*`,
    /// `hybrid.max_solver_steps`, `statistical.*`, `exact_prob.*`, or `identity.input_bytes`.
    #[implements("FSpec-FR-059-AC-11")]
    pub fn setting(self) -> &'static str {
        match self {
            Self::MaxStates => "model_check.max_states",
            Self::MaxTransitions => "model_check.max_transitions",
            Self::MaxAutomatonStates => "model_check.max_automaton_states",
            Self::SpillMemoryBytes => "model_check.spill_memory_ceiling_bytes",
            Self::ExactProbMaxStates => "exact_prob.max_states",
            Self::ExactProbMaxTransitions => "exact_prob.max_transitions",
            Self::ExactProbMaxAutomatonStates => "exact_prob.max_automaton_states",
            Self::ExactProbMaxIterations => "exact_prob.max_iterations",
            Self::ExactProbMaxPrecisionBits => "exact_prob.max_precision_bits",
            Self::ExactProbMaxRationalBits => "exact_prob.max_rational_bits",
            Self::ExactProbMaxPolicyIterations => "exact_prob.max_policy_iterations",
            Self::ExactProbMaxWitnessPaths => "exact_prob.max_witness_paths",
            Self::ExactProbMaxClocks => "exact_prob.max_clocks",
            Self::ExactProbMaxClockScale => "exact_prob.max_clock_scale",
            Self::ExactProbMaxClockCap => "exact_prob.max_clock_cap",
            Self::EvaluationMeter { counter } => {
                crate::limits::AccountingLimits::setting_name(counter)
            }
            Self::MaxCandidates => "expansion.max_candidates",
            Self::SolverSteps => "hybrid.max_solver_steps",
            Self::SmtMaxSolverSteps => "smt.max_solver_steps",
            Self::SmtMaxSolverTime => "smt.max_solver_time",
            Self::SmtEncodingMaxConstants => "smt_encoding.max_constants",
            Self::SmtEncodingMaxApplications => "smt_encoding.max_applications",
            Self::SmtEncodingMaxMonitorAtoms => "smt_encoding.max_monitor_atoms",
            Self::SmtEncodingMaxMonitorStates => "smt_encoding.max_monitor_states",
            Self::SmtEncodingMaxCandidates => "smt_encoding.max_candidates",
            Self::SmtEncodingMaxScriptBytes => "smt_encoding.max_script_bytes",
            Self::WitnessSamples => "model_check.witness_samples",
            Self::MaxWalkSteps => "model_check.max_walk_steps",
            Self::MaxWitnessSet => "model_check.max_witness_set",
            Self::MaxRelationTuples => "model_check.max_relation_tuples",
            Self::ProtocolMaxMessages => "temporal.limits.max_messages",
            Self::CompensationMaxDefinitions => "conformance.max_compensation_definitions",
            Self::CompensationMaxRegistrations => "conformance.max_compensation_registrations",
            Self::CompensationMaxOrderNodes => "conformance.max_compensation_order_nodes",
            Self::CompensationMaxOrderEdges => "conformance.max_compensation_order_edges",
            Self::CompensationMaxAttempts => "conformance.max_compensation_attempts",
            Self::CompensationMaxIdentityBytes => "conformance.max_compensation_identity_bytes",
            Self::MaxWindowValues => "monitor.max_window_values",
            Self::Statistical(limit) => limit.setting(),
            Self::ZoneMaxSymbolicStates => "zone_check.max_symbolic_states",
            Self::ZoneMaxSymbolicTransitions => "zone_check.max_symbolic_transitions",
            Self::ZoneMaxAutomatonStates => "zone_check.max_automaton_states",
            Self::ZoneMaxZoneBytes => "zone_check.max_zone_bytes",
            Self::ZoneMaxCheckWork => "zone_check.max_check_work",
            Self::AnalysisRetainedBytes => "analysis.retained_bytes",
            Self::TaskProductWork => "temporal.limits.max_task_product_work",
            Self::MaxClocks => "model_check.max_clocks",
            Self::IdentityInputBytes => "identity.input_bytes",
            Self::CertificateMaxEdges => "certificate_check.max_certificate_edges",
            Self::CertificateMaxBytes => "certificate_check.max_certificate_bytes",
            Self::CertificateMaxWorkingBytes => "certificate_check.max_working_bytes",
            Self::CertificateMaxRank => "certificate_check.max_rank",
            Self::ValueCheckMaxCases => "value_check.max_cases",
            Self::ContractCheckMaxCases => "contract_check.max_cases",
            Self::ScheduleMaxDemandPoints => "schedule.max_demand_points",
            Self::I2InputBytes => "i2.input_bytes",
            Self::I2Nodes => "i2.nodes",
            Self::I2Edges => "i2.edges",
            Self::I2Occurrences => "i2.occurrences",
            Self::I2Diagnostics => "i2.diagnostics",
            Self::I2WorkUnits => "i2.work_units",
        }
    }
}

/// The configured bound for one evaluation counter.
pub fn meter_bound(limits: &ScalarLimits, counter: LimitKind) -> u64 {
    match counter {
        LimitKind::IntegerBits => limits.integer_bits,
        LimitKind::DecimalDigits => limits.decimal_digits,
        LimitKind::ScaleExpansion => limits.scale_expansion,
        LimitKind::TextInputBytes => limits.text_input_bytes,
        LimitKind::TextScalars => limits.text_scalars,
        LimitKind::NormalizedScalars => limits.normalized_scalars,
        LimitKind::UnitEdges => limits.unit_edges,
        LimitKind::ValueOccurrences => limits.value_occurrences,
        LimitKind::WorkUnits => limits.work_units,
        LimitKind::ResultUnits => limits.result_units,
        LimitKind::ProjectionBytes => limits.projection_bytes,
        // The live-occurrence cap is session-level and is not in ScalarLimits.
        LimitKind::LiveOccurrences => 1_048_576,
    }
}

/// A limit a run reached and the value it was set to.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ReachedLimit {
    /// The limit.
    pub limit: ModelCheckLimit,
    /// Its value in the run.
    pub value: u64,
}

impl ReachedLimit {
    /// Read a closed native limit/setting pair through the existing limit owner.
    /// The value remains the original configured allowance, including zero.
    #[implements("FR-630-AC-14")]
    pub fn from_wire(name: &str, setting: &str, value: u64) -> Option<Self> {
        use filament_exact::LimitKind;
        [
            ModelCheckLimit::MaxStates,
            ModelCheckLimit::MaxTransitions,
            ModelCheckLimit::MaxAutomatonStates,
            ModelCheckLimit::SpillMemoryBytes,
            ModelCheckLimit::ExactProbMaxStates,
            ModelCheckLimit::ExactProbMaxTransitions,
            ModelCheckLimit::ExactProbMaxAutomatonStates,
            ModelCheckLimit::ExactProbMaxIterations,
            ModelCheckLimit::ExactProbMaxPrecisionBits,
            ModelCheckLimit::ExactProbMaxRationalBits,
            ModelCheckLimit::ExactProbMaxPolicyIterations,
            ModelCheckLimit::ExactProbMaxWitnessPaths,
            ModelCheckLimit::ExactProbMaxClocks,
            ModelCheckLimit::ExactProbMaxClockScale,
            ModelCheckLimit::ExactProbMaxClockCap,
            ModelCheckLimit::MaxCandidates,
            ModelCheckLimit::SolverSteps,
            ModelCheckLimit::SmtMaxSolverSteps,
            ModelCheckLimit::SmtMaxSolverTime,
            ModelCheckLimit::SmtEncodingMaxConstants,
            ModelCheckLimit::SmtEncodingMaxApplications,
            ModelCheckLimit::SmtEncodingMaxMonitorAtoms,
            ModelCheckLimit::SmtEncodingMaxMonitorStates,
            ModelCheckLimit::SmtEncodingMaxCandidates,
            ModelCheckLimit::SmtEncodingMaxScriptBytes,
            ModelCheckLimit::WitnessSamples,
            ModelCheckLimit::MaxWalkSteps,
            ModelCheckLimit::MaxWitnessSet,
            ModelCheckLimit::MaxRelationTuples,
            ModelCheckLimit::ProtocolMaxMessages,
            ModelCheckLimit::CompensationMaxDefinitions,
            ModelCheckLimit::CompensationMaxRegistrations,
            ModelCheckLimit::CompensationMaxOrderNodes,
            ModelCheckLimit::CompensationMaxOrderEdges,
            ModelCheckLimit::CompensationMaxAttempts,
            ModelCheckLimit::CompensationMaxIdentityBytes,
            ModelCheckLimit::MaxWindowValues,
            ModelCheckLimit::ZoneMaxSymbolicStates,
            ModelCheckLimit::ZoneMaxSymbolicTransitions,
            ModelCheckLimit::ZoneMaxAutomatonStates,
            ModelCheckLimit::ZoneMaxZoneBytes,
            ModelCheckLimit::ZoneMaxCheckWork,
            ModelCheckLimit::AnalysisRetainedBytes,
            ModelCheckLimit::TaskProductWork,
            ModelCheckLimit::MaxClocks,
            ModelCheckLimit::IdentityInputBytes,
            ModelCheckLimit::CertificateMaxEdges,
            ModelCheckLimit::CertificateMaxBytes,
            ModelCheckLimit::CertificateMaxWorkingBytes,
            ModelCheckLimit::CertificateMaxRank,
            ModelCheckLimit::ValueCheckMaxCases,
            ModelCheckLimit::ContractCheckMaxCases,
            ModelCheckLimit::ScheduleMaxDemandPoints,
            ModelCheckLimit::I2InputBytes,
            ModelCheckLimit::I2Nodes,
            ModelCheckLimit::I2Edges,
            ModelCheckLimit::I2Occurrences,
            ModelCheckLimit::I2Diagnostics,
            ModelCheckLimit::I2WorkUnits,
            ModelCheckLimit::Statistical(
                crate::limits::statistical_limits::StatisticalLimit::MaxSamples,
            ),
            ModelCheckLimit::Statistical(
                crate::limits::statistical_limits::StatisticalLimit::MaxDraws,
            ),
            ModelCheckLimit::Statistical(
                crate::limits::statistical_limits::StatisticalLimit::MaxCycleSteps,
            ),
            ModelCheckLimit::Statistical(
                crate::limits::statistical_limits::StatisticalLimit::MaxSampleSteps { value },
            ),
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::IntegerBits,
            },
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::DecimalDigits,
            },
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::ScaleExpansion,
            },
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::TextInputBytes,
            },
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::TextScalars,
            },
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::NormalizedScalars,
            },
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::UnitEdges,
            },
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::ValueOccurrences,
            },
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::WorkUnits,
            },
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::ResultUnits,
            },
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::ProjectionBytes,
            },
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::LiveOccurrences,
            },
        ]
        .into_iter()
        .find(|limit| limit.as_str() == name && limit.setting() == setting)
        .map(|limit| Self { limit, value })
    }
}

#[cfg(test)]
mod tests {
    use crate::limits::statistical_limits::StatisticalLimit;
    use crate::model_check::limits::{ExactProbLimits, ModelCheckLimit};
    use filament_exact::LimitKind;
    use ix_trace_rs::trace;

    #[test]
    fn exact_prob_product_bounds_pair_a_snake_case_limit_with_an_exact_prob_setting() {
        let rows = [
            (
                ModelCheckLimit::ExactProbMaxStates,
                "max_states",
                "exact_prob.max_states",
                ModelCheckLimit::MaxStates,
            ),
            (
                ModelCheckLimit::ExactProbMaxTransitions,
                "max_transitions",
                "exact_prob.max_transitions",
                ModelCheckLimit::MaxTransitions,
            ),
            (
                ModelCheckLimit::ExactProbMaxAutomatonStates,
                "max_automaton_states",
                "exact_prob.max_automaton_states",
                ModelCheckLimit::MaxAutomatonStates,
            ),
        ];
        for (exact, name, setting, model) in rows {
            assert_eq!((exact.as_str(), exact.setting()), (name, setting));
            assert_ne!(exact.setting(), model.setting());
        }
    }

    #[trace("TC-638", "FR-203-AC-2")]
    #[test]
    fn exact_prob_limits_have_the_published_defaults() {
        let limits = ExactProbLimits::default();
        assert_eq!(limits.max_iterations, 1_000_000);
        assert_eq!(limits.precision_bits, 64);
        assert_eq!(limits.max_precision_bits, 4_096);
        assert_eq!(limits.max_rational_bits, 65_536);
        assert_eq!(limits.max_policy_iterations, 10_000);
        assert_eq!(limits.max_witness_paths, 1_024);
        assert_eq!(
            limits.model.used().map(|(limit, _)| limit),
            [
                ModelCheckLimit::MaxStates,
                ModelCheckLimit::MaxTransitions,
                ModelCheckLimit::MaxAutomatonStates,
            ]
        );
        assert_eq!(limits.value_of(super::ExactProbLimit::Time), None);
        assert_eq!(
            limits.value_of(super::ExactProbLimit::MaxStates),
            Some(u64::try_from(limits.model.limits.max_states).unwrap_or(u64::MAX))
        );
        assert_eq!(
            limits.value_of(super::ExactProbLimit::MaxTransitions),
            Some(u64::try_from(limits.model.limits.max_transitions).unwrap_or(u64::MAX))
        );
        assert_eq!(
            limits.value_of(super::ExactProbLimit::MaxAutomatonStates),
            Some(limits.model.max_automaton_states)
        );
        assert_eq!(
            limits.value_of(super::ExactProbLimit::MaxIterations),
            Some(limits.max_iterations)
        );
        assert_eq!(
            limits.value_of(super::ExactProbLimit::MaxPrecisionBits),
            Some(u64::from(limits.max_precision_bits))
        );
        assert_eq!(
            limits.value_of(super::ExactProbLimit::MaxRationalBits),
            Some(limits.max_rational_bits)
        );
        assert_eq!(
            limits.value_of(super::ExactProbLimit::MaxPolicyIterations),
            Some(limits.max_policy_iterations)
        );
    }

    #[trace("TC-521", "FR-126-AC-19")]
    #[test]
    fn evaluation_meter_stop_names_the_accounting_setting() {
        assert_eq!(
            ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::WorkUnits
            }
            .setting(),
            "accounting.work_units"
        );
        assert_eq!(
            ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::IntegerBits
            }
            .as_str(),
            "integer_bits"
        );
        assert_eq!(
            ModelCheckLimit::MaxCandidates.setting(),
            "expansion.max_candidates"
        );
    }

    /// The literal FR-255 (limit name, setting name) row of a limit. The
    /// match is exhaustive with no wildcard arm, so a new variant, meter or
    /// statistical budget fails to compile until it has a row here.
    fn row(limit: ModelCheckLimit) -> (&'static str, &'static str) {
        match limit {
            ModelCheckLimit::MaxStates => ("max_states", "model_check.max_states"),
            ModelCheckLimit::MaxTransitions => ("max_transitions", "model_check.max_transitions"),
            ModelCheckLimit::MaxAutomatonStates => {
                ("max_automaton_states", "model_check.max_automaton_states")
            }
            ModelCheckLimit::SpillMemoryBytes => (
                "spill_memory_bytes",
                "model_check.spill_memory_ceiling_bytes",
            ),
            ModelCheckLimit::ExactProbMaxStates => ("max_states", "exact_prob.max_states"),
            ModelCheckLimit::ExactProbMaxTransitions => {
                ("max_transitions", "exact_prob.max_transitions")
            }
            ModelCheckLimit::ExactProbMaxAutomatonStates => {
                ("max_automaton_states", "exact_prob.max_automaton_states")
            }
            ModelCheckLimit::ExactProbMaxIterations => {
                ("max_iterations", "exact_prob.max_iterations")
            }
            ModelCheckLimit::ExactProbMaxPrecisionBits => {
                ("max_precision_bits", "exact_prob.max_precision_bits")
            }
            ModelCheckLimit::ExactProbMaxRationalBits => {
                ("max_rational_bits", "exact_prob.max_rational_bits")
            }
            ModelCheckLimit::ExactProbMaxPolicyIterations => {
                ("max_policy_iterations", "exact_prob.max_policy_iterations")
            }
            ModelCheckLimit::ExactProbMaxWitnessPaths => {
                ("max_witness_paths", "exact_prob.max_witness_paths")
            }
            ModelCheckLimit::ExactProbMaxClocks => ("max_clocks", "exact_prob.max_clocks"),
            ModelCheckLimit::ExactProbMaxClockScale => {
                ("max_clock_scale", "exact_prob.max_clock_scale")
            }
            ModelCheckLimit::ExactProbMaxClockCap => ("max_clock_cap", "exact_prob.max_clock_cap"),
            ModelCheckLimit::EvaluationMeter { counter } => match counter {
                LimitKind::IntegerBits => ("integer_bits", "accounting.integer_bits"),
                LimitKind::DecimalDigits => ("decimal_digits", "accounting.decimal_digits"),
                LimitKind::ScaleExpansion => ("scale_expansion", "accounting.scale_expansion"),
                LimitKind::TextInputBytes => ("text_input_bytes", "accounting.text_input_bytes"),
                LimitKind::TextScalars => ("text_scalars", "accounting.text_scalars"),
                LimitKind::NormalizedScalars => {
                    ("normalized_scalars", "accounting.normalized_scalars")
                }
                LimitKind::UnitEdges => ("unit_edges", "accounting.unit_edges"),
                LimitKind::ValueOccurrences => {
                    ("value_occurrences", "accounting.value_occurrences")
                }
                LimitKind::WorkUnits => ("work_units", "accounting.work_units"),
                LimitKind::ResultUnits => ("result_units", "accounting.result_units"),
                LimitKind::ProjectionBytes => ("projection_bytes", "accounting.projection_bytes"),
                LimitKind::LiveOccurrences => ("live_occurrences", "evaluation.live_occurrences"),
            },
            ModelCheckLimit::MaxCandidates => ("max_candidates", "expansion.max_candidates"),
            ModelCheckLimit::ValueCheckMaxCases => ("max_cases", "value_check.max_cases"),
            ModelCheckLimit::ContractCheckMaxCases => ("max_cases", "contract_check.max_cases"),
            ModelCheckLimit::ScheduleMaxDemandPoints => {
                ("max_demand_points", "schedule.max_demand_points")
            }
            ModelCheckLimit::I2InputBytes => ("input_bytes", "i2.input_bytes"),
            ModelCheckLimit::I2Nodes => ("nodes", "i2.nodes"),
            ModelCheckLimit::I2Edges => ("edges", "i2.edges"),
            ModelCheckLimit::I2Occurrences => ("occurrences", "i2.occurrences"),
            ModelCheckLimit::I2Diagnostics => ("diagnostics", "i2.diagnostics"),
            ModelCheckLimit::I2WorkUnits => ("work_units", "i2.work_units"),
            ModelCheckLimit::SolverSteps => ("max_solver_steps", "hybrid.max_solver_steps"),
            ModelCheckLimit::SmtMaxSolverSteps => ("max_solver_steps", "smt.max_solver_steps"),
            ModelCheckLimit::SmtMaxSolverTime => ("max_solver_time", "smt.max_solver_time"),
            ModelCheckLimit::SmtEncodingMaxConstants => {
                ("max_constants", "smt_encoding.max_constants")
            }
            ModelCheckLimit::SmtEncodingMaxApplications => {
                ("max_applications", "smt_encoding.max_applications")
            }
            ModelCheckLimit::SmtEncodingMaxMonitorAtoms => {
                ("max_monitor_atoms", "smt_encoding.max_monitor_atoms")
            }
            ModelCheckLimit::SmtEncodingMaxMonitorStates => {
                ("max_monitor_states", "smt_encoding.max_monitor_states")
            }
            ModelCheckLimit::SmtEncodingMaxCandidates => {
                ("max_candidates", "smt_encoding.max_candidates")
            }
            ModelCheckLimit::SmtEncodingMaxScriptBytes => {
                ("max_script_bytes", "smt_encoding.max_script_bytes")
            }
            ModelCheckLimit::WitnessSamples => ("witness_samples", "model_check.witness_samples"),
            ModelCheckLimit::MaxWalkSteps => ("max_walk_steps", "model_check.max_walk_steps"),
            ModelCheckLimit::MaxWitnessSet => ("max_witness_set", "model_check.max_witness_set"),
            ModelCheckLimit::MaxRelationTuples => {
                ("max_relation_tuples", "model_check.max_relation_tuples")
            }
            ModelCheckLimit::ProtocolMaxMessages => {
                ("max_messages", "temporal.limits.max_messages")
            }
            ModelCheckLimit::CompensationMaxDefinitions => (
                "max_compensation_definitions",
                "conformance.max_compensation_definitions",
            ),
            ModelCheckLimit::CompensationMaxRegistrations => (
                "max_compensation_registrations",
                "conformance.max_compensation_registrations",
            ),
            ModelCheckLimit::CompensationMaxOrderNodes => (
                "max_compensation_order_nodes",
                "conformance.max_compensation_order_nodes",
            ),
            ModelCheckLimit::CompensationMaxOrderEdges => (
                "max_compensation_order_edges",
                "conformance.max_compensation_order_edges",
            ),
            ModelCheckLimit::CompensationMaxAttempts => (
                "max_compensation_attempts",
                "conformance.max_compensation_attempts",
            ),
            ModelCheckLimit::CompensationMaxIdentityBytes => (
                "max_compensation_identity_bytes",
                "conformance.max_compensation_identity_bytes",
            ),
            ModelCheckLimit::MaxWindowValues => ("max_window_values", "monitor.max_window_values"),
            ModelCheckLimit::Statistical(budget) => match budget {
                StatisticalLimit::MaxSamples => ("max_samples", "statistical.max_samples"),
                StatisticalLimit::MaxDraws => ("max_draws", "statistical.max_draws"),
                StatisticalLimit::MaxCycleSteps => {
                    ("max_cycle_steps", "statistical.max_cycle_steps")
                }
                StatisticalLimit::MaxSampleSteps { .. } => {
                    ("max_sample_steps", "statistical.max_sample_steps")
                }
            },
            ModelCheckLimit::ZoneMaxSymbolicStates => {
                ("max_symbolic_states", "zone_check.max_symbolic_states")
            }
            ModelCheckLimit::ZoneMaxSymbolicTransitions => (
                "max_symbolic_transitions",
                "zone_check.max_symbolic_transitions",
            ),
            ModelCheckLimit::ZoneMaxAutomatonStates => {
                ("max_automaton_states", "zone_check.max_automaton_states")
            }
            ModelCheckLimit::ZoneMaxZoneBytes => ("max_zone_bytes", "zone_check.max_zone_bytes"),
            ModelCheckLimit::ZoneMaxCheckWork => ("max_check_work", "zone_check.max_check_work"),
            ModelCheckLimit::AnalysisRetainedBytes => ("retained_bytes", "analysis.retained_bytes"),
            ModelCheckLimit::TaskProductWork => (
                "max_task_product_work",
                "temporal.limits.max_task_product_work",
            ),
            ModelCheckLimit::MaxClocks => ("max_clocks", "model_check.max_clocks"),
            ModelCheckLimit::IdentityInputBytes => ("input_bytes", "identity.input_bytes"),
            ModelCheckLimit::CertificateMaxEdges => (
                "max_certificate_edges",
                "certificate_check.max_certificate_edges",
            ),
            ModelCheckLimit::CertificateMaxBytes => (
                "max_certificate_bytes",
                "certificate_check.max_certificate_bytes",
            ),
            ModelCheckLimit::CertificateMaxWorkingBytes => {
                ("max_working_bytes", "certificate_check.max_working_bytes")
            }
            ModelCheckLimit::CertificateMaxRank => ("max_rank", "certificate_check.max_rank"),
        }
    }

    /// Every limit, one instance per variant, meter and statistical budget.
    fn every_limit() -> Vec<ModelCheckLimit> {
        let mut all = vec![
            ModelCheckLimit::CompensationMaxDefinitions,
            ModelCheckLimit::CompensationMaxRegistrations,
            ModelCheckLimit::CompensationMaxOrderNodes,
            ModelCheckLimit::CompensationMaxOrderEdges,
            ModelCheckLimit::CompensationMaxAttempts,
            ModelCheckLimit::CompensationMaxIdentityBytes,
            ModelCheckLimit::MaxStates,
            ModelCheckLimit::MaxTransitions,
            ModelCheckLimit::MaxAutomatonStates,
            ModelCheckLimit::SpillMemoryBytes,
            ModelCheckLimit::ExactProbMaxStates,
            ModelCheckLimit::ExactProbMaxTransitions,
            ModelCheckLimit::ExactProbMaxAutomatonStates,
            ModelCheckLimit::ExactProbMaxIterations,
            ModelCheckLimit::ExactProbMaxPrecisionBits,
            ModelCheckLimit::ExactProbMaxRationalBits,
            ModelCheckLimit::ExactProbMaxPolicyIterations,
            ModelCheckLimit::ExactProbMaxWitnessPaths,
            ModelCheckLimit::ExactProbMaxClocks,
            ModelCheckLimit::ExactProbMaxClockScale,
            ModelCheckLimit::ExactProbMaxClockCap,
            ModelCheckLimit::MaxCandidates,
            ModelCheckLimit::ValueCheckMaxCases,
            ModelCheckLimit::ContractCheckMaxCases,
            ModelCheckLimit::SolverSteps,
            ModelCheckLimit::SmtMaxSolverSteps,
            ModelCheckLimit::SmtMaxSolverTime,
            ModelCheckLimit::SmtEncodingMaxConstants,
            ModelCheckLimit::SmtEncodingMaxApplications,
            ModelCheckLimit::SmtEncodingMaxMonitorAtoms,
            ModelCheckLimit::SmtEncodingMaxMonitorStates,
            ModelCheckLimit::SmtEncodingMaxCandidates,
            ModelCheckLimit::SmtEncodingMaxScriptBytes,
            ModelCheckLimit::WitnessSamples,
            ModelCheckLimit::MaxWalkSteps,
            ModelCheckLimit::MaxWitnessSet,
            ModelCheckLimit::MaxRelationTuples,
            ModelCheckLimit::ProtocolMaxMessages,
            ModelCheckLimit::CompensationMaxDefinitions,
            ModelCheckLimit::CompensationMaxRegistrations,
            ModelCheckLimit::CompensationMaxOrderNodes,
            ModelCheckLimit::CompensationMaxOrderEdges,
            ModelCheckLimit::CompensationMaxAttempts,
            ModelCheckLimit::CompensationMaxIdentityBytes,
            ModelCheckLimit::MaxWindowValues,
            ModelCheckLimit::ScheduleMaxDemandPoints,
            ModelCheckLimit::I2InputBytes,
            ModelCheckLimit::I2Nodes,
            ModelCheckLimit::I2Edges,
            ModelCheckLimit::I2Occurrences,
            ModelCheckLimit::I2Diagnostics,
            ModelCheckLimit::I2WorkUnits,
            ModelCheckLimit::Statistical(StatisticalLimit::MaxSamples),
            ModelCheckLimit::Statistical(StatisticalLimit::MaxDraws),
            ModelCheckLimit::Statistical(StatisticalLimit::MaxCycleSteps),
            ModelCheckLimit::Statistical(StatisticalLimit::MaxSampleSteps { value: 1 }),
            ModelCheckLimit::ZoneMaxSymbolicStates,
            ModelCheckLimit::ZoneMaxSymbolicTransitions,
            ModelCheckLimit::ZoneMaxAutomatonStates,
            ModelCheckLimit::ZoneMaxZoneBytes,
            ModelCheckLimit::ZoneMaxCheckWork,
            ModelCheckLimit::AnalysisRetainedBytes,
            ModelCheckLimit::TaskProductWork,
            ModelCheckLimit::MaxClocks,
            ModelCheckLimit::IdentityInputBytes,
            ModelCheckLimit::CertificateMaxEdges,
            ModelCheckLimit::CertificateMaxBytes,
            ModelCheckLimit::CertificateMaxWorkingBytes,
            ModelCheckLimit::CertificateMaxRank,
        ];
        all.extend(
            [
                LimitKind::IntegerBits,
                LimitKind::DecimalDigits,
                LimitKind::ScaleExpansion,
                LimitKind::TextInputBytes,
                LimitKind::TextScalars,
                LimitKind::NormalizedScalars,
                LimitKind::UnitEdges,
                LimitKind::ValueOccurrences,
                LimitKind::WorkUnits,
                LimitKind::ResultUnits,
                LimitKind::ProjectionBytes,
                LimitKind::LiveOccurrences,
            ]
            .map(|counter| ModelCheckLimit::EvaluationMeter { counter }),
        );
        all
    }

    /// FR-255-AC-12: every limit name matches `^[a-z][a-z0-9_]*$` and each
    /// limit pairs with its engine-table (limit name, setting name) row.
    #[trace("TC-1161", "FR-255-AC-12")]
    #[test]
    fn every_limit_spells_its_name_in_snake_case() {
        for limit in every_limit() {
            let (name, setting) = row(limit);
            assert_eq!((limit.as_str(), limit.setting()), (name, setting));
            assert_eq!(
                super::ReachedLimit::from_wire(name, setting, 1),
                Some(super::ReachedLimit { limit, value: 1 })
            );
            assert!(
                name.starts_with(|c: char| c.is_ascii_lowercase())
                    && name
                        .chars()
                        .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_'),
                "{name} must match ^[a-z][a-z0-9_]*$"
            );
        }
    }
}

/// Caller-owned byte and working-storage ceilings for certificate transport.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProbabilityDocumentIoLimits {
    /// Maximum canonical certificate document bytes.
    pub bytes: u64,
    /// Maximum working bytes admitted by the canonical writer or reader.
    pub storage_bytes: u64,
}

impl Default for ProbabilityDocumentIoLimits {
    fn default() -> Self {
        let bytes = crate::limits::CertificateCheckLimits::default().max_certificate_bytes;
        Self {
            bytes,
            storage_bytes: bytes,
        }
    }
}
