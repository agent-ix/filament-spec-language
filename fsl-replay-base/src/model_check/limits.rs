// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126 (ADR-018 IV-6, LA-5): EN-1's run limits and the limit a stopped
//! run names.

use crate::result::terminal_data::ModelCheckLimit;
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord};
use ix_trace_rs::implements;

/// Product fixed Verus `--rlimit` value, recorded in linked evidence.
pub const VERUS_SOLVER_RLIMIT: u64 = 10;

use crate::limits::model_check_limits::ModelCheckLimits;

/// FR-166's published default seed, which a request that names none runs
/// under (FSpec FR-392, ADR-022 QS-7).
pub const DEFAULT_WITNESS_SEED: u64 = 0;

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
            Self::MaxCandidates => "max_candidates",
            Self::SolverSteps => "max_solver_steps",
            Self::SmtMaxSolverSteps => "max_solver_steps",
            Self::VerusSolverResource => "solver_rlimit",
            Self::VerusMemory | Self::KaniMemory => "memory_bytes",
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
            Self::TaskProductMaxSteps => "max_steps",
            Self::AnalysisRetainedBytes => "retained_bytes",
            Self::StorageCheckerBytes => "checker_bytes",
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
            S::TaskProductMaxWork => Some(Self::TaskProductMaxSteps),
            S::AnalysisRetainedBytes => Some(Self::AnalysisRetainedBytes),
            S::StorageCheckerBytes => Some(Self::StorageCheckerBytes),
            S::I2InputBytes => Some(Self::I2InputBytes),
            S::I2Nodes => Some(Self::I2Nodes),
            S::I2Edges => Some(Self::I2Edges),
            S::I2Occurrences => Some(Self::I2Occurrences),
            S::I2Diagnostics => Some(Self::I2Diagnostics),
            _ => None,
        }
    }

    /// The request setting name for this limit: `model_check.*`,
    /// `expansion.max_candidates`, solver/encoding settings, `accounting.*`,
    /// `hybrid.max_solver_steps`, `statistical.*`, `exact_prob.*`, or `identity.input_bytes`.
    #[implements("FSpec-FR-059-AC-11")]
    #[implements("FR-255-AC-12")]
    pub fn setting(self) -> &'static str {
        match self {
            Self::MaxStates => "model_check.max_states",
            Self::MaxTransitions => "model_check.max_transitions",
            Self::MaxAutomatonStates => "model_check.max_automaton_states",
            Self::SpillMemoryBytes => {
                fsl_foundation::Setting::ModelCheckSpillMemoryCeilingBytes.name()
            }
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
            Self::MaxCandidates => "expansion.max_candidates",
            Self::SolverSteps => "hybrid.max_solver_steps",
            Self::SmtMaxSolverSteps => "smt.max_solver_steps",
            Self::VerusSolverResource => "product.verus.solver_rlimit",
            Self::VerusMemory => "verus.memory_bytes",
            Self::KaniMemory => "kani.memory_bytes",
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
            Self::TaskProductMaxSteps => "task_product.max_steps",
            Self::AnalysisRetainedBytes => "analysis.retained_bytes",
            Self::StorageCheckerBytes => "storage.checker_bytes",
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
        }
    }
}

impl ModelCheckLimit {
    /// Build FR-286's common record from a closed model-check limit. Callers
    /// pass the actual refused size/count when its producer retained it.
    #[implements("FR-630-AC-14")]
    pub fn stop_record(self, bound: u64, needed: Option<StopNeeded>) -> StopRecord {
        let cause = match self {
            Self::SpillMemoryBytes
            | Self::VerusMemory
            | Self::KaniMemory
            | Self::CertificateMaxBytes
            | Self::CertificateMaxWorkingBytes
            | Self::AnalysisRetainedBytes => StopCause::StorageLimit,
            Self::IdentityInputBytes | Self::I2InputBytes => StopCause::InputLimit,
            _ => StopCause::SearchLimit,
        };
        StopRecord {
            cause,
            setting: Some(self.setting()),
            bound: Some(bound),
            needed,
            location: None,
            call_stack: Vec::new(),
            position: None,
            steps: None,
        }
    }

    /// The model-check limit and configured allowance `record` names, the
    /// pair a replay row writes. `None` for a stop at no such limit.
    pub fn reached(record: &StopRecord) -> Option<(Self, u64)> {
        Some((Self::from_setting_name(record.setting?)?, record.bound?))
    }

    /// Resolve a wire limit/setting pair against the closed engine table.
    pub fn from_wire(name: &str, setting: &str) -> Option<Self> {
        Self::from_setting_name(setting).filter(|limit| limit.as_str() == name)
    }

    /// The limit a native state search reports for this setting.
    #[implements("FR-621-AC-34")]
    pub fn native_search_limit(setting: &str) -> Option<Self> {
        [
            Self::ValueCheckMaxCases,
            Self::MaxStates,
            Self::MaxTransitions,
            Self::MaxAutomatonStates,
            Self::SpillMemoryBytes,
        ]
        .into_iter()
        .find(|limit| setting == limit.setting())
    }

    /// The limit a request's `setting` name raises.
    pub fn from_setting_name(setting: &str) -> Option<Self> {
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
            ModelCheckLimit::VerusSolverResource,
            ModelCheckLimit::VerusMemory,
            ModelCheckLimit::KaniMemory,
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
            ModelCheckLimit::TaskProductMaxSteps,
            ModelCheckLimit::AnalysisRetainedBytes,
            ModelCheckLimit::StorageCheckerBytes,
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
                crate::limits::statistical_limits::StatisticalLimit::MaxSampleSteps { value: 0 },
            ),
        ]
        .into_iter()
        .find(|limit| limit.setting() == setting)
    }
}

#[cfg(test)]
mod tests {
    use crate::limits::model_check_limits::{ExactProbLimit, ExactProbLimits};
    use crate::limits::statistical_limits::StatisticalLimit;
    use crate::result::terminal_data::ModelCheckLimit;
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
        assert_eq!(limits.max_state_edge_visits, 1_000_000_000);
        assert_eq!(
            limits.value_of(ExactProbLimit::MaxStateEdgeVisits),
            Some(limits.max_state_edge_visits)
        );
        assert_eq!(
            limits.model.used().map(|(limit, _)| limit),
            [
                ModelCheckLimit::MaxStates,
                ModelCheckLimit::MaxTransitions,
                ModelCheckLimit::MaxAutomatonStates,
            ]
        );
        assert_eq!(limits.value_of(ExactProbLimit::Time), None);
        assert_eq!(
            limits.value_of(ExactProbLimit::MaxStates),
            Some(u64::try_from(limits.model.limits.max_states).unwrap_or(u64::MAX))
        );
        assert_eq!(
            limits.value_of(ExactProbLimit::MaxTransitions),
            Some(u64::try_from(limits.model.limits.max_transitions).unwrap_or(u64::MAX))
        );
        assert_eq!(
            limits.value_of(ExactProbLimit::MaxAutomatonStates),
            Some(limits.model.max_automaton_states)
        );
        assert_eq!(
            limits.value_of(ExactProbLimit::MaxIterations),
            Some(limits.max_iterations)
        );
        assert_eq!(
            limits.value_of(ExactProbLimit::MaxPrecisionBits),
            Some(u64::from(limits.max_precision_bits))
        );
        assert_eq!(
            limits.value_of(ExactProbLimit::MaxRationalBits),
            Some(limits.max_rational_bits)
        );
        assert_eq!(
            limits.value_of(ExactProbLimit::MaxPolicyIterations),
            Some(limits.max_policy_iterations)
        );
    }

    #[trace("TC-521", "FR-126-AC-19")]
    #[test]
    fn candidate_stop_names_the_expansion_setting() {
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
            ModelCheckLimit::TaskProductMaxSteps => ("max_steps", "task_product.max_steps"),
            ModelCheckLimit::AnalysisRetainedBytes => ("retained_bytes", "analysis.retained_bytes"),
            ModelCheckLimit::StorageCheckerBytes => ("checker_bytes", "storage.checker_bytes"),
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
        let all = vec![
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
            ModelCheckLimit::Statistical(StatisticalLimit::MaxSamples),
            ModelCheckLimit::Statistical(StatisticalLimit::MaxDraws),
            ModelCheckLimit::Statistical(StatisticalLimit::MaxCycleSteps),
            ModelCheckLimit::Statistical(StatisticalLimit::MaxSampleSteps { value: 0 }),
            ModelCheckLimit::ZoneMaxSymbolicStates,
            ModelCheckLimit::ZoneMaxSymbolicTransitions,
            ModelCheckLimit::ZoneMaxAutomatonStates,
            ModelCheckLimit::ZoneMaxZoneBytes,
            ModelCheckLimit::ZoneMaxCheckWork,
            ModelCheckLimit::TaskProductMaxSteps,
            ModelCheckLimit::AnalysisRetainedBytes,
            ModelCheckLimit::StorageCheckerBytes,
            ModelCheckLimit::MaxClocks,
            ModelCheckLimit::IdentityInputBytes,
            ModelCheckLimit::CertificateMaxEdges,
            ModelCheckLimit::CertificateMaxBytes,
            ModelCheckLimit::CertificateMaxWorkingBytes,
            ModelCheckLimit::CertificateMaxRank,
        ];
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
            assert_eq!(ModelCheckLimit::from_wire(name, setting), Some(limit));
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
