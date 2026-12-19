// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-owned limits for explicit-state and exact-probability requests.

use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::ExplorationLimits;
use fsl_foundation::setting::{Setting, SettingLimits};
use ix_trace_rs::implements;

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
/// FR-203's published item-wide count of state and edge visits.
pub const DEFAULT_EXACT_PROB_MAX_STATE_EDGE_VISITS: u64 = 1_000_000_000;
/// FR-922's published region clock-count bound: the model clocks plus the
/// claim clock.
pub const DEFAULT_EXACT_PROB_MAX_CLOCKS: u64 = 10;
/// FR-922's published bound on the plain LCD scale of the constraint
/// constants, in ticks per base unit.
pub const DEFAULT_EXACT_PROB_MAX_CLOCK_SCALE: u64 = 1_048_576;
/// FR-922's published bound on the largest constraint constant, in ticks.
pub const DEFAULT_EXACT_PROB_MAX_CLOCK_CAP: u64 = 1_048_576;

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
    pub document: ProbabilityDocumentIoLimits,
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
    /// Cumulative state and edge visits of one item across production,
    /// checking, witness replay and re-exploration
    /// (`exact_prob.max_state_edge_visits`).
    pub max_state_edge_visits: u64,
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
            document: ProbabilityDocumentIoLimits::default(),
            model: ModelCheckLimits::default(),
            max_iterations: DEFAULT_EXACT_PROB_MAX_ITERATIONS,
            precision_bits: DEFAULT_EXACT_PROB_PRECISION_BITS,
            max_precision_bits: DEFAULT_EXACT_PROB_MAX_PRECISION_BITS,
            max_rational_bits: DEFAULT_EXACT_PROB_MAX_RATIONAL_BITS,
            max_policy_iterations: DEFAULT_EXACT_PROB_MAX_POLICY_ITERATIONS,
            max_witness_paths: DEFAULT_EXACT_PROB_MAX_WITNESS_PATHS,
            max_state_edge_visits: DEFAULT_EXACT_PROB_MAX_STATE_EDGE_VISITS,
            max_clocks: DEFAULT_EXACT_PROB_MAX_CLOCKS,
            max_clock_scale: DEFAULT_EXACT_PROB_MAX_CLOCK_SCALE,
            max_clock_cap: DEFAULT_EXACT_PROB_MAX_CLOCK_CAP,
        }
    }
}

impl ExactProbLimits {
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
            ExactProbLimit::MaxStateEdgeVisits => Some(self.max_state_edge_visits),
            ExactProbLimit::MaxIterations => Some(self.max_iterations),
            ExactProbLimit::MaxPrecisionBits => Some(u64::from(self.max_precision_bits)),
            ExactProbLimit::MaxRationalBits => Some(self.max_rational_bits),
            ExactProbLimit::MaxPolicyIterations => Some(self.max_policy_iterations),
            ExactProbLimit::Time
            | ExactProbLimit::MaxClauseInvocations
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
            (
                Setting::ExactProbMaxStateEdgeVisits,
                self.max_state_edge_visits,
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
            Setting::ExactProbMaxStateEdgeVisits => self.max_state_edge_visits = bound,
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
    /// Item-wide state and edge visits, from `exact_prob.max_state_edge_visits`.
    MaxStateEdgeVisits,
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
    /// Clause invocations of one expansion.
    MaxClauseInvocations,
    /// Candidate expansion bound.
    MaxCandidates,
    /// Cancellation.
    Cancelled,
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
