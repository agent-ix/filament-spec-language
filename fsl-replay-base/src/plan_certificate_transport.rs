// SPDX-License-Identifier: AGPL-3.0-or-later
//! Data-only transport for a checked plan certificate.
//!
//! This is the base-owned representation shared by the producer's certificate
//! writer and the rank-2 certificate checker. It contains no plan-search
//! rules, producer types, checking decisions, or settlement payloads.

use filament_exact::{Integer, ObjectReference, Rational, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{ModelSimState, ScheduledIdentity};

/// The certificate form carried to the independent checker.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CertificateKind {
    /// A lower-bound map for a non-negative per-step sum.
    Potential,
    /// The complete set of admissible-prefix nodes.
    Closure,
}

impl CertificateKind {
    /// The stable wire name used by plan-certificate reports.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Potential => "potential",
            Self::Closure => "closure",
        }
    }
}

/// The objective mode recorded by the producer for checker interpretation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CertificateObjective {
    /// A nonnegative sum of per-step costs.
    StepSum,
    /// An objective evaluated over the complete plan.
    General,
}

/// A certificate node's canonical search identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertificateNodeKey {
    /// Canonical encoding of the model or probability-distribution state.
    pub state: Vec<u8>,
    /// Canonical policy monitor states.
    pub monitors: Vec<Vec<u8>>,
    /// Number of transitions from the initial node.
    pub depth: u64,
    /// Accumulated step cost, when dominance does not apply.
    pub accumulated: Option<Rational>,
    /// Distinct prefix identity, when prefixes cannot be merged.
    pub prefix: Option<usize>,
}

/// A model transition and the native values needed to check it independently.
#[derive(Clone, Debug)]
pub struct CertificateStep {
    /// The model transition.
    pub invocation: ModelTransition,
    /// The canonical stochastic outcome ordinal, when there are several.
    pub outcome_ordinal: Option<u64>,
    /// Exact delay before the invocation, zero for untimed plans.
    pub delay: Rational,
    /// Exact elapsed infimum and whether it is attained, when timed.
    pub objective_bound: Option<(Rational, bool)>,
    /// Native receiver and arguments used to create the invocation.
    pub native: Option<std::sync::Arc<(ObjectReference, Vec<Value>)>>,
    /// Scheduled identity for grouped random draws.
    pub scheduled: Option<std::sync::Arc<ScheduledIdentity>>,
}

/// A weighted model state in one stochastic scenario.
#[derive(Clone, Debug)]
pub struct CertificateOutcomeState {
    /// The resulting model state.
    pub state: ModelSimState,
    /// Its exact probability.
    pub probability: Rational,
    /// Policy monitor states for this outcome.
    pub monitors: Vec<Vec<u8>>,
}

/// One adversarial stochastic successor scenario.
#[derive(Clone, Debug)]
pub struct CertificateScenario {
    /// Weighted outcomes in canonical order.
    pub outcomes: Vec<CertificateOutcomeState>,
}

/// A timed cell's closed timestamp differences in row-major order, with
/// their strictness and whether an original policy rejects the cell.
/// Values use the denominator independently derived from the selected word.
pub type TimedCertificateCell = (Vec<Option<(Integer, bool)>>, bool);

/// One certificate entry written by the producer and read by the checker.
#[derive(Clone, Debug)]
pub struct PlanCertificateEntry {
    /// Canonical node identity.
    pub key: CertificateNodeKey,
    /// Representative concrete state.
    pub state: ModelSimState,
    /// Full stochastic support when the model is probabilistic.
    pub scenarios: Vec<CertificateScenario>,
    /// Policy monitor states for the representative path.
    pub monitors: Vec<Vec<u8>>,
    /// Exact timed cells claimed for this prefix's completed-goal check.
    pub timed_cells: Vec<TimedCertificateCell>,
    /// A native complete-support cell reached at this weighted timed prefix.
    pub weighted_clock_cell: Option<TimedCertificateCell>,
    /// Earlier parent entry and the transition into this entry.
    pub parent: Option<(usize, CertificateStep)>,
    /// Potential value, or completed-goal objective value.
    pub value: Option<Rational>,
    /// Ordered transition and successor-entry records.
    pub successors: Vec<(CertificateStep, usize)>,
}

/// Request facts the checker needs without depending on planner-owned limits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PlanCertificateCheckConfig {
    /// Smallest admissible plan length.
    pub min_length: u64,
    /// Largest admissible plan length.
    pub max_length: u64,
    /// Maximum canonical state-key size.
    pub max_state_key_bytes: u64,
    /// Maximum checker work units.
    pub max_check_work: u64,
}

/// The complete data-only certificate handed to the independent checker.
#[derive(Clone, Debug)]
pub struct PlanCertificateTransport {
    /// Certificate form.
    pub kind: CertificateKind,
    /// Objective interpretation.
    pub objective: CertificateObjective,
    /// Whether equivalent search prefixes may merge.
    pub merges: bool,
    /// The request domain and checker limits.
    pub config: PlanCertificateCheckConfig,
    /// Entries in canonical exploration order.
    pub entries: Vec<PlanCertificateEntry>,
}
