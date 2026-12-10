// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-069 (ADR-013 O-24): the typed proof-result envelope. Reads one FR-331
//! `filament.backend-provider/v1` terminal record into exactly one of the
//! seven ADR-013 O-16 outcome categories the proof column produces.
//!
//! The category is the one `fsl_foundation` [`Category`] (FR-285). The
//! proof column never produces `undefined`: an undefined claim evaluation
//! settles `refuted`, category violation.

use fsl_semantics::check::NegotiationOutcome;

use crate::bounds::{BoundExceeded, ReplayLimits};
use crate::call_site::CallSiteRefusal;
use crate::certificate::closed_form::outcome::ClosedFormAnalysis;
use crate::certificate::{CertificateLocus, CertificateRule};
use crate::execute::ReplayRefusal;
use crate::hybrid::{BoundDimension, SolverHorizon, SolverMethod};
use crate::hybrid_replay::{HybridTrace, ReplayRecord};
use crate::model_check::limits::ModelCheckLimit;
use crate::model_check::state_graph::{StateGraphPropertyForm, WitnessSource};
use crate::result::{DisagreementCause, ReplayResult, WitnessSettlement};
use crate::scalar::ScalarAgreement;
use crate::statistical::{Decision, StatisticalVerdict};
use filament_checked::key::DeclarationKey;
use filament_checked::model::hyper::HyperUnsupported;
use filament_contract_model::Std001Code;
use filament_exact::{CancelCause, Integer, NodeKey, ObjectReference, Rational};
use filament_semantic_value::catalog::{CatalogCode, Category};
use filament_semantic_value::fairness::{FairnessConstraint, PropertyForm};
use fsl_eval::simulation::{Permutation, SymmetryClass};
use fsl_eval::temporal::TemporalOutcome;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::{BackendId, ReductionKind, RequestIndex};
use fsl_semantics::family::UnsupportedItem;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;
use serde::{Serialize, Serializer};
use std::collections::BTreeSet;

mod basis_wire;
mod cross_check;
#[cfg(test)]
mod hyper_retention_tests;
pub(crate) use basis_wire::serialize_bounded_solver;
#[cfg(test)]
mod graph_retention_tests;
mod plugin;
mod plugin_read;
mod plugin_refusal;
mod plugin_replay;
mod read_proof_cap;
#[cfg(test)]
mod refusal_value_tests;
mod retention;
pub(crate) use read_proof_cap::RetainedProofView;
pub(crate) use retention::shared_storage_bytes;
pub use retention::RetainedUncertifiedProof;
pub(crate) mod warning_retention;
pub(crate) use warning_retention::RecordWarning;
pub use warning_retention::{RecordWarnings, RetainedLoadBufferingWarning, RetainedWarningSource};
mod tool_failure;
pub use cross_check::{
    CrossCheck, CrossCheckRefusal, CrossCheckRefused, CrossCheckRun, CrossCheckVerdict,
    RecordedWarning, RecordedWarningView, SmtCrossCheckTool,
};
pub use plugin::read_plugin_cause_kind;
pub(crate) use plugin_read::{child, first_undefined, name_order};
pub use plugin_read::{
    read_assignment_counterexample, read_first_party_solver_basis, read_plugin_assignments,
    read_plugin_basis, read_plugin_certification, read_plugin_hybrid_counterexample,
    read_plugin_hybrid_counterexample_over, read_plugin_inconclusive_cause,
    read_plugin_inconclusive_cause_over,
};
pub use plugin_refusal::{
    FslOnlyCause, PluginInconclusiveRefused, PluginResultRefusal, ValueFault,
};
pub use plugin_replay::{PluginReplayContext, PluginReplayRefusal};
pub use tool_failure::ToolFailure;

/// The wire spelling of `replay-parity`, one definition for the cause's own
/// spelling and the plugin reader's refusal of it.
pub(crate) const REPLAY_PARITY_KIND: &str = "replay-parity";
/// The wire spelling of `replay-refused`.
pub(crate) const REPLAY_REFUSED_KIND: &str = "replay-refused";
/// The wire spelling of `premise-unproved`, a planner-only cause.
pub(crate) const PREMISE_UNPROVED_KIND: &str = "premise-unproved";
/// The wire spelling of `provider-answer-unconfirmed`, a producer-only cause.
pub(crate) const PROVIDER_ANSWER_UNCONFIRMED_KIND: &str = "provider-answer-unconfirmed";
/// The wire spelling of `proof-not-certified`, a producer-only cause.
pub(crate) const PROOF_NOT_CERTIFIED_KIND: &str = "proof-not-certified";
/// The wire spelling of `transfer-not-preserving`, a planner-only cause.
pub(crate) const TRANSFER_NOT_PRESERVING_KIND: &str = "transfer-not-preserving";
/// The wire spelling of `kani-vacuous-proof`.
pub(crate) const KANI_VACUOUS_PROOF_KIND: &str = "kani-vacuous-proof";

/// Why the value-validity arm does not decide an element (FSpec FR-483
/// `unsupported`, whose `detail.reason` names it).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ValueCheckUnsupported {
    /// A parameter whose type the arm does not enumerate.
    ParameterDomain,
    /// A function call's body is outside the checked package closure.
    CallNotEvaluable,
    /// The evaluator refused a result.
    EvaluationRefused,
}

impl ValueCheckUnsupported {
    /// The reason's wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ParameterDomain => "parameter-domain-not-enumerable",
            Self::CallNotEvaluable => "call-not-evaluable",
            Self::EvaluationRefused => "evaluation-refused",
        }
    }
}

/// FR-127: how a proof established its claim, independently of certification.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofBasis {
    /// Kani's completed SUCCESS checks; zero denotes a vacuous proof.
    Checks {
        /// Number of completed SUCCESS checks.
        success_checks: u32,
    },
    /// Every reachable product state was explored.
    Exhaustive,
    /// Unrolling completed at or beyond the formula's horizon.
    BoundedComplete {
        /// Completed unrolling depth.
        depth: u64,
    },
    /// FR-235 (ADR-026 CF-4): EN-6's zone search completed with no
    /// admitted violation and the core's checker accepted its zone
    /// certificate (FR-245).
    ZoneCertified,
    /// FR-203: an exact probabilistic value whose certificate the qualified
    /// core accepted.
    ExactValue {
        /// The value at the least favourable initial state.
        value: ExactRational,
        /// The values for every initial state and binding.
        entries: Vec<ExactEntry>,
        /// The reductions used by the run.
        reductions: Vec<AppliedReduction>,
    },
    /// FR-203/FR-1042: a checked value interval, or a partial lower proof with
    /// the objective's least upper bound.
    ValueBounds {
        /// The lower endpoint.
        lower: ExactRational,
        /// The upper endpoint, or positive infinity for a partial lower proof.
        upper: ExactBound,
        /// The method used to produce the interval.
        method: BoundsMethod,
        /// Whether the product was fully explored.
        exploration: BoundsExploration,
        /// The values or intervals for every initial state and binding.
        entries: Vec<ExactEntry>,
        /// The reductions used by the run.
        reductions: Vec<AppliedReduction>,
    },
    /// The property was established by induction.
    Inductive {
        /// Induction depth.
        depth: u64,
    },
    /// A closed-form schedulability analysis whose evidence the core
    /// recomputed (ADR-026 RT-7).
    ClosedForm {
        /// The analysis.
        analysis: ClosedFormAnalysis,
    },
    /// FR-250: a hybrid solver's sound result, holding for the claim within
    /// its time horizon and jump bound. Always paired with
    /// [`Certification::Uncertified`]: a solver FSL runs has no core
    /// certificate checker, and `SolverResult::terminal_value` is the only
    /// place that builds one.
    BoundedSolver {
        /// The kind of method that produced the result.
        method: SolverMethod,
        /// The time horizon the proof covers.
        horizon: SolverHorizon,
        /// The jump bound the proof covers.
        jumps: u64,
        /// The bounds established complete by the solver.
        exhaustive: BTreeSet<BoundDimension>,
    },
    /// A solver's inductive proof over every time and jump count.
    InductiveSolver {
        /// The method that established the enclosure.
        method: SolverMethod,
    },
    /// FR-169 (ADR-022 GV-1): a replayed witness for every initial state of
    /// a state-graph `possible` item, from a run that completed with no open
    /// node, and how each was found; FSpec FR-391's `witnessed{sources}`.
    Witness {
        /// One source per initial state, in initial-state order.
        sources: Vec<WitnessSource>,
    },
    /// ADR-021 RV-1 (FR-160): a model check that completed with a reduction
    /// applied and found no counterexample, a technique of its own and never
    /// `Exhaustive`. Always paired with [`Certification::Uncertified`]: no
    /// core checker covers a reduced graph.
    Reduced {
        /// Each applied reduction, in the order symmetry, partial-order.
        reductions: Vec<AppliedReduction>,
    },
}

impl ProofBasis {
    /// Construct the exact basis from the checker's accepted native values and
    /// original covered binding/instance rows. Rejected checks yield no basis.
    #[implements("FR-203-AC-8", "FR-125-AC-9")]
    pub fn from_exact_probability(
        check: &crate::ExactProbabilityCertificateCheck,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        if matches!(
            check,
            crate::ExactProbabilityCertificateCheck::AcceptedVacuous(_)
                | crate::ExactProbabilityCertificateCheck::AcceptedInfinite(_)
        ) {
            return Some(Self::Exhaustive);
        }
        let crate::ExactProbabilityCertificateCheck::Accepted(accepted) = check else {
            return None;
        };
        let value = ExactRational::new(accepted.value().clone());
        let entries = match accepted.initial_values() {
            Some(coverage) => {
                if coverage.is_empty()
                    || coverage.first().map(|(initial, _)| *initial) != Some(0)
                    || coverage
                        .windows(2)
                        .any(|pair| pair[1].0 != pair[0].0 && pair[1].0 != pair[0].0 + 1)
                {
                    return None;
                }
                let entries = coverage
                    .iter()
                    .enumerate()
                    .filter_map(|(position, (initial, value))| {
                        value.as_ref().map(|value| ExactEntry {
                            initial: *initial,
                            binding: accepted
                                .initial_bindings()
                                .and_then(|bindings| bindings.get(position))
                                .cloned()
                                .flatten(),
                            instance: accepted
                                .initial_instances()
                                .and_then(|instances| instances.get(position))
                                .cloned()
                                .flatten(),
                            value: ExactOrBounds::Exact {
                                value: ExactRational::new(value.clone()),
                            },
                            extremum,
                        })
                    })
                    .collect::<Vec<_>>();
                if entries.is_empty() {
                    return None;
                }
                entries
            }
            None => vec![ExactEntry {
                initial: 0,
                binding,
                instance: None,
                value: ExactOrBounds::Exact {
                    value: value.clone(),
                },
                extremum,
            }],
        };
        if !accepted.initial_entries_match(&entries) {
            return None;
        }
        Some(Self::ExactValue {
            value,
            entries,
            reductions: Vec::new(),
        })
    }

    /// Construct a complete interval from accepted opposite-side documents.
    #[implements("FR-1042-AC-11", "FR-125-AC-9")]
    pub fn from_probability_bounds(
        claim: &crate::ExactProbabilityCertificateCheck,
        counterpart: &crate::ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        use crate::{ExactProbabilityCertificateCheck::Accepted, SubsystemBoundKind};
        let (Accepted(claim), Accepted(counterpart)) = (claim, counterpart) else {
            return None;
        };
        if claim.initial_values().is_some() || counterpart.initial_values().is_some() {
            return None;
        }
        let (lower, upper) = match (claim.bound()?, counterpart.bound()?) {
            (SubsystemBoundKind::Lower, SubsystemBoundKind::Upper) => (claim, counterpart),
            (SubsystemBoundKind::Upper, SubsystemBoundKind::Lower) => (counterpart, claim),
            _ => return None,
        };
        let side_kind = match claim.side() {
            crate::ProbabilityBoundSide::AtLeast => SubsystemBoundKind::Lower,
            crate::ProbabilityBoundSide::AtMost => SubsystemBoundKind::Upper,
        };
        if claim.bound()? != side_kind || lower.value() > upper.value() {
            return None;
        }
        let (lower_value, upper_value) = (
            ExactRational::new(lower.value().clone()),
            ExactBound::Finite(ExactRational::new(upper.value().clone())),
        );
        Some(Self::ValueBounds {
            lower: lower_value.clone(),
            upper: upper_value.clone(),
            method,
            exploration: BoundsExploration::Complete,
            entries: vec![ExactEntry {
                initial: 0,
                binding,
                instance: None,
                value: ExactOrBounds::Bounds {
                    lower: lower_value,
                    upper: upper_value,
                },
                extremum,
            }],
            reductions: Vec::new(),
        })
    }

    /// Construct a partial interval from an accepted lower document and the
    /// objective's original least upper bound.
    #[implements("FR-1042-AC-11", "FR-125-AC-9")]
    pub fn from_partial_probability_bounds(
        claim: &crate::ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        use crate::{ExactProbabilityCertificateCheck::Accepted, SubsystemBoundKind};
        let Accepted(claim) = claim else {
            return None;
        };
        if claim.bound()? != SubsystemBoundKind::Lower {
            return None;
        }
        if let ExactBound::Finite(upper) = &upper {
            if claim.value() > upper.value() {
                return None;
            }
        }
        let lower = ExactRational::new(claim.value().clone());
        let entry_upper = upper.clone();
        Some(Self::ValueBounds {
            lower: lower.clone(),
            upper,
            method,
            exploration: BoundsExploration::Partial,
            entries: vec![ExactEntry {
                initial: 0,
                binding,
                instance: None,
                value: ExactOrBounds::Bounds {
                    lower,
                    upper: entry_upper,
                },
                extremum,
            }],
            reductions: Vec::new(),
        })
    }
}

/// The extremum an exact probabilistic item computes over scheduler choices.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Extremum {
    /// The least scheduler value.
    Min,
    /// The greatest scheduler value.
    Max,
}

/// Spell an entry's binding as the FR-181 reference a counterexample's
/// `binding` is written as (FR-741 "Binding"), or null.
#[implements("FR-125-AC-9", "FR-1042-AC-11", "FR-267-AC-32")]
fn written_binding<S: serde::Serializer>(
    reference: &Option<ObjectReference>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    crate::outcome::binding_wire(reference.as_ref())
        .map_err(serde::ser::Error::custom)?
        .serialize(serializer)
}

/// One value for an initial state and optional `over` binding.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ExactEntry {
    /// The initial state's index in subject order.
    pub initial: u32,
    /// The `over` object as its FR-181 reference, absent when the claim has no
    /// `over` parameter.
    #[serde(serialize_with = "written_binding")]
    pub binding: Option<ObjectReference>,
    /// The `on each` object the entry is read for (FR-741 "Binding"), null
    /// for an `on origin` claim.
    #[serde(serialize_with = "written_binding")]
    pub instance: Option<ObjectReference>,
    /// The exact value or its certified interval.
    pub value: ExactOrBounds,
    /// The scheduler extremum, absent for a workload.
    pub extremum: Option<Extremum>,
}

/// An exact value or the outward interval accepted by the checker.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "kebab-case")]
pub enum ExactOrBounds {
    /// An exact rational value.
    Exact {
        /// The reduced exact value.
        value: ExactRational,
    },
    /// An interval containing the true value, or a partial lower proof.
    Bounds {
        /// Lower endpoint.
        lower: ExactRational,
        /// Upper endpoint, or positive infinity for partial evidence.
        upper: ExactBound,
    },
}

/// A finite exact endpoint or positive infinity (FR-331 ExtRational).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExactBound {
    /// A finite rational endpoint.
    Finite(ExactRational),
    /// Positive infinity.
    Infinity,
}

impl Serialize for ExactBound {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Finite(value) => value.serialize(serializer),
            Self::Infinity => serializer.serialize_str("infinity"),
        }
    }
}

/// Whether a value-bounds proof covers the complete product or a partial one.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum BoundsExploration {
    /// The complete product was explored.
    Complete,
    /// A lower bound settled a partial product.
    Partial,
}

/// A reduced exact rational with FR-331's decimal-string JSON form.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ExactRational(Rational);

impl ExactRational {
    /// Wrap a rational value for a terminal record.
    pub fn new(value: Rational) -> Self {
        Self(value)
    }

    /// The reduced rational value.
    pub fn value(&self) -> &Rational {
        &self.0
    }
}

impl Serialize for ExactRational {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        let mut object = serializer.serialize_struct("ExactRational", 2)?;
        object.serialize_field("numerator", &self.0.numerator().to_string())?;
        object.serialize_field("denominator", &self.0.denominator().to_string())?;
        object.end()
    }
}

/// The interval method FR-203 records beside an accepted probabilistic proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "kebab-case")]
pub enum BoundsMethod {
    /// Finite-horizon backward induction (FR-197).
    BackwardInduction {
        /// Dyadic precision used.
        precision_bits: u32,
    },
    /// Interval iteration for an unbounded form.
    IntervalIteration {
        /// Dyadic precision used.
        precision_bits: u32,
        /// The number of completed sweeps.
        sweeps: u64,
    },
}

/// One reduction a [`ProofBasis::Reduced`] proof applied (FR-160).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "kebab-case")]
pub enum AppliedReduction {
    /// Symmetry: the run's group, the keys the checked instance stands for,
    /// and the stabiliser it ran under.
    Symmetry {
        /// The run's group, class by class.
        groups: Vec<SymmetryClass>,
        /// Every key of the checked instance's orbit; empty for an item with
        /// no `over` binding.
        orbit: Vec<String>,
        /// The group the instance ran under.
        stabiliser: Vec<SymmetryClass>,
    },
    /// Partial-order reduction with the proviso it was run under.
    PartialOrder {
        /// The cycle proviso.
        proviso: Proviso,
    },
    /// FR-174 (ADR-023 CS-5): a hyper item run over the quotient by the
    /// swaps of its copies of one model, which the compiler found the clause
    /// to be symmetric under and no request selected.
    CopySwap {
        /// The classes of swappable trace variables, in quantifier order.
        classes: Vec<Vec<String>>,
    },
}

/// The cycle proviso of a partial-order reduction (ADR-021 POR-8).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Proviso {
    /// A state with an ample-set successor already discovered is fully
    /// expanded.
    BreadthFirstRevisit,
}

/// Why a symmetry declaration does not admit its subject (FR-160).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SymmetryBrokenCause {
    /// ADR-021 SYM-4: the generator maps the initial state with index
    /// `initial` in the subject's list to no initial state.
    InitialStatesNotClosed {
        /// The initial state's index in the subject's list.
        initial: u64,
        /// The generator.
        generator: Permutation,
    },
}

/// Why a symmetry declaration's form refuses the request (FR-151 "Form"):
/// `invalid_runtime_input`/`invalid-value`, naming the declaration (its
/// index in the request) and the failing member.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum SymmetryRefusal {
    /// The population is not declared `symmetric` in the checked package.
    #[error("invalid_runtime_input/invalid-value: declaration {declaration}: {} is not symmetric", population.node)]
    NotSymmetric {
        /// The declaration's index.
        declaration: usize,
        /// Its population.
        population: DeclarationKey,
    },
    /// The subject has no universe for the population.
    #[error("invalid_runtime_input/invalid-value: declaration {declaration}: {} has no universe", population.node)]
    NoUniverse {
        /// The declaration's index.
        declaration: usize,
        /// Its population.
        population: DeclarationKey,
    },
    /// A class names a key outside the population's universe.
    #[error(
        "invalid_runtime_input/invalid-value: declaration {declaration}: key {key} is not in the universe"
    )]
    UnknownKey {
        /// The declaration's index.
        declaration: usize,
        /// The key.
        key: String,
    },
    /// A key appears in two classes of its population, in one declaration
    /// or across two, or twice in one class.
    #[error(
        "invalid_runtime_input/invalid-value: declaration {declaration}: key {key} is in two classes"
    )]
    RepeatedKey {
        /// The declaration's index.
        declaration: usize,
        /// The key.
        key: String,
    },
}

impl SymmetryRefusal {
    /// The refusal's catalog code: `invalid_runtime_input`.
    pub fn code(&self) -> Code {
        Code::InvalidRuntimeInput
    }

    /// The refusal's catalog cause: `invalid-value`.
    pub fn cause(&self) -> &'static str {
        "invalid-value"
    }
}

/// ADR-018 PC-1: who stands behind a proved result.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Certification {
    /// The qualified core produced or checked the proof.
    Certified,
    /// A first-party engine or solver proved it without a core check.
    Uncertified,
    /// A third-party plugin proved it without a core check.
    Trusted,
}

/// Which proofs a request admits as `proved` (FSL FR-1052), the one
/// definition every route that can settle `proved` takes.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum CertificationPolicy {
    /// Every certification settles `proved` (ADR-018 PC-1).
    #[default]
    AdmitAny,
    /// Only a `certified` proof settles `proved`.
    RequireCertified,
}

impl CertificationPolicy {
    /// Whether a proof of `certification` may not settle `proved`.
    pub const fn withholds(self, certification: Certification) -> bool {
        match (self, certification) {
            (Self::AdmitAny, _) | (Self::RequireCertified, Certification::Certified) => false,
            (Self::RequireCertified, Certification::Uncertified | Certification::Trusted) => true,
        }
    }
}

impl Certification {
    /// The required FSpec FR-331 certification member's spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Certified => "certified",
            Self::Uncertified => "uncertified",
            Self::Trusted => "trusted",
        }
    }
}

/// FSpec FR-243's settlement basis: the closed vocabulary every truth
/// result carries exactly one of (ADR-031 SW-3, SW-10). Compared by its
/// exact label.
#[derive(
    Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, serde::Deserialize,
)]
#[serde(rename_all = "kebab-case")]
pub enum SettlementBasis {
    /// `closed-scope`: the decision scope is complete and closed.
    ClosedScope,
    /// `decisive-witness`: a retained witness preserves a `satisfied`
    /// truth.
    DecisiveWitness,
    /// `decisive-counterexample`: a retained counterexample preserves a
    /// `violated` truth.
    DecisiveCounterexample,
    /// `unsettled`: execution completed but the truth is still pending.
    Unsettled,
    /// `unavailable`: no truth was settled (a refusal, an undefined or
    /// incomplete execution, an internal failure).
    Unavailable,
}

impl SettlementBasis {
    /// The exact FSpec FR-243 label.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::ClosedScope => "closed-scope",
            Self::DecisiveWitness => "decisive-witness",
            Self::DecisiveCounterexample => "decisive-counterexample",
            Self::Unsettled => "unsettled",
            Self::Unavailable => "unavailable",
        }
    }

    /// Whether this basis is decisive, so a separating witness record
    /// accompanies it (FSpec FR-351).
    pub fn is_decisive(self) -> bool {
        match self {
            Self::DecisiveWitness | Self::DecisiveCounterexample => true,
            Self::ClosedScope | Self::Unsettled | Self::Unavailable => false,
        }
    }

    /// The decisive basis for a clause whose truth is `truth` (ADR-031
    /// SW-3): `decisive-witness` for `true`, `decisive-counterexample` for
    /// `false`.
    pub fn decisive(truth: bool) -> Self {
        if truth {
            Self::DecisiveWitness
        } else {
            Self::DecisiveCounterexample
        }
    }
}

/// A semantic-incomplete cause retained in its original predicate outcome.
#[derive(Debug)]
pub struct RetainedClauseSemanticIncomplete {
    source: std::sync::Arc<fsl_eval::simulation::model::ClauseOutcome>,
}

impl RetainedClauseSemanticIncomplete {
    /// Accept only a semantic-incomplete source, returning any other source unchanged.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn new(
        source: std::sync::Arc<fsl_eval::simulation::model::ClauseOutcome>,
    ) -> Result<Self, std::sync::Arc<fsl_eval::simulation::model::ClauseOutcome>> {
        if matches!(
            source.as_ref(),
            fsl_eval::simulation::model::ClauseOutcome::FamilyIncomplete(_)
        ) {
            Ok(Self { source })
        } else {
            Err(source)
        }
    }

    /// Borrow the native cause from the validated original outcome.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn cause(&self) -> &fsl_foundation::semantic_incomplete::SemanticIncomplete {
        match self.source.as_ref() {
            fsl_eval::simulation::model::ClauseOutcome::FamilyIncomplete(cause) => cause,
            _ => unreachable!("the retained source variant was checked before construction"),
        }
    }
}

/// FR-331's reason a run has no completed result.
#[derive(Debug)]
pub enum IncompleteCause {
    /// A family-specific semantic cause reported an incomplete result.
    FamilySemanticIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The same original cause retained by its shared predicate outcome.
    RetainedFamilySemanticIncomplete(RetainedClauseSemanticIncomplete),
    /// An already shared native cause moved from the producing request.
    SharedFamilySemanticIncomplete(
        std::sync::Arc<fsl_foundation::semantic_incomplete::SemanticIncomplete>,
    ),
    /// The run exceeded its configured time budget.
    TimedOut,
    /// The run was cancelled before it produced a result.
    Cancelled {
        /// The caller-owned cancellation handle's FR-276 cause.
        source: CancelCause,
    },
    /// The run exhausted a configured resource bound before completing.
    ResourceExhausted,
    /// FR-127: an EN-1 run reached one of its named limits before it
    /// completed its method: the limit, the value it was set to, and so the
    /// request member that raises it ([`ModelCheckLimit::setting`]).
    LimitReached {
        /// The limit reached.
        limit: ModelCheckLimit,
        /// The value the run used for it.
        value: u64,
        /// FR-191, FSpec FR-331: the sample count `N` a fixed-N statistical
        /// method requires, set only by its preflight stop.
        required: Option<Integer>,
    },
    /// FSpec FR-331: a bounded task-automaton search stopped at a choice it
    /// cannot resolve (continuous demand or jitter, or a full job queue).
    /// Wire cause `bounded-search-incomplete` with reason
    /// `unresolved-dynamics`; a task search carries `task_search` evidence.
    /// A digital state graph that stops at a protocol expression with no
    /// value also settles it without frontier evidence.
    UnresolvedDynamics,
    /// FSpec FR-331: an exhaustive result closed without an accepted core
    /// certificate, including an HP-1 relation or an FR-418 task product.
    /// Wire cause `bounded-search-incomplete` with reason
    /// `certificate-unchecked`; it carries no frontier evidence.
    CertificateUnchecked,
    /// FSpec FR-331: the required exact region MDP route cannot be built.
    /// Wire cause `route-unavailable` with reason `region-mdp`.
    RouteUnavailableRegionMdp,
    /// FR-203: dyadic refinement exhausted its precision while the initial
    /// value still straddled the claim threshold.
    PrecisionBudget {
        /// The lower endpoint.
        lower: Box<ExactRational>,
        /// The upper endpoint.
        upper: Box<ExactRational>,
    },
    /// A statistical sample's reading over a dense idle tail is not decided
    /// over every completion (FR-254; FSpec FR-420 "Undecided completions").
    IdleTailUndecided(crate::statistical::IdleTailUndecided),
}

impl IncompleteCause {
    /// Borrow an owned or retained family cause without projecting its payload.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn semantic_cause(
        &self,
    ) -> Option<&fsl_foundation::semantic_incomplete::SemanticIncomplete> {
        match self {
            Self::FamilySemanticIncomplete(cause) => Some(cause),
            Self::RetainedFamilySemanticIncomplete(cause) => Some(cause.cause()),
            Self::SharedFamilySemanticIncomplete(cause) => Some(cause.as_ref()),
            _ => None,
        }
    }

    /// The cause's FR-331 wire spelling.
    #[implements("FSpec-FR-331-AC-74")]
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::FamilySemanticIncomplete(_)
            | Self::RetainedFamilySemanticIncomplete(_)
            | Self::SharedFamilySemanticIncomplete(_) => "family-semantic-incomplete",
            Self::TimedOut => "timed-out",
            Self::Cancelled { .. } => "cancelled",
            Self::ResourceExhausted | Self::LimitReached { .. } => "limit-reached",
            Self::PrecisionBudget { .. } => "precision-budget",
            Self::IdleTailUndecided(_) => crate::statistical::IdleTailUndecided::CAUSE,
            Self::RouteUnavailableRegionMdp => "route-unavailable",
            Self::UnresolvedDynamics | Self::CertificateUnchecked => "bounded-search-incomplete",
        }
    }

    /// Bytes this cause adds beyond its fixed-size terminal value.
    #[implements("FR-069-AC-4")]
    pub(crate) fn measured_bytes(&self) -> usize {
        if let Some(cause) = self.semantic_cause() {
            return cause
                .code
                .len()
                .saturating_add(cause.cause.len())
                .saturating_add(cause.projected_fields().map_or(usize::MAX, |fields| {
                    fields.map_or(0, |fields| {
                        fields.iter().fold(0usize, |bytes, (key, value)| {
                            bytes.saturating_add(key.len()).saturating_add(value.len())
                        })
                    })
                }));
        }
        match self {
            Self::FamilySemanticIncomplete(_)
            | Self::RetainedFamilySemanticIncomplete(_)
            | Self::SharedFamilySemanticIncomplete(_) => {
                unreachable!("family causes returned above")
            }
            Self::TimedOut
            | Self::Cancelled { .. }
            | Self::ResourceExhausted
            | Self::LimitReached { .. }
            | Self::UnresolvedDynamics
            | Self::CertificateUnchecked
            | Self::RouteUnavailableRegionMdp
            | Self::PrecisionBudget { .. }
            | Self::IdleTailUndecided(_) => 0,
        }
    }
}

/// FR-331's `declined` (refusal) cause: `Refused`, `InvalidInput` or
/// `IncompleteInput` all collapse to one FR-331 result with this typed
/// cause (ADR-013 O-16, QC-9).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum ProofRefusalCause {
    /// The backend declined the request outright.
    Refused,
    /// The request's input was invalid.
    InvalidInput,
    /// The request's input was incomplete.
    IncompleteInput,
}

impl ProofRefusalCause {
    /// The cause's wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Refused => "refused",
            Self::InvalidInput => "invalid-input",
            Self::IncompleteInput => "incomplete-input",
        }
    }
}

/// FR-331's `unsupported` cause: the solver or backend is absent after
/// negotiation (ADR-013 O-16), or the premise a clause needs is not there
/// (FR-132).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UnavailabilityCause {
    /// No solver satisfying the request's capability negotiation is present.
    SolverAbsent,
    /// No registration holds the hybrid dynamics requested by this claim.
    /// Wire cause `unsupported_projection`/`unsupported-requested-capability`.
    HybridProviderAbsent,
    /// No backend satisfying the request's capability negotiation is
    /// present.
    BackendAbsent,
    /// Marks an `unsupported` record the request's disposition settled
    /// (FR-281, FR-286): it carries the FR-272 diagnostic and no cause, so
    /// this value is never written as a cause.
    Disposition,
    /// A clause with a fairness constraint was evaluated over a supplied
    /// trace, which carries no enabledness (FR-132, ADR-019 SV-2): the
    /// first constraint of its checked fairness set. Wire cause
    /// `unsupported_projection`/`missing-fairness-premise` (FSpec FR-362).
    MissingFairnessPremise {
        /// The first constraint of the checked fairness set.
        constraint: FairnessConstraint,
    },
    /// ADR-018 V-8, ADR-021 RV-6: the item selects a reduction its system
    /// does not offer. Wire cause
    /// `unsupported_projection`/`unsupported-requested-capability`.
    UnsupportedReduction {
        /// The first selected reduction, in the order symmetry,
        /// partial-order, constraint, that is not offered.
        reduction: ReductionKind,
    },
    /// ADR-027 ST-12 (FR-207-AC-5): a compensation template's recovery
    /// predicate reads its recovery binder, whose recovery view no rule
    /// derives from a model state. Wire cause `recovery-view`.
    RecoveryView {
        /// The template, by its qualified name.
        predicate: String,
    },
    /// ADR-025 MA-4, MV-1 (FSpec FR-439): the EN-1 pre-check found an
    /// access shape under a weak memory model, including every failure
    /// found at the first failing state. Wire cause `weak-access-shape`.
    WeakAccessShape {
        /// Every `{site, transition, shape}` failure at the first failing
        /// state, in the order required by FR-220 and ADR-025 MA-4.
        failures: Vec<WeakAccessFailure>,
    },
    /// FR-204: a timed probabilistic claim uses a strict clock constraint,
    /// which has no digital-clock reading.
    StrictClockConstraint {
        /// The source span of the first unsupported strict constraint.
        span: fsl_foundation::Span,
    },
    /// FR-204: an operation uses a delay distribution without an exact
    /// digital-clock reading.
    DelayDistribution {
        /// The operation whose delay distribution is unsupported.
        operation: String,
    },
    /// FR-204: the digital product contains a reachable cycle with no delay.
    ZeroDelayCycle {
        /// The product states in the reachable zero-delay cycle component.
        states: Vec<String>,
    },
    /// FR-204: the timed claim uses a form outside the admitted digital
    /// product shapes.
    TimedFormShape {
        /// The source span of the unsupported form.
        span: fsl_foundation::Span,
        /// The selected claim's checked-package `{declaration, occurrence}`
        /// (FR-498); `None` for a claim checked outside an assembled
        /// package, which keeps the span as its locus.
        claim: Option<filament_semantic_value::provenance::OccurrenceKey>,
        /// The member path of the unsupported part of the claim (FSL FR-498):
        /// FSL's own; the FSpec FR-331 wire locus stays `{node, occurrence}`.
        member: Option<fsl_semantics::check::ClaimMemberPath>,
    },
    /// ADR-023 section 3, FR-173: a hyper clause S3 classified into HP-4
    /// has no construction, so negotiation settles it without an engine run.
    /// Wire cause `unsupported_projection`/`unsupported-requested-capability`.
    UnsupportedHyperForm {
        /// The rule that placed the clause in HP-4.
        reason: HyperUnsupported,
    },
    /// FR-182 V-8: an SMT hyper encoding is outside its supported fragment.
    UnsupportedSmtFragment,
    /// FR-187: a drawn step of an EN-4 or EN-5 run broke the Markov condition
    /// (ADR-024 PM-3). Wire cause `not-markov`.
    NotMarkov(Box<fsl_eval::simulation::model::NotMarkov>),
    /// FR-192: a choice's scaled weight total exceeds `2^256`, so no draw is
    /// accepted (FSpec FR-181-AC-14). Wire cause `total-above-draw-range`,
    /// `total` a decimal string.
    TotalAboveDrawRange {
        /// The scaled total.
        total: Integer,
    },
    /// A free delay is not stochastic for an exact EN-5 claim or races in a
    /// timed statistical sample.
    NotStochastic {
        /// The canonical timed-state or exact digital product key.
        state: NotStochasticState,
        /// The typed transition identity whose delay is free.
        identity: filament_semantic_value::model_transition::ModelTransition,
    },
    /// Two completions of a dense idle tail read differently (FR-254).
    /// Wire cause `not-stochastic` with `idle_tail` and no `identity`.
    NotStochasticIdleTail {
        /// The canonical timed-state key at the idle tail's first position.
        state: fsl_eval::simulation::StateKey,
    },
    /// FR-192: `min(α', β')` has no normal-quantile bound for the
    /// regenerative method (FSpec FR-408 Admission). Wire cause
    /// `confidence-beyond-precision`.
    ConfidenceBeyondPrecision,
    /// FR-192: EN-4 refused a request it cannot run as asked. Wire cause
    /// `unsupported_projection`/`unsupported-requested-capability`, naming
    /// the refusal.
    StatisticalRequest(StatisticalRequestRefusal),
    /// FR-235 (ADR-026 DF-5, TV-1): a timed invariant, safety or liveness
    /// claim holds a punctual interval, so the request writer routed it to
    /// no engine. Wire cause `punctual-interval`.
    ///
    /// Unwired: FSpec FR-331 spells the wire cause `punctual-interval{locus}`
    /// with a checked-package `{node, occurrence}` locus, and S3 holds only
    /// the interval's source span. The outcome wire therefore carries the
    /// cause kind alone and no settlement path produces it yet; the locus is
    /// remaining work on QSL-1704.
    PunctualInterval {
        /// The punctual interval's span.
        span: fsl_foundation::Span,
    },
    /// FSpec FR-483 arm outcome `unsupported`: the value-validity arm does
    /// not decide the claim's form or an element it reads.
    ValueCheck {
        /// The claim form.
        form: crate::value_check::ClaimForm,
        /// The reason.
        reason: ValueCheckUnsupported,
    },
    /// FSpec FR-483 arm outcome `unsupported`: the operation-contract arm
    /// does not decide the claim's form or an element it reads.
    ContractCheck {
        /// The claim form.
        form: crate::contract_check::ContractForm,
        /// The reason.
        reason: crate::contract_check::ContractCheckUnsupported,
    },
    /// FSpec FR-485-AC-20: an operation-contract item reads the populations
    /// of a second model, which the state record does not carry.
    ContractCrossModelState {
        /// The claim form.
        form: crate::contract_check::ContractForm,
        /// The context model's name, then each other model's the item reads,
        /// in ascending declaration key.
        models: Vec<String>,
    },
    /// ADR-036 PA-21 (FSL FR-575): a protocol analysis met a construct
    /// outside the `bounded-static` profile, spelled by its slug.
    ProtocolAnalysis(crate::protocol_analysis::UnsupportedCause),
}

/// The state key carried by the existing `not-stochastic` cause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NotStochasticState {
    /// FR-254's canonical timed model-state key.
    Model(fsl_eval::simulation::StateKey),
    /// FR-203-AC-17's canonical EN-5 digital product key.
    Product(crate::ProbabilityProductKey),
}

/// One wire failure in FR-220's `WeakAccessShape.failures` list.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct WeakAccessFailure {
    /// The node's static declaration path.
    pub site: String,
    /// The canonical transition identity; none for a node reader or join
    /// policy.
    pub transition: Option<String>,
    /// The canonical JSON text of the shape.
    pub shape: String,
}

/// FR-235 V-8: an item the request writer disposed `Unsupported` settles
/// with the cause it was disposed for.
impl From<&UnsupportedItem> for UnavailabilityCause {
    fn from(item: &UnsupportedItem) -> Self {
        match item {
            UnsupportedItem::PunctualInterval { span } => Self::PunctualInterval { span: *span },
            UnsupportedItem::HyperForm { reason } => Self::UnsupportedHyperForm { reason: *reason },
        }
    }
}

/// The EN-4 refusal an [`UnavailabilityCause::StatisticalRequest`] names
/// (FR-189, FR-192).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum StatisticalRequestRefusal {
    /// The sampler is not `filament.simulation.sampler/v1`.
    GeneratorMismatch,
    /// More tests than a test index counts.
    TooManyTests,
    /// `max_draws · m` exceeds the trace-index range.
    TraceIndexRange,
    /// The sampler returned a fraction for a Bernoulli test.
    FractionForEvent,
    /// The claim is under every scheduler: only exact evidence decides it.
    EveryScheduler,
    /// The claim's form is one only exact evidence decides.
    ExactOnlyForm,
    /// The claim states no confidence parameters: only exact evidence
    /// decides it.
    MissingConfidence,
}

impl StatisticalRequestRefusal {
    /// The refusal's name, as the diagnostic names it.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::GeneratorMismatch => "generator-mismatch",
            Self::TooManyTests => "too-many-tests",
            Self::TraceIndexRange => "trace-index-range",
            Self::FractionForEvent => "fraction-for-event",
            Self::EveryScheduler => "every-scheduler",
            Self::ExactOnlyForm => "exact-only-form",
            Self::MissingConfidence => "missing-confidence",
        }
    }
}

impl UnavailabilityCause {
    /// The cause's wire spelling.
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::SolverAbsent => "solver-absent",
            Self::HybridProviderAbsent => NegotiationOutcome::UnsupportedRequestedCapability
                .code()
                .cause(),
            Self::BackendAbsent => "backend-absent",
            // Never written as a cause; the spelling is the closed FR-272
            // cause the disposition's own diagnostic carries.
            Self::Disposition => NegotiationOutcome::UnsupportedRequestedCapability
                .code()
                .cause(),
            Self::MissingFairnessPremise { .. } => "missing-fairness-premise",
            Self::UnsupportedReduction { .. }
            | Self::UnsupportedHyperForm { .. }
            | Self::UnsupportedSmtFragment
            | Self::StatisticalRequest(_) => NegotiationOutcome::UnsupportedRequestedCapability
                .code()
                .cause(),
            Self::NotMarkov(_) => "not-markov",
            Self::TotalAboveDrawRange { .. } => "total-above-draw-range",
            Self::NotStochastic { .. } | Self::NotStochasticIdleTail { .. } => "not-stochastic",
            Self::ConfidenceBeyondPrecision => "confidence-beyond-precision",
            Self::WeakAccessShape { .. } => "weak-access-shape",
            Self::RecoveryView { .. } => "recovery-view",
            Self::StrictClockConstraint { .. } => "strict-clock-constraint",
            Self::DelayDistribution { .. } => "delay-distribution",
            Self::ZeroDelayCycle { .. } => "zero-delay-cycle",
            Self::TimedFormShape { .. } => "timed-form-shape",
            Self::PunctualInterval { .. } => "punctual-interval",
            Self::ValueCheck { .. }
            | Self::ContractCheck { .. }
            | Self::ContractCrossModelState { .. } => {
                NegotiationOutcome::UnsupportedRequestedCapability
                    .code()
                    .cause()
            }
            Self::ProtocolAnalysis(cause) => cause.slug.as_str(),
        }
    }

    /// The catalog code the wire cause travels under, where the cause has
    /// one (FSpec FR-362).
    pub const fn code(&self) -> Option<&'static str> {
        match self {
            Self::SolverAbsent
            | Self::BackendAbsent
            | Self::Disposition
            | Self::NotMarkov(_)
            | Self::TotalAboveDrawRange { .. }
            | Self::NotStochastic { .. }
            | Self::NotStochasticIdleTail { .. }
            | Self::ConfidenceBeyondPrecision
            | Self::WeakAccessShape { .. }
            | Self::RecoveryView { .. }
            | Self::PunctualInterval { .. }
            | Self::StrictClockConstraint { .. }
            | Self::DelayDistribution { .. }
            | Self::ZeroDelayCycle { .. }
            | Self::TimedFormShape { .. } => None,
            Self::MissingFairnessPremise { .. }
            | Self::HybridProviderAbsent
            | Self::UnsupportedReduction { .. }
            | Self::UnsupportedHyperForm { .. }
            | Self::UnsupportedSmtFragment
            | Self::StatisticalRequest(_)
            | Self::ValueCheck { .. }
            | Self::ContractCheck { .. }
            | Self::ContractCrossModelState { .. }
            | Self::ProtocolAnalysis(_) => Some("unsupported_projection"),
        }
    }

    /// The FSpec FR-243 basis every unavailability settles with: no truth
    /// was settled.
    pub const fn basis(&self) -> SettlementBasis {
        SettlementBasis::Unavailable
    }

    /// The cause an evaluator outcome settles with, for the outcome that
    /// is a missing premise (FR-132); `None` for every other outcome.
    #[implements("FR-132-AC-1")]
    pub fn from_temporal_outcome(outcome: &TemporalOutcome) -> Option<Self> {
        match outcome {
            TemporalOutcome::MissingFairnessPremise { constraint } => {
                Some(Self::MissingFairnessPremise {
                    constraint: constraint.clone(),
                })
            }
            TemporalOutcome::Holds
            | TemporalOutcome::Violated { .. }
            | TemporalOutcome::Undefined(_)
            | TemporalOutcome::InsufficientData(_)
            | TemporalOutcome::Pending
            | TemporalOutcome::Incomplete(_)
            | TemporalOutcome::FamilyIncomplete(_)
            | TemporalOutcome::FamilyIncompleteShared(_)
            | TemporalOutcome::WindowLimitReached(_) => None,
        }
    }
}

/// One original certificate locus retained by sibling settlements and output.
/// Cloning this carrier shares the admitted storage without copying the locus.
#[derive(Clone, Debug)]
pub struct SharedCertificateLocus(std::sync::Arc<CertificateLocus>);

impl SharedCertificateLocus {
    /// Retained-storage charge under the existing shared header/payload policy.
    /// This accounts for initialized storage, not allocator reservation size.
    pub(crate) fn retained_bytes() -> usize {
        std::alloc::Layout::new::<(
            std::sync::atomic::AtomicUsize,
            std::sync::atomic::AtomicUsize,
        )>()
        .extend(std::alloc::Layout::new::<CertificateLocus>())
        .expect("Arc header and certificate locus fit address space")
        .0
        .pad_to_align()
        .size()
    }

    /// Admit the shared storage through the existing request owner, then move
    /// the original locus into it once. Denial returns that same owned locus.
    #[implements("FR-146-AC-7", "FR-146-AC-8", "FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Return the original typed locus without allocation on admission denial"
    )]
    pub fn try_new(
        locus: CertificateLocus,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Self,
        (
            CertificateLocus,
            fsl_foundation::budget::OutputAdmissionFailure,
        ),
    > {
        if let Err(failure) = owner.admit_output_materialization(Self::retained_bytes()) {
            return Err((locus, failure));
        }
        Ok(Self(std::sync::Arc::new(locus)))
    }

    /// Borrow the original typed locus retained by every handle.
    #[implements("FR-146-AC-7", "FR-146-AC-8", "FSpec-FR-331-AC-87")]
    pub fn as_locus(&self) -> &CertificateLocus {
        self.0.as_ref()
    }
}

impl Serialize for SharedCertificateLocus {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.as_locus().serialize(serializer)
    }
}

/// The cause of a `TerminalValue::Inconclusive`: a closed set that later
/// causes extend (ADR-018 §1, ADR-020 RE-4, ADR-022, ADR-023 HV-4, ADR-025
/// MV-1), with no vacuous-proof member, because a vacuous proof has basis
/// `Checks { success_checks: 0 }`
/// (ADR-013 C-09) and a second spelling of it must be unrepresentable.
#[derive(Debug)]
pub enum InconclusiveCause {
    /// The primary SMT solver and its independent cross-check disagree.
    CrossCheckDisagreement {
        /// The cross-checking tool.
        tool: String,
        /// The primary solver's verdict.
        primary: CrossCheckVerdict,
        /// The independent solver's verdict.
        cross_check: CrossCheckVerdict,
    },
    /// FR-059's recording assessment found an undecided obligation or an
    /// open/contradicted closure premise without a run limit.
    OpenHistory,
    /// The premises held for no assignment in a value-validity check arm
    /// (FSpec FR-483). This is an inconclusive terminal result, not a proof
    /// with zero Kani SUCCESS checks.
    KaniVacuousProof,
    /// The completed search horizon found no counterexample.
    BoundReached {
        /// Completed search depth.
        depth: u64,
    },
    /// The induction step did not close the proof.
    InductionNotClosed {
        /// Attempted induction depth.
        depth: u64,
    },
    /// FSpec FR-468: a hypothesis item of a refinement's per-step
    /// simulation obligations is not `proved`, so no step query's refutation
    /// can settle the safety half `proved`.
    HypothesesNotEstablished {
        /// The invariant clause's node, as its wire id.
        hypothesis: NodeKey,
        /// The result its item settled.
        result: crate::outcome::ItemLabel,
    },
    /// A successor's contract conjunction could not be decided.
    UndecidedSuccessor,
    /// The subject supplies no initial state.
    NoInitialState,
    /// FR-126-AC-33: inexact fingerprint exploration completed without a
    /// candidate, so this collision-risk bound cannot establish a proof.
    FingerprintCollisionBound {
        /// The selected fingerprint width, in bits.
        fingerprint_bits: u8,
        /// The exact run seed used by HMAC-SHA-256.
        fingerprint_seed: [u8; 32],
        /// Every canonical-key input occurrence, including repeats.
        fingerprint_key_inputs: u64,
    },
    /// A liveness lasso exists only after memory-origin fairness constraints
    /// are omitted. It is diagnostic evidence, never a refutation or proof.
    RefutedIgnoringConstraints,
    /// The item has zero instances (FR-125).
    NoInstance,
    /// FR-941: a required temporal clause is neither violated nor satisfied by
    /// the finite behaviour a supplied trace replays (FSpec FR-352 `pending`,
    /// `pending-window`, `pending-next-event`): the category is `pending`.
    TemporalPending,
    /// FR-941: the finite behaviour does not determine a required clause
    /// (FSpec FR-352 `indeterminate`): the category is `indeterminate`.
    TemporalIndeterminate,
    /// FR-941: a window of a required clause held `count` values, fewer than
    /// its `min_count` (FSpec FR-352 `insufficient-data`).
    InsufficientData {
        /// The values the window held.
        count: u64,
        /// The window minimum.
        min_count: u64,
    },
    /// `match-undetermined` (ADR-023 HV-4): a hyper item's `match` block was
    /// refused or incomplete at a reachable joint step.
    MatchUndetermined,
    /// `vacuous-match` (ADR-023 HM-7): a hyper item's non-empty universal
    /// `match` is satisfied by no fair tuple of universal behaviours.
    VacuousMatch,
    /// `mapping-undetermined` (ADR-020 RE-4): a refinement's mapping row or
    /// step-row argument was refused or incomplete at a reachable state.
    MappingUndetermined,
    /// FR-148's typed product-level environment-assumption relation could not
    /// be established. This remains inconclusive and is never an FSpec
    /// `RefinementFailure`.
    ProtocolAssumptionNotEstablished(crate::refinement::ProtocolAssumptionWitness),
    /// The core rejected a certificate, retaining its failing rule and locus.
    CertificateRejected {
        /// The check rule that failed.
        rule: CertificateRule,
        /// Where the rule failed.
        at: SharedCertificateLocus,
    },
    /// `replay_parity`: the counterexample's E9 replay settled
    /// `inconclusive`, so the reason travels with the cause.
    ReplayParity(DisagreementCause),
    /// The original refinement replay disagreement shared with its native report.
    RetainedRefinementReplayParity(
        crate::model_check::refinement_replay::RetainedRefinementReplayParity,
    ),
    /// `replay_refused`: the counterexample's E9 replay refused (an
    /// identity mismatch, a decode refusal, a stale dependency, a limit
    /// reached), carrying the refusal's catalog code
    /// ([`ReplayRefusal::code`]). A fault is never this cause: it settles
    /// [`TerminalValue::Failed`].
    ReplayRefused(Code),
    /// `replay_refused` for a replay read refused by the run's
    /// `replay.input_bytes` bound: the refusal's code
    /// (`stage_limit_exceeded`), its cause (`input-bytes-exceeded`) and the
    /// setting that raises the bound (`replay.input_bytes`), as
    /// `LimitReached` names its limit (FR-940-AC-22).
    ReplayRefusedAtBound {
        /// The refusal's catalog code.
        code: Code,
        /// The refusal's catalog cause.
        cause: &'static str,
        /// The setting that raises the bound.
        setting: &'static str,
        /// The original numeric byte bound and full attempted input size.
        exceeded: crate::BoundExceeded,
    },
    /// A replay re-read stopped at a stage limit other than
    /// `replay.input_bytes` (an `i2.*` reader or native-join limit): the
    /// refusal's code, and the limit itself, which names its setting, its
    /// configured bound and the count the refused charge would have reached
    /// (FR-255-AC-58, FR-255 Behavior 1).
    ReplayRefusedAtLimit {
        /// The refusal's catalog code.
        code: Code,
        /// The limit reached.
        limit: Box<fsl_foundation::diagnostic::LimitExceeded>,
    },
    /// A requested package or refinement identity differs from the current
    /// package or refinement identity (FR-149, FR-282, FR-331).
    StaleDependency {
        /// The identity the request or certificate names.
        requested: StaleIdentity,
        /// The identity the current package or request names.
        recompiled: StaleIdentity,
    },
    /// `scalar_agrees`: a scalar-parity counterexample (FR-357), operator-
    /// or function-level, did not reproduce, because the exact outcome
    /// equals the generated one. The harness reported a divergence there is
    /// none of: a harness defect. The agreement names the claim and the
    /// outcome, and no predicate verdict.
    ScalarAgrees(ScalarAgreement),
    /// FR-235 (ADR-026 TD-6): EN-6 found no admitted violation, but no
    /// initial state reaches a time-divergent behaviour, so the proof is
    /// vacuous.
    NoAdmittedBehaviour,
    /// FR-235 (ADR-026 CT-2): EN-6 found a violating symbolic lasso, but no
    /// concrete timed lasso through it was found; or a finite trap stem that
    /// cannot show its final delay (FSpec FR-712).
    LassoNotConcretized,
    /// AMC-rtb's high-mode criterion failed; the test is sufficient and
    /// not necessary, so it decides nothing (ADR-026 RT-6).
    SufficientTestFailed,
    /// FR-250: a hybrid solver result that proves nothing (`δ-sat`, a
    /// flowpipe meeting the unsafe set, `unknown`, or a method not sound for
    /// its outcome). The path the solver reported, if any, stays as
    /// unverified evidence with the outcome of its FR-450 replay.
    SolverInconclusive {
        /// The reported trace, checked against the claim's model.
        trace: Option<Box<HybridTrace>>,
        /// The replay outcomes kept with the trace; `None` when it was not
        /// replayed.
        replay: Option<Box<ReplayRecord>>,
    },
    /// A sound bounded solver proof did not cover every state the claim reads.
    InsufficientHorizon {
        /// The proof's time bound.
        horizon: SolverHorizon,
        /// The proof's jump bound.
        jumps: u64,
        /// Which dimensions the solver established complete.
        exhaustive: BTreeSet<BoundDimension>,
    },
    /// FR-169 (ADR-022 GV-1, RU-5): every initial state of a state-graph
    /// `possible` item has a replayed witness, but the run a limit stopped,
    /// or that ended with open nodes, did not rule out a reachable undefined
    /// evaluation of the target.
    WellDefinednessUnchecked {
        /// Each witness's source, in initial-state order.
        sources: Vec<WitnessSource>,
    },
    /// ADR-021 RV-2: a selected reduction's preservation-table row reads
    /// "no" for the claim's form.
    ReductionNotPreserving {
        /// The first selected reduction the table refuses.
        reduction: ReductionKind,
        /// The claim's property form.
        form: PropertyForm,
    },
    /// ADR-021 RV-2: a state-graph reduction's preservation-table row reads
    /// "no" for the claim's form.
    StateGraphReductionNotPreserving {
        /// The first selected reduction the table refuses.
        reduction: ReductionKind,
        /// The state-graph claim's property form.
        form: StateGraphPropertyForm,
    },
    /// ADR-021 RV-3: a symmetry declaration's initial states are not closed
    /// under its group.
    SymmetryBroken {
        /// The declaration's population.
        population: DeclarationKey,
        /// Why.
        cause: SymmetryBrokenCause,
    },
    /// ADR-021 RV-4: the run completed with no counterexample and reached
    /// boundary states of its state constraint.
    ConstraintReached {
        /// The boundary states the run stored.
        boundary_states: u64,
    },
    /// ADR-021 RV-5: a partial-order run completed to its search horizon
    /// with no counterexample. A reduced graph does not keep short
    /// counterexamples short, so the horizon proves no bound.
    ReductionHorizon {
        /// The search horizon.
        max_depth: u64,
    },
    /// ADR-025 MB-4 (FSpec FR-439): the run completed with no
    /// counterexample and left a store of at least one state unexpanded
    /// under a memory bound.
    MemoryBoundReached {
        /// The bound, by the request member that raises it, and its value.
        bound: MemoryBound,
        /// The bound-limited states.
        states: u64,
    },
    /// ADR-027 AE-4 (FSpec FR-428): the run completed with no counterexample
    /// and left an `activate` step of at least one state unexpanded at
    /// `max_live_instances`.
    InstanceBoundReached {
        /// The bound, by the request member that raises it, and its value.
        bound: InstanceBound,
        /// The instance-limited states.
        states: u64,
    },
    /// FSpec FR-380, FR-488 and FR-492, `premise-unproved{premise, result}`: a
    /// premise slot of a planner-local item is neither `proved` nor
    /// `supplied`. Only `planner` constructs it; no provider's entry carries
    /// it (FSL FR-529).
    PremiseUnproved {
        /// The premise slot index (for a transfer item, the premise item's
        /// `request_index`).
        premise: u64,
        /// The premise's outcome.
        result: PremiseOutcome,
    },
    /// FSpec FR-380, FR-488 and FR-492,
    /// `transfer-not-preserving{reason}`: a stuttering or fairness fact of the
    /// transfer fails. Only `planner` constructs it (FSL FR-529).
    TransferNotPreserving {
        /// Which fact fails.
        reason: TransferReason,
    },
    /// FSpec FR-331 `provider-answer-unconfirmed{premise}`: a provider
    /// answered a `composition` item `proved` and the request's own
    /// `component-guarantee` settlements do not confirm it. Only the
    /// producer's proof guard constructs it; no provider's entry carries it
    /// (FSL FR-1044).
    ProviderAnswerUnconfirmed {
        /// The `premises` index of the first `component-guarantee` entry the
        /// request does not hold or does not settle `proved`.
        premise: u64,
    },
    /// FSpec FR-331 `proof-not-certified{basis, certification}`: the request
    /// requires certified proofs and no core check stands behind this one.
    /// Only the certified-proof requirement constructs it (FSL FR-1052).
    ProofNotCertified {
        /// The basis of the proof; none for a planner result, which has no
        /// basis object.
        basis: Option<Box<ProofBasis>>,
        /// Who stands behind the proof.
        certification: Certification,
    },
    /// The original shared proof withheld by the certified-proof policy.
    RetainedProofNotCertified(RetainedUncertifiedProof),
    /// ADR-036 PA-20 (FSL FR-573): a protocol analysis that settled
    /// `inconclusive` for a cause other than its horizon, which settles
    /// `bound-reached`.
    ProtocolAnalysis(crate::protocol_analysis::InconclusiveCause),
}

/// The `result` of a `premise-unproved` cause (FSpec FR-331): the premise's
/// FR-331 result value, `absent` for an unfilled slot, or `assumption` for a
/// premise supplied only as an assumption.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PremiseOutcome {
    /// The premise's result value.
    Label(crate::outcome::ItemLabel),
    /// The slot is unfilled.
    Absent,
    /// The premise is supplied only as an assumption.
    Assumption,
}

/// The `reason` of a `transfer-not-preserving` cause (FSpec FR-331).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TransferReason {
    /// `fragment`: the clause lies outside the stuttering-invariant fragment
    /// at `operator`, the first such operator in clause order.
    Fragment {
        /// The operator's spelling.
        operator: String,
    },
    /// `fairness`: no supplied premise implies `constraint`.
    Fairness {
        /// The unimplied `F_P` constraint.
        constraint: FairnessConstraint,
    },
    /// `stutter-closure`: the liveness premise is over maximal behaviours.
    StutterClosure,
}

/// The domain-specific identity retained by a stale-dependency result.
/// A refinement name is a refinement identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StaleIdentity {
    /// An FR-149 refinement name.
    Refinement(String),
}

/// The instance bound a run used (ADR-027 AE-4): the value of the request
/// member `max_live_instances`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InstanceBound {
    /// The value of `max_live_instances`.
    pub value: u64,
}

impl InstanceBound {
    /// The request member that raises the bound.
    pub const MEMBER: &'static str = "max_live_instances";
}

/// The instance bound a terminal record over an `on each` protocol states
/// (ADR-027 AE-4): the bound its run used and whether a state of the run was
/// instance-limited.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StatedInstanceBound {
    /// The bound.
    pub bound: InstanceBound,
    /// Whether a state of the run was instance-limited.
    pub reached: bool,
}

/// A request's memory bound member (ADR-025 MB-2, FR-225).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MemoryBoundMember {
    /// `max_store_buffer`, the entries per thread's buffer under `tso`.
    MaxStoreBuffer,
    /// `max_messages`, the live messages per location under `ra`.
    MaxMessages,
}

impl MemoryBoundMember {
    /// The request member's spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MaxStoreBuffer => "max_store_buffer",
            Self::MaxMessages => "max_messages",
        }
    }
}

/// A memory bound a run used: the request member and its value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MemoryBound {
    /// The member.
    pub member: MemoryBoundMember,
    /// Its value.
    pub value: u64,
}

/// The memory bound a terminal record states (ADR-025 MB-2, FR-225): the
/// bound its run used and whether a state of the run reached it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StatedMemoryBound {
    /// The bound.
    pub bound: MemoryBound,
    /// Whether a state of the run was bound-limited (MB-3).
    pub reached: bool,
}

impl InconclusiveCause {
    /// The cause of a refused replay: `replay_refused` with the refusal's
    /// code, naming the cause and the setting when the run's
    /// `replay.input_bytes` bound refused it (FR-940-AC-22).
    pub fn from_replay_refusal(refusal: &ReplayRefusal) -> Self {
        match refusal {
            ReplayRefusal::Request(crate::ReplayRequestRefusal::BoundExceeded(exceeded)) => {
                Self::ReplayRefusedAtBound {
                    code: refusal.code(),
                    cause: "input-bytes-exceeded",
                    setting: "replay.input_bytes",
                    exceeded: *exceeded,
                }
            }
            ReplayRefusal::Package(admission)
            | ReplayRefusal::PackageWithIdentity {
                refusal: admission, ..
            } => match admission.limit() {
                Some(limit) => Self::ReplayRefusedAtLimit {
                    code: refusal.code(),
                    limit: Box::new(limit),
                },
                None => Self::ReplayRefused(refusal.code()),
            },
            ReplayRefusal::Recompile {
                refusal: compile, ..
            } => match &**compile {
                crate::spine::CompileRefusal::Limit(limit) => Self::ReplayRefusedAtLimit {
                    code: refusal.code(),
                    limit: Box::new(limit.clone()),
                },
                _ => Self::ReplayRefused(refusal.code()),
            },
            _ => Self::ReplayRefused(refusal.code()),
        }
    }

    /// The cause's FR-331 wire spelling.
    #[implements("FR-290-AC-16")]
    #[implements("FR-630-AC-14")]
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::CrossCheckDisagreement { .. } => "cross-check-disagreement",
            Self::OpenHistory => "open-history",
            Self::KaniVacuousProof => KANI_VACUOUS_PROOF_KIND,
            Self::BoundReached { .. } => "bound-reached",
            Self::InductionNotClosed { .. } => "induction-not-closed",
            Self::HypothesesNotEstablished { .. } => "hypotheses-not-established",
            Self::UndecidedSuccessor => "undecided-successor",
            Self::NoInitialState => "no-initial-state",
            Self::FingerprintCollisionBound { .. } => "fingerprint-collision-bound",
            Self::RefutedIgnoringConstraints => "refuted-ignoring-constraints",
            Self::NoInstance => "no-instance",
            Self::TemporalPending => "pending",
            Self::TemporalIndeterminate => "indeterminate",
            Self::InsufficientData { .. } => "insufficient-data",
            Self::MatchUndetermined => "match-undetermined",
            Self::VacuousMatch => "vacuous-match",
            Self::MappingUndetermined => "mapping-undetermined",
            Self::ProtocolAssumptionNotEstablished(_) => "protocol-assumption-not-established",
            Self::CertificateRejected { .. } => "certificate-rejected",
            Self::ReplayParity(_) | Self::RetainedRefinementReplayParity(_) => REPLAY_PARITY_KIND,
            Self::ReplayRefused(_)
            | Self::ReplayRefusedAtBound { .. }
            | Self::ReplayRefusedAtLimit { .. } => REPLAY_REFUSED_KIND,
            Self::StaleDependency { .. } => "stale-dependency",
            Self::ScalarAgrees(_) => "scalar-agrees",
            Self::SolverInconclusive { .. } => "solver-inconclusive",
            Self::InsufficientHorizon { .. } => "insufficient-horizon",
            Self::SufficientTestFailed => "sufficient-test-failed",
            Self::NoAdmittedBehaviour => "no-admitted-behaviour",
            Self::LassoNotConcretized => "lasso-not-concretized",
            Self::WellDefinednessUnchecked { .. } => "well-definedness-unchecked",
            Self::ReductionNotPreserving { .. } => "reduction-not-preserving",
            Self::StateGraphReductionNotPreserving { .. } => "reduction-not-preserving",
            Self::SymmetryBroken { .. } => "symmetry-broken",
            Self::ConstraintReached { .. } => "constraint-reached",
            Self::ReductionHorizon { .. } => "reduction-horizon",
            Self::MemoryBoundReached { .. } => "memory-bound-reached",
            Self::InstanceBoundReached { .. } => "instance-bound-reached",
            Self::PremiseUnproved { .. } => PREMISE_UNPROVED_KIND,
            Self::TransferNotPreserving { .. } => TRANSFER_NOT_PRESERVING_KIND,
            Self::ProviderAnswerUnconfirmed { .. } => PROVIDER_ANSWER_UNCONFIRMED_KIND,
            Self::ProofNotCertified { .. } | Self::RetainedProofNotCertified(_) => {
                PROOF_NOT_CERTIFIED_KIND
            }
            Self::ProtocolAnalysis(cause) => cause.as_str(),
        }
    }

    /// Bytes this cause adds to an encoded record beyond its fixed size:
    /// the nested witness records and failure of a parity disagreement.
    #[implements("FR-069-AC-4")]
    fn measured_bytes(&self) -> usize {
        match self {
            Self::CrossCheckDisagreement { tool, .. } => tool.len(),
            Self::KaniVacuousProof
            | Self::OpenHistory
            | Self::BoundReached { .. }
            | Self::InductionNotClosed { .. }
            | Self::HypothesesNotEstablished { .. }
            | Self::UndecidedSuccessor
            | Self::NoInitialState
            | Self::FingerprintCollisionBound { .. }
            | Self::RefutedIgnoringConstraints
            | Self::NoInstance
            | Self::TemporalPending
            | Self::TemporalIndeterminate
            | Self::InsufficientData { .. }
            | Self::MatchUndetermined
            | Self::VacuousMatch
            | Self::MappingUndetermined
            | Self::ProtocolAssumptionNotEstablished(_)
            | Self::SufficientTestFailed
            | Self::NoAdmittedBehaviour
            | Self::LassoNotConcretized
            | Self::CertificateRejected { .. }
            | Self::SolverInconclusive { .. }
            | Self::InsufficientHorizon { .. }
            | Self::ReductionNotPreserving { .. }
            | Self::StateGraphReductionNotPreserving { .. }
            | Self::StaleDependency { .. }
            | Self::ConstraintReached { .. }
            | Self::ReductionHorizon { .. }
            | Self::MemoryBoundReached { .. }
            | Self::InstanceBoundReached { .. }
            | Self::PremiseUnproved { .. }
            | Self::TransferNotPreserving { .. }
            | Self::ProviderAnswerUnconfirmed { .. }
            | Self::ProofNotCertified { .. }
            | Self::RetainedProofNotCertified(_)
            | Self::ProtocolAnalysis(_) => 0,
            Self::SymmetryBroken { population, cause } => {
                let SymmetryBrokenCause::InitialStatesNotClosed { generator, .. } = cause;
                let moved: usize = generator
                    .maps()
                    .values()
                    .map(|map| {
                        map.iter()
                            .map(|(from, to)| from.len().saturating_add(to.len()))
                            .sum::<usize>()
                    })
                    .sum();
                population
                    .package
                    .len()
                    .saturating_add(population.node.len())
                    .saturating_add(moved)
            }
            Self::WellDefinednessUnchecked { .. } => 0,
            Self::ReplayParity(cause) => cause.measured_bytes(),
            Self::RetainedRefinementReplayParity(retained) => retained.cause().measured_bytes(),
            Self::ReplayRefused(_)
            | Self::ReplayRefusedAtBound { .. }
            | Self::ReplayRefusedAtLimit { .. } => 0,
            Self::ScalarAgrees(agreement) => agreement.measured_bytes(),
        }
    }
}

/// FR-331's `inconclusive` cause as an envelope reports it (ADR-013 O-16
/// inconclusive row): a closed set covering Kani and ValueValidity vacuity,
/// as well as the other typed inconclusive causes.
#[derive(Debug)]
pub enum ReportedInconclusiveCause<'a> {
    /// `kani_vacuous_proof`: either a `Proved` run with zero SUCCESS checks,
    /// derived from its `Checks { success_checks: 0 }` basis, or a
    /// ValueValidity inconclusive result whose premises admit no assignment.
    KaniVacuousProof,
    /// The cause of a `TerminalValue::Inconclusive`.
    Cause(&'a InconclusiveCause),
}

/// The code a `declined` result carries, in the registry it belongs to.
/// Codes are never remapped across registries: a STD-001 registry code
/// (IR's `kani_*` codes among them) is never spelled as an FSL catalog code,
/// and the reverse. The `Std001` arm names the registry, not an issuer, and
/// refuses no unregistered code: `Std001Code`'s own form check is all.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeclineCode {
    /// An FSL catalog code.
    Fsl(Code),
    /// A STD-001 registry code.
    Std001(Std001Code),
}

/// One FR-331 terminal record's result value (ADR-013 O-16 proof column).
/// FR-331's `results` vocabulary admits eight wire values and `measured`
/// is a ninth; this type names seven of the proof column's and `measured`
/// (FR-192), with `Proved`
/// distinguishing a vacuous run (zero SUCCESS checks, FR-331-AC-8's
/// `inconclusive`) from an ordinary one by its own field rather than by a
/// second variant (ADR-013 C-09), so the category-mapping reader can tell
/// them apart without inspecting anything but this value.
///
/// filament:canonical
#[derive(Debug)]
pub enum TerminalValue {
    /// Storage-only sharing of one request-admitted original native value.
    /// This never introduces a distinct result or cause on the wire.
    Shared(std::sync::Arc<TerminalValue>),
    /// Storage-only byte-read proof view over the same admitted original source.
    /// Logical result/basis stay unchanged; certification has its read ceiling.
    ProofView(RetainedProofView),
    /// A proof carrying its strength and exactly one certification.
    /// A zero-check `Checks` basis is vacuous (category `inconclusive`);
    /// every other basis maps to `success`, with any certification.
    Proved {
        /// How the claim was established.
        basis: ProofBasis,
        /// Who produced or checked the proof (ADR-018 PC-1).
        certification: Certification,
    },
    /// A backend result of `tested`: `success` category, but never promoted
    /// to `proved` and never counted as proof evidence.
    Tested,
    /// A backend result of `refuted`: the property does not hold.
    Refuted,
    /// A backend result of `declined`, `invalid-input` or
    /// `incomplete-input`, collapsed to one typed cause, with the code of
    /// the refusal it settles (FR-121).
    Declined {
        /// The typed refusal cause.
        cause: ProofRefusalCause,
        /// The refusal's catalog code.
        code: DeclineCode,
    },
    /// A backend result of `unsupported`.
    Unsupported(UnavailabilityCause),
    /// A backend result of `incomplete`.
    Incomplete(IncompleteCause),
    /// A request-funded shared incomplete cause retained by repeated output
    /// rows. The wire value is identical to [`TerminalValue::Incomplete`];
    /// the shared form avoids duplicating a non-copyable semantic cause.
    IncompleteShared(std::sync::Arc<IncompleteCause>),
    /// A backend result of `inconclusive`, with its typed cause.
    Inconclusive(InconclusiveCause),
    /// A backend result of `failed`: the tool itself failed.
    Failed,
    /// FR-331's provider-defined failure while reading or writing model-check
    /// spill storage.
    SpillStorageFailed(SpillStorageFailure),
    /// FR-291: a `failed` result whose cause is a plugin-run failure.
    ToolFailed(ToolFailure),
    /// FR-192: a completed statistical run's `measured` result, on its own
    /// axis with no truth and no basis; never proof evidence (ADR-024
    /// SV-1, SV-10).
    Measured(Box<StatisticalVerdict>),
}

/// FR-331's stable cause for a model-check scratch-store failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SpillStorageFailure {
    /// The affected frontier or seen set.
    pub store: &'static str,
    /// The failed create/read/write/flush/verify/close/remove operation.
    pub operation: &'static str,
    /// Stable platform-neutral storage error category.
    pub category: &'static str,
    /// The affected segment, if the operation names one.
    pub segment: Option<u64>,
}

impl ReportedInconclusiveCause<'_> {
    /// The cause's wire spelling: a vacuous proof's, or the cause's own.
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::KaniVacuousProof => KANI_VACUOUS_PROOF_KIND,
            Self::Cause(cause) => cause.as_str(),
        }
    }
}

impl TerminalValue {
    /// Borrow the effective storage through shared handles. A proof-cap leaf
    /// remains visible; proof_view supplies its basis and effective certification.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn native_value(&self) -> &Self {
        let mut value = self;
        while let Self::Shared(original) = value {
            value = original.as_ref();
        }
        value
    }

    fn invalid_not_markov(&self) -> bool {
        matches!(
            self.native_value(),
            Self::Unsupported(UnavailabilityCause::NotMarkov(cause))
                if cause.post_states == 1
                    || u64::try_from(cause.post_state_examples.len()).ok()
                        != Some(cause.post_states.min(2))
                    || cause.post_state_examples.windows(2).any(|pair| pair[0] >= pair[1])
        )
    }

    /// Whether this value is a `certificate-rejected` settlement whose rule
    /// FSpec FR-331's Certification table does not list at its locus. The
    /// analyze/prove writer must fault the route rather than publish this
    /// inconsistent terminal record.
    #[implements("FR-338-AC-13")]
    pub fn is_unlisted_certificate_rejection(&self) -> bool {
        matches!(
            self.native_value(),
            Self::Inconclusive(InconclusiveCause::CertificateRejected { rule, at })
                if !rule.listed_at(at.as_locus())
        )
    }

    /// Map this value to its ADR-013 O-16 category. Exhaustive with no `_`
    /// arm; a further `TerminalValue` variant fails this match to compile
    /// rather than silently falling into an existing row (FR-069's
    /// Behavior: "one exhaustive function with no `_` fallback arm").
    #[implements("FR-069-AC-1")]
    pub fn category(&self) -> Category {
        match self {
            Self::Shared(original) => original.category(),
            Self::ProofView(view) => view.original_value().category(),
            Self::Inconclusive(InconclusiveCause::TemporalPending) => Category::Pending,
            Self::Inconclusive(InconclusiveCause::TemporalIndeterminate) => Category::Indeterminate,
            Self::Proved {
                basis: ProofBasis::Checks { success_checks: 0 },
                ..
            }
            | Self::Inconclusive(_) => Category::Inconclusive,
            Self::Proved {
                basis:
                    ProofBasis::Checks { .. }
                    | ProofBasis::Exhaustive
                    | ProofBasis::ZoneCertified
                    | ProofBasis::BoundedComplete { .. }
                    | ProofBasis::Inductive { .. }
                    | ProofBasis::ClosedForm { .. }
                    | ProofBasis::ExactValue { .. }
                    | ProofBasis::ValueBounds { .. }
                    | ProofBasis::BoundedSolver { .. }
                    | ProofBasis::InductiveSolver { .. }
                    | ProofBasis::Witness { .. }
                    | ProofBasis::Reduced { .. },
                ..
            }
            | Self::Tested => Category::Success,
            Self::Refuted => Category::Violation,
            Self::Declined { .. } => Category::Refusal,
            Self::Unsupported(_) => Category::Unsupported,
            Self::Incomplete(_) | Self::IncompleteShared(_) => Category::Incomplete,
            Self::Failed | Self::SpillStorageFailed(_) | Self::ToolFailed(_) => {
                Category::InternalFailure
            }
            // FR-192 (ADR-024 RU-2): a rejected measurement fails the
            // pipeline as a violation does.
            Self::Measured(verdict) => match verdict.decision {
                Decision::Accepted => Category::Success,
                Decision::Rejected => Category::Violation,
                Decision::Undecided(_) => Category::Inconclusive,
            },
        }
    }

    /// The typed cause of a vacuous proof, if this value is one.
    #[implements("FR-069-AC-1")]
    pub fn vacuous_proof_cause(&self) -> Option<ReportedInconclusiveCause<'_>> {
        match self.proof_basis() {
            Some(ProofBasis::Checks { success_checks: 0 }) => {
                Some(ReportedInconclusiveCause::KaniVacuousProof)
            }
            _ => None,
        }
    }

    /// The typed cause of this value's `inconclusive` category: a vacuous
    /// proof's `KaniVacuousProof`, or an `Inconclusive` value's own cause;
    /// `None` for every other value.
    #[implements("FR-069-AC-1")]
    pub fn inconclusive_cause(&self) -> Option<ReportedInconclusiveCause<'_>> {
        match self {
            Self::Shared(original) => original.inconclusive_cause(),
            Self::Inconclusive(InconclusiveCause::KaniVacuousProof) => {
                Some(ReportedInconclusiveCause::KaniVacuousProof)
            }
            Self::Inconclusive(cause) => Some(ReportedInconclusiveCause::Cause(cause)),
            Self::Proved { .. } | Self::ProofView(_) => self.vacuous_proof_cause(),
            Self::Tested
            | Self::Refuted
            | Self::Declined { .. }
            | Self::Unsupported(_)
            | Self::Incomplete(_)
            | Self::IncompleteShared(_)
            | Self::Failed
            | Self::SpillStorageFailed(_)
            | Self::ToolFailed(_)
            | Self::Measured(_) => None,
        }
    }

    /// Borrow the incomplete cause regardless of whether this terminal row
    /// owns it or shares a request-funded cause with sibling rows.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn incomplete_cause(&self) -> Option<&IncompleteCause> {
        match self.native_value() {
            Self::Incomplete(cause) => Some(cause),
            Self::IncompleteShared(cause) => Some(cause),
            _ => None,
        }
    }

    /// Borrow the original proof basis through storage-only sharing.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn proof_basis(&self) -> Option<&ProofBasis> {
        self.proof_view().map(|(basis, _)| basis)
    }

    /// Read the original proof certification through storage-only sharing.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn certification(&self) -> Option<Certification> {
        self.proof_view().map(|(_, certification)| certification)
    }

    /// ADR-013 C-09's replay-refusal row, for a refusal of a counterexample's
    /// E9 replay (a refusal after a backend run): `Inconclusive` with
    /// `ReplayRefused` carrying the refusal's code, or [`Self::Failed`] when
    /// the refusal is a fault (`ReplayRefusal::Fault`, or
    /// `ReplayRefusal::Admission` with `AdmissionFailure::Fault`), so a
    /// defect stays a tool failure. A refusal before any backend run is no
    /// replay refusal: it settles `declined` (FR-121).
    pub fn from_replay_refusal(refusal: &ReplayRefusal) -> Self {
        match refusal {
            ReplayRefusal::Fault(_) | ReplayRefusal::Admission(AdmissionFailure::Fault(_)) => {
                Self::Failed
            }
            _ => Self::Inconclusive(InconclusiveCause::from_replay_refusal(refusal)),
        }
    }

    /// FR-121's call-site-refusal row, for a refusal before any backend run:
    /// the obligation's own input is refused, so a non-fault refusal settles
    /// `Declined` with cause `InvalidInput` and the refusal's own code
    /// ([`CallSiteRefusal::code`]); `CallSiteRefusal::Fault` settles
    /// [`Self::Failed`], so a defect stays a tool failure.
    pub fn from_call_site_refusal(refusal: &CallSiteRefusal) -> Self {
        match refusal {
            CallSiteRefusal::Fault(_) => Self::Failed,
            CallSiteRefusal::Compile { .. }
            | CallSiteRefusal::ModelIntake { .. }
            | CallSiteRefusal::DependencyInput(_)
            | CallSiteRefusal::Import { .. }
            | CallSiteRefusal::Dependency { .. }
            | CallSiteRefusal::UnknownFunction { .. }
            | CallSiteRefusal::UnknownOperation { .. }
            | CallSiteRefusal::NotAnOperationOwner { .. }
            | CallSiteRefusal::AmbiguousOperation { .. }
            | CallSiteRefusal::UnknownClause { .. }
            | CallSiteRefusal::UnknownField { .. }
            | CallSiteRefusal::UnknownPopulation { .. }
            | CallSiteRefusal::UnknownImport { .. }
            | CallSiteRefusal::UnknownImportedFunction { .. }
            | CallSiteRefusal::NotImportable { .. } => Self::Declined {
                cause: ProofRefusalCause::InvalidInput,
                code: DeclineCode::Fsl(refusal.code()),
            },
        }
    }

    /// Bytes this value adds to an encoded record beyond its fixed size.
    #[implements("FR-069-AC-4")]
    fn measured_bytes(&self) -> usize {
        match self {
            Self::Shared(original) => original.measured_bytes(),
            Self::ProofView(view) => view.original_value().measured_bytes(),
            Self::Inconclusive(cause) => cause.measured_bytes(),
            Self::Proved { .. }
            | Self::Tested
            | Self::Refuted
            | Self::Declined { .. }
            | Self::Unsupported(_)
            | Self::Failed
            | Self::SpillStorageFailed(_)
            | Self::ToolFailed(_) => 0,
            Self::Incomplete(cause) => cause.measured_bytes(),
            Self::IncompleteShared(cause) => cause.measured_bytes(),
            Self::Measured(verdict) => verdict.measured_bytes(),
        }
    }
}

/// One requested item's FR-331 terminal record: its `request_index` and its
/// result value. A backend reports exactly one per `request_index`
/// (ADR-013 O-24), and a consumer joins on the index, never on text.
///
/// filament:canonical
#[derive(Debug)]
pub struct TerminalRecord<D = crate::RecordedDiagnosticStream> {
    request_index: RequestIndex,
    /// The producing backend, present when this record was settled from a
    /// replay result through the public constructor.  Legacy provider-side
    /// values assembled inside FSL use the crate-private `from_value` helper
    /// and are completed with the envelope's manifest identity on read.
    backend: Option<BackendId>,
    value: TerminalValue,
    /// What the SMT backend reported of its independent cross-check: a run
    /// on a `proved` record alone, or the warning that none ran (FR-290).
    cross_check: Option<CrossCheckRun>,
    /// Non-semantic warnings retained from the model-check settlement.
    warnings: warning_retention::TerminalWarnings,
    /// Completion and original typed causes from only the pair producer.
    load_buffering_diagnostics: Option<D>,
    /// Genuine authority captured at verdict settlement; never read from wire.
    verdict_cancellation: Option<fsl_foundation::budget::VerdictCancellation>,
    replay: Option<ReplayResult>,
    protocol_analysis_key: Option<crate::protocol_analysis::ProtocolAnalysisKey>,
    protocol_analysis_root: Option<crate::RuntimeValuePath>,
    /// The one diagnostic a `failed` record carries, when its settlement
    /// names one (FR-192: an internal failure's
    /// `runtime_invariant`/`established-invariant-broken`, or an expansion
    /// stop's own cause).
    diagnostic: Option<CatalogCode>,
    exact_certificate: Option<Box<crate::ExactProbabilityCertificate>>,
    exact_certificate_document: Option<Box<[u8]>>,
    /// The other side's document of a `ValueBounds` proof (FR-1042).
    exact_counterpart_document: Option<Box<[u8]>>,
    /// The `detail` of `diagnostic`, keyed by FR-272 payload names, present
    /// exactly when a disposition settled the record (FR-281, FR-286).
    disposition_detail: Option<serde_json::Map<String, serde_json::Value>>,
    /// Whether a request disposition settled the record before any backend
    /// produced a result (FR-621 `settled_by: "disposition"`).
    disposed: bool,
    /// The `detail` of `diagnostic` for a record an engine settled, naming
    /// what the refusal concerns (a replayed trace step's position).
    diagnostic_detail: Option<serde_json::Map<String, serde_json::Value>>,
    recording_diagnostic: Option<crate::outcome::RecordingDiagnostic>,
    recording_document_diagnostics: Option<crate::outcome::RecordingDocumentDiagnostics>,
    /// Backend spelling retained while the actual reference runtime was live.
    /// The original native cause remains in `value` for settlement and replay.
    backend_transition: Option<crate::ReferenceOutput>,
    backend_verdict: Option<crate::ReferenceOutput>,
    backend_basis: Option<crate::ReferenceOutput>,
}

/// The non-value fields of a terminal record, moved out without copying its
/// diagnostic, warning, replay, or certificate owners.
#[derive(Debug)]
pub struct TerminalRecordParts<D = crate::RecordedDiagnosticStream> {
    request_index: RequestIndex,
    backend: Option<BackendId>,
    cross_check: Option<CrossCheckRun>,
    warnings: warning_retention::TerminalWarnings,
    load_buffering_diagnostics: Option<D>,
    verdict_cancellation: Option<fsl_foundation::budget::VerdictCancellation>,
    replay: Option<ReplayResult>,
    protocol_analysis_key: Option<crate::protocol_analysis::ProtocolAnalysisKey>,
    protocol_analysis_root: Option<crate::RuntimeValuePath>,
    diagnostic: Option<CatalogCode>,
    recording_diagnostic: Option<crate::outcome::RecordingDiagnostic>,
    recording_document_diagnostics: Option<crate::outcome::RecordingDocumentDiagnostics>,
    exact_certificate: Option<Box<crate::ExactProbabilityCertificate>>,
    exact_certificate_document: Option<Box<[u8]>>,
    exact_counterpart_document: Option<Box<[u8]>>,
    disposition_detail: Option<serde_json::Map<String, serde_json::Value>>,
    disposed: bool,
    diagnostic_detail: Option<serde_json::Map<String, serde_json::Value>>,
    backend_transition: Option<crate::ReferenceOutput>,
    backend_verdict: Option<crate::ReferenceOutput>,
    backend_basis: Option<crate::ReferenceOutput>,
}

impl<D> TerminalRecordParts<D> {
    /// Put a transformed terminal value back with every original record field.
    #[implements("FR-226-AC-16")]
    #[must_use]
    pub fn with_value(self, value: TerminalValue) -> TerminalRecord<D> {
        TerminalRecord {
            request_index: self.request_index,
            backend: self.backend,
            value,
            cross_check: self.cross_check,
            warnings: self.warnings,
            load_buffering_diagnostics: self.load_buffering_diagnostics,
            verdict_cancellation: self.verdict_cancellation,
            replay: self.replay,
            protocol_analysis_key: self.protocol_analysis_key,
            protocol_analysis_root: self.protocol_analysis_root,
            diagnostic: self.diagnostic,
            recording_diagnostic: self.recording_diagnostic,
            recording_document_diagnostics: self.recording_document_diagnostics,
            exact_certificate: self.exact_certificate,
            exact_certificate_document: self.exact_certificate_document,
            exact_counterpart_document: self.exact_counterpart_document,
            disposition_detail: self.disposition_detail,
            disposed: self.disposed,
            diagnostic_detail: self.diagnostic_detail,
            backend_transition: self.backend_transition,
            backend_verdict: self.backend_verdict,
            backend_basis: self.backend_basis,
        }
    }
}
impl<D> TerminalRecord<D> {
    /// Consume this record into its terminal value and the untouched fields
    /// that preserve its request identity, warnings, diagnostics and evidence.
    #[implements("FR-226-AC-16")]
    #[must_use]
    pub fn into_parts(self) -> (TerminalRecordParts<D>, TerminalValue) {
        let Self {
            request_index,
            backend,
            value,
            cross_check,
            warnings,
            load_buffering_diagnostics,
            verdict_cancellation,
            replay,
            protocol_analysis_key,
            protocol_analysis_root,
            diagnostic,
            recording_diagnostic,
            recording_document_diagnostics,
            exact_certificate,
            exact_certificate_document,
            exact_counterpart_document,
            disposition_detail,
            disposed,
            diagnostic_detail,
            backend_transition,
            backend_verdict,
            backend_basis,
        } = self;
        (
            TerminalRecordParts {
                request_index,
                backend,
                cross_check,
                warnings,
                load_buffering_diagnostics,
                verdict_cancellation,
                replay,
                protocol_analysis_key,
                protocol_analysis_root,
                diagnostic,
                recording_diagnostic,
                recording_document_diagnostics,
                exact_certificate,
                exact_certificate_document,
                exact_counterpart_document,
                disposition_detail,
                disposed,
                diagnostic_detail,
                backend_transition,
                backend_verdict,
                backend_basis,
            },
            value,
        )
    }

    /// Move this diagnostic field into an already prepared outcome item.
    /// Return this terminal record with the field absent, the target owning the
    /// original field, and the target's previous field. All verdict and evidence
    /// fields stay in their original holders. This move allocates nothing and
    /// does not establish that the two supplied records describe the same run.
    /// The caller prepares the outcome item through the ordinary terminal route
    /// before diagnostic production can stop.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    #[must_use]
    pub fn move_load_buffering_diagnostics_to_outcome<E>(
        self,
        item: crate::OutcomeItem<E>,
    ) -> (TerminalRecord, crate::OutcomeItem<D>, Option<E>) {
        let mut diagnostic = None;
        let terminal = match self.try_map_load_buffering_diagnostics(|original| {
            diagnostic = original;
            Ok::<_, (Option<D>, core::convert::Infallible)>(None::<crate::RecordedDiagnosticStream>)
        }) {
            Ok(terminal) => terminal,
            Err((_, never)) => match never {},
        };
        let mut previous = None;
        let item = match item.try_map_load_buffering_diagnostics(|original| {
            previous = original;
            Ok::<_, (Option<E>, core::convert::Infallible)>(diagnostic)
        }) {
            Ok(item) => item,
            Err((_, never)) => match never {},
        };
        (terminal, item, previous)
    }

    /// Convert the independently owned diagnostic field while moving all verdict
    /// and evidence fields unchanged. On refusal, return this original holder
    /// and the converter's original failure; no pair, point or cause is copied.
    /// The converter retains its own admission policy. This transfer allocates
    /// nothing and supplies no diagnostic completion or provenance authority.
    ///
    /// # Errors
    /// The converter returns the original diagnostic field and failure by move.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    #[allow(
        clippy::result_large_err,
        reason = "Return the original native holder by move without allocating after a diagnostic denial"
    )]
    pub fn try_map_load_buffering_diagnostics<E, F>(
        self,
        convert: impl FnOnce(Option<D>) -> Result<Option<E>, (Option<D>, F)>,
    ) -> Result<TerminalRecord<E>, (Self, F)> {
        let Self {
            request_index,
            backend,
            value,
            cross_check,
            warnings,
            load_buffering_diagnostics,
            verdict_cancellation,
            replay,
            protocol_analysis_key,
            protocol_analysis_root,
            diagnostic,
            recording_diagnostic,
            recording_document_diagnostics,
            exact_certificate,
            exact_certificate_document,
            exact_counterpart_document,
            disposition_detail,
            disposed,
            diagnostic_detail,
            backend_transition,
            backend_verdict,
            backend_basis,
        } = self;
        match convert(load_buffering_diagnostics) {
            Ok(load_buffering_diagnostics) => Ok(TerminalRecord {
                request_index,
                backend,
                value,
                cross_check,
                warnings,
                load_buffering_diagnostics,
                verdict_cancellation,
                replay,
                protocol_analysis_key,
                protocol_analysis_root,
                diagnostic,
                recording_diagnostic,
                recording_document_diagnostics,
                exact_certificate,
                exact_certificate_document,
                exact_counterpart_document,
                disposition_detail,
                disposed,
                diagnostic_detail,
                backend_transition,
                backend_verdict,
                backend_basis,
            }),
            Err((load_buffering_diagnostics, original)) => Err((
                Self {
                    request_index,
                    backend,
                    value,
                    cross_check,
                    warnings,
                    load_buffering_diagnostics,
                    verdict_cancellation,
                    replay,
                    protocol_analysis_key,
                    protocol_analysis_root,
                    diagnostic,
                    recording_diagnostic,
                    recording_document_diagnostics,
                    exact_certificate,
                    exact_certificate_document,
                    exact_counterpart_document,
                    disposition_detail,
                    disposed,
                    diagnostic_detail,
                    backend_transition,
                    backend_verdict,
                    backend_basis,
                },
                original,
            )),
        }
    }

    /// Borrow this holder's original diagnostic field without projecting it.
    #[implements("FSpec-FR-331-AC-79")]
    #[implements("FR-226-AC-6")]
    pub fn load_buffering_diagnostics(&self) -> Option<&D> {
        self.load_buffering_diagnostics.as_ref()
    }

    /// Move the original diagnostic field into its final outcome holder.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    pub(crate) fn take_load_buffering_diagnostics(&mut self) -> Option<D> {
        self.load_buffering_diagnostics.take()
    }
}

/// Pre-funded storage for the public observation copy of a native recording
/// terminal. It contains no terminal, proof, context or native fact.
#[derive(Debug)]
pub struct RecordingObservationStorage {
    backend: Option<BackendId>,
    // The recording method's fixed exhaustive basis, never a proof terminal.
    uncertified_basis: Box<ProofBasis>,
}
impl RecordingObservationStorage {
    #[implements("FR-621-AC-36", "FR-621-AC-42", "FR-895-AC-58")]
    pub fn prepare(
        original: &fsl_eval::simulation::model::ReferenceBudget,
        cancel: &filament_exact::Cancel,
        backend: Option<&str>,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<Self, crate::NativeProtocolPrefixRefusal> {
        use crate::NativeProtocolPrefixRefusal as P;
        use filament_contract_model::NativeJoinChargeKind as K;
        // Fixed record copying and Arc-handle increments are funded before the
        // computation can deny; no late policy check is needed for a partial.
        crate::protocol_analysis::admit_recording_read_charge(
            original,
            cancel,
            K::Work,
            std::mem::size_of::<TerminalRecord>() as u128,
            locus,
        )?;
        let backend = backend
            .map(|text| {
                crate::protocol_analysis::admit_recording_read_charge(
                    original,
                    cancel,
                    K::Work,
                    text.len() as u128,
                    locus,
                )?;
                crate::protocol_analysis::admit_recording_read_charge(
                    original,
                    cancel,
                    K::Storage,
                    text.len() as u128,
                    locus,
                )?;
                let mut owned = String::new();
                owned.try_reserve_exact(text.len()).map_err(|_| {
                    P::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_eval::simulation::EncodingRefusal::Allocation {
                            requested: text.len(),
                        },
                    ))
                })?;
                owned.push_str(text);
                Ok::<_, P>(BackendId::new(owned))
            })
            .transpose()?;
        crate::protocol_analysis::admit_recording_read_charge(
            original,
            cancel,
            K::Storage,
            std::mem::size_of::<ProofBasis>() as u128,
            locus,
        )?;
        let uncertified_basis = Box::new(ProofBasis::Exhaustive);
        Ok(Self {
            backend,
            uncertified_basis,
        })
    }
}

impl TerminalRecord {
    /// Retain the backend transition spelling of the original native cause.
    #[must_use]
    #[implements("FR-940-AC-61")]
    pub fn with_backend_transition(mut self, transition: crate::ReferenceOutput) -> Self {
        self.backend_transition = Some(transition);
        self
    }

    /// The backend spelling prepared against the cause's actual runtime.
    pub fn backend_transition(&self) -> Option<&crate::ReferenceOutput> {
        self.backend_transition.as_ref()
    }

    /// Retain the complete backend verdict prepared by the original runtime.
    #[must_use]
    pub fn with_backend_verdict(mut self, verdict: crate::ReferenceOutput) -> Self {
        self.backend_verdict = Some(verdict);
        self
    }

    /// Borrow the complete backend verdict without rebuilding its references.
    pub fn backend_verdict(&self) -> Option<&crate::ReferenceOutput> {
        self.backend_verdict.as_ref()
    }

    /// Retain the complete basis spelling prepared against its actual runtime.
    #[must_use]
    #[implements("FR-940-AC-61", "FR-277-AC-14")]
    pub fn with_backend_basis(mut self, basis: crate::ReferenceOutput) -> Self {
        self.backend_basis = Some(basis);
        self
    }

    /// Borrow the backend basis without changing the native proof value.
    pub fn backend_basis(&self) -> Option<&crate::ReferenceOutput> {
        self.backend_basis.as_ref()
    }

    /// Preserve a backend output refusal's existing catalog diagnostic and
    /// member pointer beside the settlement that classified its typed cause.
    #[must_use]
    pub fn with_reference_output_error(mut self, error: &crate::ReferenceOutputError) -> Self {
        self.diagnostic = Some(error.catalog_code());
        self.diagnostic_detail = Some(serde_json::Map::from_iter([(
            "pointer".to_owned(),
            serde_json::Value::String(error.pointer().to_owned()),
        )]));
        self
    }

    /// Build a refuted terminal record from a replay result that reproduced
    /// a violation.  The backend identity is required evidence for the
    /// producing provider; a replay that did not settle `violation` is
    /// refused rather than being relabelled as `refuted`.
    ///
    /// ```compile_fail
    /// use fsl_replay::{RequestIndex, TerminalRecord, TerminalValue};
    ///
    /// // A terminal value alone is not enough evidence to construct a record.
    /// let _ = TerminalRecord::new(RequestIndex::new(0), TerminalValue::Refuted);
    /// ```
    ///
    /// The evidence-bearing constructor remains usable with a replay result:
    ///
    /// ```no_run
    /// use fsl_foundation::BackendId;
    /// use fsl_replay::{ReplayResult, RequestIndex, TerminalRecord};
    ///
    /// # let replay: ReplayResult = unimplemented!();
    /// let _ = TerminalRecord::new(
    ///     RequestIndex::new(0),
    ///     BackendId::new("backend"),
    ///     replay,
    /// );
    /// ```
    ///
    /// A successful proof likewise requires a producing backend.  There is no
    /// constructor that accepts a bare `Proved` value.
    ///
    /// ```compile_fail
    /// use fsl_replay::{RequestIndex, TerminalRecord};
    ///
    /// let _ = TerminalRecord::proved(RequestIndex::new(0), 1);
    /// ```
    ///
    /// A proved record with its required backend is a compiling control:
    ///
    /// ```
    /// use fsl_foundation::BackendId;
    /// use fsl_replay::{RequestIndex, TerminalRecord};
    ///
    /// let _ = TerminalRecord::proved(RequestIndex::new(0), BackendId::new("backend"), 1);
    /// ```
    #[implements("FR-072-AC-2")]
    pub fn new(
        request_index: RequestIndex,
        backend: BackendId,
        replay: ReplayResult,
    ) -> Result<Self, TerminalRecordRefusal> {
        match &replay {
            ReplayResult::Witness(arm) => match arm.settlement() {
                WitnessSettlement::ReproducedWithEvaluatedWitness
                    if arm.category() == Category::Violation => {}
                WitnessSettlement::ReproducedWithEvaluatedWitness => {
                    return Err(TerminalRecordRefusal::ReplayDidNotRefute(arm.category()));
                }
                WitnessSettlement::Inconclusive => {
                    return Err(TerminalRecordRefusal::ReplayDidNotRefute(
                        Category::Inconclusive,
                    ));
                }
            },
            ReplayResult::Input(_)
            | ReplayResult::ObservedTemporal(_)
            | ReplayResult::ModelGraph(_)
            | ReplayResult::ProtocolAnalysis(_)
            | ReplayResult::Hybrid(_) => {
                return Err(TerminalRecordRefusal::ReplayLacksWitness);
            }
        }
        Ok(Self {
            request_index,
            backend: Some(backend),
            value: TerminalValue::Refuted,
            replay: Some(replay),
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: None,
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
            disposition_detail: None,
            diagnostic_detail: None,
            recording_diagnostic: None,
            recording_document_diagnostics: None,
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed: false,
            cross_check: None,
            warnings: Vec::new().into(),
            load_buffering_diagnostics: None,
            verdict_cancellation: None,
        })
    }

    /// Build a proved record with the producing backend identity and the
    /// number of successful checks that established the proof.
    pub fn proved(request_index: RequestIndex, backend: BackendId, success_checks: u32) -> Self {
        Self::with_backend(
            request_index,
            backend,
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks },
                certification: Certification::Certified,
            },
        )
    }

    /// A temporal SMT proof accepted by FR-314's certificate checker.
    ///
    /// A record is produced only from the matching certified settlement;
    /// callers cannot label an uncertified result as an accepted SMT proof.
    #[implements("FR-290-AC-16")]
    pub fn proved_by_smt_proof(
        request_index: RequestIndex,
        backend: BackendId,
        settlement: crate::SmtProofSettlement,
    ) -> Option<Self> {
        if settlement.checker() != Some(crate::CertificateChecker::SmtProof)
            || !matches!(
                settlement.value(),
                TerminalValue::Proved {
                    certification: Certification::Certified,
                    ..
                }
            )
        {
            return None;
        }
        // A cross-check the table refuses yields no record: the caller faults
        // rather than settling a proof whose cross-check was lost.
        let (value, _, _, cross_check) = settlement.into_parts();
        Self::with_backend(request_index, backend, value)
            .settled_beside_handed_cross_check(cross_check)
            .ok()
    }

    /// A `proved` record for a supplied finite trace that replayed step by step
    /// (FR-636): its basis is the completed replay depth, the trace's length.
    pub fn proved_by_replay(request_index: RequestIndex, backend: BackendId, steps: u64) -> Self {
        Self::with_backend(
            request_index,
            backend,
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: steps },
                certification: Certification::Certified,
            },
        )
    }

    /// FR-203: a `proved` record with basis `ExactValue` for an exact
    /// probability the EN-5 certificate checker accepted. The accepted check
    /// is the only evidence taken: its value is the record's value, and a
    /// rejected check yields no record. `binding` is the claim's one `over`
    /// instance, absent without `over`. `extremum` is the scheduler extremum
    /// of the entry, absent for a workload.
    pub fn proved_by_exact_certificate(
        request_index: RequestIndex,
        backend: BackendId,
        check: &crate::probability_certificate::ExactProbabilityCertificateCheck,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        if let crate::ExactProbabilityCertificateCheck::AcceptedVacuous(accepted)
        | crate::ExactProbabilityCertificateCheck::AcceptedInfinite(accepted) = check
        {
            let mut record = Self::with_backend(
                request_index,
                backend,
                TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Certified,
                },
            );
            record.exact_certificate_document = Some(accepted.document().into());
            return Some(record);
        }
        let crate::probability_certificate::ExactProbabilityCertificateCheck::Accepted(accepted) =
            check
        else {
            return None;
        };
        let basis = ProofBasis::from_exact_probability(check, extremum, binding)?;
        let mut record = Self::with_backend(
            request_index,
            backend,
            TerminalValue::Proved {
                basis,
                certification: Certification::Certified,
            },
        );
        record.exact_certificate = Some(Box::new(accepted.certificate().clone()));
        record.exact_certificate_document = accepted.document().map(Into::into);
        Some(record)
    }

    /// FR-203 and FR-1042: a `proved` record with basis `ValueBounds` for an
    /// interval whose two ends the EN-5 certificate checker accepted. `claim`
    /// is the accepted document on the claim's side and `counterpart` the
    /// accepted document of the other kind; the interval is their two initial
    /// values, so a record is built only from two accepted checks of opposite
    /// kinds whose ends are ordered. `binding` is the claim's one `over`
    /// instance, absent without `over`.
    pub fn proved_by_value_bounds(
        request_index: RequestIndex,
        backend: BackendId,
        claim: &crate::ExactProbabilityCertificateCheck,
        counterpart: &crate::ExactProbabilityCertificateCheck,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        let basis =
            ProofBasis::from_probability_bounds(claim, counterpart, method, extremum, binding)?;
        let (
            crate::ExactProbabilityCertificateCheck::Accepted(claim),
            crate::ExactProbabilityCertificateCheck::Accepted(counterpart),
        ) = (claim, counterpart)
        else {
            return None;
        };
        let mut record = Self::with_backend(
            request_index,
            backend,
            TerminalValue::Proved {
                basis,
                certification: Certification::Certified,
            },
        );
        record.exact_certificate_document = claim.document().map(Into::into);
        record.exact_counterpart_document = counterpart.document().map(Into::into);
        Some(record)
    }

    /// FR-1042: settle an accepted lower document on a partial product using
    /// the objective's least upper bound and no counterpart document.
    pub fn proved_by_partial_value_bounds(
        request_index: RequestIndex,
        backend: BackendId,
        claim: &crate::ExactProbabilityCertificateCheck,
        upper: ExactBound,
        method: BoundsMethod,
        extremum: Option<Extremum>,
        binding: Option<ObjectReference>,
    ) -> Option<Self> {
        let basis =
            ProofBasis::from_partial_probability_bounds(claim, upper, method, extremum, binding)?;
        let crate::ExactProbabilityCertificateCheck::Accepted(claim) = claim else {
            return None;
        };
        let mut record = Self::with_backend(
            request_index,
            backend,
            TerminalValue::Proved {
                basis,
                certification: Certification::Certified,
            },
        );
        record.exact_certificate_document = claim.document().map(Into::into);
        Some(record)
    }

    /// FSpec FR-483: a `proved` record for a finite domain every assignment
    /// of which was evaluated: basis `exhaustive`, `uncertified` because the
    /// method has no core certificate checker.
    pub fn exhaustive(request_index: RequestIndex, backend: BackendId) -> Self {
        Self::with_backend(
            request_index,
            backend,
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Uncertified,
            },
        )
    }

    /// FR-281 "External provider arm": a `proved` record for a registered
    /// external provider's `proved` verdict over a `value-validity` item.
    /// The proof basis is `inductive` at depth 0 (a value-validity item has
    /// no transition). `certification` is `uncertified` for a first-party
    /// provider and `trusted` for a plugin's (FSpec FR-331 "Certification",
    /// FR-354); no core checker covers either proof.
    pub fn proved_by_provider(
        request_index: RequestIndex,
        backend: BackendId,
        certification: Certification,
    ) -> Self {
        Self::with_backend(
            request_index,
            backend,
            TerminalValue::Proved {
                basis: ProofBasis::Inductive { depth: 0 },
                certification,
            },
        )
    }

    /// FSpec FR-483: a `refuted` record whose violating assignment the
    /// native replay reproduced. The token is the only evidence accepted.
    pub(crate) fn refuted_by_assignment(
        request_index: RequestIndex,
        backend: BackendId,
        _reproduced: &crate::value_check::ReproducedViolation,
    ) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Refuted)
    }

    /// FSpec FR-331, FR-492 "Interface mismatch": a `refuted` record for a
    /// composition whose declared interface is absent or weaker than a
    /// premise needs. The caller admits the witness only when it equals the
    /// mismatch recomputed from the checked declaration, so the record has no
    /// replay, no certification and no conclusion.
    pub fn refuted_by_interface_mismatch(request_index: RequestIndex, backend: BackendId) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Refuted)
    }

    /// FR-202: settle only a probabilistic refutation reproduced by the core.
    /// The token owns its matching checked claim, binding and evidence.
    pub fn refuted_by_probability_witness(
        request_index: RequestIndex,
        backend: BackendId,
        item: &crate::ObligationIdentity,
        reproduced: &crate::ReproducedProbabilityWitness,
    ) -> Option<Self> {
        (item == &reproduced.evidence().item)
            .then(|| Self::with_backend(request_index, backend, TerminalValue::Refuted))
    }

    /// FR-922-AC-6: settle an expected-elapsed refutation only from the
    /// checker's own acceptance of the refuting chain.
    pub fn refuted_by_timed_chain(
        request_index: RequestIndex,
        backend: BackendId,
        item: &crate::ObligationIdentity,
        reproduced: &crate::ReproducedTimedChain,
    ) -> Option<Self> {
        (item == reproduced.item())
            .then(|| Self::with_backend(request_index, backend, TerminalValue::Refuted))
    }

    /// FSpec FR-483: a `refuted` record whose `contract-counterexample` the
    /// native replay reproduced. The token is the only evidence accepted.
    pub(crate) fn refuted_by_contract(
        request_index: RequestIndex,
        backend: BackendId,
        _reproduced: &crate::contract_check::ReproducedContractViolation,
    ) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Refuted)
    }

    /// FR-898: a finite-hyperproperty refutation whose population and exact
    /// trace-pair witness were reproduced by the checked body.
    pub fn refuted_by_finite_hyper(
        request_index: RequestIndex,
        backend: BackendId,
        _reproduced: &crate::ReproducedFiniteHyperRefutation,
    ) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Refuted)
    }

    /// ADR-036 PA-20 (FSL FR-573): the record of a settled protocol
    /// analysis. The engine establishes its native counterexample before
    /// returning `refuted`; acting-instance projection decisions are typed
    /// witnesses and other decisive protocol results are replayed. `key`
    /// retains the native projection or realizability key; `root` retains
    /// its decisive witness's assessed root. Both are absent for a
    /// global-conformance settlement.
    pub fn of_protocol_analysis(
        request_index: RequestIndex,
        backend: BackendId,
        settlement: crate::protocol_analysis::ProtocolAnalysisSettlement,
        key: Option<crate::protocol_analysis::ProtocolAnalysisKey>,
        root: Option<crate::RuntimeValuePath>,
    ) -> Self {
        let mut record = Self::with_backend(request_index, backend, settlement.value);
        record.protocol_analysis_key = key;
        record.protocol_analysis_root = root;
        record
    }

    /// Settle a proof that is not `certified` `inconclusive`,
    /// `proof-not-certified`, for a request that requires certified proofs.
    /// Every other record is unchanged.
    ///
    /// # Errors
    /// Return the same record box and original value if its actual output
    /// owner cannot admit the inline proof's retained source.
    #[implements(
        "FR-1052-AC-1",
        "FR-1052-AC-2",
        "FR-1052-AC-3",
        "FR-1052-AC-4",
        "FR-1052-AC-5"
    )]
    #[implements("FSpec-FR-331-AC-8")]
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub fn require_certified(
        mut self: Box<Self>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Box<Self>, (Box<Self>, fsl_foundation::budget::OutputAdmissionFailure)> {
        if self.value.category() != Category::Success {
            return Ok(self);
        }
        let Some((_, certification)) = self.value.proof_view() else {
            return Ok(self);
        };
        if !CertificationPolicy::RequireCertified.withholds(certification) {
            return Ok(self);
        }
        // Moving this field out of its Box and restoring it on both paths
        // preserves the original record allocation and all other fields.
        let value = self.value;
        match retention::RetainedUncertifiedProof::retain_checked(value, owner) {
            Ok(proof) => {
                self.value = TerminalValue::Inconclusive(
                    InconclusiveCause::RetainedProofNotCertified(proof),
                );
                Ok(self)
            }
            Err((original, failure)) => {
                self.value = original;
                Err((self, failure))
            }
        }
    }

    /// Build a tested record with the producing backend identity.
    pub fn tested(request_index: RequestIndex, backend: BackendId) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Tested)
    }

    /// Build an inconclusive record with the producing backend identity and
    /// its typed cause.
    pub fn inconclusive(
        request_index: RequestIndex,
        backend: BackendId,
        cause: InconclusiveCause,
    ) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Inconclusive(cause))
    }

    /// Build a declined record with the producing backend identity and its
    /// typed refusal cause and code.
    pub fn declined(
        request_index: RequestIndex,
        backend: BackendId,
        cause: ProofRefusalCause,
        code: DeclineCode,
    ) -> Self {
        Self::with_backend(
            request_index,
            backend,
            TerminalValue::Declined { cause, code },
        )
    }

    /// A result-acquisition disposition, independent of original engine execution.
    /// Returns None for a proof or other successful execution value.
    #[implements("FR-621-AC-42")]
    pub fn recording_acquisition_disposition(
        request_index: RequestIndex,
        value: TerminalValue,
        diagnostic: CatalogCode,
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Option<Self> {
        if !matches!(
            &value,
            TerminalValue::Declined { .. }
                | TerminalValue::Unsupported(UnavailabilityCause::Disposition)
                | TerminalValue::Incomplete(_)
                | TerminalValue::Failed
        ) {
            return None;
        }
        Some(Self {
            request_index,
            backend: None,
            value,
            replay: None,
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: Some(diagnostic),
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
            disposition_detail: None,
            diagnostic_detail: Some(detail),
            recording_diagnostic: None,
            recording_document_diagnostics: None,
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed: true,
            cross_check: None,
            warnings: Vec::new().into(),
            load_buffering_diagnostics: None,
            verdict_cancellation: None,
        })
    }

    /// Build a declined record settled by request disposition, with no
    /// producing backend and the disposition's diagnostic.
    pub fn disposition_declined(
        request_index: RequestIndex,
        cause: ProofRefusalCause,
        code: DeclineCode,
        diagnostic: CatalogCode,
    ) -> Self {
        Self {
            request_index,
            backend: None,
            value: TerminalValue::Declined { cause, code },
            replay: None,
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: Some(diagnostic),
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
            disposition_detail: None,
            diagnostic_detail: None,
            recording_diagnostic: None,
            recording_document_diagnostics: None,
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed: true,
            cross_check: None,
            warnings: Vec::new().into(),
            load_buffering_diagnostics: None,
            verdict_cancellation: None,
        }
    }

    /// Build an unsupported record with the producing backend identity.
    /// Malformed NotMarkov evidence settles as an internal failure.
    pub fn unsupported(
        request_index: RequestIndex,
        backend: BackendId,
        cause: UnavailabilityCause,
    ) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Unsupported(cause))
    }

    /// Build an unsupported record settled by request disposition: no
    /// producing backend, no cause, and the disposition's diagnostic with its
    /// `detail` (FR-286: an `unsupported` record carries exactly one of
    /// `cause` and `diagnostic`).
    pub fn disposition_unsupported(
        request_index: RequestIndex,
        diagnostic: CatalogCode,
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Self {
        Self::disposition_unsupported_by(request_index, None, diagnostic, detail)
    }

    /// [`Self::disposition_unsupported`] for a refusal the engine `backend`
    /// itself returned: FSL FR-281 "Engine refusals" requires the record to
    /// name the engine that decided it.
    pub fn disposition_unsupported_by(
        request_index: RequestIndex,
        backend: Option<BackendId>,
        diagnostic: CatalogCode,
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Self {
        Self {
            request_index,
            backend,
            value: TerminalValue::Unsupported(UnavailabilityCause::Disposition),
            replay: None,
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: Some(diagnostic),
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
            disposition_detail: Some(detail),
            diagnostic_detail: None,
            recording_diagnostic: None,
            recording_document_diagnostics: None,
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed: true,
            cross_check: None,
            warnings: Vec::new().into(),
            load_buffering_diagnostics: None,
            verdict_cancellation: None,
        }
    }

    /// Build the record of an `invalid-request` disposition no engine
    /// decided: no producing backend, and the disposition's diagnostic with
    /// its `detail`. Its item carries the diagnostic and no `result` and no
    /// `cause` (FR-286, FR-621); the declined value is internal.
    pub fn disposition_invalid_request(
        request_index: RequestIndex,
        diagnostic: CatalogCode,
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Self {
        Self::disposition_invalid_request_by(request_index, None, diagnostic, detail)
    }

    /// [`Self::disposition_invalid_request`] for a refusal the engine
    /// `backend` itself returned (an invalid option value): FR-621 "The
    /// record's `backend` member" has the record name the engine that decided
    /// it.
    pub fn disposition_invalid_request_by(
        request_index: RequestIndex,
        backend: Option<BackendId>,
        diagnostic: CatalogCode,
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Self {
        Self {
            request_index,
            backend,
            value: TerminalValue::Declined {
                cause: ProofRefusalCause::InvalidInput,
                code: DeclineCode::Fsl(Code::InvalidRequest),
            },
            replay: None,
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: Some(diagnostic),
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
            disposition_detail: Some(detail),
            diagnostic_detail: None,
            recording_diagnostic: None,
            recording_document_diagnostics: None,
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed: true,
            cross_check: None,
            warnings: Vec::new().into(),
            load_buffering_diagnostics: None,
            verdict_cancellation: None,
        }
    }

    /// Settle an item whose output needs an unavailable package graph.
    /// The original stop code determines its category; the diagnostic keeps
    /// the stop's typed cause and detail without retaining unavailable ids.
    #[implements("FR-621-AC-30")]
    pub fn disposition_unavailable_graph(
        request_index: RequestIndex,
        code: Code,
        diagnostic: CatalogCode,
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Self {
        let mut record = Self::disposition_invalid_request(request_index, diagnostic, detail);
        record.value = match code.category() {
            Category::Incomplete => TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
            Category::Unsupported => TerminalValue::Unsupported(UnavailabilityCause::Disposition),
            Category::InternalFailure => TerminalValue::Failed,
            _ => TerminalValue::Declined {
                cause: ProofRefusalCause::InvalidInput,
                code: DeclineCode::Fsl(code),
            },
        };
        record
    }

    /// Build a failed record settled before an engine ran, with no producing
    /// backend and the failure's diagnostic.
    pub fn disposition_failed(request_index: RequestIndex, diagnostic: CatalogCode) -> Self {
        Self {
            request_index,
            backend: None,
            value: TerminalValue::Failed,
            replay: None,
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: Some(diagnostic),
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
            disposition_detail: None,
            diagnostic_detail: None,
            recording_diagnostic: None,
            recording_document_diagnostics: None,
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed: true,
            cross_check: None,
            warnings: Vec::new().into(),
            load_buffering_diagnostics: None,
            verdict_cancellation: None,
        }
    }

    /// Build an incomplete record with the producing backend identity.
    pub fn incomplete(
        request_index: RequestIndex,
        backend: BackendId,
        cause: IncompleteCause,
    ) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Incomplete(cause))
    }

    /// Build an incomplete record sharing one request-funded cause with
    /// sibling output rows.
    pub fn incomplete_shared(
        request_index: RequestIndex,
        backend: BackendId,
        cause: std::sync::Arc<IncompleteCause>,
    ) -> Self {
        Self::with_backend(
            request_index,
            backend,
            TerminalValue::IncompleteShared(cause),
        )
    }

    /// Enforce a cancellation observed by the caller during verdict work.
    /// Replaces the prior verdict and its evidence as a fresh cancelled record,
    /// while moving the independent diagnostic stream and captured authority.
    /// The caller supplies the genuine verdict-phase source, never a stop that
    /// was observed only during diagnostics.
    #[implements("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-82")]
    pub fn into_cancelled(self, source: CancelCause) -> Self {
        let mut cancelled = Self::from_value(
            self.request_index,
            TerminalValue::Incomplete(IncompleteCause::Cancelled { source }),
        );
        cancelled.backend = self.backend;
        cancelled.load_buffering_diagnostics = self.load_buffering_diagnostics;
        cancelled.verdict_cancellation = self.verdict_cancellation;
        cancelled
    }

    /// FR-259 B6: an allocator stop, carrying its requested byte count and
    /// no configured setting or bound. This is not a semantic replay refusal.
    #[implements("FR-286-AC-43")]
    pub fn allocation_failed(
        request_index: RequestIndex,
        backend: BackendId,
        requested: usize,
    ) -> Self {
        Self::allocation_failed_with_location(request_index, backend, requested, None)
    }

    /// Preserve a physical allocation failure's actual native point, when owned.
    #[implements("FR-286-AC-43")]
    pub fn allocation_failed_with_location(
        request_index: RequestIndex,
        backend: BackendId,
        requested: usize,
        location: Option<&filament_semantic_value::location::ExpressionLocation>,
    ) -> Self {
        Self::incomplete(request_index, backend, IncompleteCause::ResourceExhausted)
            .with_diagnostic(Some(fsl_foundation::diagnostic::ALLOCATION_FAILED))
            .with_diagnostic_detail(crate::outcome::native_allocation_details(
                requested, location,
            ))
    }

    /// Build a failed record with the producing backend identity.
    pub fn failed(request_index: RequestIndex, backend: BackendId) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::Failed)
    }

    /// FR-291: a `failed` record for a plugin-run failure, with the
    /// producing backend identity.
    pub fn tool_failed(
        request_index: RequestIndex,
        backend: BackendId,
        failure: ToolFailure,
    ) -> Self {
        Self::with_backend(request_index, backend, TerminalValue::ToolFailed(failure))
    }

    /// FR-281: a `declined` record carrying the refusal's full FR-272
    /// diagnostic (code and cause) beside its `DeclineCode`.
    pub fn declined_with(
        request_index: RequestIndex,
        backend: BackendId,
        cause: ProofRefusalCause,
        code: DeclineCode,
        diagnostic: CatalogCode,
    ) -> Self {
        Self::declined(request_index, backend, cause, code).with_diagnostic(Some(diagnostic))
    }

    /// Forward an already admitted plugin refusal without copying its source.
    /// Plugin-specific body/diagnostic acceptance remains with the caller.
    /// FSL decline metadata stays in its own catalog; STD-001 codes are never
    /// remapped or required to be registered. Full diagnostics stay owned by
    /// the caller beside this record.
    ///
    /// # Errors
    /// Return the original value for a non-refusal or malformed native cause.
    #[implements("FR-069-AC-1", "FSpec-FR-331-AC-87")]
    pub fn from_plugin_refusal_value(
        request_index: RequestIndex,
        backend: BackendId,
        original: TerminalValue,
    ) -> Result<Self, (TerminalValue, TerminalRecordRefusal)> {
        if original.invalid_not_markov() {
            return Err((original, TerminalRecordRefusal::InvalidNotMarkov));
        }
        let declined_diagnostic = match original.native_value() {
            TerminalValue::Declined {
                cause,
                code: DeclineCode::Fsl(code),
            } => Some(CatalogCode::new(code.as_str(), cause.as_str())),
            TerminalValue::Declined {
                code: DeclineCode::Std001(_),
                ..
            }
            | TerminalValue::Failed
            | TerminalValue::Unsupported(_)
            | TerminalValue::ToolFailed(_)
            | TerminalValue::Incomplete(_)
            | TerminalValue::IncompleteShared(_) => None,
            _ => {
                let category = original.category();
                return Err((original, TerminalRecordRefusal::NotAPluginRefusal(category)));
            }
        };
        let mut record = Self::with_backend(request_index, backend, original);
        if let Some(diagnostic) = declined_diagnostic {
            record.diagnostic = Some(diagnostic);
        }
        Ok(record)
    }

    /// FR-281: a `failed` record carrying the refusal's FR-272 diagnostic.
    pub fn failed_with(
        request_index: RequestIndex,
        backend: BackendId,
        diagnostic: CatalogCode,
    ) -> Self {
        Self::failed(request_index, backend).with_diagnostic(Some(diagnostic))
    }

    /// Build a failed record with FR-331's typed spill-storage cause.
    pub fn spill_storage_failed(
        request_index: RequestIndex,
        backend: BackendId,
        cause: SpillStorageFailure,
    ) -> Self {
        Self::with_backend(
            request_index,
            backend,
            TerminalValue::SpillStorageFailed(cause),
        )
    }

    /// The record of a settled state-graph instance (FR-169) produced by
    /// `backend`, retaining its original native report under the same owner.
    ///
    /// # Errors
    /// Returns the original report and the actual shared-storage denial.
    #[implements("FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Return the original native report on denial"
    )]
    pub fn of_state_graph(
        request_index: RequestIndex,
        backend: BackendId,
        mut record: crate::StateGraphRecord,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        (Self, crate::StateGraphRecord),
        (
            crate::StateGraphRecord,
            fsl_foundation::budget::OutputAdmissionFailure,
        ),
    > {
        match record.value.try_split_for_retention(owner) {
            Ok((native, terminal)) => {
                record.value = native;
                Ok((Self::with_backend(request_index, backend, terminal), record))
            }
            Err((original, failure)) => {
                record.value = original;
                Err((record, failure))
            }
        }
    }

    /// The terminal value of a settled hyperproperty item. A refutation
    /// requires the counterexample retained by the replay-gated settlement.
    ///
    /// # Errors
    ///
    /// Return the same native report box on validation or retention denial.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn of_hyper(
        request_index: RequestIndex,
        backend: BackendId,
        mut record: Box<crate::HyperRecord>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<(Self, Box<crate::HyperRecord>), HyperTerminalRetentionError> {
        if matches!(record.value.native_value(), TerminalValue::Refuted)
            && record.counterexample.is_none()
        {
            return Err(HyperTerminalRetentionError::Terminal {
                original: record,
                refusal: TerminalRecordRefusal::RefutedWithoutCounterexample,
            });
        }
        if record.value.invalid_not_markov() {
            return Err(HyperTerminalRetentionError::Terminal {
                original: record,
                refusal: TerminalRecordRefusal::InvalidNotMarkov,
            });
        }
        let value = record.value;
        match value.try_split_for_retention(owner) {
            Ok((native, terminal)) => {
                record.value = native;
                Ok((Self::with_backend(request_index, backend, terminal), record))
            }
            Err((original, failure)) => {
                record.value = original;
                Err(HyperTerminalRetentionError::OutputAdmission {
                    original: record,
                    failure,
                })
            }
        }
    }

    /// The record of `value`, a model-check settlement map's (FR-127's,
    /// FR-235's or FR-144's), produced by `backend`: a `refuted` value only
    /// with the counterexample `reproduced`, which its replay reproduced.
    ///
    /// # Errors
    ///
    /// [`TerminalRecordRefusal::RefutedWithoutCounterexample`] for a
    /// `refuted` value with no reproduced counterexample.
    pub fn of_model_settlement<T: fsl_eval::simulation::SubjectTransition>(
        request_index: RequestIndex,
        backend: BackendId,
        value: TerminalValue,
        reproduced: Option<&crate::model_check::counterexample::TemporalCounterexample<T>>,
    ) -> Result<Self, TerminalRecordRefusal> {
        if matches!(value.native_value(), TerminalValue::Refuted) && reproduced.is_none() {
            return Err(TerminalRecordRefusal::RefutedWithoutCounterexample);
        }
        Ok(Self::with_backend(request_index, backend, value))
    }

    /// The record of `value`, FR-248's settlement of the closed-form
    /// `outcome` produced by `backend`: a `refuted` value only with the miss
    /// evidence `outcome` carries.
    ///
    /// # Errors
    ///
    /// [`TerminalRecordRefusal::RefutedWithoutCounterexample`] for a
    /// `refuted` value whose outcome is not a miss.
    pub fn of_closed_form(
        request_index: RequestIndex,
        backend: BackendId,
        value: TerminalValue,
        outcome: &crate::ClosedFormOutcome,
    ) -> Result<Self, TerminalRecordRefusal> {
        if matches!(value.native_value(), TerminalValue::Refuted)
            && !matches!(outcome, crate::ClosedFormOutcome::Miss(_))
        {
            return Err(TerminalRecordRefusal::RefutedWithoutCounterexample);
        }
        Ok(Self::with_backend(request_index, backend, value))
    }

    /// The record of a hybrid item settled by FR-250 and FR-450: `value`
    /// produced by `backend`, a `refuted` value only with the replayed
    /// `counterexample` it carries.
    ///
    /// # Errors
    ///
    /// [`TerminalRecordRefusal::RefutedWithoutCounterexample`] for a
    /// `refuted` value without a counterexample.
    pub fn of_hybrid(
        request_index: RequestIndex,
        backend: BackendId,
        value: TerminalValue,
        counterexample: Option<&crate::HybridCounterexample>,
    ) -> Result<Self, TerminalRecordRefusal> {
        if matches!(value.native_value(), TerminalValue::Refuted) && counterexample.is_none() {
            return Err(TerminalRecordRefusal::RefutedWithoutCounterexample);
        }
        Ok(Self::with_backend(request_index, backend, value))
    }

    /// FR-750: the record of a hybrid item whose candidate set is empty,
    /// `unsupported` with `HybridProviderAbsent`; its diagnostic names
    /// `temporal-satisfaction` and `hybrid-dynamics`.
    pub fn hybrid_provider_absent(request_index: RequestIndex) -> Self {
        let mut detail = serde_json::Map::new();
        detail.insert("kind".to_owned(), "temporal-satisfaction".into());
        detail.insert("requirement".to_owned(), "hybrid-dynamics".into());
        Self {
            request_index,
            backend: None,
            value: TerminalValue::Unsupported(UnavailabilityCause::HybridProviderAbsent),
            replay: None,
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: Some(NegotiationOutcome::UnsupportedRequestedCapability.code()),
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
            disposition_detail: None,
            diagnostic_detail: Some(detail),
            recording_diagnostic: None,
            recording_document_diagnostics: None,
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed: false,
            cross_check: None,
            warnings: Vec::new().into(),
            load_buffering_diagnostics: None,
            verdict_cancellation: None,
        }
    }

    /// FR-750: the record of a hybrid item whose provider named a construct
    /// outside the class its method decides: `unsupported`,
    /// `unsupported_construct`/`expression-form`, no cause, its `detail`
    /// naming `form`, `declaration`, `mode`, `variable` for a flow, `backend`
    /// (in the place of the profile, FSpec FR-272) and `locus`. The backend
    /// produced the record, no disposition settled it, and no engine verdict
    /// is written.
    pub fn hybrid_unsupported_construct(
        request_index: RequestIndex,
        backend: BackendId,
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Self {
        Self {
            request_index,
            backend: Some(backend),
            value: TerminalValue::Unsupported(UnavailabilityCause::Disposition),
            replay: None,
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: Some(CatalogCode::new("unsupported_construct", "expression-form")),
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
            disposition_detail: None,
            diagnostic_detail: Some(detail),
            recording_diagnostic: None,
            recording_document_diagnostics: None,
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed: false,
            cross_check: None,
            warnings: Vec::new().into(),
            load_buffering_diagnostics: None,
            verdict_cancellation: None,
        }
    }

    /// FR-750: the record of a hybrid item routed to `backend`, which no
    /// registered engine or process provider serves: `unsupported`,
    /// `unsupported_projection`/`tool-unavailable`, naming the backend.
    pub fn hybrid_tool_unavailable(request_index: RequestIndex, backend: BackendId) -> Self {
        let mut detail = serde_json::Map::new();
        detail.insert("kind".to_owned(), "temporal-satisfaction".into());
        detail.insert("backend".to_owned(), backend.as_str().into());
        Self {
            request_index,
            backend: Some(backend),
            value: TerminalValue::Unsupported(UnavailabilityCause::Disposition),
            replay: None,
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: Some(CatalogCode::new(
                "unsupported_projection",
                "tool-unavailable",
            )),
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
            disposition_detail: Some(detail),
            diagnostic_detail: None,
            recording_diagnostic: None,
            recording_document_diagnostics: None,
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed: true,
            cross_check: None,
            warnings: Vec::new().into(),
            load_buffering_diagnostics: None,
            verdict_cancellation: None,
        }
    }

    pub(crate) fn with_backend(
        request_index: RequestIndex,
        backend: BackendId,
        value: TerminalValue,
    ) -> Self {
        let invalid_not_markov = value.invalid_not_markov();
        let value = if invalid_not_markov {
            TerminalValue::Failed
        } else {
            value
        };
        // An `unsupported` record settled by disposition carries the FR-272
        // diagnostic (FR-286); a caller that builds one without a
        // diagnostic gets the generic capability diagnostic, never a record
        // with neither `cause` nor `diagnostic`.
        let disposed = matches!(
            value.native_value(),
            TerminalValue::Unsupported(UnavailabilityCause::Disposition)
        );
        Self {
            request_index,
            backend: Some(backend),
            value,
            replay: None,
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: if invalid_not_markov {
                Some(CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                ))
            } else {
                disposed.then(|| NegotiationOutcome::UnsupportedRequestedCapability.code())
            },
            disposition_detail: disposed.then(serde_json::Map::new),
            diagnostic_detail: None,
            recording_diagnostic: None,
            recording_document_diagnostics: None,
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed,
            cross_check: None,
            warnings: Vec::new().into(),
            load_buffering_diagnostics: None,
            verdict_cancellation: None,
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
        }
    }

    /// Build an internally settled value.  Provider-facing callers must use
    /// [`Self::new`] so a `refuted` value is tied to replay evidence and a
    /// producing backend.
    #[allow(
        dead_code,
        reason = "used by fsl-replay's crate-local outcome fixtures"
    )]
    pub(crate) fn from_value(request_index: RequestIndex, value: TerminalValue) -> Self {
        let invalid_not_markov = value.invalid_not_markov();
        Self {
            request_index,
            backend: None,
            value: if invalid_not_markov {
                TerminalValue::Failed
            } else {
                value
            },
            replay: None,
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: invalid_not_markov
                .then(|| CatalogCode::new("runtime_invariant", "established-invariant-broken")),
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
            disposition_detail: None,
            diagnostic_detail: None,
            recording_diagnostic: None,
            recording_document_diagnostics: None,
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed: false,
            cross_check: None,
            warnings: Vec::new().into(),
            load_buffering_diagnostics: None,
            verdict_cancellation: None,
        }
    }

    /// The `request_index` of the item this record was read for.
    pub fn request_index(&self) -> RequestIndex {
        self.request_index
    }

    /// The original protocol-analysis key retained when its native result settled.
    /// Global-conformance records carry no projection or realizability key.
    pub fn protocol_analysis_key(&self) -> Option<&crate::protocol_analysis::ProtocolAnalysisKey> {
        self.protocol_analysis_key.as_ref()
    }

    /// The assessed root retained from the original decisive protocol witness.
    pub fn protocol_analysis_root(&self) -> Option<&crate::RuntimeValuePath> {
        self.protocol_analysis_root.as_ref()
    }

    /// The certificate accepted for this exact probabilistic proof, if any.
    pub fn exact_certificate(&self) -> Option<&crate::ExactProbabilityCertificate> {
        self.exact_certificate.as_deref()
    }

    /// Canonical probability certificate bytes accepted by the core and
    /// retained unchanged through analyze/provider record projection.
    pub fn exact_certificate_document(&self) -> Option<&[u8]> {
        self.exact_certificate_document.as_deref()
    }

    /// The other side's accepted document of a `ValueBounds` proof (FR-1042).
    pub fn exact_counterpart_document(&self) -> Option<&[u8]> {
        self.exact_counterpart_document.as_deref()
    }

    /// The FR-331 result value this record carries.
    #[implements("FR-069-AC-1", "FSpec-FR-331-AC-87")]
    pub fn value(&self) -> &TerminalValue {
        self.value.native_value()
    }

    /// Borrow storage for a codec view that retains the same admitted source.
    pub(crate) fn storage_value(&self) -> &TerminalValue {
        &self.value
    }

    /// Move the terminal value out after reading any other required evidence.
    #[must_use]
    pub fn into_value(self) -> TerminalValue {
        self.value
    }

    /// Move the terminal value through an in-crate settlement while retaining
    /// every other record field, including original replay and diagnostic owners.
    /// The caller applies its existing settlement and witness-admission rules.
    #[implements("FR-226-AC-16")]
    #[must_use]
    pub(crate) fn map_value(self, map: impl FnOnce(TerminalValue) -> TerminalValue) -> Self {
        Self {
            value: map(self.value),
            ..self
        }
    }

    /// The non-semantic FR-331 warnings, including an absent cross-check.
    #[implements("FR-226-AC-6")]
    pub fn warnings(&self) -> impl Iterator<Item = RecordedWarning> + '_ {
        self.warnings.iter().chain(self.cross_check_warning())
    }

    /// The output bytes needed to materialize warnings for a second owner.
    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    pub fn warning_copy_bytes(&self) -> u128 {
        let cross_check_bytes = match &self.cross_check {
            Some(CrossCheckRun::Absent { tool }) => {
                u128::try_from(std::mem::size_of::<RecordedWarning>().saturating_add(tool.len()))
                    .unwrap_or(u128::MAX)
            }
            Some(CrossCheckRun::Ran(_)) | None => 0,
        };
        self.warnings.copy_bytes().saturating_add(cross_check_bytes)
    }

    /// Retain the warnings established by the model-check settlement.
    #[implements("FR-226-AC-6")]
    pub(crate) fn with_warnings(mut self, warnings: Vec<RecordedWarning>) -> Self {
        self.warnings = warnings.into();
        self
    }

    /// Forward the original admitted load-buffering warning source.
    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    pub(crate) fn with_retained_warnings(mut self, source: RetainedWarningSource) -> Self {
        self.warnings = warning_retention::TerminalWarnings::Retained(source);
        self
    }

    /// Number of new borrowed warning views the outcome projection materializes.
    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    pub(crate) fn retained_warning_count(&self) -> usize {
        self.warnings.retained_len()
    }

    /// Move the admitted stream into this native settlement without cloning pairs.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    pub(crate) fn with_load_buffering_diagnostics(
        mut self,
        stream: crate::RecordedDiagnosticStream,
    ) -> Self {
        self.load_buffering_diagnostics = Some(stream);
        self
    }

    /// The actual request cancellation authority captured when the verdict settled.
    #[implements("FR-226-AC-13")]
    pub fn verdict_cancellation(&self) -> Option<fsl_foundation::budget::VerdictCancellation> {
        self.verdict_cancellation
    }

    /// Preserve actual native phase authority independently of stream status.
    #[implements("FR-226-AC-13")]
    pub(crate) fn with_verdict_cancellation(
        mut self,
        snapshot: fsl_foundation::budget::VerdictCancellation,
    ) -> Self {
        self.verdict_cancellation = Some(snapshot);
        self
    }

    /// The producing backend evidence, when this record came from a public
    /// replay settlement.
    pub fn backend(&self) -> Option<&BackendId> {
        self.backend.as_ref()
    }

    /// The replay evidence retained by a refuted record, when it was built
    /// through [`Self::new`].
    pub fn replay_result(&self) -> Option<&ReplayResult> {
        self.replay.as_ref()
    }

    /// The diagnostic a `failed` record carries, when its settlement names
    /// one.
    pub fn diagnostic(&self) -> Option<CatalogCode> {
        self.diagnostic
    }

    /// Whether a request disposition settled this record, so no backend
    /// produced a result for it (FR-621 `settled_by: "disposition"`).
    pub const fn settled_by_disposition(&self) -> bool {
        self.disposed
    }

    /// FR-621 "The record's `backend` member": the backend that produced
    /// this record's result, its own or else `negotiated`, the backend its
    /// item was negotiated to. A record a disposition settled names only the
    /// engine that decided it (`disposition_unsupported_by`,
    /// `disposition_invalid_request_by`), never the negotiated backend.
    pub fn producer<'a>(&'a self, negotiated: Option<&'a BackendId>) -> Option<&'a BackendId> {
        if self.disposed {
            self.backend.as_ref()
        } else {
            self.backend.as_ref().or(negotiated)
        }
    }

    /// Duplicate the native recording terminal for public observations under
    /// the original resource owner. The original value and diagnostic owners
    /// stay shared; this grants no evidence or result provenance.
    #[implements("FR-621-AC-36", "FR-621-AC-42", "FR-895-AC-58")]
    pub fn clone_recording_observation(
        &mut self,
        prepared: RecordingObservationStorage,
    ) -> Result<Self, crate::NativeProtocolPrefixRefusal> {
        use crate::NativeProtocolPrefixRefusal as P;
        let proof_box =
            match &self.value {
                TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    ..
                }
                | TerminalValue::Refuted
                | TerminalValue::Inconclusive(InconclusiveCause::OpenHistory)
                | TerminalValue::Declined { .. }
                | TerminalValue::Unsupported(UnavailabilityCause::Disposition)
                | TerminalValue::Incomplete(
                    IncompleteCause::TimedOut
                    | IncompleteCause::ResourceExhausted
                    | IncompleteCause::Cancelled { .. }
                    | IncompleteCause::LimitReached { required: None, .. },
                )
                | TerminalValue::Failed => false,
                TerminalValue::Inconclusive(InconclusiveCause::ProofNotCertified {
                    basis, ..
                }) if matches!(basis.as_deref(), Some(ProofBasis::Exhaustive)) => true,
                _ => {
                    return Err(P::Fault(
                        "recording observation terminal is outside its original closed owner",
                    ));
                }
            };
        if self.replay.is_some()
            || self.protocol_analysis_key.is_some()
            || self.protocol_analysis_root.is_some()
            || self.exact_certificate.is_some()
            || self.exact_certificate_document.is_some()
            || self.exact_counterpart_document.is_some()
            || self.disposition_detail.is_some()
            || self.diagnostic_detail.is_some()
            || self.backend_transition.is_some()
            || self.backend_verdict.is_some()
            || self.backend_basis.is_some()
            || self.cross_check.is_some()
            || !self.warnings.is_empty()
        {
            return Err(P::Fault(
                "recording observation retains an unprepared nested owner",
            ));
        }
        let RecordingObservationStorage {
            backend,
            uncertified_basis,
        } = prepared;
        if self.backend.as_ref().map(BackendId::as_str) != backend.as_ref().map(BackendId::as_str) {
            return Err(P::Fault(
                "recording observation backend differs from its original prepared selection",
            ));
        }
        let load_buffering_diagnostics = match self.load_buffering_diagnostics.as_mut() {
            Some(stream) => Some(stream.share_for_recording_observation().ok_or(P::Fault(
                "recording observation diagnostic lacks a funded shared reservation",
            ))?),
            None => None,
        };
        let value = if proof_box {
            let TerminalValue::Inconclusive(InconclusiveCause::ProofNotCertified {
                certification,
                ..
            }) = &self.value
            else {
                unreachable!("closed matched terminal");
            };
            TerminalValue::Inconclusive(InconclusiveCause::ProofNotCertified {
                basis: Some(uncertified_basis),
                certification: *certification,
            })
        } else {
            let original = std::mem::replace(&mut self.value, TerminalValue::Failed);
            let shared = std::sync::Arc::new(original);
            self.value = TerminalValue::Shared(std::sync::Arc::clone(&shared));
            TerminalValue::Shared(shared)
        };
        Ok(Self {
            request_index: self.request_index,
            backend,
            value,
            replay: None,
            protocol_analysis_key: None,
            protocol_analysis_root: None,
            diagnostic: self.diagnostic,
            exact_certificate: None,
            exact_certificate_document: None,
            exact_counterpart_document: None,
            disposition_detail: None,
            diagnostic_detail: None,
            recording_diagnostic: self.recording_diagnostic.clone(),
            recording_document_diagnostics: self.recording_document_diagnostics.clone(),
            backend_transition: None,
            backend_verdict: None,
            backend_basis: None,
            disposed: self.disposed,
            cross_check: self.cross_check.clone(),
            warnings: Vec::new().into(),
            load_buffering_diagnostics,
            verdict_cancellation: self.verdict_cancellation,
        })
    }

    /// Original funded native diagnostic, shared without copying error metadata.
    pub fn recording_diagnostic(&self) -> Option<&crate::outcome::RecordingDiagnostic> {
        self.recording_diagnostic.as_ref()
    }

    pub fn recording_document_diagnostics(
        &self,
    ) -> Option<&crate::outcome::RecordingDocumentDiagnostics> {
        self.recording_document_diagnostics.as_ref()
    }
    pub fn with_recording_document_diagnostics(
        mut self,
        diagnostics: crate::outcome::RecordingDocumentDiagnostics,
    ) -> Result<Self, Self> {
        if self.diagnostic != Some(diagnostics.catalog()) {
            return Err(self);
        }
        self.recording_document_diagnostics = Some(diagnostics);
        Ok(self)
    }

    /// Whether the original disposition actually carries its diagnostic.
    pub fn has_disposition_diagnostic(&self) -> bool {
        self.disposition_detail.is_some() || (self.disposed && self.recording_diagnostic.is_some())
    }

    /// Attach existing prepared diagnostic storage; catalog identity must match
    /// the original terminal. This grants no lifecycle or result provenance.
    pub fn with_recording_diagnostic(
        mut self,
        diagnostic: crate::outcome::RecordingDiagnostic,
    ) -> Result<Self, Self> {
        if self
            .diagnostic
            .is_some_and(|original| original != diagnostic.catalog())
        {
            return Err(self);
        }
        self.diagnostic = Some(diagnostic.catalog());
        self.recording_diagnostic = Some(diagnostic);
        Ok(self)
    }

    /// Preserve an original engine Unsupported disposition with its funded
    /// typed diagnostic, without creating a later detail Map.
    #[implements("FR-990-AC-20", "FR-895-AC-58")]
    pub fn disposition_unsupported_by_recording(
        request_index: RequestIndex,
        backend: BackendId,
        diagnostic: crate::outcome::RecordingDiagnostic,
    ) -> Self {
        let mut record =
            Self::unsupported(request_index, backend, UnavailabilityCause::Disposition);
        record.disposed = true;
        record.diagnostic = Some(diagnostic.catalog());
        record.recording_diagnostic = Some(diagnostic);
        record
    }

    /// Existing invalid-request disposition using its original funded metadata.
    /// Result/cause omission follows the same disposition policy as the map arm.
    pub fn disposition_invalid_request_by_recording(
        request_index: RequestIndex,
        backend: BackendId,
        diagnostic: crate::outcome::RecordingDiagnostic,
    ) -> Self {
        let mut record = Self::declined_with(
            request_index,
            backend,
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(Code::InvalidRequest),
            diagnostic.catalog(),
        );
        record.disposed = true;
        record.recording_diagnostic = Some(diagnostic);
        record
    }

    /// The `detail` of the diagnostic of a record a disposition settled
    /// (`None` for every other record).
    pub fn disposition_detail(&self) -> Option<&serde_json::Map<String, serde_json::Value>> {
        self.disposition_detail.as_ref()
    }

    /// The `detail` an engine gave the diagnostic of a record it settled
    /// (`None` when it gave none).
    pub fn diagnostic_detail(&self) -> Option<&serde_json::Map<String, serde_json::Value>> {
        self.diagnostic_detail.as_ref()
    }

    /// This record with `detail` as the detail of its diagnostic.
    #[must_use]
    pub fn with_diagnostic_detail(
        mut self,
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Self {
        self.diagnostic_detail = Some(detail);
        self
    }

    /// This record with `diagnostic`, the one diagnostic its settlement
    /// names.
    #[must_use]
    pub fn with_diagnostic(mut self, diagnostic: Option<CatalogCode>) -> Self {
        self.diagnostic = diagnostic;
        self
    }
}

/// Validation or retention denial that preserves the original hyper report.
#[derive(Debug, thiserror::Error)]
pub enum HyperTerminalRetentionError {
    /// The original report fails a terminal-record evidence invariant.
    #[error("{refusal}")]
    Terminal {
        /// The same original report box and native source.
        original: Box<crate::HyperRecord>,
        /// The exact evidence-validation refusal.
        refusal: TerminalRecordRefusal,
    },
    /// The real request owner cannot admit shared native value storage.
    #[error("hyper terminal retention refused: {failure:?}")]
    OutputAdmission {
        /// The same report box restored with its original value.
        original: Box<crate::HyperRecord>,
        /// The original cumulative output-admission failure.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
}

/// Why a public terminal-record construction was refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TerminalRecordRefusal {
    /// The value is not one of the admitted plugin-refusal terminal forms.
    #[error("the plugin value is not a refusal terminal (category {0:?})")]
    NotAPluginRefusal(Category),
    /// The native not-Markov cause fails the existing record invariants.
    #[error("the plugin refusal carries an invalid not-Markov cause")]
    InvalidNotMarkov,
    /// The replay result did not settle as a reproduced violation.
    #[error("replay result settled as {0:?}, not violation")]
    ReplayDidNotRefute(Category),
    /// Only a reproduced witness arm can provide refutation evidence.
    #[error("input-arm replay does not carry backend witness evidence")]
    ReplayLacksWitness,
    /// A `refuted` value arrived without the counterexample its replay
    /// reproduced.
    #[error("a refuted value carries no reproduced counterexample")]
    RefutedWithoutCounterexample,
}

/// FR-069/ADR-013 O-24: the typed proof-result envelope for one requested
/// item. No public constructor other than [`read_backend_provider_envelope`]
/// (FR-069-CON-1): a caller cannot name an arbitrary category directly.
///
/// filament:canonical
#[derive(Debug)]
pub struct ProofResultEnvelope<'a> {
    category: Category,
    record: &'a TerminalRecord,
    source: &'a BackendProviderSource,
    backend: BackendId,
    inconclusive_cause: Option<ReportedInconclusiveCause<'a>>,
}

impl ProofResultEnvelope<'_> {
    /// The item's ADR-013 O-16 category.
    pub fn category(&self) -> Category {
        self.category
    }

    /// The FR-331 terminal record this category was read from.
    pub fn record(&self) -> &TerminalRecord {
        self.record
    }

    /// The `backend` member (ADR-013 O-19).
    pub fn backend(&self) -> &BackendId {
        &self.backend
    }

    /// FR-069 Behavior's typed cause: `Some` exactly when this envelope's
    /// category is `Inconclusive` -- `KaniVacuousProof` for a vacuous
    /// `Proved` (zero SUCCESS checks), or the `Inconclusive` value's own
    /// typed inconclusive cause; `None` for every other category.
    /// A consumer that reads `category() == Inconclusive` never re-derives
    /// the cause from [`Self::record`] itself.
    pub fn inconclusive_cause(&self) -> Option<&ReportedInconclusiveCause<'_>> {
        self.inconclusive_cause.as_ref()
    }
}

/// [`read_backend_provider_envelope`]'s structured refusal.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProofResultRefusal {
    /// The encoded envelope exceeds the configured reader bound.
    #[error(transparent)]
    BoundExceeded(#[from] BoundExceeded),
    /// The caller did not supply or contradicted diagnostic route/grant facts.
    #[error(transparent)]
    Diagnostics(#[from] crate::DiagnosticReadError),
    /// Borrowed identity traversal needs more metadata than the admitted input.
    #[error("diagnostic traversal storage {required} exceeds input admission {bound}")]
    DiagnosticTraversalStorage {
        /// The actual caller input bound.
        bound: u64,
        /// The metadata high-water requested before allocation.
        required: u64,
    },
    /// Input-admitted metadata could not be allocated.
    #[error("diagnostic traversal allocation failed for {requested} bytes")]
    DiagnosticTraversalAllocation {
        /// The actual requested allocation, distinct from an encoded-size claim.
        requested: u64,
    },
    /// A record's producing backend differs from the provider identity in
    /// the source envelope.
    #[error("record backend {record} differs from provider backend {provider}")]
    BackendIdentityMismatch {
        /// The identity embedded in the record.
        record: BackendId,
        /// The identity declared by the provider source.
        provider: BackendId,
    },
}

/// A minimal, already-parsed representation of one FR-331
/// `filament.backend-provider/v1` envelope: exactly the members FR-069's
/// Inputs section names (`results`, `manifest`), enough to build
/// and round-trip a [`ProofResultEnvelope`] per item. This is not a general
/// FR-331 wire reader; it is the input shape FR-069's reader consumes. It
/// is never read from bytes, so it carries no contract version or
/// vocabulary member: the version check belongs to a byte reader, and none
/// exists yet.
#[derive(Debug)]
pub struct BackendProviderSource {
    /// The provider identity, as the FR-331 manifest states it.
    pub backend_identity: String,
    /// The per-item terminal records this envelope reports.
    pub items: Vec<TerminalRecord>,
}

/// The reader's own measurement of `source`'s encoded size (FR-069-AC-4):
/// the provider and record backend identities' byte lengths, a fixed
/// per-item allowance for the index and terminal value, and the retained
/// replay, cross-check, warning and nested cause bytes. No caller-declared number can
/// understate an oversized item list past the bound (B3).
#[implements("FR-069-AC-4", "FR-226-AC-6")]
#[implements("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-80")]
fn measured_encoded_bytes(
    source: &BackendProviderSource,
    limits: ReplayLimits,
) -> Result<u128, ProofResultRefusal> {
    struct Admission {
        bound: u64,
    }
    impl crate::shared_wire::DiagnosticNodeAdmission for Admission {
        type Error = ProofResultRefusal;
        fn visit(&mut self) -> Result<(), Self::Error> {
            Ok(())
        }
        fn reserve(&mut self, required: u64) -> Result<(), Self::Error> {
            if required > self.bound {
                return Err(ProofResultRefusal::DiagnosticTraversalStorage {
                    bound: self.bound,
                    required,
                });
            }
            Ok(())
        }
        fn allocation(&mut self, requested: u64) -> Self::Error {
            ProofResultRefusal::DiagnosticTraversalAllocation { requested }
        }
    }
    let mut admission = Admission {
        bound: limits.input_bytes,
    };
    source.items.iter().try_fold(
        u128::try_from(source.backend_identity.len()).unwrap_or(u128::MAX),
        |bytes, record| {
            let retained = [
                std::mem::size_of::<RequestIndex>(),
                std::mem::size_of::<TerminalValue>(),
                record.value().measured_bytes(),
                record.backend().map_or(0, |backend| backend.as_str().len()),
                record.cross_check_bytes(),
                record
                    .replay_result()
                    .map_or(0, crate::result::measured_encoded_bytes),
            ]
            .into_iter()
            .fold(bytes, |bytes, part| {
                bytes.saturating_add(u128::try_from(part).unwrap_or(u128::MAX))
            });
            let retained = record.warnings.iter().fold(retained, |bytes, warning| {
                bytes.saturating_add(warning.measured_bytes())
            });
            match &record.load_buffering_diagnostics {
                Some(stream) => Ok(retained.saturating_add(stream.measured_bytes(&mut |key| {
                    crate::shared_wire::measure_diagnostic_node(key, &mut admission)
                })?)),
                None => Ok(retained),
            }
        },
    )
}

/// FR-069's reader: read every item of `source` into its
/// [`ProofResultEnvelope`], refusing before any `results`/`dispositions`/
/// `counterexamples`/`accounting` member is read if the encoded size is over
/// the configured reader bound (FR-069-AC-4).
#[implements("FR-069-AC-4", "FR-226-AC-6")]
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-81")]
pub fn read_backend_provider_envelope(
    source: &BackendProviderSource,
    limits: ReplayLimits,
) -> Result<Vec<ProofResultEnvelope<'_>>, ProofResultRefusal> {
    read_backend_provider_envelope_in_context(source, limits, None)
}

/// Read a provider envelope against the actual caller diagnostic route/grant facts.
///
/// # Errors
/// Retains reader bound/storage errors and typed diagnostic context refusals.
#[implements("FR-069-AC-4", "FSpec-FR-331-AC-81")]
pub fn read_backend_provider_envelope_with_diagnostics<'a>(
    source: &'a BackendProviderSource,
    limits: ReplayLimits,
    context: &crate::DiagnosticReadContext<'_>,
) -> Result<Vec<ProofResultEnvelope<'a>>, ProofResultRefusal> {
    read_backend_provider_envelope_in_context(source, limits, Some(context))
}

#[implements("FR-069-AC-4", "FSpec-FR-331-AC-81")]
fn read_backend_provider_envelope_in_context<'a>(
    source: &'a BackendProviderSource,
    limits: ReplayLimits,
    context: Option<&crate::DiagnosticReadContext<'_>>,
) -> Result<Vec<ProofResultEnvelope<'a>>, ProofResultRefusal> {
    // The bound check happens strictly first: nothing below this point
    // touches `source.items` until it has passed.
    let actual = measured_encoded_bytes(source, limits)?;
    if actual > u128::from(limits.input_bytes) {
        return Err(BoundExceeded {
            bound: limits.input_bytes,
            actual,
        }
        .into());
    }

    for record in &source.items {
        if let Some(stream) = record.load_buffering_diagnostics() {
            stream.validate_catalog()?;
        }
    }

    match context {
        Some(context) => {
            for (position, record) in source.items.iter().enumerate() {
                if source.items[..position]
                    .iter()
                    .any(|prior| prior.request_index == record.request_index)
                {
                    return Err(
                        crate::DiagnosticReadError::ItemContext(record.request_index).into(),
                    );
                }
                if !context
                    .items
                    .iter()
                    .any(|item| item.request_index == record.request_index)
                {
                    return Err(
                        crate::DiagnosticReadError::ItemContext(record.request_index).into(),
                    );
                }
            }
            validate_provider_diagnostic_context(context, |index| {
                source
                    .items
                    .iter()
                    .find(|record| record.request_index == index)
                    .map(|record| {
                        (
                            record.load_buffering_diagnostics(),
                            record
                                .warnings
                                .iter()
                                .any(|warning| warning.is_load_buffering()),
                        )
                    })
            })?;
        }
        None if source
            .items
            .iter()
            .any(|record| record.load_buffering_diagnostics.is_some()) =>
        {
            return Err(crate::DiagnosticReadError::ContextRequired.into())
        }
        None => {}
    }

    let backend = BackendId::new(source.backend_identity.clone());
    for record in &source.items {
        if let Some(record_backend) = record.backend() {
            if record_backend != &backend {
                return Err(ProofResultRefusal::BackendIdentityMismatch {
                    record: record_backend.clone(),
                    provider: backend.clone(),
                });
            }
        }
    }
    Ok(source
        .items
        .iter()
        .map(|record| ProofResultEnvelope {
            category: record.value().category(),
            inconclusive_cause: record.value().inconclusive_cause(),
            record,
            source,
            backend: backend.clone(),
        })
        .collect())
}

fn validate_provider_diagnostic_context<'a>(
    context: &crate::DiagnosticReadContext<'_>,
    mut record: impl FnMut(
        crate::RequestIndex,
    ) -> Option<(Option<&'a crate::RecordedDiagnosticStream>, bool)>,
) -> Result<(), crate::DiagnosticReadError> {
    let mut previous: Option<(u64, u64)> = None;
    for (position, item) in context.items.iter().enumerate() {
        if context.items[..position]
            .iter()
            .any(|prior| prior.request_index == item.request_index)
        {
            return Err(crate::DiagnosticReadError::ItemContext(item.request_index));
        }
        let (stream, legacy_pairs) = record(item.request_index)
            .ok_or(crate::DiagnosticReadError::ItemContext(item.request_index))?;
        let required = item.applicable && !item.disposition_settled;
        if required && context.grant.is_none() {
            return Err(crate::DiagnosticReadError::GrantRequired);
        }
        match (stream, required, context.grant) {
            (None, true, _) => {
                return Err(crate::DiagnosticReadError::MissingStream(
                    item.request_index,
                ));
            }
            (Some(_), false, _) | (Some(_), _, None) => {
                return Err(crate::DiagnosticReadError::InapplicableStream(
                    item.request_index,
                ));
            }
            (Some(stream), true, Some(grant)) => {
                if legacy_pairs {
                    return Err(crate::DiagnosticReadError::DuplicatedPairs(
                        item.request_index,
                    ));
                }
                if !stream.usage_within(grant) {
                    return Err(crate::DiagnosticReadError::UsageExceeded(
                        item.request_index,
                    ));
                }
                let usage = stream.usage();
                if previous.is_some_and(|previous| {
                    usage.work_units < previous.0 || usage.retained_bytes < previous.1
                }) {
                    return Err(crate::DiagnosticReadError::UsageDecreased(
                        item.request_index,
                    ));
                }
                previous = Some((usage.work_units, usage.retained_bytes));
            }
            (None, false, _) => {}
        }
    }
    Ok(())
}

impl ProofResultEnvelope<'_> {
    /// Borrow the one source retained by every envelope, preserving original
    /// terminal causes and permitting repeated reads without cloning records.
    /// An empty slice has no source; envelopes assembled from different reads
    /// are refused by source identity.
    pub fn to_source<'a>(
        envelopes: &[ProofResultEnvelope<'a>],
    ) -> Result<&'a BackendProviderSource, EnvelopeSourceRefusal> {
        let first = envelopes.first().ok_or(EnvelopeSourceRefusal::Empty)?;
        if envelopes
            .iter()
            .any(|envelope| !std::ptr::eq(envelope.source, first.source))
        {
            return Err(EnvelopeSourceRefusal::MixedSources);
        }
        Ok(first.source)
    }
}

/// Why the envelope slice cannot identify one original provider source.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum EnvelopeSourceRefusal {
    /// No envelope identifies a source.
    #[error("no proof-result envelope to serialize")]
    Empty,
    /// Envelopes refer to distinct provider source documents.
    #[error("proof-result envelopes refer to different provider sources")]
    MixedSources,
}

#[cfg(test)]
#[path = "proof_result/tests.rs"]
mod tests;

#[cfg(test)]
mod plugin_tests;

#[cfg(test)]
mod diagnostic_transport_tests {
    use super::*;
    use crate::NativeProtocolPrefixRefusal;
    use fsl_foundation::budget::{
        DiagnosticCause, DiagnosticGrant, DiagnosticStop, DiagnosticUsage, DiagnosticWarningStream,
        VerdictCancellation,
    };
    use ix_trace_rs::trace;

    fn grant() -> DiagnosticGrant {
        DiagnosticGrant {
            retained_bytes: u64::MAX,
            scalar_limits: filament_exact::ScalarLimits {
                integer_bits: u64::MAX,
                decimal_digits: u64::MAX,
                scale_expansion: u64::MAX,
                text_input_bytes: u64::MAX,
                text_scalars: u64::MAX,
                normalized_scalars: u64::MAX,
                unit_edges: u64::MAX,
                value_occurrences: u64::MAX,
                work_units: u64::MAX,
                result_units: u64::MAX,
                projection_bytes: u64::MAX,
            },
            max_candidates: u64::MAX,
        }
    }

    fn with_stop(stop: DiagnosticStop) -> TerminalRecord {
        let grant = grant();
        let owner = grant.budget(&filament_exact::Cancel::new());
        let reservation = crate::DiagnosticStreamReservation::new(&owner).unwrap();
        let cause = DiagnosticCause::from_native(stop, None, &grant).unwrap();
        let stream = reservation.finish(DiagnosticWarningStream::Incomplete {
            warnings: vec![],
            cause,
            usage: owner.usage(),
        });
        TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 1 },
                certification: Certification::Uncertified,
            },
        )
        .with_load_buffering_diagnostics(stream)
    }

    fn zero_grant_inline_stream() -> crate::RecordedDiagnosticStream {
        let mut grant = grant();
        grant.retained_bytes = 0;
        let owner = grant.budget(&filament_exact::Cancel::new());
        let cause = DiagnosticCause::from_native(
            DiagnosticStop::Budget(fsl_foundation::budget::BudgetStop::Cancelled(
                CancelCause::Deadline,
            )),
            None,
            &grant,
        )
        .expect("fixed cancellation has no source payload");
        crate::RecordedDiagnosticStream::from_inline(DiagnosticWarningStream::Incomplete {
            warnings: Vec::new(),
            cause,
            usage: owner.usage(),
        })
        .expect("zero-grant fixed cause stays inline")
    }

    fn recording_reference_budget(storage: u64) -> fsl_eval::simulation::model::ReferenceBudget {
        use std::sync::{Arc, Mutex};

        (
            Arc::new(Mutex::new(fsl_package::NativeJoinBudget::new(
                u64::MAX,
                storage,
            ))),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
    }

    #[trace("FR-621-AC-36", "FR-895-AC-58")]
    #[test]
    fn zero_grant_inline_recording_observation_refuses_without_diagnostic_reservation() {
        let cancel = filament_exact::Cancel::new();
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "recording_result_observation",
        };
        let original = recording_reference_budget(u64::MAX);
        let prepared = RecordingObservationStorage::prepare(&original, &cancel, None, locus)
            .expect("the original read owner funds terminal observation metadata");
        let mut terminal = TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Certified,
            },
        )
        .with_load_buffering_diagnostics(zero_grant_inline_stream());
        let original_stream = terminal
            .load_buffering_diagnostics()
            .expect("the zero-grant diagnostic is retained inline")
            .native() as *const _;

        assert!(matches!(
            terminal.clone_recording_observation(prepared),
            Err(NativeProtocolPrefixRefusal::Fault(_))
        ));
        let retained_stream = terminal
            .load_buffering_diagnostics()
            .expect("a refused observation leaves the original diagnostic")
            .native() as *const _;
        assert!(std::ptr::eq(original_stream, retained_stream));
    }

    #[trace("FR-621-AC-36", "FR-621-AC-42", "FR-895-AC-58")]
    #[test]
    fn diagnostic_budget_reservation_funds_one_shared_recording_observation() {
        let cancel = filament_exact::Cancel::new();
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "recording_result_observation",
        };
        let reference_budget = recording_reference_budget(u64::MAX);
        let prepared =
            RecordingObservationStorage::prepare(&reference_budget, &cancel, None, locus)
                .expect("the original read owner funds terminal observation metadata");

        let grant = grant();
        let diagnostics = grant.budget(&cancel);
        let reservation =
            crate::DiagnosticStreamReservation::new_for_recording_observation(&diagnostics)
                .expect("the diagnostic owner funds the shared envelope and observation handle");
        let stream = reservation.finish(DiagnosticWarningStream::Complete {
            warnings: Vec::new(),
            usage: diagnostics.usage(),
        });
        let mut terminal = TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Certified,
            },
        )
        .with_load_buffering_diagnostics(stream);
        let original_stream = terminal
            .load_buffering_diagnostics()
            .expect("the marked diagnostic remains in the original terminal")
            .native() as *const _;

        let observation = terminal
            .clone_recording_observation(prepared)
            .expect("the pre-funded observation shares the original diagnostic");
        let observed_stream = observation
            .load_buffering_diagnostics()
            .expect("the observation retains the diagnostic")
            .native() as *const _;
        assert!(std::ptr::eq(original_stream, observed_stream));
        let second_prepared =
            RecordingObservationStorage::prepare(&reference_budget, &cancel, None, locus)
                .expect("the original read owner can prepare a second metadata holder");
        assert!(matches!(
            terminal.clone_recording_observation(second_prepared),
            Err(NativeProtocolPrefixRefusal::Fault(_))
        ));
    }

    fn source(record: TerminalRecord) -> BackendProviderSource {
        BackendProviderSource {
            backend_identity: "en-1".into(),
            items: vec![record],
        }
    }

    #[trace("FR-226-AC-6", "FR-226-AC-16", "FSpec-FR-331-AC-87")]
    #[test]
    fn funded_outcome_moves_original_diagnostics_only_after_admission() {
        use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};

        let mut terminal = with_stop(DiagnosticStop::Budget(
            fsl_foundation::budget::BudgetStop::Cancelled(CancelCause::Deadline),
        ));
        let original = terminal.load_buffering_diagnostics().unwrap().native() as *const _;
        let mut denied = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 64,
            output_bytes: 0,
        });
        assert!(matches!(
            crate::OutcomeItem::from_terminal_using(&mut terminal, &mut denied),
            Err(crate::CauseCodecError::OutputAdmission(_))
        ));
        assert!(std::ptr::eq(
            terminal.load_buffering_diagnostics().unwrap().native(),
            original
        ));

        let mut funded = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 64,
            output_bytes: 65_536,
        });
        let borrowed_wire =
            crate::OutcomeItem::wire_from_analyze_using(&terminal, None, None, &mut funded)
                .expect("funded borrowed analyze output");
        assert!(std::ptr::eq(
            terminal.load_buffering_diagnostics().unwrap().native(),
            original
        ));
        let item = crate::OutcomeItem::from_analyze_using(&mut terminal, None, None, &mut funded)
            .expect("funded diagnostic handoff");
        assert!(terminal.load_buffering_diagnostics().is_none());
        let item = item
            .try_map_load_buffering_diagnostics(|stream| {
                assert!(std::ptr::eq(stream.as_ref().unwrap().native(), original));
                Ok::<
                    _,
                    (
                        Option<crate::RecordedDiagnosticStream>,
                        core::convert::Infallible,
                    ),
                >(stream)
            })
            .expect("infallible inspection retains the original stream");
        let wire = serde_json::to_value(item).unwrap();
        assert_eq!(wire, borrowed_wire);
        assert_eq!(wire["load_buffering_diagnostics"]["status"], "incomplete");
        assert_eq!(
            wire["load_buffering_diagnostics"]["cause"]["source"],
            "deadline"
        );
    }

    /// The actual native frame error record moves into the leaf cause with
    /// no formatted payload/map or shared envelope after a stopped grant.
    #[trace(
        "FR-226-AC-13",
        "FR-226-AC-16",
        "FSpec-FR-331-AC-80",
        "FSpec-FR-331-AC-82"
    )]
    #[test]
    fn native_frame_storage_stops_move_through_zero_grant_terminal_transport() {
        use fsl_foundation::diagnostic::DiagnosticFrameError;
        for (error, cause, requested) in [
            (
                DiagnosticFrameError::Allocation {
                    requested: usize::MAX,
                },
                "allocation-failed",
                Some(usize::MAX),
            ),
            (
                DiagnosticFrameError::SizeOverflow,
                "reservation-size-overflow",
                None,
            ),
        ] {
            let mut grant = grant();
            grant.retained_bytes = 0;
            let request = filament_exact::Cancel::new();
            let _polls = request.count_charges();
            let owner = grant.budget(&request);
            let before = owner.usage();
            let stop = DiagnosticStop::from(error);
            let cause_record = DiagnosticCause::from_native(stop, None, &grant).unwrap();
            assert!(cause_record.is_fixed_storage());
            match (cause_record.native_stop(), requested) {
                (Some(DiagnosticStop::Allocation { requested: actual }), Some(expected)) => {
                    assert_eq!(*actual, expected);
                }
                (Some(DiagnosticStop::SizeOverflow), None) => {}
                _ => panic!("the native frame storage failure retains its exact typed payload"),
            }
            let stream =
                crate::RecordedDiagnosticStream::from_inline(DiagnosticWarningStream::Incomplete {
                    warnings: Vec::new().into(),
                    cause: cause_record,
                    usage: before,
                })
                .expect("fixed native data needs no Arc envelope or emergency grant");
            let value = TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 1 },
                certification: Certification::Uncertified,
            };
            let mut terminal = TerminalRecord::from_value(RequestIndex::new(0), value)
                .with_load_buffering_diagnostics(stream);
            assert!(matches!(
                terminal.value(),
                TerminalValue::Proved {
                    basis: ProofBasis::BoundedComplete { depth: 1 },
                    certification: Certification::Uncertified,
                }
            ));
            let original_item = crate::OutcomeItem::from_terminal(&mut terminal);
            assert!(terminal.load_buffering_diagnostics().is_none());
            let item = serde_json::to_value(&original_item).unwrap();
            let diagnostic = &item["load_buffering_diagnostics"];
            assert_eq!(diagnostic["status"], "incomplete");
            assert_eq!(diagnostic["warnings"], serde_json::json!([]));
            assert_eq!(diagnostic["cause"]["type"], "native-stopped");
            assert_eq!(diagnostic["cause"]["outcome"], "stopped");
            assert_eq!(
                diagnostic["cause"]["diagnostic"]["code"],
                "resource_exhausted"
            );
            assert_eq!(diagnostic["cause"]["diagnostic"]["cause"], cause);
            if let Some(requested) = requested {
                assert_eq!(
                    diagnostic["cause"]["diagnostic"]["detail"]["requested"],
                    requested.to_string()
                );
                let mut malformed = diagnostic.clone();
                malformed["cause"]["diagnostic"]["detail"]
                    .as_object_mut()
                    .unwrap()
                    .remove("requested");
                // Remove the now-empty detail so the failure verifies the
                // required original payload, rather than empty-map syntax.
                malformed["cause"]["diagnostic"]
                    .as_object_mut()
                    .unwrap()
                    .remove("detail");
                assert!(
                    serde_json::from_value::<crate::RecordedDiagnosticStream>(malformed).is_err()
                );
            }
            assert!(diagnostic["cause"].get("setting").is_none());
            assert!(diagnostic["cause"].get("limit").is_none());
            let mut original_stream = None;
            original_item
                .try_map_load_buffering_diagnostics::<
                    crate::RecordedDiagnosticStream,
                    core::convert::Infallible,
                >(|stream| {
                    original_stream = stream;
                    Ok(None)
                })
                .expect("move the original native stream back without reparsing");
            let stream = original_stream.expect("the original outcome still owns its stream");
            let DiagnosticWarningStream::Incomplete {
                warnings,
                cause: restored,
                usage,
            } = stream.native()
            else {
                panic!("the same native incomplete stream survives the move");
            };
            assert!(warnings.is_empty());
            assert_eq!(*usage, before);
            assert!(restored.is_fixed_storage());
            match (restored.native_stop(), requested) {
                (Some(DiagnosticStop::Allocation { requested: actual }), Some(expected)) => {
                    assert_eq!(*actual, expected);
                }
                (Some(DiagnosticStop::SizeOverflow), None) => {}
                _ => panic!("the exact original frame failure survives output and readback"),
            }
            terminal = terminal.with_load_buffering_diagnostics(stream);
            let source = source(terminal);
            let facts = [crate::DiagnosticItemContext {
                request_index: RequestIndex::new(0),
                applicable: true,
                disposition_settled: false,
            }];
            let context = crate::DiagnosticReadContext {
                grant: Some(&grant),
                items: &facts,
            };
            let read = read_backend_provider_envelope_with_diagnostics(
                &source,
                ReplayLimits::default(),
                &context,
            )
            .expect("the original zero-grant native stream must strict-read");
            assert_eq!(read.len(), 1);
            assert!(std::ptr::eq(read[0].record(), &source.items[0]));
            assert_eq!(owner.usage(), before);
            assert_eq!(
                request.charges(),
                0,
                "transport does not poll the verdict token"
            );
        }
    }

    #[trace("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-82")]
    #[test]
    fn owning_verdict_cancellation_moves_diagnostics_and_clears_prior_proof_evidence() {
        use filament_semantic_value::model_transition::ModelTransition;
        use fsl_foundation::diagnostic::LoadBufferingWarning;

        for has_backend in [false, true] {
            // Supplied evidence tests this owning handoff, not producer authority.
            let limits = filament_canonical::Limits::new(1024);
            let load =
                ModelTransition::new(r#""Cell::load""#.into(), None, vec![], limits).unwrap();
            let store =
                ModelTransition::new(r#""Cell::store""#.into(), None, vec![], limits).unwrap();
            let pair_bytes = u64::try_from(std::mem::size_of::<
                LoadBufferingWarning<ModelTransition>,
            >())
            .unwrap()
            .checked_add(u64::try_from(load.operation().len() + store.operation().len()).unwrap())
            .unwrap();
            let mut grant = grant();
            grant.retained_bytes = crate::DiagnosticStreamReservation::retained_bytes()
                .checked_add(pair_bytes)
                .unwrap();
            let request = filament_exact::Cancel::new();
            let _request_count = request.count_charges();
            let owner = grant.budget(&request);
            let diagnostic_cancel = owner.cancellation_token();
            let _diagnostic_count = diagnostic_cancel.count_charges();
            let reservation = crate::DiagnosticStreamReservation::new(&owner).unwrap();
            owner.retain(pair_bytes).unwrap();
            let warnings = vec![LoadBufferingWarning::LoadBufferingShape { load, store }];
            let diagnostic_cause = DiagnosticCause::from_native(
                DiagnosticStop::Budget(fsl_foundation::budget::BudgetStop::Cancelled(
                    CancelCause::Deadline,
                )),
                None,
                &grant,
            )
            .unwrap();
            let stream = reservation.finish(DiagnosticWarningStream::Incomplete {
                warnings,
                cause: diagnostic_cause,
                usage: owner.usage(),
            });
            let index = RequestIndex::new(7);
            let mut original = TerminalRecord::from_value(
                index,
                TerminalValue::Proved {
                    basis: ProofBasis::BoundedComplete { depth: 1 },
                    certification: Certification::Uncertified,
                },
            );
            original.backend = has_backend.then(|| BackendId::new("cvc5"));
            let mut original = original
                .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                    tool: "z3".into(),
                    verdict: CrossCheckVerdict::Proved,
                }))
                .unwrap()
                .with_load_buffering_diagnostics(stream);
            assert!(
                original.cross_check().is_some(),
                "the prior proof actually carries cross-check evidence"
            );
            request.cancel(CancelCause::Requested);
            assert!(request.poll());
            let snapshot = VerdictCancellation::capture(&request);
            assert_eq!(snapshot.cause(), Some(CancelCause::Requested));
            original = original.with_verdict_cancellation(snapshot);
            let backend_pointer = original.backend().map(|backend| backend.as_str().as_ptr());
            let (pair_pointer, load_pointer) =
                match original.load_buffering_diagnostics().unwrap().native() {
                    DiagnosticWarningStream::Incomplete { warnings, .. } => {
                        assert_eq!(warnings.len(), 1);
                        let LoadBufferingWarning::LoadBufferingShape { load, .. } = &warnings[0];
                        (warnings.as_ptr(), load.operation().as_ptr())
                    }
                    DiagnosticWarningStream::Complete { .. } => {
                        panic!("the control retains a stopped prefix")
                    }
                };
            let usage = owner.usage();
            assert_eq!(
                usage.retained_bytes, grant.retained_bytes,
                "handoff has no diagnostic retention left to spend"
            );
            let request_polls = request.charges();
            let diagnostic_polls = diagnostic_cancel.charges();
            let diagnostic_signal = diagnostic_cancel.tripped();

            let cancelled = original.into_cancelled(CancelCause::Requested);

            assert_eq!(cancelled.request_index(), index);
            assert_eq!(
                cancelled.backend().map(BackendId::as_str),
                has_backend.then_some("cvc5")
            );
            assert_eq!(
                cancelled.backend().map(|backend| backend.as_str().as_ptr()),
                backend_pointer
            );
            assert!(matches!(
                cancelled.value().incomplete_cause(),
                Some(IncompleteCause::Cancelled {
                    source: CancelCause::Requested
                })
            ));
            assert!(
                cancelled.cross_check().is_none(),
                "old proof evidence is cleared as on a fresh cancellation"
            );
            assert!(cancelled.replay_result().is_none());
            assert!(cancelled.exact_certificate().is_none());
            assert!(cancelled.exact_certificate_document().is_none());
            assert_eq!(cancelled.verdict_cancellation(), Some(snapshot));
            match cancelled.load_buffering_diagnostics().unwrap().native() {
                DiagnosticWarningStream::Incomplete {
                    warnings,
                    cause,
                    usage: retained_usage,
                } => {
                    assert_eq!(
                        warnings.as_ptr(),
                        pair_pointer,
                        "the admitted pair vector is moved, never cloned"
                    );
                    let LoadBufferingWarning::LoadBufferingShape { load, .. } = &warnings[0];
                    assert_eq!(
                        load.operation().as_ptr(),
                        load_pointer,
                        "endpoint storage also remains original"
                    );
                    assert!(matches!(
                        cause.native_stop(),
                        Some(DiagnosticStop::Budget(
                            fsl_foundation::budget::BudgetStop::Cancelled(CancelCause::Deadline)
                        ))
                    ));
                    assert_eq!(*retained_usage, usage);
                }
                DiagnosticWarningStream::Complete { .. } => {
                    panic!("cancellation must not rewrite diagnostic completion")
                }
            }
            assert_eq!(owner.usage(), usage);
            assert_eq!(request.charges(), request_polls);
            assert_eq!(diagnostic_cancel.charges(), diagnostic_polls);
            assert_eq!(diagnostic_cancel.tripped(), diagnostic_signal);
        }
    }

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-82")]
    #[test]
    fn cross_check_reconstruction_keeps_stream_and_genuine_verdict_phase_authority() {
        let cancel = filament_exact::Cancel::new();
        let snapshot = VerdictCancellation::capture(&cancel);
        let record = with_stop(DiagnosticStop::Budget(
            fsl_foundation::budget::BudgetStop::Cancelled(CancelCause::Deadline),
        ))
        .with_verdict_cancellation(snapshot);
        let before = serde_json::to_value(record.load_buffering_diagnostics()).unwrap();
        cancel.cancel(CancelCause::Requested);
        let mut settled = record
            .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                tool: "z3".into(),
                verdict: CrossCheckVerdict::Refuted,
            }))
            .unwrap();
        assert!(matches!(
            settled.value(),
            TerminalValue::Inconclusive(InconclusiveCause::CrossCheckDisagreement { .. })
        ));
        assert_eq!(settled.verdict_cancellation(), Some(snapshot));
        assert_eq!(settled.verdict_cancellation().unwrap().cause(), None);
        assert_eq!(
            serde_json::to_value(settled.load_buffering_diagnostics()).unwrap(),
            before
        );
        let item = serde_json::to_value(crate::OutcomeItem::from_terminal(&mut settled)).unwrap();
        assert_eq!(item["load_buffering_diagnostics"]["status"], "incomplete");
        assert_eq!(
            item["load_buffering_diagnostics"]["warnings"],
            serde_json::json!([])
        );
        assert_eq!(
            item["load_buffering_diagnostics"]["cause"]["source"],
            "deadline"
        );
        assert!(item.get("verdict_cancellation").is_none());
    }

    #[trace("FR-069-AC-4", "FSpec-FR-331-AC-80")]
    #[test]
    fn empty_incomplete_original_cause_payload_cannot_bypass_input_bound() {
        let make = |value: String| {
            source(with_stop(DiagnosticStop::Refused(Box::new(
                fsl_foundation::diagnostic::RefusalRecord::new(
                    CatalogCode::new("invalid_runtime_input", "invalid-value"),
                    std::collections::BTreeMap::from([("path", value)]),
                    None,
                ),
            ))))
        };
        let baseline = make(String::new());
        let oversized = make("x".repeat(8192));
        let base = measured_encoded_bytes(&baseline, ReplayLimits::default()).unwrap();
        let actual = measured_encoded_bytes(&oversized, ReplayLimits::default()).unwrap();
        assert_eq!(
            actual,
            base + 8192,
            "the original payload is measured before record cloning"
        );
        let limits = ReplayLimits::default().with_input_bytes(u64::try_from(base).unwrap());
        assert_eq!(
            read_backend_provider_envelope(&oversized, limits).unwrap_err(),
            ProofResultRefusal::BoundExceeded(BoundExceeded {
                bound: limits.input_bytes,
                actual
            })
        );
    }

    #[trace("FR-069-AC-4", "FSpec-FR-331-AC-80")]
    #[test]
    fn deep_original_kernel_keys_use_admitted_borrowed_measurement_at_exact_input_bound() {
        let mut key = NodeKey::new(
            "model",
            vec![filament_exact::PathSegment::Text("leaf".into())],
            0,
        )
        .unwrap();
        for _ in 0..512 {
            key = NodeKey::new("model", vec![filament_exact::PathSegment::Node(key)], 0).unwrap();
        }
        let input = source(with_stop(DiagnosticStop::KernelRefused(
            filament_exact::Refusal::ForeignReference {
                required: filament_exact::UniverseId::new(key.clone()),
                supplied: filament_exact::UniverseId::new(key),
            },
        )));
        let exact = measured_encoded_bytes(&input, ReplayLimits::default()).unwrap();
        let limits = ReplayLimits::default().with_input_bytes(u64::try_from(exact).unwrap());
        let grant = grant();
        let facts = [crate::DiagnosticItemContext {
            request_index: RequestIndex::new(0),
            applicable: true,
            disposition_settled: false,
        }];
        let context = crate::DiagnosticReadContext {
            grant: Some(&grant),
            items: &facts,
        };
        assert!(read_backend_provider_envelope_with_diagnostics(&input, limits, &context).is_ok());
        let too_small = limits.with_input_bytes(limits.input_bytes - 1);
        assert_eq!(
            read_backend_provider_envelope_with_diagnostics(&input, too_small, &context)
                .unwrap_err(),
            ProofResultRefusal::BoundExceeded(BoundExceeded {
                bound: too_small.input_bytes,
                actual: exact
            })
        );
    }

    #[trace("FSpec-FR-331-AC-81", "FR-226-AC-13")]
    #[test]
    fn contextual_reader_uses_actual_settlement_order_and_never_sums_usage_snapshots() {
        let make = |index, work| {
            TerminalRecord::from_value(RequestIndex::new(index), TerminalValue::Tested)
                .with_load_buffering_diagnostics(
                    crate::RecordedDiagnosticStream::from_inline(
                        DiagnosticWarningStream::Complete {
                            warnings: vec![],
                            usage: DiagnosticUsage {
                                work_units: work,
                                retained_bytes: 0,
                            },
                        },
                    )
                    .unwrap(),
                )
        };
        let input = BackendProviderSource {
            backend_identity: "en-1".into(),
            items: vec![make(9, 7), make(2, 10)],
        };
        let mut grant = grant();
        grant.scalar_limits.work_units = 10;
        let facts = [
            crate::DiagnosticItemContext {
                request_index: RequestIndex::new(9),
                applicable: true,
                disposition_settled: false,
            },
            crate::DiagnosticItemContext {
                request_index: RequestIndex::new(2),
                applicable: true,
                disposition_settled: false,
            },
        ];
        let context = crate::DiagnosticReadContext {
            grant: Some(&grant),
            items: &facts,
        };
        assert_eq!(
            read_backend_provider_envelope(&input, ReplayLimits::default()).unwrap_err(),
            ProofResultRefusal::Diagnostics(crate::DiagnosticReadError::ContextRequired)
        );
        assert!(
            read_backend_provider_envelope_with_diagnostics(
                &input,
                ReplayLimits::default(),
                &context
            )
            .is_ok(),
            "7 then 10 is cumulative usage within grant10, not total17"
        );
        let reversed = [facts[1], facts[0]];
        assert_eq!(
            read_backend_provider_envelope_with_diagnostics(
                &input,
                ReplayLimits::default(),
                &crate::DiagnosticReadContext {
                    grant: Some(&grant),
                    items: &reversed
                }
            )
            .unwrap_err(),
            ProofResultRefusal::Diagnostics(crate::DiagnosticReadError::UsageDecreased(
                RequestIndex::new(9)
            ))
        );
    }

    #[trace("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-81", "FR-226-AC-13")]
    #[test]
    fn outcome_contextual_reader_keeps_empty_incomplete_and_checks_the_actual_grant() {
        let mut record = with_stop(DiagnosticStop::Budget(
            fsl_foundation::budget::BudgetStop::Cancelled(CancelCause::Deadline),
        ));
        let document = crate::OutcomeDocument::settled(
            crate::Operation::Prove,
            None,
            vec![crate::OutcomeItem::from_terminal(&mut record)],
        );
        let bytes = document.with_empty_lifecycle_members().to_bytes().unwrap();
        let grant = grant();
        let facts = [crate::DiagnosticItemContext {
            request_index: RequestIndex::new(0),
            applicable: true,
            disposition_settled: false,
        }];
        let context = crate::DiagnosticReadContext {
            grant: Some(&grant),
            items: &facts,
        };
        let limits = ReplayLimits::default().with_input_bytes(u64::try_from(bytes.len()).unwrap());
        assert!(matches!(
            crate::read_outcome_document(&bytes),
            Err(crate::OutcomeReadError::Diagnostics(
                crate::DiagnosticReadError::ContextRequired
            ))
        ));
        let read = crate::read_outcome_document_with_diagnostics(&bytes, limits, &context).unwrap();
        assert_eq!(
            read.items()[0]["load_buffering_diagnostics"]["status"],
            "incomplete"
        );
        assert_eq!(
            read.items()[0]["load_buffering_diagnostics"]["warnings"],
            serde_json::json!([])
        );
        let mut insufficient = grant;
        insufficient.retained_bytes = 0;
        assert!(matches!(
            crate::read_outcome_document_with_diagnostics(
                &bytes,
                limits,
                &crate::DiagnosticReadContext {
                    grant: Some(&insufficient),
                    items: &facts
                }
            ),
            Err(crate::OutcomeReadError::Diagnostics(
                crate::DiagnosticReadError::UsageExceeded(_)
            ))
        ));
    }
}
