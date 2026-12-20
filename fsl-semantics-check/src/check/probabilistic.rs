// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-185, FR-186: the S3 check of the `Probabilistic` family's
//! declarations -- the `random`, `reward` and `workload` forms of FR-311 and
//! the `probabilistic` claim of FR-392.
//!
//! FR-185's three declarations are resolved, typed and recorded on the
//! checked graph ([`model`]): a random parameter's operation, parameter,
//! typed support and probabilities; a reward's operation and its integer or
//! quantity expression over the operation's parameters; a workload's model
//! and one non-negative weight per operation of it. Each refusal is the
//! `invalid_probabilistic_model` cause FR-185 names, a `missing_declaration`
//! or `ambiguous_declaration` for a name that resolves to no single
//! declaration, or the typer's own refusal.
//!
//! An exact value is measured as written and bounded before it is reduced
//! ([`exact`]), and a distribution's weight sum is bounded the same way.
//! Past the `s3.rational_bits` ceiling (default 65,536 bits) either refuses
//! with a `stage_limit_exceeded`/`rational-bits-exceeded` limit refusal.
//!
//! A `probabilistic` claim is checked in two steps ([`claim`]): its form
//! (thresholds, confidence parameters, a quantile over a fraction), then, once
//! well formed, its resolution and typing -- subject, profile, scheduler,
//! rewards, predicates, units and event -- recorded as a
//! [`ClaimDraft`] with its obligation identity (FR-186). The
//! forms only exact evidence decides (FR-195) are typed with them: an
//! unbounded reachability event under the infinite-trace profile and an
//! `expected accumulate` claim. The forms the timed checks own refuse
//! `unsupported_construct`/`not-yet-implemented`, so no claim compiles
//! unchecked.

mod claim;
mod exact;
pub(crate) use exact::{value as exact_value, ExactFault};
mod model;
mod node_key;
mod view;
pub use view::{
    claim_application_location, claim_bounded_measure, claim_declaration_location,
    claim_exact_only, claim_exact_only_form, claim_interval_location, claim_over_location,
    claim_reads_clock, formula_member_path, probabilistic_claim_requirements,
    probabilistic_declaration_location, timed_form_member_path,
};

pub(crate) use claim::weighting_reward_name;
pub use claim::{admit_confidence, weighting_reward};
pub use claim::{
    package_claim, package_temporal_formula, ClaimMemberPath, ClaimNormalForm, OverBinding,
    PackageEachActivation, PackageProbabilityClaimBody, PackageProbabilityClaimForm,
};
pub(crate) use claim::{
    ActivationDraft, ClaimDraft, ClockPartDraft, EventDraft, FractionDraft, MeasureDraft,
    PredicateDraft, ProbFormDraft, ReachDraft, TemporalFormulaDraft,
};
pub use model::declaration_location;
pub(crate) use model::{
    check, precondition_reads, site_spans, PreconditionRead, ProbabilisticInput, Unresolved,
};
pub(crate) use model::{evaluation_location, ProbabilisticModelDraft, RewardDraft};
pub use model::{
    package_declared_task_operation, package_probabilistic_model, package_probabilistic_operation,
    PackageDelay, PackageDelayFamily, PackageLiteral, PackageProbabilistic,
    PackageProbabilisticRefusal, PackageRandomParameter, PackageReward, PackageSupport,
    PackageWeight, PackageWorkload, PreconditionSite, ProbabilisticFeature,
};
pub use node_key::{
    claim_reads, claim_reward_read, delay_node_key, random_parameter_node_key, reward_node_key,
    workload_model_node_key, workload_node_key, ClaimReadFault, ClaimReads, FairnessRead,
    SchedulerRead, Statement,
};

use filament_exact::{Integer, Stop};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_forms::{
    ConfidenceItemForm, ConfidenceKey, DelayForm, ExactValueForm, ExactValueKind, ExprNode,
    IntegerLiteral, MeasureForm, ProbabilisticBody, ProbabilisticForm, RandomForm, RewardForm,
    WorkloadForm,
};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::Span;

use super::exact_ops::Exact;
use super::layer::visit_located;
use super::refusal::{
    CheckCause, CheckingLimitKind, CheckingStage, Obligation, SemanticCheckRefusal, StageLimitCause,
};

/// The largest scale a decimal is expanded at when a confidence range is
/// compared. A larger scale leaves the range unchecked here.
const MAX_EXPANDED_SCALE: u64 = 4096;

/// One probabilistic declaration of the unit, as S2 built it (FR-311,
/// FR-392).
#[derive(Clone, Debug)]
pub enum ProbabilisticDeclaration {
    /// A `random` declaration.
    Random(Box<RandomForm>),
    /// A `reward` declaration.
    Reward(Box<RewardForm>),
    /// A `delay` declaration (FR-253).
    Delay(Box<DelayForm>),
    /// A `workload` declaration.
    Workload(Box<WorkloadForm>),
    /// A `probabilistic` claim.
    Claim(Box<ProbabilisticForm>),
}

/// Whose weight violates its rule: distributions require positive weights;
/// workloads require non-negative weights.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum WeightOwner {
    /// A value of a random parameter's distribution.
    Parameter {
        /// The operation, as written.
        operation: String,
        /// The parameter.
        parameter: String,
    },
    /// An operation's weight in a workload.
    Workload {
        /// The workload.
        workload: String,
        /// The operation, as written.
        operation: String,
    },
}

/// How a `delay` declaration is malformed (FR-253 "Behavior").
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum DelayFault {
    /// An `exponential` rate that is not positive.
    NonPositiveRate,
    /// A `uniform[a, b]` that does not have `0 <= a <= b`.
    UniformRange,
    /// A `discrete` delay that is negative.
    NegativeDelay,
    /// A `discrete` delay listed twice.
    RepeatedDelay,
    /// A `discrete` weight that is not positive.
    NonPositiveWeight,
    /// A second `delay` declaration of one operation (FSpec FR-405: an
    /// operation declares at most one).
    RepeatedDeclaration,
}

/// How a confidence clause breaks the all-or-none rule of FSpec FR-407.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ConfidenceFault {
    /// A parameter the clause leaves out.
    Omitted(&'static str),
    /// A parameter the clause states a second time.
    Repeated(&'static str),
}

/// Why the `Probabilistic` family's check refused a declaration (FR-185,
/// FR-186). Each variant but `RandomReadInPrecondition` carries its own span,
/// which `region::DeclarationRegions::refusal_region` reads directly.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum ProbabilisticCause {
    /// A distribution weight that is not positive, or a workload weight that
    /// is negative.
    /// `invalid_probabilistic_model`/`invalid-weight`.
    InvalidWeight {
        /// Whose weight it is.
        owner: WeightOwner,
        /// The weight's span.
        span: Span,
    },
    /// An exact value with a zero denominator, such as `rational(1, 0)`.
    /// `undefined_expression`/`unproved-nonzero`.
    ZeroDenominator {
        /// The value's span.
        span: Span,
    },
    /// A value listed twice in one distribution.
    /// `invalid_probabilistic_model`/`repeated-support-value`.
    RepeatedSupportValue {
        /// The operation, as written.
        operation: String,
        /// The parameter.
        parameter: String,
        /// The second value's span.
        span: Span,
    },
    /// A second `random` declaration of one parameter.
    /// `invalid_probabilistic_model`/`duplicate-distribution`.
    DuplicateDistribution {
        /// The operation, as written.
        operation: String,
        /// The parameter.
        parameter: String,
        /// The second declaration's span.
        span: Span,
    },
    /// An operation weighted twice in one workload.
    /// `invalid_probabilistic_model`/`duplicate-weight`.
    DuplicateWeight {
        /// The workload.
        workload: String,
        /// The operation, as written.
        operation: String,
        /// The second weight's span.
        span: Span,
    },
    /// A `delay` declaration whose distribution is malformed.
    /// `invalid_model_binding`/`malformed-declaration` (FR-253).
    InvalidDelay {
        /// The operation, as written.
        operation: String,
        /// What the declaration got wrong.
        fault: DelayFault,
        /// The offending value's span, or the declaration's.
        span: Span,
    },
    /// A `delay` declaration on an operation of a model that is not `time
    /// dense`. `invalid_probabilistic_model`/`delay-on-untimed-model`
    /// (FSpec FR-405).
    DelayOnUntimedModel {
        /// The operation, as written.
        operation: String,
        /// The declaration's span.
        span: Span,
    },
    /// A second reward of one name on one operation.
    /// `invalid_probabilistic_model`/`duplicate-reward`.
    DuplicateReward {
        /// The reward.
        reward: String,
        /// The operation, as written.
        operation: String,
        /// The second declaration's span.
        span: Span,
    },
    /// A `quantile` claim over a `fraction` measure, which has no quantile.
    /// `invalid_probabilistic_model`/`quantile-over-fraction`.
    QuantileOverFraction {
        /// The claim.
        claim: String,
        /// The measure's span.
        span: Span,
    },
    /// A reward that reads state or an ambient value.
    /// `invalid_probabilistic_model`/`state-read-in-reward`.
    StateReadInReward {
        /// The reward.
        reward: String,
        /// The operation, as written.
        operation: String,
        /// The read's span.
        span: Span,
    },
    /// A reward's value is negative for one finite argument vector
    /// (`invalid_probabilistic_model`/`negative-reward`, FR-185).
    NegativeReward {
        /// The operation, as written.
        operation: String,
        /// The reward.
        reward: String,
        /// The argument names and values in operation parameter order.
        arguments: Vec<(String, String)>,
    },
    /// A probability threshold, quantile level, mean threshold or long-run
    /// threshold of 0, 1 or outside `(0, 1)`.
    /// `invalid_probabilistic_model`/`qualitative-threshold`.
    QualitativeThreshold {
        /// The claim.
        claim: String,
        /// The qualitative form equivalent to the threshold, when it is 0 or 1.
        qualitative_form: Option<QualitativeForm>,
        /// The threshold's span.
        span: Span,
    },
    /// A confidence clause that omits or repeats a parameter.
    /// `invalid_probabilistic_model`/`partial-confidence`.
    PartialConfidence {
        /// The claim.
        claim: String,
        /// What the clause got wrong.
        fault: ConfidenceFault,
        /// The offending item's span, or the clause's.
        span: Span,
    },
    /// Confidence parameters that leave no indifference region, or a
    /// parameter outside its range. `invalid_probabilistic_model`/
    /// `invalid-confidence`.
    InvalidConfidence {
        /// The claim.
        claim: String,
        /// The parameter that breaks its range.
        parameter: &'static str,
        /// The parameter's span.
        span: Span,
    },
    /// A `random` or `reward` operation name that names no operation of a
    /// selected model (a workload weight's is [`Self::UnknownOperation`]).
    /// `missing_declaration`/`missing-name`.
    UnresolvedOperation {
        /// The operation, as written.
        name: String,
        /// The name's span.
        span: Span,
    },
    /// An operation name that names operations of several models or
    /// several declarations none of which is more derived.
    /// `ambiguous_declaration`/`ambiguous-name`.
    AmbiguousOperation {
        /// The operation, as written.
        name: String,
        /// The name's span.
        span: Span,
    },
    /// A `random` declaration naming no parameter of its operation.
    /// `missing_declaration`/`missing-name`.
    UnresolvedParameter {
        /// The operation, as written.
        operation: String,
        /// The parameter, as written.
        parameter: String,
        /// The parameter's span.
        span: Span,
    },
    /// A workload on a name that is neither a `model` alias of the unit nor an
    /// object type of its source model.
    /// `missing_declaration`/`missing-name`.
    UnresolvedModel {
        /// The workload.
        workload: String,
        /// The `on` name, as written.
        model: String,
        /// The name's span.
        span: Span,
    },
    /// A support value that is not a literal of the parameter's type.
    /// `invalid_probabilistic_model`/`value-outside-type`.
    ValueOutsideType {
        /// The operation, as written.
        operation: String,
        /// The parameter.
        parameter: String,
        /// The value's span.
        span: Span,
    },
    /// A precondition of an operation that reads one of its random
    /// parameters, located at the read.
    /// `invalid_probabilistic_model`/`random-read-in-precondition`.
    RandomReadInPrecondition {
        /// The operation's name.
        operation: String,
        /// The random parameter read.
        parameter: String,
        /// The precondition that reads it.
        precondition: PreconditionSite,
    },
    /// A workload that gives an operation of its model no weight.
    /// `invalid_probabilistic_model`/`incomplete-workload`.
    IncompleteWorkload {
        /// The workload.
        workload: String,
        /// The omitted operation, `Type::op`.
        operation: String,
        /// The workload's span.
        span: Span,
    },
    /// A workload weight for an operation that is not in the workload's
    /// model. `invalid_probabilistic_model`/`unknown-operation`.
    UnknownOperation {
        /// The workload.
        workload: String,
        /// The operation, as written.
        operation: String,
        /// The operation's span.
        span: Span,
    },
    /// A reward whose value type is neither an integer nor a quantity type.
    /// `invalid_probabilistic_model`/`reward-type`.
    RewardType {
        /// The reward.
        reward: String,
        /// The operation, as written.
        operation: String,
        /// The expression's span.
        span: Span,
    },
    /// A second `workload` of a name already declared on any model of the
    /// package: a workload name is package-wide (FR-185, FR-186).
    /// `conflicting_declaration`/`duplicate-declaration` (FSpec FR-272).
    DuplicateWorkload {
        /// The workload name: the refusal's `subject`.
        workload: String,
        /// The second declaration's name span.
        span: Span,
        /// Both declarations' name spans, in source order: the refusal's
        /// `related`.
        related: [Span; 2],
    },
    /// A claim's `on` subject that names no `model` alias and declares no
    /// type. `missing_declaration`/`missing-name`.
    UnresolvedSubject {
        /// The claim.
        claim: String,
        /// The subject, as written.
        subject: String,
        /// The subject's span.
        span: Span,
    },
    /// A claim over a trace subject, which is outside the kind
    /// `probabilistic-satisfaction` (ADR-024 PF-9): observed statistics are
    /// window aggregates (FR-194). `invalid_probabilistic_model`/
    /// `trace-subject` (FSL-proposed, STD-188).
    TraceSubject {
        /// The claim.
        claim: String,
        /// The subject, as written.
        subject: String,
        /// The subject's span.
        span: Span,
    },
    /// A claim's `using` alias that names no profile of the unit.
    /// `missing_declaration`/`missing-name`.
    UnresolvedProfile {
        /// The claim.
        claim: String,
        /// The alias, as written.
        alias: String,
        /// The alias's span.
        span: Span,
    },
    /// A claim's profile that is not a temporal profile (FR-326's catalog).
    /// `invalid_probabilistic_model`/`not-temporal-profile` (FSL-proposed,
    /// STD-188).
    NotTemporalProfile {
        /// The claim.
        claim: String,
        /// The selected profile's identity.
        profile: String,
        /// The alias's span.
        span: Span,
    },
    /// An event with an operator that has no closed interval, or whose
    /// profile is not bounded: a probabilistic event needs a finite window
    /// (ADR-024 PF-8). `invalid_probabilistic_model`/`unbounded-event`
    /// (FSL-proposed, STD-188).
    UnboundedEvent {
        /// The claim.
        claim: String,
        /// The operator's, or the event's, span.
        span: Span,
    },
    /// An `under W` that names no workload of the unit.
    /// `missing_declaration`/`missing-name`.
    UnresolvedWorkload {
        /// The claim.
        claim: String,
        /// The workload, as written.
        workload: String,
        /// The name's span.
        span: Span,
    },
    /// An `under W` naming a workload declared on another model than the
    /// claim's subject (ADR-024 PM-8). `invalid_probabilistic_model`/
    /// `foreign-workload` (FSpec FR-407).
    ForeignWorkload {
        /// The claim.
        claim: String,
        /// The workload.
        workload: String,
        /// The `model` alias the workload is declared on.
        model: String,
        /// The workload name's span.
        span: Span,
    },
    /// A reward a claim names that no operation of its subject's model
    /// declares. `missing_declaration`/`missing-name`.
    UnresolvedReward {
        /// The claim.
        claim: String,
        /// The reward, as written.
        reward: String,
        /// The name's span.
        span: Span,
    },
    /// A reward a claim names that operations of its subject's model declare
    /// with different value types. `ambiguous_declaration`/`ambiguous-name`.
    AmbiguousReward {
        /// The claim.
        claim: String,
        /// The reward, as written.
        reward: String,
        /// The name's span.
        span: Span,
    },
    /// A threshold whose dimension is not the reward's. `ill_typed`/
    /// `unit-mismatch` (FSpec FR-407).
    UnitMismatch {
        /// The claim.
        claim: String,
        /// The threshold's dimension, or `dimensionless`.
        threshold: String,
        /// The reward's dimension, or `dimensionless`.
        reward: String,
        /// The threshold's span.
        span: Span,
    },
    /// A comparison's threshold in an event's `fraction` measure that is not
    /// an exact rational strictly between 0 and 1.
    /// `invalid_probabilistic_model`/`fraction-bound-out-of-range` (FSL-proposed, STD-188).
    FractionBound {
        /// The claim.
        claim: String,
        /// The threshold's span.
        span: Span,
    },
    /// A comparison's threshold that is not a literal of its measure's type.
    /// `ill_typed`/`type-mismatch`.
    ThresholdNotLiteral {
        /// The claim.
        claim: String,
        /// The threshold's span.
        span: Span,
    },
    /// A time-valued form at a subject that declares no model-time binding,
    /// or a step count where a time quantity is required.
    /// `ill_typed`/`type-mismatch`.
    TimeTypeMismatch {
        /// The claim.
        claim: String,
        /// The time position's span.
        span: Span,
        /// Why the time position is incompatible.
        reason: TimeTypeMismatchReason,
    },
    /// A claim's `over` parameter whose type is not an object type of the
    /// subject's model. `invalid_probabilistic_model`/`over-not-object-type`
    /// (FSL-proposed, STD-188).
    OverNotObjectType {
        /// The claim.
        claim: String,
        /// The parameter.
        parameter: String,
        /// The parameter name's span.
        span: Span,
    },
    /// An operand of an unbounded `eventually`, `until` or `always` that is a
    /// temporal operator or a constant, not a `holds(P)` state predicate
    /// (ADR-028 XF-4). `invalid_probabilistic_model`/`not-state-predicate`
    /// (FSL-proposed, STD-188).
    NotStatePredicate {
        /// The claim.
        claim: String,
        /// The operand's span.
        span: Span,
    },
}

/// The reason a probabilistic time-valued position is ill typed.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TimeTypeMismatchReason {
    /// The subject's model does not declare a model-time binding.
    MissingTimeBinding,
    /// A step count appears where a time quantity is required.
    IncompatiblePosition,
}

/// The qualitative property equivalent to a probabilistic threshold of 0 or 1.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum QualitativeForm {
    /// A probability threshold of 0 asks whether a property is possible.
    Possible,
    /// A probability threshold of 1 asks whether a property always holds.
    Always,
}

impl ProbabilisticCause {
    /// The refusal's own span, when it has one; a quantity literal and a
    /// precondition read are located through their `Location`.
    pub fn span(&self) -> Option<Span> {
        match self {
            Self::InvalidWeight { span, .. }
            | Self::ZeroDenominator { span }
            | Self::RepeatedSupportValue { span, .. }
            | Self::DuplicateDistribution { span, .. }
            | Self::DuplicateWeight { span, .. }
            | Self::DuplicateReward { span, .. }
            | Self::InvalidDelay { span, .. }
            | Self::DelayOnUntimedModel { span, .. }
            | Self::QuantileOverFraction { span, .. }
            | Self::StateReadInReward { span, .. }
            | Self::QualitativeThreshold { span, .. }
            | Self::PartialConfidence { span, .. }
            | Self::InvalidConfidence { span, .. }
            | Self::UnresolvedOperation { span, .. }
            | Self::AmbiguousOperation { span, .. }
            | Self::UnresolvedParameter { span, .. }
            | Self::UnresolvedModel { span, .. }
            | Self::ValueOutsideType { span, .. }
            | Self::IncompleteWorkload { span, .. }
            | Self::UnknownOperation { span, .. }
            | Self::RewardType { span, .. }
            | Self::DuplicateWorkload { span, .. }
            | Self::UnresolvedSubject { span, .. }
            | Self::TraceSubject { span, .. }
            | Self::UnresolvedProfile { span, .. }
            | Self::NotTemporalProfile { span, .. }
            | Self::UnboundedEvent { span, .. }
            | Self::UnresolvedWorkload { span, .. }
            | Self::ForeignWorkload { span, .. }
            | Self::UnresolvedReward { span, .. }
            | Self::AmbiguousReward { span, .. }
            | Self::UnitMismatch { span, .. }
            | Self::FractionBound { span, .. }
            | Self::ThresholdNotLiteral { span, .. }
            | Self::TimeTypeMismatch { span, .. }
            | Self::OverNotObjectType { span, .. }
            | Self::NotStatePredicate { span, .. } => Some(*span),
            Self::RandomReadInPrecondition { .. } | Self::NegativeReward { .. } => None,
        }
    }

    /// The declarations this refusal relates, in source order: both
    /// workloads of a repeated name; none for every other cause.
    pub fn related(&self) -> &[Span] {
        if let Self::DuplicateWorkload { related, .. } = self {
            related
        } else {
            &[]
        }
    }

    /// This cause's catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::InvalidWeight { .. }
            | Self::RepeatedSupportValue { .. }
            | Self::DuplicateDistribution { .. }
            | Self::DuplicateWeight { .. }
            | Self::DuplicateReward { .. }
            | Self::QuantileOverFraction { .. }
            | Self::StateReadInReward { .. }
            | Self::NegativeReward { .. }
            | Self::QualitativeThreshold { .. }
            | Self::PartialConfidence { .. }
            | Self::InvalidConfidence { .. }
            | Self::ValueOutsideType { .. }
            | Self::RandomReadInPrecondition { .. }
            | Self::DelayOnUntimedModel { .. }
            | Self::IncompleteWorkload { .. }
            | Self::UnknownOperation { .. }
            | Self::RewardType { .. }
            | Self::TraceSubject { .. }
            | Self::NotTemporalProfile { .. }
            | Self::UnboundedEvent { .. }
            | Self::ForeignWorkload { .. }
            | Self::FractionBound { .. }
            | Self::OverNotObjectType { .. }
            | Self::NotStatePredicate { .. } => Code::InvalidProbabilisticModel,
            Self::InvalidDelay { .. } => Code::InvalidModelBinding,
            Self::UnitMismatch { .. }
            | Self::ThresholdNotLiteral { .. }
            | Self::TimeTypeMismatch { .. } => Code::IllTyped,
            Self::ZeroDenominator { .. } => Code::UndefinedExpression,
            Self::UnresolvedOperation { .. }
            | Self::UnresolvedParameter { .. }
            | Self::UnresolvedModel { .. }
            | Self::UnresolvedSubject { .. }
            | Self::UnresolvedProfile { .. }
            | Self::UnresolvedWorkload { .. }
            | Self::UnresolvedReward { .. } => Code::MissingDeclaration,
            Self::AmbiguousOperation { .. } | Self::AmbiguousReward { .. } => {
                Code::AmbiguousDeclaration
            }
            Self::DuplicateWorkload { .. } => Code::ConflictingDeclaration,
        }
    }

    /// This cause's catalog tag.
    pub fn tag(&self) -> &'static str {
        match self {
            Self::InvalidWeight { .. } => "invalid-weight",
            Self::ZeroDenominator { .. } => "unproved-nonzero",
            Self::RepeatedSupportValue { .. } => "repeated-support-value",
            Self::DuplicateDistribution { .. } => "duplicate-distribution",
            Self::DuplicateWeight { .. } => "duplicate-weight",
            Self::DuplicateReward { .. } => "duplicate-reward",
            Self::InvalidDelay { .. } => "malformed-declaration",
            Self::DelayOnUntimedModel { .. } => "delay-on-untimed-model",
            Self::QuantileOverFraction { .. } => "quantile-over-fraction",
            Self::StateReadInReward { .. } => "state-read-in-reward",
            Self::NegativeReward { .. } => "negative-reward",
            Self::QualitativeThreshold { .. } => "qualitative-threshold",
            Self::PartialConfidence { .. } => "partial-confidence",
            Self::InvalidConfidence { .. } => "invalid-confidence",
            Self::ValueOutsideType { .. } => "value-outside-type",
            Self::RandomReadInPrecondition { .. } => "random-read-in-precondition",
            Self::IncompleteWorkload { .. } => "incomplete-workload",
            Self::UnknownOperation { .. } => "unknown-operation",
            Self::RewardType { .. } => "reward-type",
            Self::UnresolvedOperation { .. }
            | Self::UnresolvedParameter { .. }
            | Self::UnresolvedModel { .. }
            | Self::UnresolvedSubject { .. }
            | Self::UnresolvedProfile { .. }
            | Self::UnresolvedWorkload { .. }
            | Self::UnresolvedReward { .. } => "missing-name",
            Self::AmbiguousOperation { .. } | Self::AmbiguousReward { .. } => "ambiguous-name",
            Self::TraceSubject { .. } => "trace-subject",
            Self::NotTemporalProfile { .. } => "not-temporal-profile",
            Self::UnboundedEvent { .. } => "unbounded-event",
            Self::ForeignWorkload { .. } => "foreign-workload",
            Self::UnitMismatch { .. } => "unit-mismatch",
            Self::ThresholdNotLiteral { .. } => "type-mismatch",
            Self::TimeTypeMismatch { .. } => "type-mismatch",
            Self::FractionBound { .. } => "fraction-bound-out-of-range",
            Self::OverNotObjectType { .. } => "over-not-object-type",
            Self::NotStatePredicate { .. } => "not-state-predicate",
            Self::DuplicateWorkload { .. } => "duplicate-declaration",
        }
    }
}

/// An exact value's measure past the configured `s3.rational_bits` ceiling.
#[derive(Clone, Copy)]
struct Excess {
    /// The measure of the value.
    bits: u64,
    /// The configured ceiling it passed.
    ceiling: u64,
}

/// The limit refusal of an exact value, written or derived, whose measure is
/// past the configured `s3.rational_bits` (FR-185 "Exact values"). The
/// refusal names that setting and the configured limit.
fn limit_refusal(excess: Excess, location: Location) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location,
        cause: Box::new(CheckCause::ResourceExhausted(Box::new(StageLimitCause {
            stage: CheckingStage::Typing,
            kind: CheckingLimitKind::RationalBits,
            limit: excess.ceiling,
            actual: u128::from(excess.bits),
            region: None,
        }))),
    }
}

/// The limit refusal of an event's horizon, a sum of interval bounds `actual`
/// past the largest `u64` (FR-186 "Events and measures"; ADR-014 TR-4),
/// located at the operator whose interval overflowed it.
fn horizon_refusal(actual: u128, location: Location) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location,
        cause: Box::new(CheckCause::ResourceExhausted(Box::new(StageLimitCause {
            stage: CheckingStage::Typing,
            kind: CheckingLimitKind::WorkBudget,
            limit: u64::MAX,
            actual,
            region: None,
        }))),
    }
}

/// The refusal an exact value at `span` and `location` is.
fn exact_refusal(
    fault: exact::ExactFault,
    ceiling: u64,
    span: Span,
    location: Location,
) -> SemanticCheckRefusal {
    match fault {
        exact::ExactFault::ZeroDenominator => refusal(ProbabilisticCause::ZeroDenominator { span }),
        exact::ExactFault::AboveCeiling { bits } => {
            limit_refusal(Excess { bits, ceiling }, location)
        }
        exact::ExactFault::Stopped(stop) => super::stage_exec::stop_refusal(&location, &stop),
    }
}

/// A quantity literal's magnitude in a value expression, reduced, or the
/// refusal it is at `location`, the whole literal (FR-093 "Refusals"). A
/// zero denominator is the value expression's own unproved-nonzero cause,
/// not a probabilistic one, so it is located like the ceiling refusal.
pub(crate) fn quantity_magnitude(
    magnitude: &ExactValueForm,
    ceiling: u64,
    location: &Location,
    exact: Exact<'_>,
) -> Result<filament_exact::Rational, SemanticCheckRefusal> {
    exact::value(magnitude, ceiling, exact).map_err(|fault| match fault {
        exact::ExactFault::Stopped(stop) => super::stage_exec::stop_refusal(location, &stop),
        exact::ExactFault::ZeroDenominator => SemanticCheckRefusal {
            location: location.clone(),
            cause: Box::new(CheckCause::Unproved(Obligation::Nonzero)),
        },
        exact::ExactFault::AboveCeiling { bits } => {
            limit_refusal(Excess { bits, ceiling }, location.clone())
        }
    })
}

fn refusal(cause: ProbabilisticCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        // A declaration has no expression tree for a `Location` path to
        // walk; `region::DeclarationRegions::refusal_region` reads the
        // cause's own span, so this `Location` is never resolved.
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::Probabilistic(Box::new(cause))),
    }
}

/// Whether an exact value is a weight or threshold in `(0, 1)`, `[1, ∞)`, or
/// neither.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Magnitude {
    /// Zero or negative.
    NonPositive,
    /// Greater than 0 and less than 1.
    UnitInterval,
    /// 1 or more.
    AtLeastOne,
    /// A rational with denominator 0.
    ZeroDenominator,
}

/// The digits of the canonical literal `literal` without its sign, and
/// whether it is negative.
fn unsigned(literal: &IntegerLiteral) -> (&str, bool) {
    match literal.as_str().strip_prefix('-') {
        Some(digits) => (digits, true),
        None => (literal.as_str(), false),
    }
}

/// Whether the canonical literal is greater than zero.
fn is_positive(literal: &IntegerLiteral) -> bool {
    let (digits, negative) = unsigned(literal);
    !negative && digits != "0"
}

/// Whether the canonical unsigned digits `left` spell a smaller number
/// than `right`: fewer digits, or as many and lexicographically before.
fn digits_less(left: &str, right: &str) -> bool {
    (left.len(), left) < (right.len(), right)
}

/// Where `value` lies, read from its canonical spelling without building
/// or expanding it: `c / 10^s` is below one exactly when `c` has at most
/// `s` decimal digits.
fn magnitude(value: &ExactValueForm) -> Magnitude {
    match value.kind {
        ExactValueKind::Natural => {
            if is_positive(&value.first) {
                Magnitude::AtLeastOne
            } else {
                Magnitude::NonPositive
            }
        }
        ExactValueKind::DecimalLiteral | ExactValueKind::Decimal => {
            if !is_positive(&value.first) {
                return Magnitude::NonPositive;
            }
            let below_one = match value.second.to_u64() {
                Some(scale) => u64::try_from(value.first.as_str().len()).is_ok_and(|d| d <= scale),
                None => true,
            };
            if below_one {
                Magnitude::UnitInterval
            } else {
                Magnitude::AtLeastOne
            }
        }
        ExactValueKind::Rational => {
            let (numerator, numerator_negative) = unsigned(&value.first);
            let (denominator, denominator_negative) = unsigned(&value.second);
            if denominator == "0" {
                Magnitude::ZeroDenominator
            } else if numerator == "0" || numerator_negative != denominator_negative {
                Magnitude::NonPositive
            } else if digits_less(numerator, denominator) {
                Magnitude::UnitInterval
            } else {
                Magnitude::AtLeastOne
            }
        }
    }
}

/// `value` as `numerator / denominator` with a positive denominator, built
/// under the stage's bounds, or `None` for a zero denominator or a scale
/// beyond [`MAX_EXPANDED_SCALE`].
fn ratio(value: &ExactValueForm, exact: Exact<'_>) -> Result<Option<(Integer, Integer)>, Stop> {
    let (bounds, storage) = (exact.bounds(), exact.storage());
    let first = || value.first.to_integer(bounds, storage);
    match value.kind {
        ExactValueKind::Natural => Ok(Some((first()?, Integer::one()))),
        ExactValueKind::DecimalLiteral | ExactValueKind::Decimal => {
            match value.second.to_u64().filter(|s| *s <= MAX_EXPANDED_SCALE) {
                Some(scale) => Ok(Some((
                    first()?,
                    Integer::power_of_ten(scale, bounds, storage)?,
                ))),
                None => Ok(None),
            }
        }
        ExactValueKind::Rational => {
            let numerator = first()?;
            let denominator = value.second.to_integer(bounds, storage)?;
            if denominator.is_zero() {
                Ok(None)
            } else if denominator.is_negative() {
                Ok(Some((exact.neg(&numerator)?, exact.neg(&denominator)?)))
            } else {
                Ok(Some((numerator, denominator)))
            }
        }
    }
}

/// A reward reads the operation's parameters and constants only: `self`, a
/// reference, a population, a dispatched call, a pre-state or `result` is a
/// read of state or of an ambient value.
fn reward(form: &RewardForm) -> Vec<ProbabilisticCause> {
    let mut causes = Vec::new();
    visit_located(
        &form.expression.expression,
        &form.expression.spans,
        form.span,
        |node, span| {
            let reads_state = matches!(
                node,
                ExprNode::SelfRef
                    | ExprNode::Result
                    | ExprNode::Deref(_)
                    | ExprNode::AllInstances { .. }
                    | ExprNode::Lookup { .. }
                    | ExprNode::Dispatch { .. }
                    | ExprNode::Reaches { .. }
                    | ExprNode::Pre(_)
                    | ExprNode::ProtocolReference { .. }
            );
            reads_state.then(|| {
                causes.push(ProbabilisticCause::StateReadInReward {
                    reward: form.name.name.clone(),
                    operation: form.operation.name.clone(),
                    span,
                });
            })
        },
    );
    causes
}

fn confidence_name(key: ConfidenceKey) -> &'static str {
    match key {
        ConfidenceKey::Alpha => "alpha",
        ConfidenceKey::Beta => "beta",
        ConfidenceKey::Indifference => "indifference",
    }
}

fn claim(form: &ProbabilisticForm, exact: Exact<'_>) -> Result<Vec<ProbabilisticCause>, Stop> {
    let mut causes = Vec::new();
    let claim = &form.name.name;
    let qualitative =
        |value: &ExactValueForm, causes: &mut Vec<ProbabilisticCause>| -> Result<bool, Stop> {
            match magnitude(value) {
                Magnitude::UnitInterval => Ok(true),
                Magnitude::ZeroDenominator => {
                    causes.push(ProbabilisticCause::ZeroDenominator { span: value.span });
                    Ok(false)
                }
                Magnitude::NonPositive | Magnitude::AtLeastOne => {
                    causes.push(ProbabilisticCause::QualitativeThreshold {
                        claim: claim.clone(),
                        qualitative_form: qualitative_form(value, exact)?,
                        span: value.span,
                    });
                    Ok(false)
                }
            }
        };
    // The probability, level or fraction the confidence parameters are
    // measured against; `expected` claims have none.
    let theta = match &form.body {
        ProbabilisticBody::Probability { threshold, .. } => Some(threshold),
        ProbabilisticBody::Quantile { level, .. } => Some(level),
        ProbabilisticBody::MeanOfFraction { threshold, .. }
        | ProbabilisticBody::LongRunFraction { threshold, .. } => Some(threshold),
        ProbabilisticBody::ExpectedUntil { .. } => None,
    };
    if let ProbabilisticBody::Quantile { measure, .. } = &form.body {
        if let MeasureForm::Fraction(fraction) = measure.as_ref() {
            causes.push(ProbabilisticCause::QuantileOverFraction {
                claim: claim.clone(),
                span: fraction.span,
            });
        }
    }
    let theta = match theta {
        Some(theta) if qualitative(theta, &mut causes)? => Some(theta),
        _ => None,
    };
    confidence(form, theta, &mut causes, exact)?;
    Ok(causes)
}

fn qualitative_form(
    value: &ExactValueForm,
    exact: Exact<'_>,
) -> Result<Option<QualitativeForm>, Stop> {
    let Some((numerator, denominator)) = ratio(value, exact)? else {
        return Ok(None);
    };
    Ok(if numerator.is_zero() {
        Some(QualitativeForm::Possible)
    } else if numerator == denominator {
        Some(QualitativeForm::Always)
    } else {
        None
    })
}

/// A claim states `alpha`, `beta` and `indifference` each once, or none; when
/// stated they satisfy `0 < α < 1`, `0 < β < 1`, `0 < ι`, `θ − ι > 0` and
/// `θ + ι < 1`.
fn confidence(
    form: &ProbabilisticForm,
    theta: Option<&ExactValueForm>,
    causes: &mut Vec<ProbabilisticCause>,
    exact: Exact<'_>,
) -> Result<(), Stop> {
    let Some(first) = form.confidence.first() else {
        return Ok(());
    };
    let claim = &form.name.name;
    let mut partial = Vec::new();
    let mut seen: Vec<&ConfidenceItemForm> = Vec::new();
    for item in &form.confidence {
        if seen.iter().any(|earlier| earlier.key == item.key) {
            partial.push(ProbabilisticCause::PartialConfidence {
                claim: claim.clone(),
                fault: ConfidenceFault::Repeated(confidence_name(item.key)),
                span: item.key_span,
            });
        }
        seen.push(item);
    }
    let clause = Span {
        start: first.key_span.start,
        end: form
            .confidence
            .last()
            .map_or(first.value.span.end, |last| last.value.span.end),
    };
    for key in [
        ConfidenceKey::Alpha,
        ConfidenceKey::Beta,
        ConfidenceKey::Indifference,
    ] {
        if !seen.iter().any(|item| item.key == key) {
            partial.push(ProbabilisticCause::PartialConfidence {
                claim: claim.clone(),
                fault: ConfidenceFault::Omitted(confidence_name(key)),
                span: clause,
            });
        }
    }
    if !partial.is_empty() {
        causes.extend(partial);
        return Ok(());
    }
    let value = |key: ConfidenceKey| seen.iter().find(|item| item.key == key);
    let (Some(alpha), Some(beta), Some(indifference)) = (
        value(ConfidenceKey::Alpha),
        value(ConfidenceKey::Beta),
        value(ConfidenceKey::Indifference),
    ) else {
        return Ok(());
    };
    let invalid = |item: &ConfidenceItemForm| ProbabilisticCause::InvalidConfidence {
        claim: claim.clone(),
        parameter: confidence_name(item.key),
        span: item.key_span,
    };
    for item in [alpha, beta] {
        if magnitude(&item.value) != Magnitude::UnitInterval {
            causes.push(invalid(item));
        }
    }
    if matches!(
        magnitude(&indifference.value),
        Magnitude::NonPositive | Magnitude::ZeroDenominator
    ) {
        causes.push(invalid(indifference));
        return Ok(());
    }
    let theta = match theta {
        Some(theta) => ratio(theta, exact)?,
        None => None,
    };
    let (Some((theta_n, theta_d)), Some((iota_n, iota_d))) =
        (theta, ratio(&indifference.value, exact)?)
    else {
        return Ok(());
    };
    // θ − ι > 0 and θ + ι < 1, over the common denominator θd · ιd.
    let theta_scaled = exact.mul(&theta_n, &iota_d)?;
    let iota_scaled = exact.mul(&iota_n, &theta_d)?;
    let below = exact.sub(&theta_scaled, &iota_scaled)?;
    let above = exact.add(&theta_scaled, &iota_scaled)?;
    let common = exact.mul(&theta_d, &iota_d)?;
    if below.is_zero() || below.is_negative() || !exact.less(&above, &common)? {
        causes.push(invalid(indifference));
    }
    Ok(())
}
