// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original derived cause forms, used only at shallow depths.
#![allow(dead_code)]
use super::super as native;
use super::*;
use crate::check::protocol_obligation::{ObligationOwner, ObligationStage, ReadClass};
use crate::check::refinement::{ListDefect, RowClass, UnsupportedFeature};
use crate::check::refusal::*;
use crate::check::type_form::TypeFormFault;
use filament_checked::key::DeclarationKey;
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum CheckCause {
    TypeCheckAllocation(filament_semantic_value::declaration::StorageRequest),
    TypeCheckCapacity(filament_semantic_value::declaration::StorageRequest),
    ProfileProhibitedOperator(fsl_forms::BinaryOperator),
    LayerEquality {
        selected: crate::value::layer::HeaderLayer,
        required: crate::value::layer::HeaderLayer,
        span: Option<Span>,
    },
    StateModel(Box<StateModelRefusal>),
    TypeInvariant(Box<TypeInvariantRefusal>),
    Probabilistic(Box<crate::check::probabilistic::ProbabilisticCause>),
    RewardEvaluation(Box<crate::check::RewardEvaluationFailure>),
    Terminal(Box<TerminalRefusal>),
    TerminalWithoutObjectType {
        name: String,
        span: Span,
    },
    UntypedMember(Box<UntypedMemberRefusal>),
    Abstraction(Box<crate::check::abstraction::AbstractionRefusal>),
    Extension(Box<crate::check::extension::ExtensionCause>),
    Refinement(Box<RefinementRefusal>),
    RefinementNotEmitted {
        name: String,
        span: Span,
    },
    TimedNotChecked {
        construct: TimedConstruct,
        span: Span,
    },
    PlanUnsupported {
        form: String,
        span: Span,
    },
    PlanUnknownField {
        owner: Box<str>,
        field: Box<str>,
        span: Option<Span>,
    },
    SynthesisUnboundedDomain {
        component: String,
        span: Span,
    },
    PlanUnboundedParameter {
        operation: String,
        parameter: String,
        component: String,
        origin: Option<Box<PlanParameterOrigin>>,
    },
    ModelConformance(Box<crate::check::model_conformance::ModelConformanceFailure>),
    ModelIncomplete(crate::model::accounting::NormalizationIncomplete),
    TypeAdmission {
        code: Code,
        cause: &'static str,
        limit: Option<Box<fsl_foundation::diagnostic::LimitExceeded>>,
    },
    EmptyPackage {
        package_name: String,
        sources: Vec<fsl_foundation::source::provenance::RawSourceRef>,
    },
    UnitBound {
        member: Box<filament_checked::key::DeclarationKey>,
        constraint: Box<filament_checked::key::DeclarationKey>,
        keyword: &'static str,
        bound: String,
        expected: String,
    },
    IllTyped(IllTypedCause),
    NullExpression,
    UndeclaredVariantCase {
        owner: String,
        case: String,
    },
    OperandTypeMismatch {
        operator: BinaryOperator,
        left_type: Box<ValueType>,
        right_type: Box<ValueType>,
    },
    WrongSnapshot(WrongSnapshotCause),
    MissingName(String),
    UnknownField {
        owner: Box<str>,
        field: Box<str>,
        span: Option<Span>,
    },
    ExecutionPointBinding(ExecutionPointRefusal),
    ClockReadingCall(String),
    DuplicateClockDeclaration(
        Box<crate::model::clock_reference::normalization::ClockDeclarationCollision>,
    ),
    AmbiguousClockDeclaration(
        Box<crate::model::clock_reference::normalization::ClockDeclarationAmbiguity>,
    ),
    MissingQualifiedName(fsl_forms::NameForm),
    UnresolvedUnitName {
        name: String,
        packages: Vec<String>,
    },
    MissingSegment {
        name: String,
        offset: usize,
        span: Option<Span>,
    },
    MissingSelf,
    AmbiguousName {
        name: String,
        loci: Vec<Location>,
    },
    AmbiguousMember(Box<AmbiguousMember>),
    ReservedSlotName(Box<ReservedSlotName>),
    AmbiguousQualified(Box<AmbiguousQualified>),
    UnsupportedNavigation(NavigationBound),
    ObjectReadInValueInvariant,
    PopulationFormOutsideRefinement,
    PopulationFormNotChecked {
        what: &'static str,
    },
    IntegerOutsideI128(crate::check::type_form::IntegerOutsideI128),
    MalformedUuidLiteral {
        argument: String,
    },
    TextLiteralOutsideBounds {
        argument: String,
        min: u64,
        max: u64,
        profile: TextProfile,
        retained_length: u64,
    },
    ReferenceLiteralTypeMismatch {
        name: fsl_forms::NameForm,
        actual: Box<ValueType>,
    },
    EmptyReferenceLiteralKey {
        span: Span,
    },
    IdentityObservingForm(Box<IdentityObserving>),
    NonBooleanRoot,
    UnitMismatch,
    UnanchoredResult {
        clause: Option<filament_semantic_value::temporal::StateClauseKind>,
        operation: Option<String>,
    },
    Unproved(Obligation),
    SumCase(Box<crate::check::SumCaseCause>),
    UnprovedDecrease {
        cycle: Vec<String>,
        obligation: MeasureObligation,
    },
    ResourceExhausted(Box<StageLimitCause>),
    IeeeProfileNotAdmitted,
    ReservedIntrinsicConflict(String),
    UnrepresentableBound,
    DefinitionCycle {
        edges: Vec<(String, String)>,
    },
    DuplicateVerificationStep {
        name: String,
        first: Span,
        second: Span,
    },
    VerificationPlanBoundZero {
        span: Span,
    },
    VerificationPlanInapplicableMethod {
        method: String,
        span: Span,
    },
    InvalidDispatchDeclaration(Box<InvalidDispatchDeclaration>),
    MissingSelection {
        role: crate::check::node_key::LawRole,
    },
    UnsupportedFeature {
        loci: Vec<Location>,
    },
    InternalFault(Box<KeyFault>),
    NodePreimage(crate::check::node_key::NodeKeyRefusal),
    Identity(IdentityRefusal),
    ProtocolAnchor(Box<ProtocolAnchorCause>),
    ProtocolReference(Box<ProtocolReferenceCause>),
    Temporal(Box<TemporalCause>),
    Hyper(Box<crate::check::hyper_clause::HyperCause>),
    StateGraph(Box<StateGraphCause>),
    Hybrid(Box<crate::check::hybrid::HybridCause>),
    ProtocolObligation(Box<ObligationCause>),
    DispatchLink(Box<DispatchLinkCause>),
    #[cfg(seam_probe)]
    __SeamProbe,
}
impl From<&native::CheckCause> for CheckCause {
    fn from(value: &native::CheckCause) -> Self {
        match value {
            native::CheckCause::TypeCheckAllocation(f0) => Self::TypeCheckAllocation(f0.clone()),
            native::CheckCause::TypeCheckCapacity(f0) => Self::TypeCheckCapacity(f0.clone()),
            native::CheckCause::ProfileProhibitedOperator(f0) => {
                Self::ProfileProhibitedOperator(f0.clone())
            }
            native::CheckCause::LayerEquality {
                selected: selected,
                required: required,
                span: span,
            } => Self::LayerEquality {
                selected: selected.clone(),
                required: required.clone(),
                span: span.clone(),
            },
            native::CheckCause::StateModel(f0) => {
                Self::StateModel(Box::new(StateModelRefusal::from(&**f0)))
            }
            native::CheckCause::TypeInvariant(f0) => {
                Self::TypeInvariant(Box::new(TypeInvariantRefusal::from(&**f0)))
            }
            native::CheckCause::Probabilistic(f0) => Self::Probabilistic(f0.clone()),
            native::CheckCause::RewardEvaluation(f0) => Self::RewardEvaluation(f0.clone()),
            native::CheckCause::Terminal(f0) => {
                Self::Terminal(Box::new(TerminalRefusal::from(&**f0)))
            }
            native::CheckCause::TerminalWithoutObjectType {
                name: name,
                span: span,
            } => Self::TerminalWithoutObjectType {
                name: name.clone(),
                span: span.clone(),
            },
            native::CheckCause::UntypedMember(f0) => Self::UntypedMember(f0.clone()),
            native::CheckCause::Abstraction(f0) => Self::Abstraction(f0.clone()),
            native::CheckCause::Extension(f0) => Self::Extension(f0.clone()),
            native::CheckCause::Refinement(f0) => {
                Self::Refinement(Box::new(RefinementRefusal::from(&**f0)))
            }
            native::CheckCause::RefinementNotEmitted {
                name: name,
                span: span,
            } => Self::RefinementNotEmitted {
                name: name.clone(),
                span: span.clone(),
            },
            native::CheckCause::TimedNotChecked {
                construct: construct,
                span: span,
            } => Self::TimedNotChecked {
                construct: construct.clone(),
                span: span.clone(),
            },
            native::CheckCause::PlanUnsupported {
                form: form,
                span: span,
            } => Self::PlanUnsupported {
                form: form.clone(),
                span: span.clone(),
            },
            native::CheckCause::PlanUnknownField {
                owner: owner,
                field: field,
                span: span,
            } => Self::PlanUnknownField {
                owner: owner.clone(),
                field: field.clone(),
                span: span.clone(),
            },
            native::CheckCause::SynthesisUnboundedDomain {
                component: component,
                span: span,
            } => Self::SynthesisUnboundedDomain {
                component: component.clone(),
                span: span.clone(),
            },
            native::CheckCause::PlanUnboundedParameter {
                operation: operation,
                parameter: parameter,
                component: component,
                origin: origin,
            } => Self::PlanUnboundedParameter {
                operation: operation.clone(),
                parameter: parameter.clone(),
                component: component.clone(),
                origin: origin.clone(),
            },
            native::CheckCause::ModelConformance(f0) => Self::ModelConformance(f0.clone()),
            native::CheckCause::ModelIncomplete(f0) => Self::ModelIncomplete(f0.clone()),
            native::CheckCause::TypeAdmission {
                code: code,
                cause: cause,
                limit: limit,
            } => Self::TypeAdmission {
                code: code.clone(),
                cause: cause.clone(),
                limit: limit.clone(),
            },
            native::CheckCause::EmptyPackage {
                package_name: package_name,
                sources: sources,
            } => Self::EmptyPackage {
                package_name: package_name.clone(),
                sources: sources.clone(),
            },
            native::CheckCause::UnitBound {
                member: member,
                constraint: constraint,
                keyword: keyword,
                bound: bound,
                expected: expected,
            } => Self::UnitBound {
                member: member.clone(),
                constraint: constraint.clone(),
                keyword: keyword.clone(),
                bound: bound.clone(),
                expected: expected.clone(),
            },
            native::CheckCause::IllTyped(f0) => Self::IllTyped(f0.clone()),
            native::CheckCause::NullExpression => Self::NullExpression,
            native::CheckCause::UndeclaredVariantCase {
                owner: owner,
                case: case,
            } => Self::UndeclaredVariantCase {
                owner: owner.clone(),
                case: case.clone(),
            },
            native::CheckCause::OperandTypeMismatch {
                operator: operator,
                left_type: left_type,
                right_type: right_type,
            } => Self::OperandTypeMismatch {
                operator: operator.clone(),
                left_type: left_type.clone(),
                right_type: right_type.clone(),
            },
            native::CheckCause::WrongSnapshot(f0) => Self::WrongSnapshot(f0.clone()),
            native::CheckCause::MissingName(f0) => Self::MissingName(f0.clone()),
            native::CheckCause::UnknownField {
                owner: owner,
                field: field,
                span: span,
            } => Self::UnknownField {
                owner: owner.clone(),
                field: field.clone(),
                span: span.clone(),
            },
            native::CheckCause::ExecutionPointBinding(f0) => {
                Self::ExecutionPointBinding(f0.clone())
            }
            native::CheckCause::ClockReadingCall(f0) => Self::ClockReadingCall(f0.clone()),
            native::CheckCause::DuplicateClockDeclaration(f0) => {
                Self::DuplicateClockDeclaration(f0.clone())
            }
            native::CheckCause::AmbiguousClockDeclaration(f0) => {
                Self::AmbiguousClockDeclaration(f0.clone())
            }
            native::CheckCause::MissingQualifiedName(f0) => Self::MissingQualifiedName(f0.clone()),
            native::CheckCause::UnresolvedUnitName {
                name: name,
                packages: packages,
            } => Self::UnresolvedUnitName {
                name: name.clone(),
                packages: packages.clone(),
            },
            native::CheckCause::MissingSegment {
                name: name,
                offset: offset,
                span: span,
            } => Self::MissingSegment {
                name: name.clone(),
                offset: offset.clone(),
                span: span.clone(),
            },
            native::CheckCause::MissingSelf => Self::MissingSelf,
            native::CheckCause::AmbiguousName {
                name: name,
                loci: loci,
            } => Self::AmbiguousName {
                name: name.clone(),
                loci: loci.clone(),
            },
            native::CheckCause::AmbiguousMember(f0) => Self::AmbiguousMember(f0.clone()),
            native::CheckCause::ReservedSlotName(f0) => Self::ReservedSlotName(f0.clone()),
            native::CheckCause::AmbiguousQualified(f0) => Self::AmbiguousQualified(f0.clone()),
            native::CheckCause::UnsupportedNavigation(f0) => {
                Self::UnsupportedNavigation(f0.clone())
            }
            native::CheckCause::ObjectReadInValueInvariant => Self::ObjectReadInValueInvariant,
            native::CheckCause::PopulationFormOutsideRefinement => {
                Self::PopulationFormOutsideRefinement
            }
            native::CheckCause::PopulationFormNotChecked { what: what } => {
                Self::PopulationFormNotChecked { what: what.clone() }
            }
            native::CheckCause::IntegerOutsideI128(f0) => Self::IntegerOutsideI128(f0.clone()),
            native::CheckCause::MalformedUuidLiteral { argument: argument } => {
                Self::MalformedUuidLiteral {
                    argument: argument.clone(),
                }
            }
            native::CheckCause::TextLiteralOutsideBounds {
                argument: argument,
                min: min,
                max: max,
                profile: profile,
                retained_length: retained_length,
            } => Self::TextLiteralOutsideBounds {
                argument: argument.clone(),
                min: min.clone(),
                max: max.clone(),
                profile: profile.clone(),
                retained_length: retained_length.clone(),
            },
            native::CheckCause::ReferenceLiteralTypeMismatch {
                name: name,
                actual: actual,
            } => Self::ReferenceLiteralTypeMismatch {
                name: name.clone(),
                actual: actual.clone(),
            },
            native::CheckCause::EmptyReferenceLiteralKey { span: span } => {
                Self::EmptyReferenceLiteralKey { span: span.clone() }
            }
            native::CheckCause::IdentityObservingForm(f0) => {
                Self::IdentityObservingForm(f0.clone())
            }
            native::CheckCause::NonBooleanRoot => Self::NonBooleanRoot,
            native::CheckCause::UnitMismatch => Self::UnitMismatch,
            native::CheckCause::UnanchoredResult {
                clause: clause,
                operation: operation,
            } => Self::UnanchoredResult {
                clause: clause.clone(),
                operation: operation.clone(),
            },
            native::CheckCause::Unproved(f0) => Self::Unproved(f0.clone()),
            native::CheckCause::SumCase(f0) => Self::SumCase(f0.clone()),
            native::CheckCause::UnprovedDecrease {
                cycle: cycle,
                obligation: obligation,
            } => Self::UnprovedDecrease {
                cycle: cycle.clone(),
                obligation: obligation.clone(),
            },
            native::CheckCause::ResourceExhausted(f0) => Self::ResourceExhausted(f0.clone()),
            native::CheckCause::IeeeProfileNotAdmitted => Self::IeeeProfileNotAdmitted,
            native::CheckCause::ReservedIntrinsicConflict(f0) => {
                Self::ReservedIntrinsicConflict(f0.clone())
            }
            native::CheckCause::UnrepresentableBound => Self::UnrepresentableBound,
            native::CheckCause::DefinitionCycle { edges: edges } => Self::DefinitionCycle {
                edges: edges.clone(),
            },
            native::CheckCause::DuplicateVerificationStep {
                name: name,
                first: first,
                second: second,
            } => Self::DuplicateVerificationStep {
                name: name.clone(),
                first: first.clone(),
                second: second.clone(),
            },
            native::CheckCause::VerificationPlanBoundZero { span: span } => {
                Self::VerificationPlanBoundZero { span: span.clone() }
            }
            native::CheckCause::VerificationPlanInapplicableMethod {
                method: method,
                span: span,
            } => Self::VerificationPlanInapplicableMethod {
                method: method.clone(),
                span: span.clone(),
            },
            native::CheckCause::InvalidDispatchDeclaration(f0) => {
                Self::InvalidDispatchDeclaration(f0.clone())
            }
            native::CheckCause::MissingSelection { role: role } => {
                Self::MissingSelection { role: role.clone() }
            }
            native::CheckCause::UnsupportedFeature { loci: loci } => {
                Self::UnsupportedFeature { loci: loci.clone() }
            }
            native::CheckCause::InternalFault(f0) => Self::InternalFault(f0.clone()),
            native::CheckCause::NodePreimage(f0) => Self::NodePreimage(f0.clone()),
            native::CheckCause::Identity(f0) => Self::Identity(f0.clone()),
            native::CheckCause::ProtocolAnchor(f0) => {
                Self::ProtocolAnchor(Box::new(ProtocolAnchorCause::from(&**f0)))
            }
            native::CheckCause::ProtocolReference(f0) => Self::ProtocolReference(f0.clone()),
            native::CheckCause::Temporal(f0) => {
                Self::Temporal(Box::new(TemporalCause::from(&**f0)))
            }
            native::CheckCause::Hyper(f0) => Self::Hyper(f0.clone()),
            native::CheckCause::StateGraph(f0) => {
                Self::StateGraph(Box::new(StateGraphCause::from(&**f0)))
            }
            native::CheckCause::Hybrid(f0) => Self::Hybrid(f0.clone()),
            native::CheckCause::ProtocolObligation(f0) => {
                Self::ProtocolObligation(Box::new(ObligationCause::from(&**f0)))
            }
            native::CheckCause::DispatchLink(f0) => Self::DispatchLink(f0.clone()),
            #[cfg(seam_probe)]
            native::CheckCause::__SeamProbe => Self::__SeamProbe,
        }
    }
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum TemporalCause {
    Multiple {
        causes: Vec<TemporalCause>,
    },
    TimedFacetRequired {
        construct: TimedConstruct,
        owner: String,
        selected: Vec<crate::value::layer::HeaderLayer>,
        required: crate::value::layer::HeaderLayer,
        span: Span,
    },
    DuplicateTimeSource {
        model: String,
        first: Span,
        span: Span,
    },
    MissingTimedModel {
        name: String,
        span: Span,
    },
    AmbiguousTimedModel {
        name: String,
        span: Span,
    },
    UrgencyWithoutTimeSource {
        span: Span,
    },
    TimeInvariantWithoutTimeSource {
        span: Span,
    },
    AmbiguousTimedDeclaration {
        span: Span,
    },
    TimedStateObject {
        ambiguous: bool,
        span: Span,
    },
    ClockWithoutDenseTime {
        field: String,
        span: Span,
    },
    ClockReadOutsideConstraint {
        span: Span,
    },
    ClockReadingCycle {
        cycle: Vec<String>,
        span: Span,
    },
    ClockComparison {
        span: Span,
    },
    NegativeClockConstant {
        span: Span,
    },
    ClockBoundNotConstant {
        span: Span,
    },
    NotAPlaceExpression {
        span: Span,
    },
    ClockWrite {
        span: Span,
    },
    TimeInvariantShape {
        span: Span,
    },
    ConflictingClockWrite {
        span: Span,
    },
    ClockPresenceUnwritten {
        span: Span,
    },
    UnprovedPresence {
        span: Span,
    },
    PresenceNotChecked {
        span: Span,
    },
    SelectionNotChecked {
        span: Span,
    },
    UnknownClock {
        span: Span,
    },
    UrgentOperation {
        name: String,
        ambiguous: bool,
        span: Span,
    },
    UrgentGuardReadsClock {
        clock: String,
        span: Span,
    },
    TimedPredicate {
        cause: Box<CheckCause>,
        span: Span,
    },
    TimedModelNotEmitted {
        model: String,
        member: UnwrittenTimedMember,
        span: Span,
    },
    ExcludedClauseForm {
        model: String,
        form: ExcludedClauseForm,
        span: Span,
    },
    InvalidTickPeriod {
        span: Span,
    },
    MalformedTimeUnit {
        name: String,
        span: Span,
    },
    MissingTickOperation {
        name: String,
        span: Span,
    },
    AmbiguousTickOperation {
        name: String,
        span: Span,
    },
    ProfileSelection {
        alias: String,
        selected: Vec<String>,
        found: Vec<&'static str>,
        span: Span,
    },
    MissingInterval {
        span: Span,
    },
    OpenInterval {
        span: Span,
    },
    InvertedInterval {
        lower: u64,
        upper: u64,
        span: Span,
    },
    ParameterType {
        parameter: String,
        fault: crate::check::type_form::TypeFormFault,
        span: Span,
    },
    TriggerType {
        parameter: String,
        span: Span,
    },
    DuplicateTrigger {
        name: String,
        first: Span,
        span: Span,
    },
    DuplicateCapture {
        name: String,
        first: Span,
        span: Span,
    },
    UnresolvedFairnessOperation {
        name: String,
        span: Span,
    },
    AmbiguousFairnessOperation {
        name: String,
        span: Span,
    },
    FairnessUnderBoundedProfile {
        span: Span,
    },
    AggregateModelSubject {
        span: Span,
    },
    InvalidAggregateValue {
        span: Span,
    },
    InvalidAggregateWindow {
        span: Span,
    },
    AggregateWindowKindMismatch {
        span: Span,
    },
    AggregateProfileUnsupported {
        span: Span,
    },
    TimedIntervalUnderStepCount {
        span: Span,
    },
    TimedIntervalNotChecked {
        span: Span,
    },
    NotEmitted {
        name: String,
        span: Span,
    },
    ProtocolFairnessNotEmitted {
        constraint: Box<crate::check::temporal_clause::CheckedProtocolFairness>,
        span: Span,
    },
    InvalidTimedInterval {
        reason: filament_semantic_value::bound::InvalidTimedInterval,
        span: Span,
    },
    ModelTimeOnUntimedModel {
        model: String,
        span: Span,
    },
    UnitlessTimedBound {
        span: Span,
    },
    ZeroDenominator {
        span: Span,
    },
    TimeQuantity {
        cause: Box<TimeUnitCause>,
        span: Span,
    },
    TimedProfileModelSteps {
        span: Span,
    },
    ModelClockName {
        clock: String,
        span: Span,
    },
    ClockRoleSpellsTick {
        role: String,
        profile: crate::check::profile::TemporalProfile,
        span: Span,
    },
    TimedTraceSubject {
        span: Span,
    },
    ModelTimeOnTraceSubject {
        span: Span,
    },
    ClockSelection {
        fault: ClockSelectionFault,
        clock: String,
        declaration: String,
        profile: crate::check::TemporalProfile,
        span: Span,
    },
    InvalidTaskSet {
        task_set: String,
        tasks: Vec<String>,
        defect: TaskSetDefect,
        span: Span,
    },
    DuplicateTask {
        task_set: String,
        task: String,
        first: Span,
        span: Span,
    },
    DuplicateTaskSet {
        name: String,
        first: Span,
        span: Span,
    },
    MissingTaskSet {
        claim: String,
        name: String,
        span: Span,
    },
    UnknownResponseTask {
        claim: String,
        task_set: String,
        task: String,
        span: Span,
    },
    UnknownReleaseTaskSet {
        name: String,
        operation: String,
        span: Span,
    },
    UnknownReleaseTask {
        task_set: String,
        task: String,
        span: Span,
    },
    UnresolvedReleaseOperation {
        name: String,
        span: Span,
    },
    AmbiguousReleaseOperation {
        name: String,
        span: Span,
    },
    DuplicateRelease {
        task_set: String,
        task: String,
        operation: String,
        first: Span,
        span: Span,
    },
    UnknownModeSwitchTaskSet {
        name: String,
        operation: String,
        span: Span,
    },
    UnresolvedModeSwitchOperation {
        name: String,
        span: Span,
    },
    AmbiguousModeSwitchOperation {
        name: String,
        span: Span,
    },
    DuplicateModeSwitch {
        task_set: String,
        operation: String,
        first: Span,
        span: Span,
    },
}
impl From<&native::TemporalCause> for TemporalCause {
    fn from(value: &native::TemporalCause) -> Self {
        match value {
            native::TemporalCause::Multiple { causes: causes } => Self::Multiple {
                causes: causes.iter().map(TemporalCause::from).collect(),
            },
            native::TemporalCause::TimedFacetRequired {
                construct: construct,
                owner: owner,
                selected: selected,
                required: required,
                span: span,
            } => Self::TimedFacetRequired {
                construct: construct.clone(),
                owner: owner.clone(),
                selected: selected.clone(),
                required: required.clone(),
                span: span.clone(),
            },
            native::TemporalCause::DuplicateTimeSource {
                model: model,
                first: first,
                span: span,
            } => Self::DuplicateTimeSource {
                model: model.clone(),
                first: first.clone(),
                span: span.clone(),
            },
            native::TemporalCause::MissingTimedModel {
                name: name,
                span: span,
            } => Self::MissingTimedModel {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::AmbiguousTimedModel {
                name: name,
                span: span,
            } => Self::AmbiguousTimedModel {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::UrgencyWithoutTimeSource { span: span } => {
                Self::UrgencyWithoutTimeSource { span: span.clone() }
            }
            native::TemporalCause::TimeInvariantWithoutTimeSource { span: span } => {
                Self::TimeInvariantWithoutTimeSource { span: span.clone() }
            }
            native::TemporalCause::AmbiguousTimedDeclaration { span: span } => {
                Self::AmbiguousTimedDeclaration { span: span.clone() }
            }
            native::TemporalCause::TimedStateObject {
                ambiguous: ambiguous,
                span: span,
            } => Self::TimedStateObject {
                ambiguous: ambiguous.clone(),
                span: span.clone(),
            },
            native::TemporalCause::ClockWithoutDenseTime {
                field: field,
                span: span,
            } => Self::ClockWithoutDenseTime {
                field: field.clone(),
                span: span.clone(),
            },
            native::TemporalCause::ClockReadOutsideConstraint { span: span } => {
                Self::ClockReadOutsideConstraint { span: span.clone() }
            }
            native::TemporalCause::ClockReadingCycle {
                cycle: cycle,
                span: span,
            } => Self::ClockReadingCycle {
                cycle: cycle.clone(),
                span: span.clone(),
            },
            native::TemporalCause::ClockComparison { span: span } => {
                Self::ClockComparison { span: span.clone() }
            }
            native::TemporalCause::NegativeClockConstant { span: span } => {
                Self::NegativeClockConstant { span: span.clone() }
            }
            native::TemporalCause::ClockBoundNotConstant { span: span } => {
                Self::ClockBoundNotConstant { span: span.clone() }
            }
            native::TemporalCause::NotAPlaceExpression { span: span } => {
                Self::NotAPlaceExpression { span: span.clone() }
            }
            native::TemporalCause::ClockWrite { span: span } => {
                Self::ClockWrite { span: span.clone() }
            }
            native::TemporalCause::TimeInvariantShape { span: span } => {
                Self::TimeInvariantShape { span: span.clone() }
            }
            native::TemporalCause::ConflictingClockWrite { span: span } => {
                Self::ConflictingClockWrite { span: span.clone() }
            }
            native::TemporalCause::ClockPresenceUnwritten { span: span } => {
                Self::ClockPresenceUnwritten { span: span.clone() }
            }
            native::TemporalCause::UnprovedPresence { span: span } => {
                Self::UnprovedPresence { span: span.clone() }
            }
            native::TemporalCause::PresenceNotChecked { span: span } => {
                Self::PresenceNotChecked { span: span.clone() }
            }
            native::TemporalCause::SelectionNotChecked { span: span } => {
                Self::SelectionNotChecked { span: span.clone() }
            }
            native::TemporalCause::UnknownClock { span: span } => {
                Self::UnknownClock { span: span.clone() }
            }
            native::TemporalCause::UrgentOperation {
                name: name,
                ambiguous: ambiguous,
                span: span,
            } => Self::UrgentOperation {
                name: name.clone(),
                ambiguous: ambiguous.clone(),
                span: span.clone(),
            },
            native::TemporalCause::UrgentGuardReadsClock {
                clock: clock,
                span: span,
            } => Self::UrgentGuardReadsClock {
                clock: clock.clone(),
                span: span.clone(),
            },
            native::TemporalCause::TimedPredicate {
                cause: cause,
                span: span,
            } => Self::TimedPredicate {
                cause: Box::new(CheckCause::from(&**cause)),
                span: span.clone(),
            },
            native::TemporalCause::TimedModelNotEmitted {
                model: model,
                member: member,
                span: span,
            } => Self::TimedModelNotEmitted {
                model: model.clone(),
                member: member.clone(),
                span: span.clone(),
            },
            native::TemporalCause::ExcludedClauseForm {
                model: model,
                form: form,
                span: span,
            } => Self::ExcludedClauseForm {
                model: model.clone(),
                form: form.clone(),
                span: span.clone(),
            },
            native::TemporalCause::InvalidTickPeriod { span: span } => {
                Self::InvalidTickPeriod { span: span.clone() }
            }
            native::TemporalCause::MalformedTimeUnit {
                name: name,
                span: span,
            } => Self::MalformedTimeUnit {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::MissingTickOperation {
                name: name,
                span: span,
            } => Self::MissingTickOperation {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::AmbiguousTickOperation {
                name: name,
                span: span,
            } => Self::AmbiguousTickOperation {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::ProfileSelection {
                alias: alias,
                selected: selected,
                found: found,
                span: span,
            } => Self::ProfileSelection {
                alias: alias.clone(),
                selected: selected.clone(),
                found: found.clone(),
                span: span.clone(),
            },
            native::TemporalCause::MissingInterval { span: span } => {
                Self::MissingInterval { span: span.clone() }
            }
            native::TemporalCause::OpenInterval { span: span } => {
                Self::OpenInterval { span: span.clone() }
            }
            native::TemporalCause::InvertedInterval {
                lower: lower,
                upper: upper,
                span: span,
            } => Self::InvertedInterval {
                lower: lower.clone(),
                upper: upper.clone(),
                span: span.clone(),
            },
            native::TemporalCause::ParameterType {
                parameter: parameter,
                fault: fault,
                span: span,
            } => Self::ParameterType {
                parameter: parameter.clone(),
                fault: fault.clone(),
                span: span.clone(),
            },
            native::TemporalCause::TriggerType {
                parameter: parameter,
                span: span,
            } => Self::TriggerType {
                parameter: parameter.clone(),
                span: span.clone(),
            },
            native::TemporalCause::DuplicateTrigger {
                name: name,
                first: first,
                span: span,
            } => Self::DuplicateTrigger {
                name: name.clone(),
                first: first.clone(),
                span: span.clone(),
            },
            native::TemporalCause::DuplicateCapture {
                name: name,
                first: first,
                span: span,
            } => Self::DuplicateCapture {
                name: name.clone(),
                first: first.clone(),
                span: span.clone(),
            },
            native::TemporalCause::UnresolvedFairnessOperation {
                name: name,
                span: span,
            } => Self::UnresolvedFairnessOperation {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::AmbiguousFairnessOperation {
                name: name,
                span: span,
            } => Self::AmbiguousFairnessOperation {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::FairnessUnderBoundedProfile { span: span } => {
                Self::FairnessUnderBoundedProfile { span: span.clone() }
            }
            native::TemporalCause::AggregateModelSubject { span: span } => {
                Self::AggregateModelSubject { span: span.clone() }
            }
            native::TemporalCause::InvalidAggregateValue { span: span } => {
                Self::InvalidAggregateValue { span: span.clone() }
            }
            native::TemporalCause::InvalidAggregateWindow { span: span } => {
                Self::InvalidAggregateWindow { span: span.clone() }
            }
            native::TemporalCause::AggregateWindowKindMismatch { span: span } => {
                Self::AggregateWindowKindMismatch { span: span.clone() }
            }
            native::TemporalCause::AggregateProfileUnsupported { span: span } => {
                Self::AggregateProfileUnsupported { span: span.clone() }
            }
            native::TemporalCause::TimedIntervalUnderStepCount { span: span } => {
                Self::TimedIntervalUnderStepCount { span: span.clone() }
            }
            native::TemporalCause::TimedIntervalNotChecked { span: span } => {
                Self::TimedIntervalNotChecked { span: span.clone() }
            }
            native::TemporalCause::NotEmitted {
                name: name,
                span: span,
            } => Self::NotEmitted {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::ProtocolFairnessNotEmitted {
                constraint: constraint,
                span: span,
            } => Self::ProtocolFairnessNotEmitted {
                constraint: constraint.clone(),
                span: span.clone(),
            },
            native::TemporalCause::InvalidTimedInterval {
                reason: reason,
                span: span,
            } => Self::InvalidTimedInterval {
                reason: reason.clone(),
                span: span.clone(),
            },
            native::TemporalCause::ModelTimeOnUntimedModel {
                model: model,
                span: span,
            } => Self::ModelTimeOnUntimedModel {
                model: model.clone(),
                span: span.clone(),
            },
            native::TemporalCause::UnitlessTimedBound { span: span } => {
                Self::UnitlessTimedBound { span: span.clone() }
            }
            native::TemporalCause::ZeroDenominator { span: span } => {
                Self::ZeroDenominator { span: span.clone() }
            }
            native::TemporalCause::TimeQuantity {
                cause: cause,
                span: span,
            } => Self::TimeQuantity {
                cause: cause.clone(),
                span: span.clone(),
            },
            native::TemporalCause::TimedProfileModelSteps { span: span } => {
                Self::TimedProfileModelSteps { span: span.clone() }
            }
            native::TemporalCause::ModelClockName {
                clock: clock,
                span: span,
            } => Self::ModelClockName {
                clock: clock.clone(),
                span: span.clone(),
            },
            native::TemporalCause::ClockRoleSpellsTick {
                role: role,
                profile: profile,
                span: span,
            } => Self::ClockRoleSpellsTick {
                role: role.clone(),
                profile: profile.clone(),
                span: span.clone(),
            },
            native::TemporalCause::TimedTraceSubject { span: span } => {
                Self::TimedTraceSubject { span: span.clone() }
            }
            native::TemporalCause::ModelTimeOnTraceSubject { span: span } => {
                Self::ModelTimeOnTraceSubject { span: span.clone() }
            }
            native::TemporalCause::ClockSelection {
                fault: fault,
                clock: clock,
                declaration: declaration,
                profile: profile,
                span: span,
            } => Self::ClockSelection {
                fault: fault.clone(),
                clock: clock.clone(),
                declaration: declaration.clone(),
                profile: profile.clone(),
                span: span.clone(),
            },
            native::TemporalCause::InvalidTaskSet {
                task_set: task_set,
                tasks: tasks,
                defect: defect,
                span: span,
            } => Self::InvalidTaskSet {
                task_set: task_set.clone(),
                tasks: tasks.clone(),
                defect: defect.clone(),
                span: span.clone(),
            },
            native::TemporalCause::DuplicateTask {
                task_set: task_set,
                task: task,
                first: first,
                span: span,
            } => Self::DuplicateTask {
                task_set: task_set.clone(),
                task: task.clone(),
                first: first.clone(),
                span: span.clone(),
            },
            native::TemporalCause::DuplicateTaskSet {
                name: name,
                first: first,
                span: span,
            } => Self::DuplicateTaskSet {
                name: name.clone(),
                first: first.clone(),
                span: span.clone(),
            },
            native::TemporalCause::MissingTaskSet {
                claim: claim,
                name: name,
                span: span,
            } => Self::MissingTaskSet {
                claim: claim.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::UnknownResponseTask {
                claim: claim,
                task_set: task_set,
                task: task,
                span: span,
            } => Self::UnknownResponseTask {
                claim: claim.clone(),
                task_set: task_set.clone(),
                task: task.clone(),
                span: span.clone(),
            },
            native::TemporalCause::UnknownReleaseTaskSet {
                name: name,
                operation: operation,
                span: span,
            } => Self::UnknownReleaseTaskSet {
                name: name.clone(),
                operation: operation.clone(),
                span: span.clone(),
            },
            native::TemporalCause::UnknownReleaseTask {
                task_set: task_set,
                task: task,
                span: span,
            } => Self::UnknownReleaseTask {
                task_set: task_set.clone(),
                task: task.clone(),
                span: span.clone(),
            },
            native::TemporalCause::UnresolvedReleaseOperation {
                name: name,
                span: span,
            } => Self::UnresolvedReleaseOperation {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::AmbiguousReleaseOperation {
                name: name,
                span: span,
            } => Self::AmbiguousReleaseOperation {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::DuplicateRelease {
                task_set: task_set,
                task: task,
                operation: operation,
                first: first,
                span: span,
            } => Self::DuplicateRelease {
                task_set: task_set.clone(),
                task: task.clone(),
                operation: operation.clone(),
                first: first.clone(),
                span: span.clone(),
            },
            native::TemporalCause::UnknownModeSwitchTaskSet {
                name: name,
                operation: operation,
                span: span,
            } => Self::UnknownModeSwitchTaskSet {
                name: name.clone(),
                operation: operation.clone(),
                span: span.clone(),
            },
            native::TemporalCause::UnresolvedModeSwitchOperation {
                name: name,
                span: span,
            } => Self::UnresolvedModeSwitchOperation {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::AmbiguousModeSwitchOperation {
                name: name,
                span: span,
            } => Self::AmbiguousModeSwitchOperation {
                name: name.clone(),
                span: span.clone(),
            },
            native::TemporalCause::DuplicateModeSwitch {
                task_set: task_set,
                operation: operation,
                first: first,
                span: span,
            } => Self::DuplicateModeSwitch {
                task_set: task_set.clone(),
                operation: operation.clone(),
                first: first.clone(),
                span: span.clone(),
            },
        }
    }
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum ProtocolAnchorCause {
    ObserveOnlyAction {
        action: &'static str,
        boundary: String,
        span: Span,
    },
    Missing {
        segments: Vec<String>,
        segment: String,
        scope: Vec<String>,
        span: Span,
    },
    Ambiguous {
        name: String,
        loci: Vec<Span>,
        span: Span,
    },
    WrongKind {
        site: &'static str,
        admitted: Vec<&'static str>,
        actual: &'static str,
        span: Span,
    },
    ChannelMismatch {
        receive_channel: String,
        send_channel: String,
        span: Span,
    },
    Shadow {
        name: String,
        shadowed: ShadowedDeclaration,
        span: Span,
    },
    MissingContract {
        entry: String,
        span: Span,
    },
    WrongContractAnchor {
        entry: String,
        attempt_anchor: String,
        clause_anchor: String,
        span: Span,
    },
    Unimplemented {
        name: String,
        construct: &'static str,
        span: Span,
    },
    JoinFunctionMissing {
        parallel: String,
        function: String,
        span: Span,
    },
    JoinFunctionKind {
        parallel: String,
        function: String,
        kind: &'static str,
        span: Span,
    },
    RefusedDependency {
        function: String,
        refused_dependency: Box<RefusedProtocolDependency>,
        consequence: bool,
        span: Span,
    },
    JoinFunctionType {
        parallel: String,
        function: String,
        expected_parameters: Box<[ValueType]>,
        actual_parameters: Box<[ValueType]>,
        expected_result: Box<ValueType>,
        actual_result: Box<ValueType>,
        span: Span,
    },
    MissingProfile {
        alias: String,
        span: Span,
    },
    WrongProfileKind {
        alias: String,
        selected: String,
        required: &'static str,
        span: Span,
    },
    MissingRoleType {
        role: String,
        context: String,
        span: Span,
    },
    ConnectionAdmission {
        connection: Box<filament_checked::key::DeclarationKey>,
        code: Code,
        cause: &'static str,
        detail: String,
        span: Span,
    },
    MissingRole {
        role: String,
        span: Span,
    },
    BinderType {
        binder: String,
        fault: crate::check::type_form::TypeFormFault,
        span: Span,
    },
    AttemptBinderRead {
        binder: String,
        expected_result: Option<Box<ValueType>>,
        actual_result: Box<ValueType>,
        span: Span,
    },
    ChannelRole {
        channel: String,
        end: ChannelEnd,
        name: String,
        span: Span,
    },
    ChannelType {
        channel: String,
        fault: crate::check::type_form::TypeFormFault,
        span: Span,
    },
    ChannelDeliveryRange {
        channel: String,
        lower: u64,
        upper: u64,
        span: Span,
    },
    ChannelCarriesObject {
        channel: String,
        name: String,
        span: Span,
    },
    RoleModel {
        role: String,
        context: String,
        span: Span,
    },
    JoinList {
        parallel: String,
        fault: JoinFault,
        span: Span,
    },
    MemoryConflict {
        outermost: String,
        outermost_model: MemoryModelName,
        nested: String,
        nested_model: MemoryModelName,
        span: Span,
    },
    WeakJoin {
        parallel: String,
        model: MemoryModelName,
        policy: String,
        span: Span,
    },
    AccessOrdering {
        attempt: String,
        class: AccessClass,
        ordering: Option<AccessOrdering>,
        span: Span,
    },
    AccessShape {
        attempt: String,
        model: MemoryModelName,
        locations: Vec<String>,
        span: Span,
    },
    NodeRole {
        node: String,
        name: String,
        span: Span,
    },
    MissingChannel {
        node: String,
        name: String,
        span: Span,
    },
    CarriesMismatch {
        channel: String,
        expected: Box<filament_exact::ValueType>,
        actual: Box<filament_exact::ValueType>,
        span: Span,
    },
    VariantType {
        repeat: String,
        expected: Box<filament_exact::ValueType>,
        actual: Box<filament_exact::ValueType>,
        span: Span,
    },
    KeyClause {
        channel: String,
        cause: Box<CheckCause>,
        span: Span,
    },
    KeyModelState {
        channel: String,
        span: Span,
    },
    KeyEquality {
        channel: String,
        operator: String,
        key_text: String,
        key_type: Box<filament_exact::ValueType>,
        span: Span,
    },
    SlotClause {
        node: String,
        slot: SlotKind,
        cause: Box<CheckCause>,
        span: Span,
    },
    SlotModelState {
        node: String,
        slot: SlotKind,
        span: Span,
    },
    WrongObservation {
        node: String,
        owner: String,
        binder: String,
        field: Option<String>,
        reason: ObservationReason,
        span: Span,
    },
    CausalCycle {
        nodes: Vec<String>,
        span: Span,
    },
    NoProgress {
        repeat: String,
        profile: Option<String>,
        span: Span,
    },
    RepeatMaxConflict {
        repeat: String,
        span: Span,
    },
    Exhaustiveness {
        choice: String,
        cases: Vec<String>,
        failed: Vec<ArmFault>,
        span: Span,
    },
    AwaitedForm {
        node: String,
        event: String,
        form: &'static str,
        profile: Option<String>,
        span: Span,
    },
    AwaitWindow {
        node: String,
        lower: u64,
        upper: Option<u64>,
        span: Span,
    },
    MissingTemporalProfile {
        construct: &'static str,
        node: String,
        span: Span,
    },
    RoleMax {
        role: String,
        minimum: u64,
        actual: u64,
        span: Span,
    },
    MissingRolePopulation {
        role: String,
        population: String,
        span: Span,
    },
    RolePopulationType {
        role: String,
        population: String,
        span: Span,
    },
    MissingRelationship {
        relationship: String,
        name: String,
        span: Span,
    },
    RelationshipExport {
        relationship: String,
        name: String,
        required: &'static str,
        actual: &'static str,
        export: Box<filament_checked::key::DeclarationKey>,
        span: Span,
    },
    MissingChannelConnection {
        channel: String,
        name: String,
        span: Span,
    },
    ChannelConnectionExport {
        channel: String,
        name: String,
        required: &'static str,
        actual: &'static str,
        export: Box<filament_checked::key::DeclarationKey>,
        span: Span,
    },
    ChannelPortRole {
        channel: String,
        role: String,
        span: Span,
    },
    ChannelConnectionEnds {
        channel: String,
        connection: String,
        expected: [Box<filament_checked::key::DeclarationKey>; 2],
        actual: [Box<filament_checked::key::DeclarationKey>; 2],
        span: Span,
    },
    ChannelConnectionCarries {
        channel: String,
        expected: Box<filament_exact::ValueType>,
        actual: Box<filament_exact::ValueType>,
        span: Span,
    },
    RelatedConnection {
        name: String,
        message: &'static str,
        span: Span,
    },
    MissingRelated {
        node: String,
        name: String,
        span: Span,
    },
    RelatedEnd {
        relationship: String,
        end: RelatedEnd,
        expected: Box<filament_exact::ValueType>,
        actual: Box<filament_exact::ValueType>,
        span: Span,
    },
    MissingRequirement {
        name: String,
        span: Span,
    },
    RequirementKind {
        name: String,
        kind: &'static str,
        span: Span,
    },
    RequirementCycle {
        protocol: String,
        temporal: String,
        span: Span,
    },
}
impl From<&native::ProtocolAnchorCause> for ProtocolAnchorCause {
    fn from(value: &native::ProtocolAnchorCause) -> Self {
        match value {
            native::ProtocolAnchorCause::ObserveOnlyAction {
                action: action,
                boundary: boundary,
                span: span,
            } => Self::ObserveOnlyAction {
                action: action.clone(),
                boundary: boundary.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::Missing {
                segments: segments,
                segment: segment,
                scope: scope,
                span: span,
            } => Self::Missing {
                segments: segments.clone(),
                segment: segment.clone(),
                scope: scope.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::Ambiguous {
                name: name,
                loci: loci,
                span: span,
            } => Self::Ambiguous {
                name: name.clone(),
                loci: loci.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::WrongKind {
                site: site,
                admitted: admitted,
                actual: actual,
                span: span,
            } => Self::WrongKind {
                site: site.clone(),
                admitted: admitted.clone(),
                actual: actual.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::ChannelMismatch {
                receive_channel: receive_channel,
                send_channel: send_channel,
                span: span,
            } => Self::ChannelMismatch {
                receive_channel: receive_channel.clone(),
                send_channel: send_channel.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::Shadow {
                name: name,
                shadowed: shadowed,
                span: span,
            } => Self::Shadow {
                name: name.clone(),
                shadowed: shadowed.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MissingContract {
                entry: entry,
                span: span,
            } => Self::MissingContract {
                entry: entry.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::WrongContractAnchor {
                entry: entry,
                attempt_anchor: attempt_anchor,
                clause_anchor: clause_anchor,
                span: span,
            } => Self::WrongContractAnchor {
                entry: entry.clone(),
                attempt_anchor: attempt_anchor.clone(),
                clause_anchor: clause_anchor.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::Unimplemented {
                name: name,
                construct: construct,
                span: span,
            } => Self::Unimplemented {
                name: name.clone(),
                construct: construct.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::JoinFunctionMissing {
                parallel: parallel,
                function: function,
                span: span,
            } => Self::JoinFunctionMissing {
                parallel: parallel.clone(),
                function: function.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::JoinFunctionKind {
                parallel: parallel,
                function: function,
                kind: kind,
                span: span,
            } => Self::JoinFunctionKind {
                parallel: parallel.clone(),
                function: function.clone(),
                kind: kind.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::RefusedDependency {
                function: function,
                refused_dependency: refused_dependency,
                consequence: consequence,
                span: span,
            } => Self::RefusedDependency {
                function: function.clone(),
                refused_dependency: refused_dependency.clone(),
                consequence: consequence.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::JoinFunctionType {
                parallel: parallel,
                function: function,
                expected_parameters: expected_parameters,
                actual_parameters: actual_parameters,
                expected_result: expected_result,
                actual_result: actual_result,
                span: span,
            } => Self::JoinFunctionType {
                parallel: parallel.clone(),
                function: function.clone(),
                expected_parameters: expected_parameters.clone(),
                actual_parameters: actual_parameters.clone(),
                expected_result: expected_result.clone(),
                actual_result: actual_result.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MissingProfile {
                alias: alias,
                span: span,
            } => Self::MissingProfile {
                alias: alias.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::WrongProfileKind {
                alias: alias,
                selected: selected,
                required: required,
                span: span,
            } => Self::WrongProfileKind {
                alias: alias.clone(),
                selected: selected.clone(),
                required: required.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MissingRoleType {
                role: role,
                context: context,
                span: span,
            } => Self::MissingRoleType {
                role: role.clone(),
                context: context.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::ConnectionAdmission {
                connection: connection,
                code: code,
                cause: cause,
                detail: detail,
                span: span,
            } => Self::ConnectionAdmission {
                connection: connection.clone(),
                code: code.clone(),
                cause: cause.clone(),
                detail: detail.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MissingRole {
                role: role,
                span: span,
            } => Self::MissingRole {
                role: role.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::BinderType {
                binder: binder,
                fault: fault,
                span: span,
            } => Self::BinderType {
                binder: binder.clone(),
                fault: fault.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::AttemptBinderRead {
                binder: binder,
                expected_result: expected_result,
                actual_result: actual_result,
                span: span,
            } => Self::AttemptBinderRead {
                binder: binder.clone(),
                expected_result: expected_result.clone(),
                actual_result: actual_result.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::ChannelRole {
                channel: channel,
                end: end,
                name: name,
                span: span,
            } => Self::ChannelRole {
                channel: channel.clone(),
                end: end.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::ChannelType {
                channel: channel,
                fault: fault,
                span: span,
            } => Self::ChannelType {
                channel: channel.clone(),
                fault: fault.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::ChannelDeliveryRange {
                channel: channel,
                lower: lower,
                upper: upper,
                span: span,
            } => Self::ChannelDeliveryRange {
                channel: channel.clone(),
                lower: lower.clone(),
                upper: upper.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::ChannelCarriesObject {
                channel: channel,
                name: name,
                span: span,
            } => Self::ChannelCarriesObject {
                channel: channel.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::RoleModel {
                role: role,
                context: context,
                span: span,
            } => Self::RoleModel {
                role: role.clone(),
                context: context.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::JoinList {
                parallel: parallel,
                fault: fault,
                span: span,
            } => Self::JoinList {
                parallel: parallel.clone(),
                fault: fault.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MemoryConflict {
                outermost: outermost,
                outermost_model: outermost_model,
                nested: nested,
                nested_model: nested_model,
                span: span,
            } => Self::MemoryConflict {
                outermost: outermost.clone(),
                outermost_model: outermost_model.clone(),
                nested: nested.clone(),
                nested_model: nested_model.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::WeakJoin {
                parallel: parallel,
                model: model,
                policy: policy,
                span: span,
            } => Self::WeakJoin {
                parallel: parallel.clone(),
                model: model.clone(),
                policy: policy.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::AccessOrdering {
                attempt: attempt,
                class: class,
                ordering: ordering,
                span: span,
            } => Self::AccessOrdering {
                attempt: attempt.clone(),
                class: class.clone(),
                ordering: ordering.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::AccessShape {
                attempt: attempt,
                model: model,
                locations: locations,
                span: span,
            } => Self::AccessShape {
                attempt: attempt.clone(),
                model: model.clone(),
                locations: locations.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::NodeRole {
                node: node,
                name: name,
                span: span,
            } => Self::NodeRole {
                node: node.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MissingChannel {
                node: node,
                name: name,
                span: span,
            } => Self::MissingChannel {
                node: node.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::CarriesMismatch {
                channel: channel,
                expected: expected,
                actual: actual,
                span: span,
            } => Self::CarriesMismatch {
                channel: channel.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::VariantType {
                repeat: repeat,
                expected: expected,
                actual: actual,
                span: span,
            } => Self::VariantType {
                repeat: repeat.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::KeyClause {
                channel: channel,
                cause: cause,
                span: span,
            } => Self::KeyClause {
                channel: channel.clone(),
                cause: Box::new(CheckCause::from(&**cause)),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::KeyModelState {
                channel: channel,
                span: span,
            } => Self::KeyModelState {
                channel: channel.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::KeyEquality {
                channel: channel,
                operator: operator,
                key_text: key_text,
                key_type: key_type,
                span: span,
            } => Self::KeyEquality {
                channel: channel.clone(),
                operator: operator.clone(),
                key_text: key_text.clone(),
                key_type: key_type.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::SlotClause {
                node: node,
                slot: slot,
                cause: cause,
                span: span,
            } => Self::SlotClause {
                node: node.clone(),
                slot: slot.clone(),
                cause: Box::new(CheckCause::from(&**cause)),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::SlotModelState {
                node: node,
                slot: slot,
                span: span,
            } => Self::SlotModelState {
                node: node.clone(),
                slot: slot.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::WrongObservation {
                node: node,
                owner: owner,
                binder: binder,
                field: field,
                reason: reason,
                span: span,
            } => Self::WrongObservation {
                node: node.clone(),
                owner: owner.clone(),
                binder: binder.clone(),
                field: field.clone(),
                reason: reason.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::CausalCycle {
                nodes: nodes,
                span: span,
            } => Self::CausalCycle {
                nodes: nodes.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::NoProgress {
                repeat: repeat,
                profile: profile,
                span: span,
            } => Self::NoProgress {
                repeat: repeat.clone(),
                profile: profile.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::RepeatMaxConflict {
                repeat: repeat,
                span: span,
            } => Self::RepeatMaxConflict {
                repeat: repeat.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::Exhaustiveness {
                choice: choice,
                cases: cases,
                failed: failed,
                span: span,
            } => Self::Exhaustiveness {
                choice: choice.clone(),
                cases: cases.clone(),
                failed: failed.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::AwaitedForm {
                node: node,
                event: event,
                form: form,
                profile: profile,
                span: span,
            } => Self::AwaitedForm {
                node: node.clone(),
                event: event.clone(),
                form: form.clone(),
                profile: profile.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::AwaitWindow {
                node: node,
                lower: lower,
                upper: upper,
                span: span,
            } => Self::AwaitWindow {
                node: node.clone(),
                lower: lower.clone(),
                upper: upper.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MissingTemporalProfile {
                construct: construct,
                node: node,
                span: span,
            } => Self::MissingTemporalProfile {
                construct: construct.clone(),
                node: node.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::RoleMax {
                role: role,
                minimum: minimum,
                actual: actual,
                span: span,
            } => Self::RoleMax {
                role: role.clone(),
                minimum: minimum.clone(),
                actual: actual.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MissingRolePopulation {
                role: role,
                population: population,
                span: span,
            } => Self::MissingRolePopulation {
                role: role.clone(),
                population: population.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::RolePopulationType {
                role: role,
                population: population,
                span: span,
            } => Self::RolePopulationType {
                role: role.clone(),
                population: population.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MissingRelationship {
                relationship: relationship,
                name: name,
                span: span,
            } => Self::MissingRelationship {
                relationship: relationship.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::RelationshipExport {
                relationship: relationship,
                name: name,
                required: required,
                actual: actual,
                export: export,
                span: span,
            } => Self::RelationshipExport {
                relationship: relationship.clone(),
                name: name.clone(),
                required: required.clone(),
                actual: actual.clone(),
                export: export.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MissingChannelConnection {
                channel: channel,
                name: name,
                span: span,
            } => Self::MissingChannelConnection {
                channel: channel.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::ChannelConnectionExport {
                channel: channel,
                name: name,
                required: required,
                actual: actual,
                export: export,
                span: span,
            } => Self::ChannelConnectionExport {
                channel: channel.clone(),
                name: name.clone(),
                required: required.clone(),
                actual: actual.clone(),
                export: export.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::ChannelPortRole {
                channel: channel,
                role: role,
                span: span,
            } => Self::ChannelPortRole {
                channel: channel.clone(),
                role: role.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::ChannelConnectionEnds {
                channel: channel,
                connection: connection,
                expected: expected,
                actual: actual,
                span: span,
            } => Self::ChannelConnectionEnds {
                channel: channel.clone(),
                connection: connection.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::ChannelConnectionCarries {
                channel: channel,
                expected: expected,
                actual: actual,
                span: span,
            } => Self::ChannelConnectionCarries {
                channel: channel.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::RelatedConnection {
                name: name,
                message: message,
                span: span,
            } => Self::RelatedConnection {
                name: name.clone(),
                message: message.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MissingRelated {
                node: node,
                name: name,
                span: span,
            } => Self::MissingRelated {
                node: node.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::RelatedEnd {
                relationship: relationship,
                end: end,
                expected: expected,
                actual: actual,
                span: span,
            } => Self::RelatedEnd {
                relationship: relationship.clone(),
                end: end.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::MissingRequirement {
                name: name,
                span: span,
            } => Self::MissingRequirement {
                name: name.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::RequirementKind {
                name: name,
                kind: kind,
                span: span,
            } => Self::RequirementKind {
                name: name.clone(),
                kind: kind.clone(),
                span: span.clone(),
            },
            native::ProtocolAnchorCause::RequirementCycle {
                protocol: protocol,
                temporal: temporal,
                span: span,
            } => Self::RequirementCycle {
                protocol: protocol.clone(),
                temporal: temporal.clone(),
                span: span.clone(),
            },
        }
    }
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum StateGraphCause {
    NotStateLayer {
        alias: String,
        identity: String,
        span: Span,
    },
    ReadsBeyondState {
        span: Span,
    },
    TemporalOperator {
        span: Span,
    },
    Fairness {
        span: Span,
    },
    AmbiguousName {
        name: String,
        earlier: Span,
        span: Span,
    },
    Predicate {
        role: PredicateRole,
        span: Span,
        cause: Box<CheckCause>,
    },
}
impl From<&native::StateGraphCause> for StateGraphCause {
    fn from(value: &native::StateGraphCause) -> Self {
        match value {
            native::StateGraphCause::NotStateLayer {
                alias: alias,
                identity: identity,
                span: span,
            } => Self::NotStateLayer {
                alias: alias.clone(),
                identity: identity.clone(),
                span: span.clone(),
            },
            native::StateGraphCause::ReadsBeyondState { span: span } => {
                Self::ReadsBeyondState { span: span.clone() }
            }
            native::StateGraphCause::TemporalOperator { span: span } => {
                Self::TemporalOperator { span: span.clone() }
            }
            native::StateGraphCause::Fairness { span: span } => {
                Self::Fairness { span: span.clone() }
            }
            native::StateGraphCause::AmbiguousName {
                name: name,
                earlier: earlier,
                span: span,
            } => Self::AmbiguousName {
                name: name.clone(),
                earlier: earlier.clone(),
                span: span.clone(),
            },
            native::StateGraphCause::Predicate {
                role: role,
                span: span,
                cause: cause,
            } => Self::Predicate {
                role: role.clone(),
                span: span.clone(),
                cause: Box::new(CheckCause::from(&**cause)),
            },
        }
    }
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct StateModelRefusal {
    pub cause: CheckCause,
    pub absent_dereferenced_model_field: bool,
    pub receiver: Option<filament_exact::EffectiveId>,
}
impl From<&native::StateModelRefusal> for StateModelRefusal {
    fn from(value: &native::StateModelRefusal) -> Self {
        match value {
            native::StateModelRefusal {
                cause: cause,
                absent_dereferenced_model_field: absent_dereferenced_model_field,
                receiver: receiver,
            } => Self {
                cause: CheckCause::from(cause),
                absent_dereferenced_model_field: absent_dereferenced_model_field.clone(),
                receiver: receiver.clone(),
            },
        }
    }
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct TypeInvariantRefusal {
    pub clause: DeclarationKey,
    pub position: usize,
    pub cause: CheckCause,
}
impl From<&native::TypeInvariantRefusal> for TypeInvariantRefusal {
    fn from(value: &native::TypeInvariantRefusal) -> Self {
        match value {
            native::TypeInvariantRefusal {
                clause: clause,
                position: position,
                cause: cause,
            } => Self {
                clause: clause.clone(),
                position: position.clone(),
                cause: CheckCause::from(cause),
            },
        }
    }
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct TerminalRefusal {
    pub declaration: usize,
    pub cause: CheckCause,
}
impl From<&native::TerminalRefusal> for TerminalRefusal {
    fn from(value: &native::TerminalRefusal) -> Self {
        match value {
            native::TerminalRefusal {
                declaration: declaration,
                cause: cause,
            } => Self {
                declaration: declaration.clone(),
                cause: CheckCause::from(cause),
            },
        }
    }
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct RefinementRefusal {
    pub refinement: String,
    pub span: Span,
    pub cause: RefinementCause,
}
impl From<&native::RefinementRefusal> for RefinementRefusal {
    fn from(value: &native::RefinementRefusal) -> Self {
        match value {
            native::RefinementRefusal {
                refinement: refinement,
                span: span,
                cause: cause,
            } => Self {
                refinement: refinement.clone(),
                span: span.clone(),
                cause: RefinementCause::from(cause),
            },
        }
    }
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum RefinementCause {
    WrongProfile {
        selected: String,
    },
    Unresolved {
        name: String,
        held_by: Option<String>,
    },
    Ambiguous {
        name: String,
    },
    MissingRow {
        class: RowClass,
        name: String,
    },
    Conflicting {
        name: String,
        first: Span,
    },
    Malformed {
        name: String,
    },
    Unsupported {
        feature: UnsupportedFeature,
        profile: String,
    },
    UnsupportedRowForm {
        layer: &'static str,
    },
    AbstractRelationships {
        form: &'static str,
        refinement: String,
        profile: String,
    },
    ClockRead,
    InternalList(ListDefect),
    ListEntryConflict {
        class: String,
        entry: String,
    },
    PopulationBound {
        row: String,
        population: String,
        size: u64,
    },
    NodeArgumentCount {
        node: String,
        expected: usize,
        actual: usize,
    },
    NodeArgumentType {
        node: String,
        position: usize,
        expected: Box<ValueType>,
        actual: Box<ValueType>,
    },
    CompositeTypeMismatch {
        path: String,
    },
    Check(CheckCause),
}
impl From<&native::RefinementCause> for RefinementCause {
    fn from(value: &native::RefinementCause) -> Self {
        match value {
            native::RefinementCause::WrongProfile { selected: selected } => Self::WrongProfile {
                selected: selected.clone(),
            },
            native::RefinementCause::Unresolved {
                name: name,
                held_by: held_by,
            } => Self::Unresolved {
                name: name.clone(),
                held_by: held_by.clone(),
            },
            native::RefinementCause::Ambiguous { name: name } => {
                Self::Ambiguous { name: name.clone() }
            }
            native::RefinementCause::MissingRow {
                class: class,
                name: name,
            } => Self::MissingRow {
                class: class.clone(),
                name: name.clone(),
            },
            native::RefinementCause::Conflicting {
                name: name,
                first: first,
            } => Self::Conflicting {
                name: name.clone(),
                first: first.clone(),
            },
            native::RefinementCause::Malformed { name: name } => {
                Self::Malformed { name: name.clone() }
            }
            native::RefinementCause::Unsupported {
                feature: feature,
                profile: profile,
            } => Self::Unsupported {
                feature: feature.clone(),
                profile: profile.clone(),
            },
            native::RefinementCause::UnsupportedRowForm { layer: layer } => {
                Self::UnsupportedRowForm {
                    layer: layer.clone(),
                }
            }
            native::RefinementCause::AbstractRelationships {
                form: form,
                refinement: refinement,
                profile: profile,
            } => Self::AbstractRelationships {
                form: form.clone(),
                refinement: refinement.clone(),
                profile: profile.clone(),
            },
            native::RefinementCause::ClockRead => Self::ClockRead,
            native::RefinementCause::InternalList(f0) => Self::InternalList(f0.clone()),
            native::RefinementCause::ListEntryConflict {
                class: class,
                entry: entry,
            } => Self::ListEntryConflict {
                class: class.clone(),
                entry: entry.clone(),
            },
            native::RefinementCause::PopulationBound {
                row: row,
                population: population,
                size: size,
            } => Self::PopulationBound {
                row: row.clone(),
                population: population.clone(),
                size: size.clone(),
            },
            native::RefinementCause::NodeArgumentCount {
                node: node,
                expected: expected,
                actual: actual,
            } => Self::NodeArgumentCount {
                node: node.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
            },
            native::RefinementCause::NodeArgumentType {
                node: node,
                position: position,
                expected: expected,
                actual: actual,
            } => Self::NodeArgumentType {
                node: node.clone(),
                position: position.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
            },
            native::RefinementCause::CompositeTypeMismatch { path: path } => {
                Self::CompositeTypeMismatch { path: path.clone() }
            }
            native::RefinementCause::Check(f0) => Self::Check(CheckCause::from(f0)),
        }
    }
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum ObligationCause {
    StageRead {
        name: String,
        stage: ObligationStage,
        owner: ObligationOwner,
        read: ReadClass,
        span: Span,
    },
    ModelStateRead {
        stage: ObligationStage,
        owner: ObligationOwner,
        span: Span,
    },
    CaptureType {
        capture: String,
        expected: ValueType,
        actual: ValueType,
        span: Span,
    },
    Clause {
        stage: ObligationStage,
        owner: ObligationOwner,
        cause: Box<CheckCause>,
        span: Span,
    },
    ForwardType {
        compensation: String,
        expected: ValueType,
        actual: ValueType,
        span: Span,
    },
    MissingRole {
        compensation: String,
        name: String,
        span: Span,
    },
    MissingOperation {
        compensation: String,
        name: String,
        span: Span,
    },
    AmbiguousOperation {
        compensation: String,
        name: String,
        span: Span,
    },
    AmbiguousPopulation {
        compensation: String,
        populations: Vec<filament_checked::key::DeclarationKey>,
        span: Span,
    },
    ZeroAttempts {
        compensation: String,
        span: Span,
    },
    AttemptTypeName {
        compensation: String,
        fault: TypeFormFault,
        span: Span,
    },
    AttemptType {
        compensation: String,
        name: Option<String>,
        span: Span,
    },
    RetryBinder {
        compensation: String,
        binder: String,
        expected: ValueType,
        actual: ValueType,
        span: Span,
    },
    Deadline {
        compensation: String,
        lower: u64,
        upper: Option<u64>,
        span: Span,
    },
    CommitPrecedesEffect {
        profile: Option<String>,
        compensation: String,
        commit: String,
        effect: String,
        span: Span,
    },
}
impl From<&native::ObligationCause> for ObligationCause {
    fn from(value: &native::ObligationCause) -> Self {
        match value {
            native::ObligationCause::StageRead {
                name: name,
                stage: stage,
                owner: owner,
                read: read,
                span: span,
            } => Self::StageRead {
                name: name.clone(),
                stage: stage.clone(),
                owner: owner.clone(),
                read: read.clone(),
                span: span.clone(),
            },
            native::ObligationCause::ModelStateRead {
                stage: stage,
                owner: owner,
                span: span,
            } => Self::ModelStateRead {
                stage: stage.clone(),
                owner: owner.clone(),
                span: span.clone(),
            },
            native::ObligationCause::CaptureType {
                capture: capture,
                expected: expected,
                actual: actual,
                span: span,
            } => Self::CaptureType {
                capture: capture.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: span.clone(),
            },
            native::ObligationCause::Clause {
                stage: stage,
                owner: owner,
                cause: cause,
                span: span,
            } => Self::Clause {
                stage: stage.clone(),
                owner: owner.clone(),
                cause: Box::new(CheckCause::from(&**cause)),
                span: span.clone(),
            },
            native::ObligationCause::ForwardType {
                compensation: compensation,
                expected: expected,
                actual: actual,
                span: span,
            } => Self::ForwardType {
                compensation: compensation.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: span.clone(),
            },
            native::ObligationCause::MissingRole {
                compensation: compensation,
                name: name,
                span: span,
            } => Self::MissingRole {
                compensation: compensation.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::ObligationCause::MissingOperation {
                compensation: compensation,
                name: name,
                span: span,
            } => Self::MissingOperation {
                compensation: compensation.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::ObligationCause::AmbiguousOperation {
                compensation: compensation,
                name: name,
                span: span,
            } => Self::AmbiguousOperation {
                compensation: compensation.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::ObligationCause::AmbiguousPopulation {
                compensation: compensation,
                populations: populations,
                span: span,
            } => Self::AmbiguousPopulation {
                compensation: compensation.clone(),
                populations: populations.clone(),
                span: span.clone(),
            },
            native::ObligationCause::ZeroAttempts {
                compensation: compensation,
                span: span,
            } => Self::ZeroAttempts {
                compensation: compensation.clone(),
                span: span.clone(),
            },
            native::ObligationCause::AttemptTypeName {
                compensation: compensation,
                fault: fault,
                span: span,
            } => Self::AttemptTypeName {
                compensation: compensation.clone(),
                fault: fault.clone(),
                span: span.clone(),
            },
            native::ObligationCause::AttemptType {
                compensation: compensation,
                name: name,
                span: span,
            } => Self::AttemptType {
                compensation: compensation.clone(),
                name: name.clone(),
                span: span.clone(),
            },
            native::ObligationCause::RetryBinder {
                compensation: compensation,
                binder: binder,
                expected: expected,
                actual: actual,
                span: span,
            } => Self::RetryBinder {
                compensation: compensation.clone(),
                binder: binder.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: span.clone(),
            },
            native::ObligationCause::Deadline {
                compensation: compensation,
                lower: lower,
                upper: upper,
                span: span,
            } => Self::Deadline {
                compensation: compensation.clone(),
                lower: lower.clone(),
                upper: upper.clone(),
                span: span.clone(),
            },
            native::ObligationCause::CommitPrecedesEffect {
                profile: profile,
                compensation: compensation,
                commit: commit,
                effect: effect,
                span: span,
            } => Self::CommitPrecedesEffect {
                profile: profile.clone(),
                compensation: compensation.clone(),
                commit: commit.clone(),
                effect: effect.clone(),
                span: span.clone(),
            },
        }
    }
}
