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
    RewardEvaluation(Box<crate::model::reward::RewardEvaluationFailure>),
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
    StepReadTargetKind {
        node_kind: &'static str,
    },
    DuplicateMapKey,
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
    MalformedBytesLiteral {
        argument: String,
    },
    MalformedJsonObjectLiteral {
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
            native::CheckCause::TypeCheckAllocation(f0) => Self::TypeCheckAllocation(*f0),
            native::CheckCause::TypeCheckCapacity(f0) => Self::TypeCheckCapacity(*f0),
            native::CheckCause::ProfileProhibitedOperator(f0) => {
                Self::ProfileProhibitedOperator(*f0)
            }
            native::CheckCause::LayerEquality {
                selected,
                required,
                span,
            } => Self::LayerEquality {
                selected: *selected,
                required: *required,
                span: *span,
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
            native::CheckCause::TerminalWithoutObjectType { name, span } => {
                Self::TerminalWithoutObjectType {
                    name: name.clone(),
                    span: *span,
                }
            }
            native::CheckCause::UntypedMember(f0) => Self::UntypedMember(f0.clone()),
            native::CheckCause::Abstraction(f0) => Self::Abstraction(f0.clone()),
            native::CheckCause::Extension(f0) => Self::Extension(f0.clone()),
            native::CheckCause::Refinement(f0) => {
                Self::Refinement(Box::new(RefinementRefusal::from(&**f0)))
            }
            native::CheckCause::RefinementNotEmitted { name, span } => Self::RefinementNotEmitted {
                name: name.clone(),
                span: *span,
            },
            native::CheckCause::TimedNotChecked { construct, span } => Self::TimedNotChecked {
                construct: *construct,
                span: *span,
            },
            native::CheckCause::PlanUnsupported { form, span } => Self::PlanUnsupported {
                form: form.clone(),
                span: *span,
            },
            native::CheckCause::PlanUnknownField { owner, field, span } => Self::PlanUnknownField {
                owner: owner.clone(),
                field: field.clone(),
                span: *span,
            },
            native::CheckCause::SynthesisUnboundedDomain { component, span } => {
                Self::SynthesisUnboundedDomain {
                    component: component.clone(),
                    span: *span,
                }
            }
            native::CheckCause::PlanUnboundedParameter {
                operation,
                parameter,
                component,
                origin,
            } => Self::PlanUnboundedParameter {
                operation: operation.clone(),
                parameter: parameter.clone(),
                component: component.clone(),
                origin: origin.clone(),
            },
            native::CheckCause::ModelConformance(f0) => Self::ModelConformance(f0.clone()),
            native::CheckCause::ModelIncomplete(f0) => Self::ModelIncomplete(*f0),
            native::CheckCause::TypeAdmission { code, cause, limit } => Self::TypeAdmission {
                code: *code,
                cause,
                limit: limit.clone(),
            },
            native::CheckCause::EmptyPackage {
                package_name,
                sources,
            } => Self::EmptyPackage {
                package_name: package_name.clone(),
                sources: sources.clone(),
            },
            native::CheckCause::UnitBound {
                member,
                constraint,
                keyword,
                bound,
                expected,
            } => Self::UnitBound {
                member: member.clone(),
                constraint: constraint.clone(),
                keyword,
                bound: bound.clone(),
                expected: expected.clone(),
            },
            native::CheckCause::IllTyped(f0) => Self::IllTyped(*f0),
            native::CheckCause::DuplicateMapKey => Self::DuplicateMapKey,
            native::CheckCause::NullExpression => Self::NullExpression,
            native::CheckCause::UndeclaredVariantCase { owner, case } => {
                Self::UndeclaredVariantCase {
                    owner: owner.clone(),
                    case: case.clone(),
                }
            }
            native::CheckCause::OperandTypeMismatch {
                operator,
                left_type,
                right_type,
            } => Self::OperandTypeMismatch {
                operator: *operator,
                left_type: left_type.clone(),
                right_type: right_type.clone(),
            },
            native::CheckCause::WrongSnapshot(f0) => Self::WrongSnapshot(*f0),
            native::CheckCause::MissingName(f0) => Self::MissingName(f0.clone()),
            native::CheckCause::UnknownField { owner, field, span } => Self::UnknownField {
                owner: owner.clone(),
                field: field.clone(),
                span: *span,
            },
            native::CheckCause::ExecutionPointBinding(f0) => Self::ExecutionPointBinding(*f0),
            native::CheckCause::ClockReadingCall(f0) => Self::ClockReadingCall(f0.clone()),
            native::CheckCause::DuplicateClockDeclaration(f0) => {
                Self::DuplicateClockDeclaration(f0.clone())
            }
            native::CheckCause::AmbiguousClockDeclaration(f0) => {
                Self::AmbiguousClockDeclaration(f0.clone())
            }
            native::CheckCause::MissingQualifiedName(f0) => Self::MissingQualifiedName(f0.clone()),
            native::CheckCause::UnresolvedUnitName { name, packages } => Self::UnresolvedUnitName {
                name: name.clone(),
                packages: packages.clone(),
            },
            native::CheckCause::MissingSegment { name, offset, span } => Self::MissingSegment {
                name: name.clone(),
                offset: *offset,
                span: *span,
            },
            native::CheckCause::MissingSelf => Self::MissingSelf,
            native::CheckCause::AmbiguousName { name, loci } => Self::AmbiguousName {
                name: name.clone(),
                loci: loci.clone(),
            },
            native::CheckCause::AmbiguousMember(f0) => Self::AmbiguousMember(f0.clone()),
            native::CheckCause::ReservedSlotName(f0) => Self::ReservedSlotName(f0.clone()),
            native::CheckCause::AmbiguousQualified(f0) => Self::AmbiguousQualified(f0.clone()),
            native::CheckCause::UnsupportedNavigation(f0) => Self::UnsupportedNavigation(*f0),
            native::CheckCause::ObjectReadInValueInvariant => Self::ObjectReadInValueInvariant,
            native::CheckCause::PopulationFormOutsideRefinement => {
                Self::PopulationFormOutsideRefinement
            }
            native::CheckCause::PopulationFormNotChecked { what } => {
                Self::PopulationFormNotChecked { what }
            }
            native::CheckCause::StepReadTargetKind { node_kind } => {
                Self::StepReadTargetKind { node_kind }
            }
            native::CheckCause::IntegerOutsideI128(f0) => Self::IntegerOutsideI128(f0.clone()),
            native::CheckCause::MalformedUuidLiteral { argument } => Self::MalformedUuidLiteral {
                argument: argument.clone(),
            },
            native::CheckCause::MalformedBytesLiteral { argument } => Self::MalformedBytesLiteral {
                argument: argument.clone(),
            },
            native::CheckCause::MalformedJsonObjectLiteral { argument } => {
                Self::MalformedJsonObjectLiteral {
                    argument: argument.clone(),
                }
            }
            native::CheckCause::TextLiteralOutsideBounds {
                argument,
                min,
                max,
                profile,
                retained_length,
            } => Self::TextLiteralOutsideBounds {
                argument: argument.clone(),
                min: *min,
                max: *max,
                profile: *profile,
                retained_length: *retained_length,
            },
            native::CheckCause::ReferenceLiteralTypeMismatch { name, actual } => {
                Self::ReferenceLiteralTypeMismatch {
                    name: name.clone(),
                    actual: actual.clone(),
                }
            }
            native::CheckCause::EmptyReferenceLiteralKey { span } => {
                Self::EmptyReferenceLiteralKey { span: *span }
            }
            native::CheckCause::IdentityObservingForm(f0) => {
                Self::IdentityObservingForm(f0.clone())
            }
            native::CheckCause::NonBooleanRoot => Self::NonBooleanRoot,
            native::CheckCause::DuplicateMapKey => Self::DuplicateMapKey,
            native::CheckCause::UnitMismatch => Self::UnitMismatch,
            native::CheckCause::UnanchoredResult { clause, operation } => Self::UnanchoredResult {
                clause: *clause,
                operation: operation.clone(),
            },
            native::CheckCause::Unproved(f0) => Self::Unproved(f0.clone()),
            native::CheckCause::SumCase(f0) => Self::SumCase(f0.clone()),
            native::CheckCause::UnprovedDecrease { cycle, obligation } => Self::UnprovedDecrease {
                cycle: cycle.clone(),
                obligation: *obligation,
            },
            native::CheckCause::ResourceExhausted(f0) => Self::ResourceExhausted(f0.clone()),
            native::CheckCause::IeeeProfileNotAdmitted => Self::IeeeProfileNotAdmitted,
            native::CheckCause::ReservedIntrinsicConflict(f0) => {
                Self::ReservedIntrinsicConflict(f0.clone())
            }
            native::CheckCause::UnrepresentableBound => Self::UnrepresentableBound,
            native::CheckCause::DefinitionCycle { edges } => Self::DefinitionCycle {
                edges: edges.clone(),
            },
            native::CheckCause::DuplicateVerificationStep {
                name,
                first,
                second,
            } => Self::DuplicateVerificationStep {
                name: name.clone(),
                first: *first,
                second: *second,
            },
            native::CheckCause::VerificationPlanBoundZero { span } => {
                Self::VerificationPlanBoundZero { span: *span }
            }
            native::CheckCause::VerificationPlanInapplicableMethod { method, span } => {
                Self::VerificationPlanInapplicableMethod {
                    method: method.clone(),
                    span: *span,
                }
            }
            native::CheckCause::InvalidDispatchDeclaration(f0) => {
                Self::InvalidDispatchDeclaration(f0.clone())
            }
            native::CheckCause::MissingSelection { role } => Self::MissingSelection { role: *role },
            native::CheckCause::UnsupportedFeature { loci } => {
                Self::UnsupportedFeature { loci: loci.clone() }
            }
            native::CheckCause::InternalFault(f0) => Self::InternalFault(f0.clone()),
            native::CheckCause::NodePreimage(f0) => Self::NodePreimage(f0.clone()),
            native::CheckCause::Identity(f0) => Self::Identity(*f0),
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
    InvalidTimeOwner {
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
        profile: filament_checked::model::temporal::TemporalProfile,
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
        profile: filament_checked::model::temporal::TemporalProfile,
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
            native::TemporalCause::Multiple { causes } => Self::Multiple {
                causes: causes.iter().map(TemporalCause::from).collect(),
            },
            native::TemporalCause::TimedFacetRequired {
                construct,
                owner,
                selected,
                required,
                span,
            } => Self::TimedFacetRequired {
                construct: *construct,
                owner: owner.clone(),
                selected: selected.clone(),
                required: *required,
                span: *span,
            },
            native::TemporalCause::DuplicateTimeSource { model, first, span } => {
                Self::DuplicateTimeSource {
                    model: model.clone(),
                    first: *first,
                    span: *span,
                }
            }
            native::TemporalCause::MissingTimedModel { name, span } => Self::MissingTimedModel {
                name: name.clone(),
                span: *span,
            },
            native::TemporalCause::InvalidTimeOwner { name, span } => Self::InvalidTimeOwner {
                name: name.clone(),
                span: *span,
            },
            native::TemporalCause::AmbiguousTimedModel { name, span } => {
                Self::AmbiguousTimedModel {
                    name: name.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::UrgencyWithoutTimeSource { span } => {
                Self::UrgencyWithoutTimeSource { span: *span }
            }
            native::TemporalCause::TimeInvariantWithoutTimeSource { span } => {
                Self::TimeInvariantWithoutTimeSource { span: *span }
            }
            native::TemporalCause::AmbiguousTimedDeclaration { span } => {
                Self::AmbiguousTimedDeclaration { span: *span }
            }
            native::TemporalCause::TimedStateObject { ambiguous, span } => Self::TimedStateObject {
                ambiguous: *ambiguous,
                span: *span,
            },
            native::TemporalCause::ClockWithoutDenseTime { field, span } => {
                Self::ClockWithoutDenseTime {
                    field: field.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::ClockReadOutsideConstraint { span } => {
                Self::ClockReadOutsideConstraint { span: *span }
            }
            native::TemporalCause::ClockReadingCycle { cycle, span } => Self::ClockReadingCycle {
                cycle: cycle.clone(),
                span: *span,
            },
            native::TemporalCause::ClockComparison { span } => {
                Self::ClockComparison { span: *span }
            }
            native::TemporalCause::NegativeClockConstant { span } => {
                Self::NegativeClockConstant { span: *span }
            }
            native::TemporalCause::ClockBoundNotConstant { span } => {
                Self::ClockBoundNotConstant { span: *span }
            }
            native::TemporalCause::NotAPlaceExpression { span } => {
                Self::NotAPlaceExpression { span: *span }
            }
            native::TemporalCause::ClockWrite { span } => Self::ClockWrite { span: *span },
            native::TemporalCause::TimeInvariantShape { span } => {
                Self::TimeInvariantShape { span: *span }
            }
            native::TemporalCause::ConflictingClockWrite { span } => {
                Self::ConflictingClockWrite { span: *span }
            }
            native::TemporalCause::ClockPresenceUnwritten { span } => {
                Self::ClockPresenceUnwritten { span: *span }
            }
            native::TemporalCause::UnprovedPresence { span } => {
                Self::UnprovedPresence { span: *span }
            }
            native::TemporalCause::PresenceNotChecked { span } => {
                Self::PresenceNotChecked { span: *span }
            }
            native::TemporalCause::SelectionNotChecked { span } => {
                Self::SelectionNotChecked { span: *span }
            }
            native::TemporalCause::UnknownClock { span } => Self::UnknownClock { span: *span },
            native::TemporalCause::UrgentOperation {
                name,
                ambiguous,
                span,
            } => Self::UrgentOperation {
                name: name.clone(),
                ambiguous: *ambiguous,
                span: *span,
            },
            native::TemporalCause::UrgentGuardReadsClock { clock, span } => {
                Self::UrgentGuardReadsClock {
                    clock: clock.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::TimedPredicate { cause, span } => Self::TimedPredicate {
                cause: Box::new(CheckCause::from(&**cause)),
                span: *span,
            },
            native::TemporalCause::TimedModelNotEmitted {
                model,
                member,
                span,
            } => Self::TimedModelNotEmitted {
                model: model.clone(),
                member: *member,
                span: *span,
            },
            native::TemporalCause::ExcludedClauseForm { model, form, span } => {
                Self::ExcludedClauseForm {
                    model: model.clone(),
                    form: *form,
                    span: *span,
                }
            }
            native::TemporalCause::InvalidTickPeriod { span } => {
                Self::InvalidTickPeriod { span: *span }
            }
            native::TemporalCause::MalformedTimeUnit { name, span } => Self::MalformedTimeUnit {
                name: name.clone(),
                span: *span,
            },
            native::TemporalCause::MissingTickOperation { name, span } => {
                Self::MissingTickOperation {
                    name: name.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::AmbiguousTickOperation { name, span } => {
                Self::AmbiguousTickOperation {
                    name: name.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::ProfileSelection {
                alias,
                selected,
                found,
                span,
            } => Self::ProfileSelection {
                alias: alias.clone(),
                selected: selected.clone(),
                found: found.clone(),
                span: *span,
            },
            native::TemporalCause::MissingInterval { span } => {
                Self::MissingInterval { span: *span }
            }
            native::TemporalCause::OpenInterval { span } => Self::OpenInterval { span: *span },
            native::TemporalCause::InvertedInterval { lower, upper, span } => {
                Self::InvertedInterval {
                    lower: *lower,
                    upper: *upper,
                    span: *span,
                }
            }
            native::TemporalCause::ParameterType {
                parameter,
                fault,
                span,
            } => Self::ParameterType {
                parameter: parameter.clone(),
                fault: fault.clone(),
                span: *span,
            },
            native::TemporalCause::TriggerType { parameter, span } => Self::TriggerType {
                parameter: parameter.clone(),
                span: *span,
            },
            native::TemporalCause::DuplicateTrigger { name, first, span } => {
                Self::DuplicateTrigger {
                    name: name.clone(),
                    first: *first,
                    span: *span,
                }
            }
            native::TemporalCause::DuplicateCapture { name, first, span } => {
                Self::DuplicateCapture {
                    name: name.clone(),
                    first: *first,
                    span: *span,
                }
            }
            native::TemporalCause::UnresolvedFairnessOperation { name, span } => {
                Self::UnresolvedFairnessOperation {
                    name: name.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::AmbiguousFairnessOperation { name, span } => {
                Self::AmbiguousFairnessOperation {
                    name: name.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::FairnessUnderBoundedProfile { span } => {
                Self::FairnessUnderBoundedProfile { span: *span }
            }
            native::TemporalCause::AggregateModelSubject { span } => {
                Self::AggregateModelSubject { span: *span }
            }
            native::TemporalCause::InvalidAggregateValue { span } => {
                Self::InvalidAggregateValue { span: *span }
            }
            native::TemporalCause::InvalidAggregateWindow { span } => {
                Self::InvalidAggregateWindow { span: *span }
            }
            native::TemporalCause::AggregateWindowKindMismatch { span } => {
                Self::AggregateWindowKindMismatch { span: *span }
            }
            native::TemporalCause::AggregateProfileUnsupported { span } => {
                Self::AggregateProfileUnsupported { span: *span }
            }
            native::TemporalCause::TimedIntervalUnderStepCount { span } => {
                Self::TimedIntervalUnderStepCount { span: *span }
            }
            native::TemporalCause::TimedIntervalNotChecked { span } => {
                Self::TimedIntervalNotChecked { span: *span }
            }
            native::TemporalCause::NotEmitted { name, span } => Self::NotEmitted {
                name: name.clone(),
                span: *span,
            },
            native::TemporalCause::ProtocolFairnessNotEmitted { constraint, span } => {
                Self::ProtocolFairnessNotEmitted {
                    constraint: constraint.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::InvalidTimedInterval { reason, span } => {
                Self::InvalidTimedInterval {
                    reason: *reason,
                    span: *span,
                }
            }
            native::TemporalCause::ModelTimeOnUntimedModel { model, span } => {
                Self::ModelTimeOnUntimedModel {
                    model: model.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::UnitlessTimedBound { span } => {
                Self::UnitlessTimedBound { span: *span }
            }
            native::TemporalCause::ZeroDenominator { span } => {
                Self::ZeroDenominator { span: *span }
            }
            native::TemporalCause::TimeQuantity { cause, span } => Self::TimeQuantity {
                cause: cause.clone(),
                span: *span,
            },
            native::TemporalCause::TimedProfileModelSteps { span } => {
                Self::TimedProfileModelSteps { span: *span }
            }
            native::TemporalCause::ModelClockName { clock, span } => Self::ModelClockName {
                clock: clock.clone(),
                span: *span,
            },
            native::TemporalCause::ClockRoleSpellsTick {
                role,
                profile,
                span,
            } => Self::ClockRoleSpellsTick {
                role: role.clone(),
                profile: *profile,
                span: *span,
            },
            native::TemporalCause::TimedTraceSubject { span } => {
                Self::TimedTraceSubject { span: *span }
            }
            native::TemporalCause::ModelTimeOnTraceSubject { span } => {
                Self::ModelTimeOnTraceSubject { span: *span }
            }
            native::TemporalCause::ClockSelection {
                fault,
                clock,
                declaration,
                profile,
                span,
            } => Self::ClockSelection {
                fault: fault.clone(),
                clock: clock.clone(),
                declaration: declaration.clone(),
                profile: *profile,
                span: *span,
            },
            native::TemporalCause::InvalidTaskSet {
                task_set,
                tasks,
                defect,
                span,
            } => Self::InvalidTaskSet {
                task_set: task_set.clone(),
                tasks: tasks.clone(),
                defect: defect.clone(),
                span: *span,
            },
            native::TemporalCause::DuplicateTask {
                task_set,
                task,
                first,
                span,
            } => Self::DuplicateTask {
                task_set: task_set.clone(),
                task: task.clone(),
                first: *first,
                span: *span,
            },
            native::TemporalCause::DuplicateTaskSet { name, first, span } => {
                Self::DuplicateTaskSet {
                    name: name.clone(),
                    first: *first,
                    span: *span,
                }
            }
            native::TemporalCause::MissingTaskSet { claim, name, span } => Self::MissingTaskSet {
                claim: claim.clone(),
                name: name.clone(),
                span: *span,
            },
            native::TemporalCause::UnknownResponseTask {
                claim,
                task_set,
                task,
                span,
            } => Self::UnknownResponseTask {
                claim: claim.clone(),
                task_set: task_set.clone(),
                task: task.clone(),
                span: *span,
            },
            native::TemporalCause::UnknownReleaseTaskSet {
                name,
                operation,
                span,
            } => Self::UnknownReleaseTaskSet {
                name: name.clone(),
                operation: operation.clone(),
                span: *span,
            },
            native::TemporalCause::UnknownReleaseTask {
                task_set,
                task,
                span,
            } => Self::UnknownReleaseTask {
                task_set: task_set.clone(),
                task: task.clone(),
                span: *span,
            },
            native::TemporalCause::UnresolvedReleaseOperation { name, span } => {
                Self::UnresolvedReleaseOperation {
                    name: name.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::AmbiguousReleaseOperation { name, span } => {
                Self::AmbiguousReleaseOperation {
                    name: name.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::DuplicateRelease {
                task_set,
                task,
                operation,
                first,
                span,
            } => Self::DuplicateRelease {
                task_set: task_set.clone(),
                task: task.clone(),
                operation: operation.clone(),
                first: *first,
                span: *span,
            },
            native::TemporalCause::UnknownModeSwitchTaskSet {
                name,
                operation,
                span,
            } => Self::UnknownModeSwitchTaskSet {
                name: name.clone(),
                operation: operation.clone(),
                span: *span,
            },
            native::TemporalCause::UnresolvedModeSwitchOperation { name, span } => {
                Self::UnresolvedModeSwitchOperation {
                    name: name.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::AmbiguousModeSwitchOperation { name, span } => {
                Self::AmbiguousModeSwitchOperation {
                    name: name.clone(),
                    span: *span,
                }
            }
            native::TemporalCause::DuplicateModeSwitch {
                task_set,
                operation,
                first,
                span,
            } => Self::DuplicateModeSwitch {
                task_set: task_set.clone(),
                operation: operation.clone(),
                first: *first,
                span: *span,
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
    AmbiguousRelationshipExport {
        relationship: String,
        name: String,
        candidates: Vec<filament_checked::key::DeclarationKey>,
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
                action,
                boundary,
                span,
            } => Self::ObserveOnlyAction {
                action,
                boundary: boundary.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::Missing {
                segments,
                segment,
                scope,
                span,
            } => Self::Missing {
                segments: segments.clone(),
                segment: segment.clone(),
                scope: scope.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::Ambiguous { name, loci, span } => Self::Ambiguous {
                name: name.clone(),
                loci: loci.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::WrongKind {
                site,
                admitted,
                actual,
                span,
            } => Self::WrongKind {
                site,
                admitted: admitted.clone(),
                actual,
                span: *span,
            },
            native::ProtocolAnchorCause::ChannelMismatch {
                receive_channel,
                send_channel,
                span,
            } => Self::ChannelMismatch {
                receive_channel: receive_channel.clone(),
                send_channel: send_channel.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::Shadow {
                name,
                shadowed,
                span,
            } => Self::Shadow {
                name: name.clone(),
                shadowed: shadowed.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::MissingContract { entry, span } => Self::MissingContract {
                entry: entry.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::WrongContractAnchor {
                entry,
                attempt_anchor,
                clause_anchor,
                span,
            } => Self::WrongContractAnchor {
                entry: entry.clone(),
                attempt_anchor: attempt_anchor.clone(),
                clause_anchor: clause_anchor.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::Unimplemented {
                name,
                construct,
                span,
            } => Self::Unimplemented {
                name: name.clone(),
                construct,
                span: *span,
            },
            native::ProtocolAnchorCause::JoinFunctionMissing {
                parallel,
                function,
                span,
            } => Self::JoinFunctionMissing {
                parallel: parallel.clone(),
                function: function.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::JoinFunctionKind {
                parallel,
                function,
                kind,
                span,
            } => Self::JoinFunctionKind {
                parallel: parallel.clone(),
                function: function.clone(),
                kind,
                span: *span,
            },
            native::ProtocolAnchorCause::RefusedDependency {
                function,
                refused_dependency,
                consequence,
                span,
            } => Self::RefusedDependency {
                function: function.clone(),
                refused_dependency: refused_dependency.clone(),
                consequence: *consequence,
                span: *span,
            },
            native::ProtocolAnchorCause::JoinFunctionType {
                parallel,
                function,
                expected_parameters,
                actual_parameters,
                expected_result,
                actual_result,
                span,
            } => Self::JoinFunctionType {
                parallel: parallel.clone(),
                function: function.clone(),
                expected_parameters: expected_parameters.clone(),
                actual_parameters: actual_parameters.clone(),
                expected_result: expected_result.clone(),
                actual_result: actual_result.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::MissingProfile { alias, span } => Self::MissingProfile {
                alias: alias.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::WrongProfileKind {
                alias,
                selected,
                required,
                span,
            } => Self::WrongProfileKind {
                alias: alias.clone(),
                selected: selected.clone(),
                required,
                span: *span,
            },
            native::ProtocolAnchorCause::MissingRoleType {
                role,
                context,
                span,
            } => Self::MissingRoleType {
                role: role.clone(),
                context: context.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::ConnectionAdmission {
                connection,
                code,
                cause,
                detail,
                span,
            } => Self::ConnectionAdmission {
                connection: connection.clone(),
                code: *code,
                cause,
                detail: detail.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::MissingRole { role, span } => Self::MissingRole {
                role: role.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::BinderType {
                binder,
                fault,
                span,
            } => Self::BinderType {
                binder: binder.clone(),
                fault: fault.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::AttemptBinderRead {
                binder,
                expected_result,
                actual_result,
                span,
            } => Self::AttemptBinderRead {
                binder: binder.clone(),
                expected_result: expected_result.clone(),
                actual_result: actual_result.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::ChannelRole {
                channel,
                end,
                name,
                span,
            } => Self::ChannelRole {
                channel: channel.clone(),
                end: *end,
                name: name.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::ChannelType {
                channel,
                fault,
                span,
            } => Self::ChannelType {
                channel: channel.clone(),
                fault: fault.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::ChannelDeliveryRange {
                channel,
                lower,
                upper,
                span,
            } => Self::ChannelDeliveryRange {
                channel: channel.clone(),
                lower: *lower,
                upper: *upper,
                span: *span,
            },
            native::ProtocolAnchorCause::ChannelCarriesObject {
                channel,
                name,
                span,
            } => Self::ChannelCarriesObject {
                channel: channel.clone(),
                name: name.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::RoleModel {
                role,
                context,
                span,
            } => Self::RoleModel {
                role: role.clone(),
                context: context.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::JoinList {
                parallel,
                fault,
                span,
            } => Self::JoinList {
                parallel: parallel.clone(),
                fault: fault.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::MemoryConflict {
                outermost,
                outermost_model,
                nested,
                nested_model,
                span,
            } => Self::MemoryConflict {
                outermost: outermost.clone(),
                outermost_model: *outermost_model,
                nested: nested.clone(),
                nested_model: *nested_model,
                span: *span,
            },
            native::ProtocolAnchorCause::WeakJoin {
                parallel,
                model,
                policy,
                span,
            } => Self::WeakJoin {
                parallel: parallel.clone(),
                model: *model,
                policy: policy.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::AccessOrdering {
                attempt,
                class,
                ordering,
                span,
            } => Self::AccessOrdering {
                attempt: attempt.clone(),
                class: *class,
                ordering: *ordering,
                span: *span,
            },
            native::ProtocolAnchorCause::AccessShape {
                attempt,
                model,
                locations,
                span,
            } => Self::AccessShape {
                attempt: attempt.clone(),
                model: *model,
                locations: locations.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::NodeRole { node, name, span } => Self::NodeRole {
                node: node.clone(),
                name: name.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::MissingChannel { node, name, span } => {
                Self::MissingChannel {
                    node: node.clone(),
                    name: name.clone(),
                    span: *span,
                }
            }
            native::ProtocolAnchorCause::CarriesMismatch {
                channel,
                expected,
                actual,
                span,
            } => Self::CarriesMismatch {
                channel: channel.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::VariantType {
                repeat,
                expected,
                actual,
                span,
            } => Self::VariantType {
                repeat: repeat.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::KeyClause {
                channel,
                cause,
                span,
            } => Self::KeyClause {
                channel: channel.clone(),
                cause: Box::new(CheckCause::from(&**cause)),
                span: *span,
            },
            native::ProtocolAnchorCause::KeyModelState { channel, span } => Self::KeyModelState {
                channel: channel.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::KeyEquality {
                channel,
                operator,
                key_text,
                key_type,
                span,
            } => Self::KeyEquality {
                channel: channel.clone(),
                operator: operator.clone(),
                key_text: key_text.clone(),
                key_type: key_type.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::SlotClause {
                node,
                slot,
                cause,
                span,
            } => Self::SlotClause {
                node: node.clone(),
                slot: *slot,
                cause: Box::new(CheckCause::from(&**cause)),
                span: *span,
            },
            native::ProtocolAnchorCause::SlotModelState { node, slot, span } => {
                Self::SlotModelState {
                    node: node.clone(),
                    slot: *slot,
                    span: *span,
                }
            }
            native::ProtocolAnchorCause::WrongObservation {
                node,
                owner,
                binder,
                field,
                reason,
                span,
            } => Self::WrongObservation {
                node: node.clone(),
                owner: owner.clone(),
                binder: binder.clone(),
                field: field.clone(),
                reason: *reason,
                span: *span,
            },
            native::ProtocolAnchorCause::CausalCycle { nodes, span } => Self::CausalCycle {
                nodes: nodes.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::NoProgress {
                repeat,
                profile,
                span,
            } => Self::NoProgress {
                repeat: repeat.clone(),
                profile: profile.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::RepeatMaxConflict { repeat, span } => {
                Self::RepeatMaxConflict {
                    repeat: repeat.clone(),
                    span: *span,
                }
            }
            native::ProtocolAnchorCause::Exhaustiveness {
                choice,
                cases,
                failed,
                span,
            } => Self::Exhaustiveness {
                choice: choice.clone(),
                cases: cases.clone(),
                failed: failed.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::AwaitedForm {
                node,
                event,
                form,
                profile,
                span,
            } => Self::AwaitedForm {
                node: node.clone(),
                event: event.clone(),
                form,
                profile: profile.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::AwaitWindow {
                node,
                lower,
                upper,
                span,
            } => Self::AwaitWindow {
                node: node.clone(),
                lower: *lower,
                upper: *upper,
                span: *span,
            },
            native::ProtocolAnchorCause::MissingTemporalProfile {
                construct,
                node,
                span,
            } => Self::MissingTemporalProfile {
                construct,
                node: node.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::RoleMax {
                role,
                minimum,
                actual,
                span,
            } => Self::RoleMax {
                role: role.clone(),
                minimum: *minimum,
                actual: *actual,
                span: *span,
            },
            native::ProtocolAnchorCause::MissingRolePopulation {
                role,
                population,
                span,
            } => Self::MissingRolePopulation {
                role: role.clone(),
                population: population.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::RolePopulationType {
                role,
                population,
                span,
            } => Self::RolePopulationType {
                role: role.clone(),
                population: population.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::MissingRelationship {
                relationship,
                name,
                span,
            } => Self::MissingRelationship {
                relationship: relationship.clone(),
                name: name.clone(),
                span: *span,
            },
            value @ (native::ProtocolAnchorCause::AmbiguousRelationshipExport { .. }
            | native::ProtocolAnchorCause::RelationshipExport { .. }) => relationship_export(value),
            native::ProtocolAnchorCause::MissingChannelConnection {
                channel,
                name,
                span,
            } => Self::MissingChannelConnection {
                channel: channel.clone(),
                name: name.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::ChannelConnectionExport {
                channel,
                name,
                required,
                actual,
                export,
                span,
            } => Self::ChannelConnectionExport {
                channel: channel.clone(),
                name: name.clone(),
                required,
                actual,
                export: export.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::ChannelPortRole {
                channel,
                role,
                span,
            } => Self::ChannelPortRole {
                channel: channel.clone(),
                role: role.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::ChannelConnectionEnds {
                channel,
                connection,
                expected,
                actual,
                span,
            } => Self::ChannelConnectionEnds {
                channel: channel.clone(),
                connection: connection.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::ChannelConnectionCarries {
                channel,
                expected,
                actual,
                span,
            } => Self::ChannelConnectionCarries {
                channel: channel.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::RelatedConnection {
                name,
                message,
                span,
            } => Self::RelatedConnection {
                name: name.clone(),
                message,
                span: *span,
            },
            native::ProtocolAnchorCause::MissingRelated { node, name, span } => {
                Self::MissingRelated {
                    node: node.clone(),
                    name: name.clone(),
                    span: *span,
                }
            }
            native::ProtocolAnchorCause::RelatedEnd {
                relationship,
                end,
                expected,
                actual,
                span,
            } => Self::RelatedEnd {
                relationship: relationship.clone(),
                end: *end,
                expected: expected.clone(),
                actual: actual.clone(),
                span: *span,
            },
            native::ProtocolAnchorCause::MissingRequirement { name, span } => {
                Self::MissingRequirement {
                    name: name.clone(),
                    span: *span,
                }
            }
            native::ProtocolAnchorCause::RequirementKind { name, kind, span } => {
                Self::RequirementKind {
                    name: name.clone(),
                    kind,
                    span: *span,
                }
            }
            native::ProtocolAnchorCause::RequirementCycle {
                protocol,
                temporal,
                span,
            } => Self::RequirementCycle {
                protocol: protocol.clone(),
                temporal: temporal.clone(),
                span: *span,
            },
        }
    }
}
fn relationship_export(value: &native::ProtocolAnchorCause) -> ProtocolAnchorCause {
    match value {
        native::ProtocolAnchorCause::AmbiguousRelationshipExport {
            relationship,
            name,
            candidates,
            span,
        } => ProtocolAnchorCause::AmbiguousRelationshipExport {
            relationship: relationship.clone(),
            name: name.clone(),
            candidates: candidates.clone(),
            span: *span,
        },
        native::ProtocolAnchorCause::RelationshipExport {
            relationship,
            name,
            required,
            actual,
            export,
            span,
        } => ProtocolAnchorCause::RelationshipExport {
            relationship: relationship.clone(),
            name: name.clone(),
            required,
            actual,
            export: export.clone(),
            span: *span,
        },
        _ => unreachable!("the exhaustive conversion selects only relationship export refusals"),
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
                alias,
                identity,
                span,
            } => Self::NotStateLayer {
                alias: alias.clone(),
                identity: identity.clone(),
                span: *span,
            },
            native::StateGraphCause::ReadsBeyondState { span } => {
                Self::ReadsBeyondState { span: *span }
            }
            native::StateGraphCause::TemporalOperator { span } => {
                Self::TemporalOperator { span: *span }
            }
            native::StateGraphCause::Fairness { span } => Self::Fairness { span: *span },
            native::StateGraphCause::AmbiguousName {
                name,
                earlier,
                span,
            } => Self::AmbiguousName {
                name: name.clone(),
                earlier: *earlier,
                span: *span,
            },
            native::StateGraphCause::Predicate { role, span, cause } => Self::Predicate {
                role: *role,
                span: *span,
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
        let native::StateModelRefusal {
            cause,
            absent_dereferenced_model_field,
            receiver,
        } = value;
        Self {
            cause: CheckCause::from(cause),
            absent_dereferenced_model_field: *absent_dereferenced_model_field,
            receiver: receiver.clone(),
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
        let native::TypeInvariantRefusal {
            clause,
            position,
            cause,
        } = value;
        Self {
            clause: clause.clone(),
            position: *position,
            cause: CheckCause::from(cause),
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
        let native::TerminalRefusal { declaration, cause } = value;
        Self {
            declaration: *declaration,
            cause: CheckCause::from(cause),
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
        let native::RefinementRefusal {
            refinement,
            span,
            cause,
        } = value;
        Self {
            refinement: refinement.clone(),
            span: *span,
            cause: RefinementCause::from(cause),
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
            native::RefinementCause::WrongProfile { selected } => Self::WrongProfile {
                selected: selected.clone(),
            },
            native::RefinementCause::Unresolved { name, held_by } => Self::Unresolved {
                name: name.clone(),
                held_by: held_by.clone(),
            },
            native::RefinementCause::Ambiguous { name } => Self::Ambiguous { name: name.clone() },
            native::RefinementCause::MissingRow { class, name } => Self::MissingRow {
                class: *class,
                name: name.clone(),
            },
            native::RefinementCause::Conflicting { name, first } => Self::Conflicting {
                name: name.clone(),
                first: *first,
            },
            native::RefinementCause::Malformed { name } => Self::Malformed { name: name.clone() },
            native::RefinementCause::Unsupported { feature, profile } => Self::Unsupported {
                feature: *feature,
                profile: profile.clone(),
            },
            native::RefinementCause::UnsupportedRowForm { layer } => {
                Self::UnsupportedRowForm { layer }
            }
            native::RefinementCause::AbstractRelationships {
                form,
                refinement,
                profile,
            } => Self::AbstractRelationships {
                form,
                refinement: refinement.clone(),
                profile: profile.clone(),
            },
            native::RefinementCause::ClockRead => Self::ClockRead,
            native::RefinementCause::InternalList(f0) => Self::InternalList(f0.clone()),
            native::RefinementCause::ListEntryConflict { class, entry } => {
                Self::ListEntryConflict {
                    class: class.clone(),
                    entry: entry.clone(),
                }
            }
            native::RefinementCause::PopulationBound {
                row,
                population,
                size,
            } => Self::PopulationBound {
                row: row.clone(),
                population: population.clone(),
                size: *size,
            },
            native::RefinementCause::NodeArgumentCount {
                node,
                expected,
                actual,
            } => Self::NodeArgumentCount {
                node: node.clone(),
                expected: *expected,
                actual: *actual,
            },
            native::RefinementCause::NodeArgumentType {
                node,
                position,
                expected,
                actual,
            } => Self::NodeArgumentType {
                node: node.clone(),
                position: *position,
                expected: expected.clone(),
                actual: actual.clone(),
            },
            native::RefinementCause::CompositeTypeMismatch { path } => {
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
                name,
                stage,
                owner,
                read,
                span,
            } => Self::StageRead {
                name: name.clone(),
                stage: *stage,
                owner: owner.clone(),
                read: *read,
                span: *span,
            },
            native::ObligationCause::ModelStateRead { stage, owner, span } => {
                Self::ModelStateRead {
                    stage: *stage,
                    owner: owner.clone(),
                    span: *span,
                }
            }
            native::ObligationCause::CaptureType {
                capture,
                expected,
                actual,
                span,
            } => Self::CaptureType {
                capture: capture.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: *span,
            },
            native::ObligationCause::Clause {
                stage,
                owner,
                cause,
                span,
            } => Self::Clause {
                stage: *stage,
                owner: owner.clone(),
                cause: Box::new(CheckCause::from(&**cause)),
                span: *span,
            },
            native::ObligationCause::ForwardType {
                compensation,
                expected,
                actual,
                span,
            } => Self::ForwardType {
                compensation: compensation.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: *span,
            },
            native::ObligationCause::MissingRole {
                compensation,
                name,
                span,
            } => Self::MissingRole {
                compensation: compensation.clone(),
                name: name.clone(),
                span: *span,
            },
            native::ObligationCause::MissingOperation {
                compensation,
                name,
                span,
            } => Self::MissingOperation {
                compensation: compensation.clone(),
                name: name.clone(),
                span: *span,
            },
            native::ObligationCause::AmbiguousOperation {
                compensation,
                name,
                span,
            } => Self::AmbiguousOperation {
                compensation: compensation.clone(),
                name: name.clone(),
                span: *span,
            },
            native::ObligationCause::AmbiguousPopulation {
                compensation,
                populations,
                span,
            } => Self::AmbiguousPopulation {
                compensation: compensation.clone(),
                populations: populations.clone(),
                span: *span,
            },
            native::ObligationCause::ZeroAttempts { compensation, span } => Self::ZeroAttempts {
                compensation: compensation.clone(),
                span: *span,
            },
            native::ObligationCause::AttemptTypeName {
                compensation,
                fault,
                span,
            } => Self::AttemptTypeName {
                compensation: compensation.clone(),
                fault: fault.clone(),
                span: *span,
            },
            native::ObligationCause::AttemptType {
                compensation,
                name,
                span,
            } => Self::AttemptType {
                compensation: compensation.clone(),
                name: name.clone(),
                span: *span,
            },
            native::ObligationCause::RetryBinder {
                compensation,
                binder,
                expected,
                actual,
                span,
            } => Self::RetryBinder {
                compensation: compensation.clone(),
                binder: binder.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                span: *span,
            },
            native::ObligationCause::Deadline {
                compensation,
                lower,
                upper,
                span,
            } => Self::Deadline {
                compensation: compensation.clone(),
                lower: *lower,
                upper: *upper,
                span: *span,
            },
            native::ObligationCause::CommitPrecedesEffect {
                profile,
                compensation,
                commit,
                effect,
                span,
            } => Self::CommitPrecedesEffect {
                profile: profile.clone(),
                compensation: compensation.clone(),
                commit: commit.clone(),
                effect: effect.clone(),
                span: *span,
            },
        }
    }
}
