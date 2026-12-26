// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native debug formatting across the closed cycle of checking refusal causes.

use super::{CheckCause, ProtocolAnchorCause, StateGraphCause, TemporalCause};
use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;
use std::fmt;

macro_rules! cause_traits {
    ($ty:path, $node:ident, no_value_traits) => {
        impl fmt::Debug for $ty {
            #[implements("FR-356-AC-14")]
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                debug_cause(CauseNode::$node(self), f)
            }
        }
    };
}

macro_rules! node_ref {
    ((node $node:ident direct), $field:expr) => {
        CauseNode::$node($field)
    };
    ((node $node:ident boxed), $field:expr) => {
        CauseNode::$node(&**$field)
    };
    ((node $node:ident edge), $field:expr) => {
        CauseNode::$node(&**$field)
    };
}
macro_rules! debug_field {
    ((leaf), $field:expr) => {
        DebugField::Value($field)
    };
    ((nonclone), $field:expr) => {
        DebugField::Value($field)
    };
    ((list), $field:expr) => {
        DebugField::Nodes($field.iter().map(CauseNode::TemporalCause).collect())
    };
    ($kind:tt, $field:expr) => {
        DebugField::Node(node_ref!($kind, $field))
    };
}

macro_rules! native_causes {
    ($($node:ident : $ty:path => $form:ident $($trait_policy:ident)? {
        records { $($record:ident $(:: $record_variant:ident)? { $($field:ident $left:ident $right:ident $kind:tt),* $(,)? }),* $(,)? }
        tuples { $($tuple_type:ident :: $tuple:ident ($($item:ident $item_left:ident $item_right:ident $item_kind:tt),* $(,)?)),* $(,)? }
        units { $($(#[$unit_attr:meta])* $unit:path),* $(,)? }
    })*) => {
        enum CauseNode<'a> { $($node(&'a $ty),)* }

        impl<'a> CauseNode<'a> {
            #[implements("FR-356-AC-14")]
            fn debug_node(self) -> DebugNode<'a, Self> {
                match self {
                    $(Self::$node(node) => match node {
                        $($record $(:: $record_variant)? { $($field),* } => DebugNode::record(
                            stringify!($record $(:: $record_variant)?).rsplit("::").next().unwrap().trim(),
                            [$( (stringify!($field), debug_field!($kind, $field))),*]),)*
                        $($tuple_type::$tuple($($item),*) => DebugNode::tuple(
                            stringify!($tuple).rsplit("::").next().unwrap().trim(),
                            [$(debug_field!($item_kind, $item)),*]),)*
                        $($(#[$unit_attr])* $unit => DebugNode::unit(
                            stringify!($unit).rsplit("::").next().unwrap().trim()),)*
                    },)*
                }
            }
        }

        $(cause_traits!($ty, $node, $($trait_policy)?);)*
    };
}

use crate::check::{
    protocol_obligation::ObligationCause,
    refinement::{RefinementCause, RefinementRefusal},
    state_model::StateModelRefusal,
    terminal::TerminalRefusal,
    type_invariant::TypeInvariantRefusal,
};
native_causes! {
CheckCause : CheckCause => enumeration no_value_traits {
records {
CheckCause::LayerEquality{selected selected_left selected_right (leaf),required required_left required_right (leaf),span span_left span_right (leaf),},
CheckCause::TerminalWithoutObjectType{name name_left name_right (leaf),span span_left span_right (leaf),},
CheckCause::RefinementNotEmitted{name name_left name_right (leaf),span span_left span_right (leaf),},
CheckCause::TimedNotChecked{construct construct_left construct_right (leaf),span span_left span_right (leaf),},
CheckCause::PlanUnsupported{form form_left form_right (leaf),span span_left span_right (leaf),},
CheckCause::PlanUnknownField{owner owner_left owner_right (leaf),field field_left field_right (leaf),span span_left span_right (leaf),},
CheckCause::SynthesisUnboundedDomain{component component_left component_right (leaf),span span_left span_right (leaf),},
CheckCause::PlanUnboundedParameter{operation operation_left operation_right (leaf),parameter parameter_left parameter_right (leaf),component component_left component_right (leaf),origin origin_left origin_right (leaf),},
CheckCause::TypeAdmission{code code_left code_right (leaf),cause cause_left cause_right (leaf),limit limit_left limit_right (leaf),},
CheckCause::EmptyPackage{package_name package_name_left package_name_right (leaf),sources sources_left sources_right (leaf),},
CheckCause::UnitBound{member member_left member_right (leaf),constraint constraint_left constraint_right (leaf),keyword keyword_left keyword_right (leaf),bound bound_left bound_right (leaf),expected expected_left expected_right (leaf),},
CheckCause::UndeclaredVariantCase{owner owner_left owner_right (leaf),case case_left case_right (leaf),},
CheckCause::OperandTypeMismatch{operator operator_left operator_right (leaf),left_type left_type_left left_type_right (leaf),right_type right_type_left right_type_right (leaf),},
CheckCause::UnknownField{owner owner_left owner_right (leaf),field field_left field_right (leaf),span span_left span_right (leaf),},
CheckCause::UnresolvedUnitName{name name_left name_right (leaf),packages packages_left packages_right (leaf),},
CheckCause::MissingSegment{name name_left name_right (leaf),offset offset_left offset_right (leaf),span span_left span_right (leaf),},
CheckCause::UnaliasedDomainCase{qualifier qualifier_left qualifier_right (leaf),variant variant_left variant_right (leaf),case case_left case_right (leaf),namespace namespace_left namespace_right (leaf),},
CheckCause::AmbiguousName{name name_left name_right (leaf),loci loci_left loci_right (leaf),},
CheckCause::PopulationFormNotChecked{what what_left what_right (leaf),},
CheckCause::StepReadTargetKind{node_kind node_kind_left node_kind_right (leaf),},
CheckCause::MalformedUuidLiteral{argument argument_left argument_right (leaf),},
CheckCause::MalformedBytesLiteral{argument argument_left argument_right (leaf),},
CheckCause::MalformedJsonObjectLiteral{argument argument_left argument_right (leaf),},
CheckCause::TextLiteralOutsideBounds{argument argument_left argument_right (leaf),min min_left min_right (leaf),max max_left max_right (leaf),profile profile_left profile_right (leaf),retained_length retained_length_left retained_length_right (leaf),},
CheckCause::ReferenceLiteralTypeMismatch{name name_left name_right (leaf),actual actual_left actual_right (leaf),},
CheckCause::EmptyReferenceLiteralKey{span span_left span_right (leaf),},
CheckCause::UnanchoredResult{clause clause_left clause_right (leaf),operation operation_left operation_right (leaf),},
CheckCause::UnprovedDecrease{cycle cycle_left cycle_right (leaf),obligation obligation_left obligation_right (leaf),},
CheckCause::DefinitionCycle{edges edges_left edges_right (leaf),},
CheckCause::DuplicateVerificationStep{name name_left name_right (leaf),first first_left first_right (leaf),second second_left second_right (leaf),},
CheckCause::VerificationPlanBoundZero{span span_left span_right (leaf),},
CheckCause::VerificationPlanInapplicableMethod{method method_left method_right (leaf),span span_left span_right (leaf),},
CheckCause::MissingSelection{role role_left role_right (leaf),},
CheckCause::UnsupportedFeature{loci loci_left loci_right (leaf),},
}
tuples {
CheckCause::TypeCheckStorage(f0 f0_left f0_right (leaf),),
CheckCause::Stopped(f0 f0_left f0_right (leaf),),
CheckCause::ProfileProhibitedOperator(f0 f0_left f0_right (leaf),),
CheckCause::StateModel(f0 f0_left f0_right (node StateModelRefusal edge),),
CheckCause::TypeInvariant(f0 f0_left f0_right (node TypeInvariantRefusal edge),),
CheckCause::Probabilistic(f0 f0_left f0_right (leaf),),
CheckCause::RewardEvaluation(f0 f0_left f0_right (nonclone),),
CheckCause::Terminal(f0 f0_left f0_right (node TerminalRefusal edge),),
CheckCause::UntypedMember(f0 f0_left f0_right (leaf),),
CheckCause::Abstraction(f0 f0_left f0_right (leaf),),
CheckCause::Extension(f0 f0_left f0_right (leaf),),
CheckCause::Refinement(f0 f0_left f0_right (node RefinementRefusal edge),),
CheckCause::ModelConformance(f0 f0_left f0_right (leaf),),
CheckCause::ModelIncomplete(f0 f0_left f0_right (leaf),),
CheckCause::IllTyped(f0 f0_left f0_right (leaf),),
CheckCause::WrongSnapshot(f0 f0_left f0_right (leaf),),
CheckCause::MissingName(f0 f0_left f0_right (leaf),),
CheckCause::ExecutionPointBinding(f0 f0_left f0_right (leaf),),
CheckCause::ClockReadingCall(f0 f0_left f0_right (leaf),),
CheckCause::DuplicateClockDeclaration(f0 f0_left f0_right (leaf),),
CheckCause::AmbiguousClockDeclaration(f0 f0_left f0_right (leaf),),
CheckCause::MissingQualifiedName(f0 f0_left f0_right (leaf),),
CheckCause::AmbiguousMember(f0 f0_left f0_right (leaf),),
CheckCause::ReservedSlotName(f0 f0_left f0_right (leaf),),
CheckCause::AmbiguousQualified(f0 f0_left f0_right (leaf),),
CheckCause::UnsupportedNavigation(f0 f0_left f0_right (leaf),),
CheckCause::IntegerOutsideI128(f0 f0_left f0_right (leaf),),
CheckCause::IdentityObservingForm(f0 f0_left f0_right (leaf),),
CheckCause::Unproved(f0 f0_left f0_right (leaf),),
CheckCause::SumCase(f0 f0_left f0_right (leaf),),
CheckCause::ResourceExhausted(f0 f0_left f0_right (leaf),),
CheckCause::ReservedIntrinsicConflict(f0 f0_left f0_right (leaf),),
CheckCause::InvalidDispatchDeclaration(f0 f0_left f0_right (leaf),),
CheckCause::InternalFault(f0 f0_left f0_right (leaf),),
CheckCause::NodePreimage(f0 f0_left f0_right (leaf),),
CheckCause::Identity(f0 f0_left f0_right (leaf),),
CheckCause::ProtocolAnchor(f0 f0_left f0_right (node ProtocolAnchorCause edge),),
CheckCause::ProtocolReference(f0 f0_left f0_right (leaf),),
CheckCause::Temporal(f0 f0_left f0_right (node TemporalCause edge),),
CheckCause::Hyper(f0 f0_left f0_right (leaf),),
CheckCause::StateGraph(f0 f0_left f0_right (node StateGraphCause edge),),
CheckCause::Hybrid(f0 f0_left f0_right (leaf),),
CheckCause::ProtocolObligation(f0 f0_left f0_right (node ObligationCause edge),),
CheckCause::DispatchLink(f0 f0_left f0_right (leaf),),
}
units {
CheckCause::DuplicateMapKey,
CheckCause::NullExpression,
CheckCause::MissingSelf,
CheckCause::ObjectReadInValueInvariant,
CheckCause::PopulationFormOutsideRefinement,
CheckCause::NonBooleanRoot,
CheckCause::UnitMismatch,
CheckCause::IeeeProfileNotAdmitted,
CheckCause::UnrepresentableBound,
#[cfg(seam_probe)]
CheckCause::__SeamProbe,
}
}
TemporalCause : TemporalCause => enumeration no_value_traits {
records {
TemporalCause::Multiple{causes causes_left causes_right (list),},
TemporalCause::TimedFacetRequired{construct construct_left construct_right (leaf),owner owner_left owner_right (leaf),selected selected_left selected_right (leaf),required required_left required_right (leaf),span span_left span_right (leaf),},
TemporalCause::DuplicateTimeSource{model model_left model_right (leaf),first first_left first_right (leaf),span span_left span_right (leaf),},
TemporalCause::MissingTimedModel{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::InvalidTimeOwner{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::AmbiguousTimedModel{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::UrgencyWithoutTimeSource{span span_left span_right (leaf),},
TemporalCause::TimeInvariantWithoutTimeSource{span span_left span_right (leaf),},
TemporalCause::AmbiguousTimedDeclaration{span span_left span_right (leaf),},
TemporalCause::TimedStateObject{ambiguous ambiguous_left ambiguous_right (leaf),span span_left span_right (leaf),},
TemporalCause::ClockWithoutDenseTime{field field_left field_right (leaf),span span_left span_right (leaf),},
TemporalCause::ClockReadOutsideConstraint{span span_left span_right (leaf),},
TemporalCause::ClockReadingCycle{cycle cycle_left cycle_right (leaf),span span_left span_right (leaf),},
TemporalCause::ClockComparison{span span_left span_right (leaf),},
TemporalCause::NegativeClockConstant{span span_left span_right (leaf),},
TemporalCause::ClockBoundNotConstant{span span_left span_right (leaf),},
TemporalCause::NotAPlaceExpression{span span_left span_right (leaf),},
TemporalCause::ClockWrite{span span_left span_right (leaf),},
TemporalCause::TimeInvariantShape{span span_left span_right (leaf),},
TemporalCause::ConflictingClockWrite{span span_left span_right (leaf),},
TemporalCause::ClockPresenceUnwritten{span span_left span_right (leaf),},
TemporalCause::UnprovedPresence{span span_left span_right (leaf),},
TemporalCause::PresenceNotChecked{span span_left span_right (leaf),},
TemporalCause::SelectionNotChecked{span span_left span_right (leaf),},
TemporalCause::UnknownClock{span span_left span_right (leaf),},
TemporalCause::UrgentOperation{name name_left name_right (leaf),ambiguous ambiguous_left ambiguous_right (leaf),span span_left span_right (leaf),},
TemporalCause::UrgentGuardReadsClock{clock clock_left clock_right (leaf),span span_left span_right (leaf),},
TemporalCause::TimedPredicate{cause cause_left cause_right (node CheckCause boxed),span span_left span_right (leaf),},
TemporalCause::TimedModelNotEmitted{model model_left model_right (leaf),member member_left member_right (leaf),span span_left span_right (leaf),},
TemporalCause::ExcludedClauseForm{model model_left model_right (leaf),form form_left form_right (leaf),span span_left span_right (leaf),},
TemporalCause::InvalidTickPeriod{span span_left span_right (leaf),},
TemporalCause::MalformedTimeUnit{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::MissingTickOperation{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::AmbiguousTickOperation{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::ProfileSelection{alias alias_left alias_right (leaf),selected selected_left selected_right (leaf),found found_left found_right (leaf),span span_left span_right (leaf),},
TemporalCause::MissingInterval{span span_left span_right (leaf),},
TemporalCause::OpenInterval{span span_left span_right (leaf),},
TemporalCause::InvertedInterval{lower lower_left lower_right (leaf),upper upper_left upper_right (leaf),span span_left span_right (leaf),},
TemporalCause::ParameterType{parameter parameter_left parameter_right (leaf),fault fault_left fault_right (leaf),span span_left span_right (leaf),},
TemporalCause::TriggerType{parameter parameter_left parameter_right (leaf),span span_left span_right (leaf),},
TemporalCause::DuplicateTrigger{name name_left name_right (leaf),first first_left first_right (leaf),span span_left span_right (leaf),},
TemporalCause::DuplicateCapture{name name_left name_right (leaf),first first_left first_right (leaf),span span_left span_right (leaf),},
TemporalCause::UnresolvedFairnessOperation{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::AmbiguousFairnessOperation{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::FairnessUnderBoundedProfile{span span_left span_right (leaf),},
TemporalCause::AggregateModelSubject{span span_left span_right (leaf),},
TemporalCause::InvalidAggregateValue{span span_left span_right (leaf),},
TemporalCause::InvalidAggregateWindow{span span_left span_right (leaf),},
TemporalCause::AggregateWindowKindMismatch{span span_left span_right (leaf),},
TemporalCause::AggregateProfileUnsupported{span span_left span_right (leaf),},
TemporalCause::TimedIntervalUnderStepCount{span span_left span_right (leaf),},
TemporalCause::TimedIntervalNotChecked{span span_left span_right (leaf),},
TemporalCause::NotEmitted{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::ProtocolFairnessNotEmitted{constraint constraint_left constraint_right (leaf),span span_left span_right (leaf),},
TemporalCause::InvalidTimedInterval{reason reason_left reason_right (leaf),span span_left span_right (leaf),},
TemporalCause::ModelTimeOnUntimedModel{model model_left model_right (leaf),span span_left span_right (leaf),},
TemporalCause::UnitlessTimedBound{span span_left span_right (leaf),},
TemporalCause::ZeroDenominator{span span_left span_right (leaf),},
TemporalCause::TimeQuantity{cause cause_left cause_right (leaf),span span_left span_right (leaf),},
TemporalCause::TimedProfileModelSteps{span span_left span_right (leaf),},
TemporalCause::ModelClockName{clock clock_left clock_right (leaf),span span_left span_right (leaf),},
TemporalCause::ClockRoleSpellsTick{role role_left role_right (leaf),profile profile_left profile_right (leaf),span span_left span_right (leaf),},
TemporalCause::TimedTraceSubject{span span_left span_right (leaf),},
TemporalCause::ModelTimeOnTraceSubject{span span_left span_right (leaf),},
TemporalCause::ClockSelection{fault fault_left fault_right (leaf),clock clock_left clock_right (leaf),declaration declaration_left declaration_right (leaf),profile profile_left profile_right (leaf),span span_left span_right (leaf),},
TemporalCause::InvalidTaskSet{task_set task_set_left task_set_right (leaf),tasks tasks_left tasks_right (leaf),defect defect_left defect_right (leaf),span span_left span_right (leaf),},
TemporalCause::DuplicateTask{task_set task_set_left task_set_right (leaf),task task_left task_right (leaf),first first_left first_right (leaf),span span_left span_right (leaf),},
TemporalCause::DuplicateTaskSet{name name_left name_right (leaf),first first_left first_right (leaf),span span_left span_right (leaf),},
TemporalCause::MissingTaskSet{claim claim_left claim_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::UnknownResponseTask{claim claim_left claim_right (leaf),task_set task_set_left task_set_right (leaf),task task_left task_right (leaf),span span_left span_right (leaf),},
TemporalCause::UnknownReleaseTaskSet{name name_left name_right (leaf),operation operation_left operation_right (leaf),span span_left span_right (leaf),},
TemporalCause::UnknownReleaseTask{task_set task_set_left task_set_right (leaf),task task_left task_right (leaf),span span_left span_right (leaf),},
TemporalCause::UnresolvedReleaseOperation{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::AmbiguousReleaseOperation{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::DuplicateRelease{task_set task_set_left task_set_right (leaf),task task_left task_right (leaf),operation operation_left operation_right (leaf),first first_left first_right (leaf),span span_left span_right (leaf),},
TemporalCause::UnknownModeSwitchTaskSet{name name_left name_right (leaf),operation operation_left operation_right (leaf),span span_left span_right (leaf),},
TemporalCause::UnresolvedModeSwitchOperation{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::AmbiguousModeSwitchOperation{name name_left name_right (leaf),span span_left span_right (leaf),},
TemporalCause::DuplicateModeSwitch{task_set task_set_left task_set_right (leaf),operation operation_left operation_right (leaf),first first_left first_right (leaf),span span_left span_right (leaf),},
}
tuples {
TemporalCause::Stopped(f0 f0_left f0_right (leaf),),
}
units {
}
}
ProtocolAnchorCause : ProtocolAnchorCause => enumeration no_value_traits {
records {
ProtocolAnchorCause::ObserveOnlyAction{action action_left action_right (leaf),boundary boundary_left boundary_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::Missing{segments segments_left segments_right (leaf),segment segment_left segment_right (leaf),scope scope_left scope_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::Ambiguous{name name_left name_right (leaf),loci loci_left loci_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::WrongKind{site site_left site_right (leaf),admitted admitted_left admitted_right (leaf),actual actual_left actual_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::ChannelMismatch{receive_channel receive_channel_left receive_channel_right (leaf),send_channel send_channel_left send_channel_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::Shadow{name name_left name_right (leaf),shadowed shadowed_left shadowed_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MissingContract{entry entry_left entry_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::WrongContractAnchor{entry entry_left entry_right (leaf),attempt_anchor attempt_anchor_left attempt_anchor_right (leaf),clause_anchor clause_anchor_left clause_anchor_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::Unimplemented{name name_left name_right (leaf),construct construct_left construct_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::JoinFunctionMissing{parallel parallel_left parallel_right (leaf),function function_left function_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::JoinFunctionKind{parallel parallel_left parallel_right (leaf),function function_left function_right (leaf),kind kind_left kind_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::RefusedDependency{function function_left function_right (leaf),refused_dependency refused_dependency_left refused_dependency_right (leaf),consequence consequence_left consequence_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::JoinFunctionType{parallel parallel_left parallel_right (leaf),function function_left function_right (leaf),expected_parameters expected_parameters_left expected_parameters_right (leaf),actual_parameters actual_parameters_left actual_parameters_right (leaf),expected_result expected_result_left expected_result_right (leaf),actual_result actual_result_left actual_result_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MissingProfile{alias alias_left alias_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::WrongProfileKind{alias alias_left alias_right (leaf),selected selected_left selected_right (leaf),required required_left required_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MissingRoleType{role role_left role_right (leaf),context context_left context_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::ConnectionAdmission{connection connection_left connection_right (leaf),code code_left code_right (leaf),cause cause_left cause_right (leaf),detail detail_left detail_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MissingRole{role role_left role_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::BinderType{binder binder_left binder_right (leaf),fault fault_left fault_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::AttemptBinderRead{binder binder_left binder_right (leaf),expected_result expected_result_left expected_result_right (leaf),actual_result actual_result_left actual_result_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::ChannelRole{channel channel_left channel_right (leaf),end end_left end_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::ChannelType{channel channel_left channel_right (leaf),fault fault_left fault_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::ChannelDeliveryRange{channel channel_left channel_right (leaf),lower lower_left lower_right (leaf),upper upper_left upper_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::ChannelCarriesObject{channel channel_left channel_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::RoleModel{role role_left role_right (leaf),context context_left context_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::JoinList{parallel parallel_left parallel_right (leaf),fault fault_left fault_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MemoryConflict{outermost outermost_left outermost_right (leaf),outermost_model outermost_model_left outermost_model_right (leaf),nested nested_left nested_right (leaf),nested_model nested_model_left nested_model_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::WeakJoin{parallel parallel_left parallel_right (leaf),model model_left model_right (leaf),policy policy_left policy_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::AccessOrdering{attempt attempt_left attempt_right (leaf),class class_left class_right (leaf),ordering ordering_left ordering_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::AccessShape{attempt attempt_left attempt_right (leaf),model model_left model_right (leaf),locations locations_left locations_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::NodeRole{node node_left node_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MissingChannel{node node_left node_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::CarriesMismatch{channel channel_left channel_right (leaf),expected expected_left expected_right (leaf),actual actual_left actual_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::VariantType{repeat repeat_left repeat_right (leaf),expected expected_left expected_right (leaf),actual actual_left actual_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::KeyClause{channel channel_left channel_right (leaf),cause cause_left cause_right (node CheckCause boxed),span span_left span_right (leaf),},
ProtocolAnchorCause::KeyModelState{channel channel_left channel_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::KeyEquality{channel channel_left channel_right (leaf),operator operator_left operator_right (leaf),key_text key_text_left key_text_right (leaf),key_type key_type_left key_type_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::SlotClause{node node_left node_right (leaf),slot slot_left slot_right (leaf),cause cause_left cause_right (node CheckCause boxed),span span_left span_right (leaf),},
ProtocolAnchorCause::SlotModelState{node node_left node_right (leaf),slot slot_left slot_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::WrongObservation{node node_left node_right (leaf),owner owner_left owner_right (leaf),binder binder_left binder_right (leaf),field field_left field_right (leaf),reason reason_left reason_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::CausalCycle{nodes nodes_left nodes_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::NoProgress{repeat repeat_left repeat_right (leaf),profile profile_left profile_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::RepeatMaxConflict{repeat repeat_left repeat_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::Exhaustiveness{choice choice_left choice_right (leaf),cases cases_left cases_right (leaf),failed failed_left failed_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::AwaitedForm{node node_left node_right (leaf),event event_left event_right (leaf),form form_left form_right (leaf),profile profile_left profile_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::AwaitWindow{node node_left node_right (leaf),lower lower_left lower_right (leaf),upper upper_left upper_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MissingTemporalProfile{construct construct_left construct_right (leaf),node node_left node_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::RoleMax{role role_left role_right (leaf),minimum minimum_left minimum_right (leaf),actual actual_left actual_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MissingRolePopulation{role role_left role_right (leaf),population population_left population_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::RolePopulationType{role role_left role_right (leaf),population population_left population_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MissingRelationship{relationship relationship_left relationship_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::AmbiguousRelationshipExport{relationship relationship_left relationship_right (leaf),name name_left name_right (leaf),candidates candidates_left candidates_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::RelationshipExport{relationship relationship_left relationship_right (leaf),name name_left name_right (leaf),required required_left required_right (leaf),actual actual_left actual_right (leaf),export export_left export_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MissingChannelConnection{channel channel_left channel_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::ChannelConnectionExport{channel channel_left channel_right (leaf),name name_left name_right (leaf),required required_left required_right (leaf),actual actual_left actual_right (leaf),export export_left export_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::ChannelPortRole{channel channel_left channel_right (leaf),role role_left role_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::ChannelConnectionEnds{channel channel_left channel_right (leaf),connection connection_left connection_right (leaf),expected expected_left expected_right (leaf),actual actual_left actual_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::ChannelConnectionCarries{channel channel_left channel_right (leaf),expected expected_left expected_right (leaf),actual actual_left actual_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::RelatedConnection{name name_left name_right (leaf),message message_left message_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MissingRelated{node node_left node_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::RelatedEnd{relationship relationship_left relationship_right (leaf),end end_left end_right (leaf),expected expected_left expected_right (leaf),actual actual_left actual_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::MissingRequirement{name name_left name_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::RequirementKind{name name_left name_right (leaf),kind kind_left kind_right (leaf),span span_left span_right (leaf),},
ProtocolAnchorCause::RequirementCycle{protocol protocol_left protocol_right (leaf),temporal temporal_left temporal_right (leaf),span span_left span_right (leaf),},
}
tuples {
}
units {
}
}
StateGraphCause : StateGraphCause => enumeration no_value_traits {
records {
StateGraphCause::NotStateLayer{alias alias_left alias_right (leaf),identity identity_left identity_right (leaf),span span_left span_right (leaf),},
StateGraphCause::ReadsBeyondState{span span_left span_right (leaf),},
StateGraphCause::TemporalOperator{span span_left span_right (leaf),},
StateGraphCause::Fairness{span span_left span_right (leaf),},
StateGraphCause::AmbiguousName{name name_left name_right (leaf),earlier earlier_left earlier_right (leaf),span span_left span_right (leaf),},
StateGraphCause::Predicate{role role_left role_right (leaf),span span_left span_right (leaf),cause cause_left cause_right (node CheckCause boxed),},
}
tuples {
}
units {
}
}
StateModelRefusal : StateModelRefusal => structure no_value_traits {
records {
StateModelRefusal{cause cause_left cause_right (node CheckCause direct),absent_dereferenced_model_field absent_dereferenced_model_field_left absent_dereferenced_model_field_right (leaf),receiver receiver_left receiver_right (leaf),},
}
tuples {
}
units {
}
}
TypeInvariantRefusal : TypeInvariantRefusal => structure no_value_traits {
records {
TypeInvariantRefusal{clause clause_left clause_right (leaf),position position_left position_right (leaf),cause cause_left cause_right (node CheckCause direct),},
}
tuples {
}
units {
}
}
TerminalRefusal : TerminalRefusal => structure no_value_traits {
records {
TerminalRefusal{declaration declaration_left declaration_right (leaf),cause cause_left cause_right (node CheckCause direct),},
}
tuples {
}
units {
}
}
RefinementRefusal : RefinementRefusal => structure no_value_traits {
records {
RefinementRefusal{refinement refinement_left refinement_right (leaf),span span_left span_right (leaf),cause cause_left cause_right (node RefinementCause direct),},
}
tuples {
}
units {
}
}
RefinementCause : RefinementCause => enumeration no_value_traits {
records {
RefinementCause::WrongProfile{selected selected_left selected_right (leaf),},
RefinementCause::Unresolved{name name_left name_right (leaf),held_by held_by_left held_by_right (leaf),},
RefinementCause::Ambiguous{name name_left name_right (leaf),},
RefinementCause::MissingRow{class class_left class_right (leaf),name name_left name_right (leaf),},
RefinementCause::Conflicting{name name_left name_right (leaf),first first_left first_right (leaf),},
RefinementCause::Malformed{name name_left name_right (leaf),},
RefinementCause::Unsupported{feature feature_left feature_right (leaf),profile profile_left profile_right (leaf),},
RefinementCause::UnsupportedRowForm{layer layer_left layer_right (leaf),},
RefinementCause::AbstractRelationships{form form_left form_right (leaf),refinement refinement_left refinement_right (leaf),profile profile_left profile_right (leaf),},
RefinementCause::ListEntryConflict{class class_left class_right (leaf),entry entry_left entry_right (leaf),},
RefinementCause::PopulationBound{row row_left row_right (leaf),population population_left population_right (leaf),size size_left size_right (leaf),},
RefinementCause::NodeArgumentCount{node node_left node_right (leaf),expected expected_left expected_right (leaf),actual actual_left actual_right (leaf),},
RefinementCause::NodeArgumentType{node node_left node_right (leaf),position position_left position_right (leaf),expected expected_left expected_right (leaf),actual actual_left actual_right (leaf),},
RefinementCause::CompositeTypeMismatch{path path_left path_right (leaf),},
}
tuples {
RefinementCause::InternalList(f0 f0_left f0_right (leaf),),
RefinementCause::Check(f0 f0_left f0_right (node CheckCause direct),),
}
units {
RefinementCause::ClockRead,
}
}
ObligationCause : ObligationCause => enumeration no_value_traits {
records {
ObligationCause::StageRead{name name_left name_right (leaf),stage stage_left stage_right (leaf),owner owner_left owner_right (leaf),read read_left read_right (leaf),span span_left span_right (leaf),},
ObligationCause::ModelStateRead{stage stage_left stage_right (leaf),owner owner_left owner_right (leaf),span span_left span_right (leaf),},
ObligationCause::CaptureType{capture capture_left capture_right (leaf),expected expected_left expected_right (leaf),actual actual_left actual_right (leaf),span span_left span_right (leaf),},
ObligationCause::Clause{stage stage_left stage_right (leaf),owner owner_left owner_right (leaf),cause cause_left cause_right (node CheckCause boxed),span span_left span_right (leaf),},
ObligationCause::ForwardType{compensation compensation_left compensation_right (leaf),expected expected_left expected_right (leaf),actual actual_left actual_right (leaf),span span_left span_right (leaf),},
ObligationCause::MissingRole{compensation compensation_left compensation_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
ObligationCause::MissingOperation{compensation compensation_left compensation_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
ObligationCause::AmbiguousOperation{compensation compensation_left compensation_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
ObligationCause::AmbiguousPopulation{compensation compensation_left compensation_right (leaf),populations populations_left populations_right (leaf),span span_left span_right (leaf),},
ObligationCause::ZeroAttempts{compensation compensation_left compensation_right (leaf),span span_left span_right (leaf),},
ObligationCause::AttemptTypeName{compensation compensation_left compensation_right (leaf),fault fault_left fault_right (leaf),span span_left span_right (leaf),},
ObligationCause::AttemptType{compensation compensation_left compensation_right (leaf),name name_left name_right (leaf),span span_left span_right (leaf),},
ObligationCause::RetryBinder{compensation compensation_left compensation_right (leaf),binder binder_left binder_right (leaf),expected expected_left expected_right (leaf),actual actual_left actual_right (leaf),span span_left span_right (leaf),},
ObligationCause::Deadline{compensation compensation_left compensation_right (leaf),lower lower_left lower_right (leaf),upper upper_left upper_right (leaf),span span_left span_right (leaf),},
ObligationCause::CommitPrecedesEffect{profile profile_left profile_right (leaf),compensation compensation_left compensation_right (leaf),commit commit_left commit_right (leaf),effect effect_left effect_right (leaf),span span_left span_right (leaf),},
}
tuples {
}
units {
}
}
}

#[cfg(test)]
mod tests;

#[implements("FR-356-AC-14")]
fn debug_cause(root: CauseNode<'_>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    debug_tree(f, root, CauseNode::debug_node)
}
