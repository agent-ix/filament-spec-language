// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private ABI operations and entry metadata for the JIT.

use crate::exec::Signature;
use cranelift_module::FuncId;
use filament_checked::integer_division::AdmittedIntegerDivision;
use filament_checked::node::IntegerDivisionOperator;
use filament_exact::{DivisionMember, Integer, IntegerDomain, NodeKey, Outcome, ValueType};
use fsl_eval::context::EvalContext;
use fsl_plan::{KernelOp as OpKind, Rep};
use ix_trace_rs::implements;

/// Calling convention operations that only the JIT's shim executes.
pub(crate) enum FrameOp {
    /// Open the argument frame of a call to `callee`.
    FrameStart {
        callee: NodeKey,
    },
    FrameArgument {
        boolean: bool,
        integer: bool,
        target_boolean: bool,
        target_integer: bool,
        count_occurrence: bool,
    },
    FrameEnter,
    FrameAddress,
    ContinuationStart,
    ContinuationStore {
        slot: usize,
    },
    ContinuationLoad {
        slot: usize,
    },
    ContinuationRelease,
    FrameLeave,
}

/// Constant flags for a typed `FrameArgument` operand record.
pub(crate) struct FrameArgumentData {
    pub(crate) boolean: bool,
    pub(crate) integer: bool,
    pub(crate) target_boolean: bool,
    pub(crate) target_integer: bool,
    pub(crate) count_occurrence: bool,
}

pub(crate) struct RationalOperationData<'p> {
    pub(crate) operator: filament_exact::ArithmeticOperator,
    pub(crate) domain: &'p filament_exact::RationalDomain,
}

pub(crate) struct DecimalOperationData<'p> {
    pub(crate) operator: filament_exact::ArithmeticOperator,
    pub(crate) target: &'p filament_exact::DecimalType,
}

pub(crate) struct DivideOperationData {
    pub(crate) operator: filament_checked::node::IntegerDivisionOperator,
    pub(crate) selection: Option<filament_checked::integer_division::AdmittedIntegerDivision>,
}

pub(crate) struct OrderOperationData {
    pub(crate) operator: filament_exact::OrderingOperator,
    pub(crate) kind: filament_checked::node::OrderedKind,
}

pub(crate) struct EqualityOperationData<'p> {
    pub(crate) checked: &'p filament_semantic_value::declaration::CheckedEquality,
    pub(crate) left_boolean: bool,
    pub(crate) left_integer: bool,
    pub(crate) right_boolean: bool,
    pub(crate) right_integer: bool,
}

pub(crate) struct PopulationObjectsData<'p> {
    pub(crate) population: filament_checked::key::DeclarationKey,
    pub(crate) value_type: &'p filament_exact::ValueType,
}

pub(crate) struct NamedAllInstancesData<'p> {
    pub(crate) population: filament_checked::key::DeclarationKey,
    pub(crate) members: &'p [filament_exact::EffectiveId],
    pub(crate) kind: filament_exact::CollectionKind,
    pub(crate) target: &'p filament_exact::EffectiveId,
    pub(crate) bound: Option<filament_exact::CardinalityBound>,
}

pub(crate) struct SequencePushData {
    pub(crate) boolean: bool,
    pub(crate) integer: bool,
}

pub(crate) struct BuildValueData {
    pub(crate) boolean: bool,
    pub(crate) integer: bool,
}

pub(crate) struct UnionMemberData<'p> {
    pub(crate) declaration: &'p filament_exact::NodeKey,
    pub(crate) member: usize,
}

pub(crate) struct UnionPayloadData<'p> {
    pub(crate) declaration: &'p filament_exact::NodeKey,
    pub(crate) member: usize,
    pub(crate) position: usize,
    pub(crate) boolean: bool,
    pub(crate) integer: bool,
}

pub(crate) struct FieldData<'p> {
    pub(crate) field: filament_checked::node::RecordField,
    pub(crate) optional: bool,
    pub(crate) value_type: &'p filament_exact::ValueType,
}

pub(crate) struct ContainsData {
    pub(crate) item_boolean: bool,
    pub(crate) item_integer: bool,
}

pub(crate) struct TupleProjectData {
    pub(crate) declaration: filament_exact::NodeKey,
    pub(crate) position: usize,
}

pub(crate) struct BuildRecordData {
    pub(crate) declaration: filament_exact::NodeKey,
    pub(crate) slots: Vec<filament_checked::node::RecordSlot<filament_checked::node::NodeId>>,
}

pub(crate) struct BuildTupleData {
    pub(crate) declaration: filament_exact::NodeKey,
}

pub(crate) struct BuildUnionData {
    pub(crate) declaration: filament_exact::NodeKey,
    pub(crate) member: usize,
}

pub(crate) struct BuildCollectionData<'p> {
    pub(crate) collection_type: &'p filament_exact::CollectionType,
}

pub(crate) struct RemoveOneData {
    pub(crate) item_boolean: bool,
    pub(crate) item_integer: bool,
}

pub(crate) struct FlattenData<'p> {
    pub(crate) result_type: &'p filament_exact::ValueType,
}

pub(crate) struct ConvertCollectionData<'p> {
    pub(crate) target: &'p filament_exact::CollectionType,
}

pub(crate) struct ConvertDecimalData<'p> {
    pub(crate) target: &'p filament_exact::DecimalType,
}

pub(crate) struct ConvertTextData<'p> {
    pub(crate) target: &'p filament_exact::ValueType,
}

pub(crate) struct ConvertScalarData<'p> {
    pub(crate) operand: &'p filament_semantic_value::declaration::EqualityOperand,
    pub(crate) source_type: &'p filament_exact::ValueType,
    pub(crate) target_type: &'p filament_exact::ValueType,
    pub(crate) source_boolean: bool,
    pub(crate) source_integer: bool,
    pub(crate) integer_result: bool,
}

pub(crate) struct ReachesData<'p> {
    pub(crate) edge: &'p filament_semantic_value::declaration::FieldRef,
}

pub(crate) struct CoerceData<'p> {
    pub(crate) target: &'p filament_exact::IntegerInterval,
}

pub(crate) struct IterationStartData<'p> {
    pub(crate) shape: fsl_eval::value::collections::Shape,
    pub(crate) value_type: &'p filament_exact::ValueType,
    pub(crate) reduce: bool,
    pub(crate) has_identity: bool,
    pub(crate) identity_boolean: bool,
    pub(crate) identity_integer: bool,
}

pub(crate) struct IterationNextData {
    pub(crate) element_boolean: bool,
    pub(crate) element_integer: bool,
}

pub(crate) struct IterationAccumulatorData {
    pub(crate) boolean: bool,
    pub(crate) integer: bool,
}

pub(crate) struct IterationAbsorbData<'p> {
    pub(crate) shape: fsl_eval::value::collections::Shape,
    pub(crate) value_type: &'p filament_exact::ValueType,
    pub(crate) summand: Option<filament_semantic_value::location::ExpressionLocation>,
    pub(crate) result_boolean: bool,
    pub(crate) result_integer: bool,
}

pub(crate) struct IterationFinishData<'p> {
    pub(crate) shape: fsl_eval::value::collections::Shape,
    pub(crate) value_type: &'p filament_exact::ValueType,
    pub(crate) result_boolean: bool,
    pub(crate) result_integer: bool,
}

pub(crate) enum ShimOp<'g> {
    Kernel(OpKind<'g>),
    Frame(FrameOp),
}

impl<'g> From<OpKind<'g>> for ShimOp<'g> {
    fn from(op: OpKind<'g>) -> Self {
        Self::Kernel(op)
    }
}

impl From<FrameOp> for ShimOp<'_> {
    fn from(op: FrameOp) -> Self {
        Self::Frame(op)
    }
}

pub(crate) type Op<'g> = fsl_plan::Operation<ShimOp<'g>>;

/// What an entry was translated to.
pub(crate) struct Translated {
    /// The `extern "C" fn(*const EntryFrame) -> u32` trampoline of the entry.
    pub(crate) id: FuncId,
    pub(crate) result_is_boolean: bool,
    pub(crate) result_is_integer: bool,
    /// The signature the translator declared for the trampoline.
    pub(crate) signature: Signature,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RegisterKind {
    Boolean,
    Integer,
    ExactValue,
}

pub(crate) fn register_kind(value_type: &ValueType) -> Option<RegisterKind> {
    Some(match Rep::for_type(value_type)? {
        Rep::Boolean => RegisterKind::Boolean,
        Rep::Int { .. } => RegisterKind::Integer,
        Rep::Handle => RegisterKind::ExactValue,
    })
}

/// The kernel call the interpreter makes for `operator` (S6a,
/// `IntegerDivision`), or `None` when `div` or `rem` has no admitted
/// selection.
#[implements("FR-562-AC-2", "FR-562-AC-3", "FR-562-AC-4")]
pub(crate) fn divide(
    operator: IntegerDivisionOperator,
    selection: Option<&AdmittedIntegerDivision>,
    dividend: &Integer,
    divisor: &Integer,
    exec: &EvalContext<'_>,
) -> Option<Outcome<Integer>> {
    let member = match operator {
        IntegerDivisionOperator::Mod => {
            return Some(filament_exact::modulo(
                dividend,
                divisor,
                &IntegerDomain::Mathematical,
                exec.bounds(),
                exec.builder(),
            ))
        }
        IntegerDivisionOperator::Div => DivisionMember::Quotient,
        IntegerDivisionOperator::Rem => DivisionMember::Remainder,
    };
    Some(fsl_semantics::value::divide(
        selection?,
        member,
        dividend,
        divisor,
        &IntegerDomain::Mathematical,
        exec.bounds(),
        exec.builder(),
    ))
}
