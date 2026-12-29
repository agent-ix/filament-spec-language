// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked operations and their source information.

use filament_checked::integer_division::AdmittedIntegerDivision;
use filament_checked::key::DeclarationKey;
use filament_checked::node::{
    Arithmetic, Connective, IntegerDivisionOperator, OrderedKind, RecordField, RecordSlot, Slot,
};
use filament_exact::{
    ArithmeticOperator, CollectionKind, CollectionType, DecimalType, IntegerInterval,
    NativeIntegerPlan, NodeKey, OrderingOperator, RationalDomain, Value, ValueType,
};
use filament_semantic_value::declaration::{CheckedEquality, EqualityOperand, FieldRef};
use filament_semantic_value::location::ExpressionLocation;
use fsl_eval::value::collections::Shape as IterationShape;

/// A checked operation shared by backends.
#[allow(
    missing_docs,
    reason = "the variant names are the checked operation vocabulary"
)]
pub enum KernelOp<'g> {
    /// Admit a native operation's operands and result under the execution's
    /// bounds before generated machine code computes it.
    CheckNative(NativeArithmetic),
    /// An exact literal stored in the per-call value table.
    Literal(&'g Value),
    /// Materialize a register integer as an exact-value-table handle.
    MaterializeInteger,
    /// Restore a bounded integer from its exact-value-table handle to a register.
    UnboxInteger,
    PopulationObjects {
        population: DeclarationKey,
        value_type: &'g ValueType,
    },
    NamedAllInstances {
        population: DeclarationKey,
        members: &'g [filament_exact::EffectiveId],
        /// The kind of the result collection.
        kind: CollectionKind,
        /// The reference type the instances conform to.
        target: &'g filament_exact::EffectiveId,
        /// The population's cardinality bound.
        bound: Option<filament_exact::CardinalityBound>,
    },
    Arithmetic(Arithmetic),
    Rational {
        operator: ArithmeticOperator,
        domain: &'g RationalDomain,
    },
    RationalNegate(&'g RationalDomain),
    Decimal {
        operator: ArithmeticOperator,
        target: &'g DecimalType,
    },
    DecimalNegate(&'g DecimalType),
    Size,
    Field {
        field: RecordField,
        operand: ExpressionLocation,
        optional: bool,
        value_type: &'g ValueType,
    },
    Present,
    OptionValue,
    OptionSome {
        value_type: &'g ValueType,
        boolean: bool,
        integer: bool,
    },
    Attribute {
        field: &'g FieldRef,
        operand: ExpressionLocation,
        optional: bool,
        value_type: &'g ValueType,
    },
    Navigate {
        relationship: &'g DeclarationKey,
        near: filament_checked::node::EndSide,
        unique: bool,
        value_type: &'g ValueType,
    },
    Contains {
        item_boolean: bool,
        item_integer: bool,
    },
    BuildStart,
    BuildValue {
        boolean: bool,
        integer: bool,
    },
    BuildRecord {
        declaration: NodeKey,
        slots: Vec<RecordSlot<filament_checked::node::NodeId>>,
    },
    BuildTuple {
        declaration: NodeKey,
    },
    BuildUnion {
        declaration: NodeKey,
        member: usize,
    },
    BuildCollection {
        collection_type: &'g CollectionType,
    },
    TupleProject {
        declaration: NodeKey,
        position: usize,
    },
    Index,
    DropFirst,
    RemoveOne {
        item_boolean: bool,
        item_integer: bool,
    },
    Flatten {
        result_type: &'g ValueType,
    },
    ConvertCollection {
        target: &'g CollectionType,
    },
    UnionIsMember {
        declaration: &'g NodeKey,
        member: usize,
    },
    UnionPayload {
        declaration: &'g NodeKey,
        member: usize,
        position: usize,
        boolean: bool,
        integer: bool,
    },
    SequenceBound,
    SequenceStart,
    SequenceHasNext,
    SequenceAdvance,
    SequencePush {
        boolean: bool,
        integer: bool,
        source: &'g ExpressionLocation,
    },
    SequenceFinish {
        collection_type: &'g CollectionType,
    },
    ConvertDecimal {
        target: &'g DecimalType,
    },
    ConvertText {
        target: &'g ValueType,
        operation: &'static str,
    },
    /// Convert an equality operand using the checked equality's conversion.
    ConvertScalar {
        operand: &'g EqualityOperand,
        source_type: &'g ValueType,
        target_type: &'g ValueType,
        source_boolean: bool,
        source_integer: bool,
        integer_result: bool,
    },
    IterationStart {
        shape: IterationShape,
        value_type: &'g ValueType,
        source: Option<ExpressionLocation>,
        /// Every summand is the integer element itself.
        direct_integer_sum: bool,
        reduce: bool,
        has_identity: bool,
        identity_boolean: bool,
        identity_integer: bool,
    },
    IterationNext {
        element_boolean: bool,
        element_integer: bool,
        source: ExpressionLocation,
        binder: Slot,
        query_binder: bool,
    },
    IterationAccumulator {
        boolean: bool,
        integer: bool,
    },
    IterationAbsorb {
        shape: IterationShape,
        value_type: &'g ValueType,
        summand: Option<ExpressionLocation>,
        result_boolean: bool,
        result_integer: bool,
    },
    IterationFinish {
        shape: IterationShape,
        value_type: &'g ValueType,
        result_boolean: bool,
        result_integer: bool,
    },
    Negate,
    Divide {
        operator: IntegerDivisionOperator,
        selection: Option<AdmittedIntegerDivision>,
    },
    ExactDivide(&'g RationalDomain),
    Order {
        operator: OrderingOperator,
        kind: OrderedKind,
    },
    Coerce(&'g IntegerInterval),
    /// `=` or `!=` (the checked equality), over operands carried as
    /// Booleans (`true`) or Integers (`false`).
    Equality {
        checked: &'g CheckedEquality,
        left_boolean: bool,
        left_integer: bool,
        right_boolean: bool,
        right_integer: bool,
    },
    Not,
    /// Test whether a target reference is reachable from a source along a model field edge.
    Reaches(&'g FieldRef),
    /// A connective whose left operand did not decide it: its operands are
    /// the left word and the right word.
    Connective(Connective),
}

/// The checked plan of a fast-path operation: the kernel admits its operands
/// and result under the execution's bounds.
#[derive(Clone, Copy)]
pub struct NativeArithmetic {
    /// The admitted operation and register intervals.
    pub plan: NativeIntegerPlan,
    /// Whether the plan consumes one operand.
    pub unary: bool,
}

/// How a generated 64-bit operand is represented at a shim boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Repr {
    /// A Boolean or a checked bounded Integer in a machine register.
    Register,
    /// An index into the call-local exact value table.
    Handle,
}

/// One kernel operation of a translated function and where it is.
pub struct Operation<K> {
    /// The operation performed at this site.
    pub kind: K,
    /// The representation of each operand word.
    pub operands: [Repr; 2],
    /// The checked source location.
    pub location: ExpressionLocation,
    /// Where each register integer operand is read when it is a local or a
    /// literal: the interpreter admits the read value under the bounds at
    /// that node, so an operand over a limit is refused there and not at the
    /// operation.
    pub sites: [Option<ExpressionLocation>; 2],
}
