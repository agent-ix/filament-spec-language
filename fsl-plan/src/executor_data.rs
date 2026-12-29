// SPDX-License-Identifier: AGPL-3.0-or-later
//! Operation-specific immutable data used by the shared FSL executor.

use crate::Repr;
use filament_checked::integer_division::AdmittedIntegerDivision;
use filament_checked::key::DeclarationKey;
use filament_checked::node::{EndSide, NodeId, OrderedKind, RecordField, RecordSlot};
use filament_exact::{
    CardinalityBound, CollectionKind, CollectionType, DecimalType, EffectiveId, IntegerInterval,
    NodeKey, ValueType,
};
use filament_semantic_value::declaration::{CheckedEquality, EqualityOperand, FieldRef};
use filament_semantic_value::location::ExpressionLocation;
use fsl_eval::value::collections::Shape;

/// Operation metadata shared by a generated caller and the executor.
pub struct OperandMeta {
    /// How each encoded operand word is represented.
    pub operands: [Repr; 2],
    /// The location of the operation.
    pub location: ExpressionLocation,
    /// Source locations where the operands were read.
    pub sites: [Option<ExpressionLocation>; 2],
}

/// A typed operation payload paired with the metadata at its source site.
pub struct OperandRecord<T> {
    /// Operation-specific immutable data.
    pub data: T,
    /// Shared operand and source metadata.
    pub meta: OperandMeta,
}

/// Constant flags for a frame-argument operation.
pub struct FrameArgumentData {
    /// The argument is a Boolean.
    pub boolean: bool,
    /// The argument is an integer.
    pub integer: bool,
    /// The target parameter is a Boolean.
    pub target_boolean: bool,
    /// The target parameter is an integer.
    pub target_integer: bool,
    /// The argument's occurrences contribute to the live count.
    pub count_occurrence: bool,
}

/// Data for integer division.
pub struct DivideOperationData {
    /// The admitted division selection, if one exists.
    pub selection: Option<AdmittedIntegerDivision>,
}

/// Data for an ordering operation.
pub struct OrderOperationData {
    /// The checked ordering kind.
    pub kind: OrderedKind,
}

/// Data for checked equality.
pub struct EqualityOperationData<'p> {
    /// The checked equality conversion.
    pub checked: &'p CheckedEquality,
    /// Whether the left operand is a Boolean.
    pub left_boolean: bool,
    /// Whether the left operand is an integer.
    pub left_integer: bool,
    /// Whether the right operand is a Boolean.
    pub right_boolean: bool,
    /// Whether the right operand is an integer.
    pub right_integer: bool,
}

/// Data for population enumeration.
pub struct PopulationObjectsData<'p> {
    /// The checked population declaration.
    pub population: DeclarationKey,
    /// The checked value type.
    pub value_type: &'p ValueType,
}

/// Data for named-instance enumeration.
pub struct NamedAllInstancesData<'p> {
    /// The checked population declaration.
    pub population: DeclarationKey,
    /// The selected member identities.
    pub members: &'p [EffectiveId],
    /// The result collection kind.
    pub kind: CollectionKind,
    /// The target reference identity.
    pub target: &'p EffectiveId,
    /// The checked population bound.
    pub bound: Option<CardinalityBound>,
}

/// Element representation for sequence construction.
pub struct SequencePushData {
    /// The checked expression that produces each element.
    pub source: ExpressionLocation,
    /// The element is a Boolean.
    pub boolean: bool,
    /// The element is an integer.
    pub integer: bool,
}

/// Element representation for value construction.
pub struct BuildValueData {
    /// The value is a Boolean.
    pub boolean: bool,
    /// The value is an integer.
    pub integer: bool,
}

/// Data for union membership and payload access.
pub struct UnionMemberData<'p> {
    /// The checked union declaration.
    pub declaration: &'p NodeKey,
    /// The selected member index.
    pub member: usize,
}

/// Data for union payload access.
pub struct UnionPayloadData<'p> {
    /// The checked union declaration.
    pub declaration: &'p NodeKey,
    /// The selected member index.
    pub member: usize,
    /// The selected payload position.
    pub position: usize,
    /// The payload is a Boolean.
    pub boolean: bool,
    /// The payload is an integer.
    pub integer: bool,
}

/// Data for field access.
pub struct FieldData<'p> {
    /// The checked record field.
    pub field: RecordField,
    /// The checked expression that supplies the record.
    pub operand: ExpressionLocation,
    /// Whether the field is optional.
    pub optional: bool,
    /// The checked field value type.
    pub value_type: &'p ValueType,
}

/// Data for constructing an option value.
pub struct OptionSomeData<'p> {
    /// The checked option type.
    pub value_type: &'p ValueType,
    /// Whether the payload is carried as a Boolean word.
    pub boolean: bool,
    /// Whether the payload is carried as a bounded integer word.
    pub integer: bool,
}

/// Data for a model attribute read.
pub struct AttributeData<'p> {
    /// The checked field identity.
    pub field: &'p FieldRef,
    /// The checked expression that supplies the receiver.
    pub operand: ExpressionLocation,
    /// Whether the field read produces an optional value.
    pub optional: bool,
    /// The checked result type.
    pub value_type: &'p ValueType,
}

/// Data for relationship navigation.
pub struct NavigateData<'p> {
    /// The checked relationship identity.
    pub relationship: &'p DeclarationKey,
    /// The receiver end.
    pub near: EndSide,
    /// Whether the destination end is unique.
    pub unique: bool,
    /// The checked result type.
    pub value_type: &'p ValueType,
}

/// Operand representation for collection membership.
pub struct ContainsData {
    /// The item is a Boolean.
    pub item_boolean: bool,
    /// The item is an integer.
    pub item_integer: bool,
}

/// Data for tuple projection.
pub struct TupleProjectData {
    /// The checked tuple declaration.
    pub declaration: NodeKey,
    /// The selected element position.
    pub position: usize,
}

/// Data for record construction.
pub struct BuildRecordData<C = NodeId> {
    /// The checked record declaration.
    pub declaration: NodeKey,
    /// The slots in checked declaration order.
    pub slots: Vec<RecordSlot<C>>,
}

/// Data for tuple construction.
pub struct BuildTupleData {
    /// The checked tuple declaration.
    pub declaration: NodeKey,
}

/// Data for union construction.
pub struct BuildUnionData {
    /// The checked union declaration.
    pub declaration: NodeKey,
    /// The selected member index.
    pub member: usize,
}

/// Data for collection construction.
pub struct BuildCollectionData<'p> {
    /// The checked collection type.
    pub collection_type: &'p CollectionType,
}

/// Data for collection removal.
pub struct RemoveOneData {
    /// The item is a Boolean.
    pub item_boolean: bool,
    /// The item is an integer.
    pub item_integer: bool,
}

/// Data for flattening a collection.
pub struct FlattenData<'p> {
    /// The checked result type.
    pub result_type: &'p ValueType,
}

/// Data for collection conversion.
pub struct ConvertCollectionData<'p> {
    /// The checked target type.
    pub target: &'p CollectionType,
}

/// Data for decimal conversion.
pub struct ConvertDecimalData<'p> {
    /// The checked target type.
    pub target: &'p DecimalType,
}

/// Data for text conversion.
pub struct ConvertTextData<'p> {
    /// The checked target type.
    pub target: &'p ValueType,
    /// The original checked catalog identity.
    pub operation: &'static str,
}

/// Data for scalar conversion.
pub struct ConvertScalarData<'p> {
    /// The checked equality operand.
    pub operand: &'p EqualityOperand,
    /// The checked source type.
    pub source_type: &'p ValueType,
    /// The checked target type.
    pub target_type: &'p ValueType,
    /// The source is a Boolean.
    pub source_boolean: bool,
    /// The source is an integer.
    pub source_integer: bool,
    /// The result is an integer.
    pub integer_result: bool,
}

/// Data for reachability.
pub struct ReachesData<'p> {
    /// The checked field edge.
    pub edge: &'p FieldRef,
}

/// Data for integer coercion.
pub struct CoerceData<'p> {
    /// The checked target interval.
    pub target: &'p IntegerInterval,
}

/// Data for iteration initialization.
pub struct IterationStartData<'p> {
    /// The collection shape.
    pub shape: Shape,
    /// The checked element type.
    pub value_type: &'p ValueType,
    /// The expression that produced the iterated collection.
    pub source: Option<ExpressionLocation>,
    /// Whether the query is the direct integer-sum form.
    pub direct_integer_sum: bool,
    /// Whether the operation is a reduction.
    pub reduce: bool,
    /// Whether an identity is present.
    pub has_identity: bool,
    /// Whether the identity is a Boolean.
    pub identity_boolean: bool,
    /// Whether the identity is an integer.
    pub identity_integer: bool,
}

/// Data for iteration element access.
pub struct IterationNextData {
    /// The element is a Boolean.
    pub element_boolean: bool,
    /// The element is an integer.
    pub element_integer: bool,
    /// Source expression of the checked query or fold.
    pub source: ExpressionLocation,
    /// Checked local slot bound to this iteration's element.
    pub binder: usize,
    /// Query binders have FR-265 path provenance; fold binders do not.
    pub query_binder: bool,
}

/// Data for an iteration accumulator.
pub struct IterationAccumulatorData {
    /// The accumulator is a Boolean.
    pub boolean: bool,
    /// The accumulator is an integer.
    pub integer: bool,
}

/// Data for iteration absorption.
pub struct IterationAbsorbData<'p> {
    /// The collection shape.
    pub shape: Shape,
    /// The checked element type.
    pub value_type: &'p ValueType,
    /// The source location of a summand, when present.
    pub summand: Option<ExpressionLocation>,
    /// The result is a Boolean.
    pub result_boolean: bool,
    /// The result is an integer.
    pub result_integer: bool,
}

/// Data for iteration completion.
pub struct IterationFinishData<'p> {
    /// The collection shape.
    pub shape: Shape,
    /// The checked element type.
    pub value_type: &'p ValueType,
    /// The result is a Boolean.
    pub result_boolean: bool,
    /// The result is an integer.
    pub result_integer: bool,
}
