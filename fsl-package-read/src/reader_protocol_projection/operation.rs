// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact checked application identities shared by projection and witness preparation.
//! The test inventory expands from the same arms that select evaluator operations.

use super::{
    Arithmetic, ArithmeticOperator, Connective, EqualityOperator, IntegerDivisionOperator,
    OrderedKind, OrderingOperator,
};
use filament_exact::IeeeWidth;
use ix_trace_rs::implements;

pub(crate) enum Operation {
    Let,
    Call,
    Boolean(Connective),
    Not,
    If,
    Case,
    IntegerNegate,
    IntegerDivide(IntegerDivisionOperator),
    Integer(Arithmetic),
    RationalDivide,
    Rational(ArithmeticOperator),
    RationalNegate,
    Decimal(ArithmeticOperator),
    DecimalNegate,
    Pre,
    ClockReference,
    Present,
    OptionValue,
    BytesLength,
    BytesConcat,
    Size,
    Contains,
    Index,
    Seq,
    CollectionConvert,
    Flatten,
    DropFirst,
    RemoveOne,
    AllInstances,
    Lookup,
    Dereference,
    Convert,
    Quantity(ArithmeticOperator),
    Power,
    Narrow,
    QuantityConvert,
    Order(OrderedKind, OrderingOperator),
    Equality(Family, EqualityOperator),
    IeeeCompare(Comparison),
    IeeeNegate(IeeeWidth),
    Ieee(IeeeWidth, ArithmeticOperator),
    Sqrt(IeeeWidth),
    Record,
    Tuple,
    StepIdentity,
    Scalar(Scalar),
    Collection(Collection),
    Model(Model),
}

pub(crate) enum Family {
    Ordinary,
    Text,
    Quantity,
}
pub(crate) enum Comparison {
    Numeric,
    Total,
    Bits,
}
pub(crate) enum Model {
    Navigate,
    Reaches,
    ReachesField,
    DispatchCall,
    ReferenceUpcast,
    History,
}
pub(crate) enum Collection {
    Sequence,
    Set,
    Bag,
    OrderedSet,
    Only,
    FlatMap,
    Fold,
    Reduce,
    Slots,
    Map,
    Filter,
    Forall,
    Exists,
    Count,
    Sum,
}
pub(crate) enum Scalar {
    TextSize,
    Parse(TextSource, Target),
    Round,
    RationalNarrow,
    ToRational,
    Fma(IeeeWidth),
    NegateQuantity,
    Scale,
    ScaleDivide,
}
pub(crate) enum TextSource {
    Text,
    String,
}
pub(crate) enum Target {
    Integer,
    Decimal,
    Rational,
    Float(IeeeWidth),
    Quantity,
}

macro_rules! operations {
    ($($name:literal => $operation:expr,)+) => {
        #[ix_trace_rs::string_edge]
        fn classify(identity: &str) -> Option<Operation> {
            Some(match identity {
                $(concat!("filament.op.", $name) => $operation,)+
                _ => return None,
            })
        }

        /// Exact identities backed by the reader's application dispatch.
        #[cfg(feature = "test-support")]
        #[doc(hidden)]
        pub fn projected_operation_identities() -> &'static [&'static str] {
            &[$(concat!("filament.op.", $name)),+]
        }
    }
}

#[implements("FR-390-AC-41")]
pub(crate) fn resolve(identity: &str) -> Option<Operation> {
    classify(identity)
}

/// Resolve an admitted direct call application to its local function node.
#[must_use]
pub fn checked_local_call_target<'p>(
    package: &'p filament_contract_model::CheckedPackageV2,
    application: &filament_contract_model::CheckedNodeId,
) -> Option<&'p filament_contract_model::CheckedNodeId> {
    use filament_contract_model::{CheckedNodeKind, CheckedTerm, FunctionForm};

    let CheckedTerm::Application {
        operation,
        arguments,
        ..
    } = package.term(application)?
    else {
        return None;
    };
    if !matches!(
        operation.identity().and_then(resolve),
        Some(Operation::Call)
    ) {
        return None;
    }
    let CheckedTerm::Reference { target } = arguments.first()? else {
        return None;
    };
    matches!(
        package.node_kind(target),
        Some(CheckedNodeKind::Function(
            FunctionForm::PureFunction | FunctionForm::Predicate
        ))
    )
    .then_some(target)
}

/// Dispatch references live outside the application term. Projection and
/// witness preflight must visit the same candidate bodies and guards.
#[implements("FR-390-AC-41", "FR-390-AC-67")]
pub(super) fn dispatch_targets(
    table: &filament_contract_model::CheckedDispatchCandidateTable,
) -> impl Iterator<Item = &filament_contract_model::CheckedNodeId> {
    table.candidates.iter().flat_map(|candidate| {
        std::iter::once(&candidate.operation_body).chain(candidate.effective_precondition.iter())
    })
}

/// A dereference is absorbed by its enclosing field read.
pub(super) fn is_dereference(
    operation: &filament_contract_model::CheckedApplicationOperation,
) -> bool {
    matches!(
        operation.identity().and_then(resolve),
        Some(Operation::Dereference)
    )
}

/// Whether the production reader resolves this exact catalog identity.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn projects_operation(identity: &str) -> bool {
    resolve(identity).is_some()
}

use ArithmeticOperator::{Add, Divide, Multiply, Subtract};
use EqualityOperator::{Equal, NotEqual};
use Family::{Ordinary, Quantity, Text};
use IeeeWidth::{Binary32, Binary64};
use Operation as Op;
use OrderedKind::{Decimals, Enums, Integers, Quantities, Rationals, Texts};
use OrderingOperator::{Greater, GreaterOrEqual, Less, LessOrEqual};

operations! {
    "control.let" => Op::Let,
    "control.case" => Op::Case,
    "control.if" => Op::If,
    "function.call" => Op::Call,
    "boolean.and" => Op::Boolean(Connective::And),
    "boolean.or" => Op::Boolean(Connective::Or),
    "boolean.implies" => Op::Boolean(Connective::Implies),
    "boolean.not" => Op::Not,
    "integer.negate" => Op::IntegerNegate,
    "integer.div" => Op::IntegerDivide(IntegerDivisionOperator::Div),
    "integer.mod" => Op::IntegerDivide(IntegerDivisionOperator::Mod),
    "integer.rem" => Op::IntegerDivide(IntegerDivisionOperator::Rem),
    "integer.add" => Op::Integer(Arithmetic::Add),
    "integer.sub" => Op::Integer(Arithmetic::Subtract),
    "integer.mul" => Op::Integer(Arithmetic::Multiply),
    "rational.div" => Op::RationalDivide,
    "rational.add" => Op::Rational(Add),
    "rational.sub" => Op::Rational(Subtract),
    "rational.mul" => Op::Rational(Multiply),
    "rational.negate" => Op::RationalNegate,
    "decimal.add" => Op::Decimal(Add),
    "decimal.sub" => Op::Decimal(Subtract),
    "decimal.mul" => Op::Decimal(Multiply),
    "decimal.div" => Op::Decimal(Divide),
    "decimal.negate" => Op::DecimalNegate,
    "state.pre" => Op::Pre,
    "clock_reference.ref" => Op::ClockReference,
    "option.present" => Op::Present,
    "option.value" => Op::OptionValue,
    "bytes.length" => Op::BytesLength,
    "bytes.concat" => Op::BytesConcat,
    "collection.size" => Op::Size,
    "collection.contains" => Op::Contains,
    "collection.index" => Op::Index,
    "collection.seq" => Op::Seq,
    "collection.convert" => Op::CollectionConvert,
    "collection.flatten" => Op::Flatten,
    "collection.sequence.drop_first" => Op::DropFirst,
    "collection.ordered_set.drop_first" => Op::DropFirst,
    "collection.remove_one" => Op::RemoveOne,
    "collection.sequence" => Op::Collection(Collection::Sequence),
    "collection.set" => Op::Collection(Collection::Set),
    "collection.bag" => Op::Collection(Collection::Bag),
    "collection.ordered_set" => Op::Collection(Collection::OrderedSet),
    "collection.only" => Op::Collection(Collection::Only),
    "collection.flat_map" => Op::Collection(Collection::FlatMap),
    "collection.fold" => Op::Collection(Collection::Fold),
    "collection.reduce" => Op::Collection(Collection::Reduce),
    "option.slots" => Op::Collection(Collection::Slots),
    "collection.map" => Op::Collection(Collection::Map),
    "collection.filter" => Op::Collection(Collection::Filter),
    "collection.forall" => Op::Collection(Collection::Forall),
    "collection.exists" => Op::Collection(Collection::Exists),
    "collection.count" => Op::Collection(Collection::Count),
    "collection.sum.carried_quantity" => Op::Collection(Collection::Sum),
    "collection.sum.decimal" => Op::Collection(Collection::Sum),
    "collection.sum.float32" => Op::Collection(Collection::Sum),
    "collection.sum.float64" => Op::Collection(Collection::Sum),
    "collection.sum.integer" => Op::Collection(Collection::Sum),
    "collection.sum.quantity" => Op::Collection(Collection::Sum),
    "collection.sum.rational" => Op::Collection(Collection::Sum),
    "model.all_instances" => Op::AllInstances,
    "model.lookup" => Op::Lookup,
    "model.deref" => Op::Dereference,
    "model.navigate" => Op::Model(Model::Navigate),
    "model.reaches" => Op::Model(Model::Reaches),
    "model.reaches_field" => Op::Model(Model::ReachesField),
    "model.dispatch_call" => Op::Model(Model::DispatchCall),
    "reference.upcast" => Op::Model(Model::ReferenceUpcast),
    "refinement.history" => Op::Model(Model::History),
    "numeric.convert" => Op::Convert,
    "ieee.from_exact" => Op::Convert,
    "ieee.to_float32" => Op::Convert,
    "ieee.to_float64" => Op::Convert,
    "quantity.add" => Op::Quantity(Add),
    "quantity.sub" => Op::Quantity(Subtract),
    "quantity.mul" => Op::Quantity(Multiply),
    "quantity.div" => Op::Quantity(Divide),
    "quantity.pow" => Op::Power,
    "numeric.narrow" => Op::Narrow,
    "quantity.convert" => Op::QuantityConvert,
    "integer.lt" => Op::Order(Integers, Less),
    "integer.le" => Op::Order(Integers, LessOrEqual),
    "integer.gt" => Op::Order(Integers, Greater),
    "integer.ge" => Op::Order(Integers, GreaterOrEqual),
    "rational.lt" => Op::Order(Rationals, Less),
    "rational.le" => Op::Order(Rationals, LessOrEqual),
    "rational.gt" => Op::Order(Rationals, Greater),
    "rational.ge" => Op::Order(Rationals, GreaterOrEqual),
    "decimal.lt" => Op::Order(Decimals, Less),
    "decimal.le" => Op::Order(Decimals, LessOrEqual),
    "decimal.gt" => Op::Order(Decimals, Greater),
    "decimal.ge" => Op::Order(Decimals, GreaterOrEqual),
    "enum.lt" => Op::Order(Enums, Less),
    "enum.le" => Op::Order(Enums, LessOrEqual),
    "enum.gt" => Op::Order(Enums, Greater),
    "enum.ge" => Op::Order(Enums, GreaterOrEqual),
    "text.lt" => Op::Order(Texts, Less),
    "text.le" => Op::Order(Texts, LessOrEqual),
    "text.gt" => Op::Order(Texts, Greater),
    "text.ge" => Op::Order(Texts, GreaterOrEqual),
    "quantity.lt" => Op::Order(Quantities, Less),
    "quantity.le" => Op::Order(Quantities, LessOrEqual),
    "quantity.gt" => Op::Order(Quantities, Greater),
    "quantity.ge" => Op::Order(Quantities, GreaterOrEqual),
    "string.eq" => Op::Equality(Ordinary, Equal),
    "string.ne" => Op::Equality(Ordinary, NotEqual),
    "bytes.eq" => Op::Equality(Ordinary, Equal),
    "bytes.ne" => Op::Equality(Ordinary, NotEqual),
    "json_object.eq" => Op::Equality(Ordinary, Equal),
    "json_object.ne" => Op::Equality(Ordinary, NotEqual),
    "uuid.eq" => Op::Equality(Ordinary, Equal),
    "uuid.ne" => Op::Equality(Ordinary, NotEqual),
    "timestamp.eq" => Op::Equality(Ordinary, Equal),
    "timestamp.ne" => Op::Equality(Ordinary, NotEqual),
    "boolean.eq" => Op::Equality(Ordinary, Equal),
    "boolean.ne" => Op::Equality(Ordinary, NotEqual),
    "integer.eq" => Op::Equality(Ordinary, Equal),
    "integer.ne" => Op::Equality(Ordinary, NotEqual),
    "rational.eq" => Op::Equality(Ordinary, Equal),
    "rational.ne" => Op::Equality(Ordinary, NotEqual),
    "decimal.eq" => Op::Equality(Ordinary, Equal),
    "decimal.ne" => Op::Equality(Ordinary, NotEqual),
    "enum.eq" => Op::Equality(Ordinary, Equal),
    "enum.ne" => Op::Equality(Ordinary, NotEqual),
    "quantity.eq" => Op::Equality(Quantity, Equal),
    "quantity.ne" => Op::Equality(Quantity, NotEqual),
    "reference.eq" => Op::Equality(Ordinary, Equal),
    "reference.ne" => Op::Equality(Ordinary, NotEqual),
    "step_identity.eq" => Op::Equality(Ordinary, Equal),
    "step_identity.ne" => Op::Equality(Ordinary, NotEqual),
    "clock_reference.eq" => Op::Equality(Ordinary, Equal),
    "clock_reference.ne" => Op::Equality(Ordinary, NotEqual),
    "structural.eq" => Op::Equality(Ordinary, Equal),
    "structural.ne" => Op::Equality(Ordinary, NotEqual),
    "text.eq" => Op::Equality(Text, Equal),
    "text.ne" => Op::Equality(Text, NotEqual),
    "ieee.numeric_equal" => Op::IeeeCompare(Comparison::Numeric),
    "ieee.total_order" => Op::IeeeCompare(Comparison::Total),
    "ieee.bit_identical" => Op::IeeeCompare(Comparison::Bits),
    "ieee.float32.negate" => Op::IeeeNegate(Binary32),
    "ieee.float64.negate" => Op::IeeeNegate(Binary64),
    "ieee.float32.add" => Op::Ieee(Binary32, Add),
    "ieee.float32.sub" => Op::Ieee(Binary32, Subtract),
    "ieee.float32.mul" => Op::Ieee(Binary32, Multiply),
    "ieee.float32.div" => Op::Ieee(Binary32, Divide),
    "ieee.float64.add" => Op::Ieee(Binary64, Add),
    "ieee.float64.sub" => Op::Ieee(Binary64, Subtract),
    "ieee.float64.mul" => Op::Ieee(Binary64, Multiply),
    "ieee.float64.div" => Op::Ieee(Binary64, Divide),
    "ieee.float32.sqrt" => Op::Sqrt(Binary32),
    "ieee.float64.sqrt" => Op::Sqrt(Binary64),
    "record.project" => Op::Record,
    "tuple.project" => Op::Tuple,
    "step_identity.project" => Op::StepIdentity,
    "text.size" => Op::Scalar(Scalar::TextSize),
    "text.to_integer" => Op::Scalar(Scalar::Parse(TextSource::Text, Target::Integer)),
    "text.to_decimal" => Op::Scalar(Scalar::Parse(TextSource::Text, Target::Decimal)),
    "text.to_float32" => Op::Scalar(Scalar::Parse(TextSource::Text, Target::Float(Binary32))),
    "text.to_float64" => Op::Scalar(Scalar::Parse(TextSource::Text, Target::Float(Binary64))),
    "text.to_rational" => Op::Scalar(Scalar::Parse(TextSource::Text, Target::Rational)),
    "text.to_quantity" => Op::Scalar(Scalar::Parse(TextSource::Text, Target::Quantity)),
    "string.to_integer" => Op::Scalar(Scalar::Parse(TextSource::String, Target::Integer)),
    "string.to_decimal" => Op::Scalar(Scalar::Parse(TextSource::String, Target::Decimal)),
    "string.to_float32" => Op::Scalar(Scalar::Parse(TextSource::String, Target::Float(Binary32))),
    "string.to_float64" => Op::Scalar(Scalar::Parse(TextSource::String, Target::Float(Binary64))),
    "string.to_rational" => Op::Scalar(Scalar::Parse(TextSource::String, Target::Rational)),
    "string.to_quantity" => Op::Scalar(Scalar::Parse(TextSource::String, Target::Quantity)),
    "numeric.convert_rounding" => Op::Scalar(Scalar::Round),
    "rational.narrow" => Op::Scalar(Scalar::RationalNarrow),
    "ieee.to_rational" => Op::Scalar(Scalar::ToRational),
    "ieee.float32.fma" => Op::Scalar(Scalar::Fma(Binary32)),
    "ieee.float64.fma" => Op::Scalar(Scalar::Fma(Binary64)),
    "quantity.negate" => Op::Scalar(Scalar::NegateQuantity),
    "quantity.scale" => Op::Scalar(Scalar::Scale),
    "quantity.scale_div" => Op::Scalar(Scalar::ScaleDivide),
}
