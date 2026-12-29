// SPDX-License-Identifier: AGPL-3.0-or-later
//! Owned operation tags and checked provenance in an AOT projection.

use filament_checked::node::{Arithmetic, Connective};
use filament_exact::Value;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_foundation::expression_location_wire::ExpressionLocationWire;
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::value_wire::{decode_element, encode_element, ValueWireContext};
use serde::{Deserialize, Serialize};

use crate::{KernelOp, Operation, Repr};

use super::ProjectionError;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct FrozenOperation {
    pub(super) operation: Kind,
    pub(super) operands: [Representation; 2],
    pub(super) location: ExpressionLocationWire,
    pub(super) sites: [Option<ExpressionLocationWire>; 2],
}

#[derive(Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub(super) enum Representation {
    Register,
    Handle,
}

impl From<Repr> for Representation {
    fn from(value: Repr) -> Self {
        match value {
            Repr::Register => Self::Register,
            Repr::Handle => Self::Handle,
        }
    }
}

impl From<Representation> for Repr {
    fn from(value: Representation) -> Self {
        match value {
            Representation::Register => Self::Register,
            Representation::Handle => Self::Handle,
        }
    }
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub(super) enum Kind {
    CheckNative,
    Literal {
        value: String,
    },
    MaterializeInteger,
    UnboxInteger,
    Add,
    Subtract,
    Multiply,
    Negate,
    Modulo,
    Divide,
    ExactDivide,
    Order,
    Rational,
    RationalNegate,
    Decimal,
    DecimalNegate,
    Not,
    And,
    Or,
    Implies,
    Size,
    Index,
    DropFirst,
    BuildStart,
    BuildValue {
        boolean: bool,
        integer: bool,
    },
    BuildRecord,
    BuildTuple,
    BuildUnion,
    BuildCollection,
    Present,
    OptionValue,
    OptionSome {
        boolean: bool,
        integer: bool,
    },
    Field {
        operand: ExpressionLocationWire,
    },
    TupleProject,
    UnionIsMember {
        #[serde(with = "fsl_foundation::scalar_wire::runtime_usize")]
        member: usize,
    },
    UnionPayload {
        #[serde(with = "fsl_foundation::scalar_wire::runtime_usize")]
        member: usize,
        #[serde(with = "fsl_foundation::scalar_wire::runtime_usize")]
        position: usize,
        boolean: bool,
        integer: bool,
    },
    Equality {
        left_boolean: bool,
        left_integer: bool,
        right_boolean: bool,
        right_integer: bool,
    },
    Contains {
        boolean: bool,
        integer: bool,
    },
    RemoveOne {
        boolean: bool,
        integer: bool,
    },
    Flatten,
    ConvertCollection,
    ConvertDecimal,
    ConvertText,
    ConvertScalar {
        boolean: bool,
        integer: bool,
        integer_result: bool,
    },
    Coerce,
    Reaches,
    SequenceBound,
    SequenceStart,
    SequenceHasNext,
    SequenceAdvance,
    SequencePush {
        boolean: bool,
        integer: bool,
        source: ExpressionLocationWire,
    },
    SequenceFinish,
    PopulationObjects,
    NamedAllInstances,
    IterationStart {
        source: Option<ExpressionLocationWire>,
        direct_integer_sum: bool,
        reduce: bool,
        has_identity: bool,
        boolean: bool,
        integer: bool,
    },
    IterationNext {
        boolean: bool,
        integer: bool,
        source: ExpressionLocationWire,
        #[serde(with = "fsl_foundation::scalar_wire::runtime_usize")]
        binder: usize,
        query_binder: bool,
    },
    IterationAccumulator {
        boolean: bool,
        integer: bool,
    },
    IterationAbsorb {
        summand: Option<ExpressionLocationWire>,
        boolean: bool,
        integer: bool,
    },
    IterationFinish {
        boolean: bool,
        integer: bool,
    },
}

impl FrozenOperation {
    pub(super) fn freeze(
        operation: Operation<KernelOp<'_>>,
        limits: &WireLimits<'_>,
    ) -> Result<Self, ProjectionError> {
        limits.bounds.poll()?;
        let Operation {
            kind,
            operands,
            location,
            sites,
        } = operation;
        let operation = match kind {
            KernelOp::CheckNative(_) => Kind::CheckNative,
            KernelOp::Literal(value) => Kind::Literal {
                value: encode_element(value, limits)?.get().to_owned(),
            },
            KernelOp::MaterializeInteger => Kind::MaterializeInteger,
            KernelOp::UnboxInteger => Kind::UnboxInteger,
            KernelOp::Arithmetic(Arithmetic::Add) => Kind::Add,
            KernelOp::Arithmetic(Arithmetic::Subtract) => Kind::Subtract,
            KernelOp::Arithmetic(Arithmetic::Multiply) => Kind::Multiply,
            KernelOp::Negate => Kind::Negate,
            KernelOp::Divide {
                operator: filament_checked::node::IntegerDivisionOperator::Mod,
                ..
            } => Kind::Modulo,
            KernelOp::Divide { .. } => Kind::Divide,
            KernelOp::ExactDivide(_) => Kind::ExactDivide,
            KernelOp::Order { .. } => Kind::Order,
            KernelOp::Rational { .. } => Kind::Rational,
            KernelOp::RationalNegate(_) => Kind::RationalNegate,
            KernelOp::Decimal { .. } => Kind::Decimal,
            KernelOp::DecimalNegate(_) => Kind::DecimalNegate,
            KernelOp::Not => Kind::Not,
            KernelOp::Connective(Connective::And) => Kind::And,
            KernelOp::Connective(Connective::Or) => Kind::Or,
            KernelOp::Connective(Connective::Implies) => Kind::Implies,
            KernelOp::Size => Kind::Size,
            KernelOp::Index => Kind::Index,
            KernelOp::DropFirst => Kind::DropFirst,
            KernelOp::BuildStart => Kind::BuildStart,
            KernelOp::BuildValue { boolean, integer } => Kind::BuildValue { boolean, integer },
            KernelOp::BuildRecord { .. } => Kind::BuildRecord,
            KernelOp::BuildTuple { .. } => Kind::BuildTuple,
            KernelOp::BuildUnion { .. } => Kind::BuildUnion,
            KernelOp::BuildCollection { .. } => Kind::BuildCollection,
            KernelOp::Present => Kind::Present,
            KernelOp::OptionValue => Kind::OptionValue,
            KernelOp::OptionSome {
                boolean, integer, ..
            } => Kind::OptionSome { boolean, integer },
            KernelOp::Field { operand, .. } => Kind::Field {
                operand: ExpressionLocationWire::of(&operand),
            },
            KernelOp::Attribute { .. } => return unsupported("attribute access", location),
            KernelOp::Navigate { .. } => return unsupported("relationship navigation", location),
            KernelOp::TupleProject { .. } => Kind::TupleProject,
            KernelOp::UnionIsMember { member, .. } => Kind::UnionIsMember { member },
            KernelOp::UnionPayload {
                member,
                position,
                boolean,
                integer,
                ..
            } => Kind::UnionPayload {
                member,
                position,
                boolean,
                integer,
            },
            KernelOp::Equality {
                left_boolean,
                left_integer,
                right_boolean,
                right_integer,
                ..
            } => Kind::Equality {
                left_boolean,
                left_integer,
                right_boolean,
                right_integer,
            },
            KernelOp::Contains {
                item_boolean,
                item_integer,
            } => Kind::Contains {
                boolean: item_boolean,
                integer: item_integer,
            },
            KernelOp::RemoveOne {
                item_boolean,
                item_integer,
            } => Kind::RemoveOne {
                boolean: item_boolean,
                integer: item_integer,
            },
            KernelOp::Flatten { .. } => Kind::Flatten,
            KernelOp::ConvertCollection { .. } => Kind::ConvertCollection,
            KernelOp::ConvertDecimal { .. } => Kind::ConvertDecimal,
            KernelOp::ConvertText { .. } => Kind::ConvertText,
            KernelOp::ConvertScalar {
                source_boolean,
                source_integer,
                integer_result,
                ..
            } => Kind::ConvertScalar {
                boolean: source_boolean,
                integer: source_integer,
                integer_result,
            },
            KernelOp::Coerce(_) => Kind::Coerce,
            KernelOp::Reaches(_) => Kind::Reaches,
            KernelOp::SequenceBound => Kind::SequenceBound,
            KernelOp::SequenceStart => Kind::SequenceStart,
            KernelOp::SequenceHasNext => Kind::SequenceHasNext,
            KernelOp::SequenceAdvance => Kind::SequenceAdvance,
            KernelOp::SequencePush {
                boolean,
                integer,
                source,
            } => Kind::SequencePush {
                boolean,
                integer,
                source: ExpressionLocationWire::of(source),
            },
            KernelOp::SequenceFinish { .. } => Kind::SequenceFinish,
            KernelOp::PopulationObjects { .. } => Kind::PopulationObjects,
            KernelOp::NamedAllInstances { .. } => Kind::NamedAllInstances,
            KernelOp::IterationStart {
                reduce,
                has_identity,
                identity_boolean,
                identity_integer,
                source,
                direct_integer_sum,
                ..
            } => Kind::IterationStart {
                source: source.as_ref().map(ExpressionLocationWire::of),
                direct_integer_sum,
                reduce,
                has_identity,
                boolean: identity_boolean,
                integer: identity_integer,
            },
            KernelOp::IterationNext {
                element_boolean,
                element_integer,
                source,
                binder,
                query_binder,
            } => Kind::IterationNext {
                boolean: element_boolean,
                integer: element_integer,
                source: ExpressionLocationWire::of(&source),
                binder,
                query_binder,
            },
            KernelOp::IterationAccumulator { boolean, integer } => {
                Kind::IterationAccumulator { boolean, integer }
            }
            KernelOp::IterationAbsorb {
                summand,
                result_boolean,
                result_integer,
                ..
            } => Kind::IterationAbsorb {
                summand: summand.as_ref().map(ExpressionLocationWire::of),
                boolean: result_boolean,
                integer: result_integer,
            },
            KernelOp::IterationFinish {
                result_boolean,
                result_integer,
                ..
            } => Kind::IterationFinish {
                boolean: result_boolean,
                integer: result_integer,
            },
        };
        Ok(Self {
            operation,
            operands: operands.map(Representation::from),
            location: ExpressionLocationWire::of(&location),
            sites: sites.map(|site| site.as_ref().map(ExpressionLocationWire::of)),
        })
    }
}

fn unsupported(
    construct: &'static str,
    location: filament_semantic_value::location::ExpressionLocation,
) -> Result<FrozenOperation, ProjectionError> {
    Err(ProjectionError::Unsupported {
        construct,
        location: Box::new(location),
    })
}

pub(super) fn decode_literal(
    literal: &str,
    types: &TypeEnvironment,
    limits: WireLimits<'_>,
) -> Result<Value, ProjectionError> {
    let bound = u64::try_from(literal.len())
        .map_err(|_| ProjectionError::Reference("literal byte count"))?;
    let document = filament_canonical::read(literal.as_bytes(), bound)
        .map_err(|_| ProjectionError::Reference("literal"))?;
    let value = decode_element(document.root(), ValueWireContext::new(types, limits))?;
    if encode_element(&value, &limits)?.get() != literal {
        return Err(ProjectionError::Binding);
    }
    Ok(value)
}
