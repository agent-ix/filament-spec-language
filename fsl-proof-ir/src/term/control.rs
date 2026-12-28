// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked catalog's demand order for lazy control operations.

use filament_contract_model::CheckedApplicationOperation;

use crate::law::OperationId;

/// One selected arm, either an original operand or the law's decisive value.
#[derive(Clone, Copy)]
pub(super) enum Demand {
    Operand(usize),
    Boolean(bool),
}

/// The order is always true arm, then false arm. Operand zero is the selector.
#[derive(Clone, Copy)]
pub(super) struct Conditional {
    pub(super) arity: usize,
    pub(super) arms: [Demand; 2],
}

const LAZY: &[(OperationId, Conditional)] = &[
    (
        OperationId::ControlIf,
        Conditional {
            arity: 3,
            arms: [Demand::Operand(1), Demand::Operand(2)],
        },
    ),
    (
        OperationId::BooleanAnd,
        Conditional {
            arity: 2,
            arms: [Demand::Operand(1), Demand::Boolean(false)],
        },
    ),
    (
        OperationId::BooleanOr,
        Conditional {
            arity: 2,
            arms: [Demand::Boolean(true), Demand::Operand(1)],
        },
    ),
    (
        OperationId::BooleanImplies,
        Conditional {
            arity: 2,
            arms: [Demand::Operand(1), Demand::Boolean(true)],
        },
    ),
];

pub(super) fn conditional(operation: &CheckedApplicationOperation) -> Option<Conditional> {
    let operation = OperationId::from_identity(operation.read().ok()?.identity)?;
    LAZY.iter()
        .find(|(id, _)| *id == operation)
        .map(|(_, demand)| *demand)
}
