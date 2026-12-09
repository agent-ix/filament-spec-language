// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete typed payload comparisons for the refusal variants in these fixtures.

use fsl_semantics::check::CheckCause;

pub(super) fn same(left: &CheckCause, right: &CheckCause) -> bool {
    match (left, right) {
        (CheckCause::IllTyped(left), CheckCause::IllTyped(right)) => left == right,
        (CheckCause::MissingName(left), CheckCause::MissingName(right)) => left == right,
        (CheckCause::Unproved(left), CheckCause::Unproved(right)) => left == right,
        (
            CheckCause::DefinitionCycle { edges: left },
            CheckCause::DefinitionCycle { edges: right },
        ) => left == right,
        (
            CheckCause::OperandTypeMismatch {
                operator: lo,
                left_type: ll,
                right_type: lr,
            },
            CheckCause::OperandTypeMismatch {
                operator: ro,
                left_type: rl,
                right_type: rr,
            },
        ) => lo == ro && ll == rl && lr == rr,
        (
            CheckCause::InvalidDispatchDeclaration(left),
            CheckCause::InvalidDispatchDeclaration(right),
        ) => left == right,
        (CheckCause::IeeeProfileNotAdmitted, CheckCause::IeeeProfileNotAdmitted) => true,
        (
            _,
            CheckCause::IllTyped(_)
            | CheckCause::MissingName(_)
            | CheckCause::Unproved(_)
            | CheckCause::DefinitionCycle { .. }
            | CheckCause::OperandTypeMismatch { .. }
            | CheckCause::InvalidDispatchDeclaration(_)
            | CheckCause::IeeeProfileNotAdmitted,
        ) => false,
        _ => {
            panic!("fixture cause comparison must explicitly cover the expected variant: {right:?}")
        }
    }
}

macro_rules! assert_cause_eq {
    ($left:expr, $right:expr $(,)?) => {{
        match (&$left, &$right) {
            (left, right) => assert!(cause_assertions::same(left, right), "actual {left:?}, expected {right:?}"),
        }
    }};
    ($left:expr, $right:expr, $($message:tt)+) => {{
        match (&$left, &$right) {
            (left, right) => assert!(cause_assertions::same(left, right), $($message)+),
        }
    }};
}
