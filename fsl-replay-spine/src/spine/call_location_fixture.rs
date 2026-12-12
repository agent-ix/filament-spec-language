// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored body location shared by call and clause-result tests.

use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};

pub(crate) fn location() -> ExpressionLocation {
    ExpressionLocation::root(ExpressionOwner::Body {
        function: "id".to_owned(),
        index: 2,
    })
}
