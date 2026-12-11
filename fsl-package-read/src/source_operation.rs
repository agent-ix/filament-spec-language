// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared package-route data for selected source-operation clauses.

use alloc::string::String;
use ix_trace_rs::implements;

/// An authored source operation contract clause selected by its checked
/// operation anchor, never by a synthesized function name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SourceOperationClause {
    /// The operation's precondition clause function.
    Precondition {
        /// Authored clause identity in this operation's checked declaration.
        name: String,
    },
    /// The operation's postcondition clause function.
    Postcondition {
        /// Authored clause identity in this operation's checked declaration.
        name: String,
    },
}

impl SourceOperationClause {
    const fn declaration_kind(&self) -> &'static str {
        match self {
            Self::Precondition { .. } => "precondition",
            Self::Postcondition { .. } => "postcondition",
        }
    }

    fn authored_name(&self) -> &str {
        match self {
            Self::Precondition { name } | Self::Postcondition { name } => name,
        }
    }

    /// Whether `declaration`, a clause function's FR-569 declaration name
    /// `[<type>, <operation>, <kind>, <label>]`, declares this clause of the
    /// operation `operation_name` of the source type `type_name`.
    #[ix_trace_rs::string_edge]
    #[implements("FR-531-AC-40")]
    pub(crate) fn is_declared_by<'a>(
        &self,
        type_name: &str,
        operation_name: &str,
        declaration: impl IntoIterator<Item = &'a str>,
    ) -> bool {
        declaration.into_iter().eq([
            type_name,
            operation_name,
            self.declaration_kind(),
            self.authored_name(),
        ])
    }
}
