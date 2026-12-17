// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared semantic expression location, independent of a diagnostic source point.
use alloc::{string::String, vec::Vec};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Declaration, OperationClauseKind,
};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
/// An expression location: its declaration and child-index path.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExpressionLocationWire {
    declaration: DeclarationWire,
    #[serde(with = "crate::scalar_wire::runtime_usize_list")]
    path: Vec<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
enum DeclarationWire {
    Body {
        function: String,
        #[serde(with = "crate::scalar_wire::runtime_usize")]
        index: usize,
    },
    Measure {
        function: String,
        #[serde(with = "crate::scalar_wire::runtime_usize")]
        index: usize,
    },
    Expression,
    TypeDeclaration {
        name: String,
    },
    StateClause {
        clause: String,
        #[serde(with = "crate::scalar_wire::runtime_usize")]
        index: usize,
    },
    ProtocolAttempt {
        #[serde(with = "crate::scalar_wire::runtime_usize")]
        protocol: usize,
        #[serde(with = "crate::scalar_wire::runtime_usize")]
        attempt: usize,
    },
    ModelOperationClause {
        operation: String,
        clause: OperationClauseWire,
        #[serde(with = "crate::scalar_wire::runtime_usize")]
        position: usize,
    },
}

/// Which list of a model operation a clause belongs to, as it is spelled on
/// the wire.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum OperationClauseWire {
    Requires,
    Ensures,
}

impl From<OperationClauseKind> for OperationClauseWire {
    fn from(kind: OperationClauseKind) -> Self {
        match kind {
            OperationClauseKind::Requires => Self::Requires,
            OperationClauseKind::Ensures => Self::Ensures,
        }
    }
}

impl From<OperationClauseWire> for OperationClauseKind {
    fn from(kind: OperationClauseWire) -> Self {
        match kind {
            OperationClauseWire::Requires => Self::Requires,
            OperationClauseWire::Ensures => Self::Ensures,
        }
    }
}

impl ExpressionLocationWire {
    /// Preserve the semantic owner and every child index.
    pub fn of(location: &Location) -> Self {
        Self {
            declaration: match &location.origin {
                Declaration::Body { function, index } => DeclarationWire::Body {
                    function: function.clone(),
                    index: *index,
                },
                Declaration::Measure { function, index } => DeclarationWire::Measure {
                    function: function.clone(),
                    index: *index,
                },
                Declaration::Expression => DeclarationWire::Expression,
                Declaration::TypeDeclaration { name } => {
                    DeclarationWire::TypeDeclaration { name: name.clone() }
                }
                Declaration::StateClause { clause, index } => DeclarationWire::StateClause {
                    clause: clause.clone(),
                    index: *index,
                },
                Declaration::ProtocolAttempt { protocol, attempt } => {
                    DeclarationWire::ProtocolAttempt {
                        protocol: *protocol,
                        attempt: *attempt,
                    }
                }
                Declaration::ModelOperationClause {
                    operation,
                    kind,
                    position,
                } => DeclarationWire::ModelOperationClause {
                    operation: operation.clone(),
                    clause: (*kind).into(),
                    position: *position,
                },
            },
            path: location.path(),
        }
    }

    /// Reconstruct the original semantic expression location.
    pub fn read(self) -> Location {
        Location::at(
            match self.declaration {
                DeclarationWire::Body { function, index } => Declaration::Body { function, index },
                DeclarationWire::Measure { function, index } => {
                    Declaration::Measure { function, index }
                }
                DeclarationWire::Expression => Declaration::Expression,
                DeclarationWire::TypeDeclaration { name } => Declaration::TypeDeclaration { name },
                DeclarationWire::StateClause { clause, index } => {
                    Declaration::StateClause { clause, index }
                }
                DeclarationWire::ProtocolAttempt { protocol, attempt } => {
                    Declaration::ProtocolAttempt { protocol, attempt }
                }
                DeclarationWire::ModelOperationClause {
                    operation,
                    clause,
                    position,
                } => Declaration::ModelOperationClause {
                    operation,
                    kind: clause.into(),
                    position,
                },
            },
            &self.path,
        )
    }
}

impl ExpressionLocationWire {
    /// Prepare the original semantic location under the same caller's funding hook.
    #[implements("FSpec-FR-331-AC-87", "FR-226-AC-13")]
    pub fn project<E>(
        location: &Location,
        before: &mut impl FnMut(filament_exact::ValueFundingRequest) -> Result<(), E>,
    ) -> Result<Self, crate::runtime_value_path_wire::PathProjectionError<E>> {
        use crate::value_wire::ValueWireError;
        use filament_exact::{ValueFundingError, ValueFundingRequest as Request};
        let text = match &location.origin {
            Declaration::Body { function, .. } | Declaration::Measure { function, .. } => {
                function.len()
            }
            Declaration::TypeDeclaration { name } => name.len(),
            Declaration::StateClause { clause, .. } => clause.len(),
            Declaration::ModelOperationClause { operation, .. } => operation.len(),
            Declaration::Expression | Declaration::ProtocolAttempt { .. } => 0,
        };
        let work = location
            .depth()
            .checked_add(text)
            .and_then(|n| n.checked_add(1))
            .and_then(|n| u64::try_from(n).ok())
            .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
        before(Request::Work { units: work }).map_err(ValueFundingError::Policy)?;
        let bytes = location
            .depth()
            .checked_mul(core::mem::size_of::<usize>())
            .and_then(|n| n.checked_add(text))
            .and_then(|n| n.checked_add(core::mem::size_of::<Self>()))
            .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
        before(Request::Reserve { bytes }).map_err(ValueFundingError::Policy)?;
        before(Request::InitializePayload {
            retention: filament_exact::ValueRetention::Kept,
            initialized_bytes: bytes,
        })
        .map_err(ValueFundingError::Policy)?;
        Ok(Self::of(location))
    }
    /// Owned location members retained by a strict transport read.
    pub fn retained_bytes(&self) -> u128 {
        let text = match &self.declaration {
            DeclarationWire::Body { function, .. } | DeclarationWire::Measure { function, .. } => {
                function.len()
            }
            DeclarationWire::TypeDeclaration { name } => name.len(),
            DeclarationWire::StateClause { clause, .. } => clause.len(),
            DeclarationWire::ModelOperationClause { operation, .. } => operation.len(),
            DeclarationWire::Expression | DeclarationWire::ProtocolAttempt { .. } => 0,
        };
        (core::mem::size_of::<Self>() as u128)
            + (self.path.len() as u128) * (core::mem::size_of::<usize>() as u128)
            + (text as u128)
    }
}
