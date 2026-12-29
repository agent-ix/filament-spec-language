// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared semantic expression location, independent of a diagnostic source point.
use alloc::{string::String, vec::Vec};
use filament_canonical::FixedShape;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Declaration, OperationClauseKind,
};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
/// An expression location: its declaration and child-index path.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize, FixedShape)]
#[serde(deny_unknown_fields)]
pub struct ExpressionLocationWire {
    declaration: DeclarationWire,
    #[serde(with = "crate::scalar_wire::runtime_usize_list")]
    path: Vec<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize, FixedShape)]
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
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize, FixedShape)]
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

    /// Conservative retained metadata for reconstructing this location.
    #[must_use]
    pub fn retained_bytes(&self) -> usize {
        use core::mem::size_of;
        let owner_text = match &self.declaration {
            DeclarationWire::Body { function, .. }
            | DeclarationWire::Measure { function, .. } => function.len(),
            DeclarationWire::Expression => 0,
            DeclarationWire::TypeDeclaration { name } => name.len(),
            DeclarationWire::StateClause { clause, .. } => clause.len(),
            DeclarationWire::ProtocolAttempt { .. } => 0,
            DeclarationWire::ModelOperationClause { operation, .. } => operation.len(),
        };
        owner_text
            .saturating_add(size_of::<usize>().saturating_mul(self.path.len()))
            .saturating_add(size_of::<Self>())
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

    /// Check this spelling against a location supplied by the admitted package.
    ///
    /// The comparison borrows the already checked path. It does not build a
    /// new path or grant authority to a name or position from the wire.
    ///
    /// # Errors
    /// The caller's cancellation or deadline stop.
    #[implements("FR-1059-AC-4")]
    pub fn matches_checked(
        &self,
        checked: &Location,
        bounds: &filament_exact::Bounds,
    ) -> Result<bool, filament_exact::Stop> {
        bounds.poll()?;
        if self.path.len() != checked.depth() || !self.declaration.matches(&checked.origin) {
            return Ok(false);
        }
        for (candidate, (_, index)) in self.path.iter().rev().zip(checked.ancestry()) {
            bounds.poll()?;
            if *candidate != index {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl DeclarationWire {
    fn matches(&self, origin: &Declaration) -> bool {
        match (self, origin) {
            (
                Self::Body { function, index },
                Declaration::Body {
                    function: name,
                    index: position,
                },
            )
            | (
                Self::Measure { function, index },
                Declaration::Measure {
                    function: name,
                    index: position,
                },
            )
            | (
                Self::StateClause {
                    clause: function,
                    index,
                },
                Declaration::StateClause {
                    clause: name,
                    index: position,
                },
            ) => function == name && index == position,
            (Self::Expression, Declaration::Expression) => true,
            (Self::TypeDeclaration { name }, Declaration::TypeDeclaration { name: checked }) => {
                name == checked
            }
            (
                Self::ProtocolAttempt { protocol, attempt },
                Declaration::ProtocolAttempt {
                    protocol: checked_protocol,
                    attempt: checked_attempt,
                },
            ) => protocol == checked_protocol && attempt == checked_attempt,
            (
                Self::ModelOperationClause {
                    operation,
                    clause,
                    position,
                },
                Declaration::ModelOperationClause {
                    operation: name,
                    kind,
                    position: index,
                },
            ) => {
                operation == name
                    && OperationClauseKind::from(*clause) == *kind
                    && position == index
            }
            _ => false,
        }
    }
}

impl ExpressionLocationWire {
    /// Prepare the original semantic location under the caller's retained-byte admission.
    #[implements("FSpec-FR-331-AC-87", "FR-226-AC-13")]
    pub fn project<E>(
        location: &Location,
        before: &mut impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Self, crate::runtime_value_path_wire::PathProjectionError<E>> {
        use crate::value_wire::ValueWireError;
        let text = match &location.origin {
            Declaration::Body { function, .. } | Declaration::Measure { function, .. } => {
                function.len()
            }
            Declaration::TypeDeclaration { name } => name.len(),
            Declaration::StateClause { clause, .. } => clause.len(),
            Declaration::ModelOperationClause { operation, .. } => operation.len(),
            Declaration::Expression | Declaration::ProtocolAttempt { .. } => 0,
        };
        let bytes = location
            .depth()
            .checked_mul(core::mem::size_of::<usize>())
            .and_then(|n| n.checked_add(text))
            .and_then(|n| n.checked_add(core::mem::size_of::<Self>()))
            .ok_or(ValueWireError::PathAdmissionSizeOverflow)?;
        before(bytes).map_err(crate::runtime_value_path_wire::PathProjectionError::Admission)?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Bounds, Cancel, CancelCause, Stop};
    use ix_trace_rs::trace;

    #[trace("FR-1059-AC-4")]
    #[test]
    fn expression_location_spelling_checks_the_original_owner_and_path() {
        let owner = Declaration::Body {
            function: "check".into(),
            index: 1,
        };
        let location = Location::at(owner.clone(), &[2, 5, 3]);
        let candidate = ExpressionLocationWire::of(&location);
        let cancel = Cancel::new();
        let bounds = Bounds::new(crate::setting::default_value_limits(), cancel.clone());
        assert!(candidate.matches_checked(&location, &bounds).unwrap());
        assert!(!candidate
            .matches_checked(&Location::at(owner, &[3, 5, 2]), &bounds)
            .unwrap());
        let other = Declaration::Measure {
            function: "check".into(),
            index: 1,
        };
        assert!(!candidate
            .matches_checked(&Location::at(other, &[2, 5, 3]), &bounds)
            .unwrap());
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            candidate.matches_checked(&location, &bounds),
            Err(Stop::Cancelled {
                cause: CancelCause::Requested
            })
        ));
    }
}
