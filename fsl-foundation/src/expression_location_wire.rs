// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared semantic expression location, independent of a diagnostic source point.
use alloc::{string::String, vec::Vec};
use filament_canonical::{FixedShape, Node, NodeRef};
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

    /// Match a borrowed Canonical location against a location owned by the
    /// checked package, without building an owning wire value.
    pub fn matches_checked_node(
        node: NodeRef<'_>,
        checked: &Location,
        bounds: &filament_exact::Bounds,
    ) -> Result<bool, filament_exact::Stop> {
        bounds.poll()?;
        let Some(declaration) = node.get("declaration") else {
            return Ok(false);
        };
        let Some(path) = node.get("path") else {
            return Ok(false);
        };
        if !object_has_exact_fields(node, &["declaration", "path"])
            || !declaration_matches_node(declaration, &checked.origin)
        {
            return Ok(false);
        }
        let Node::Array(indices) = path.node() else {
            return Ok(false);
        };
        let path_len = indices.len();
        if path_len != checked.depth() {
            return Ok(false);
        }
        for (position, candidate) in indices.enumerate() {
            bounds.poll()?;
            let mut ancestry = checked.ancestry();
            let mut expected = None;
            for _ in 0..path_len - position {
                bounds.poll()?;
                expected = ancestry.next();
            }
            if node_usize(candidate) != expected.map(|(_, value)| value) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn declaration_matches_node(node: NodeRef<'_>, owner: &Declaration) -> bool {
    let Some(kind) = node.get("kind").and_then(node_string) else {
        return false;
    };
    use Declaration as D;
    match (kind, owner) {
        ("body", D::Body { function, index }) => {
            object_has_exact_fields(node, &["kind", "function", "index"])
                && node.get("function").and_then(node_string) == Some(function.as_str())
                && node.get("index").and_then(node_usize) == Some(*index)
        }
        ("measure", D::Measure { function, index }) => {
            object_has_exact_fields(node, &["kind", "function", "index"])
                && node.get("function").and_then(node_string) == Some(function.as_str())
                && node.get("index").and_then(node_usize) == Some(*index)
        }
        ("expression", D::Expression) => object_has_exact_fields(node, &["kind"]),
        ("type-declaration", D::TypeDeclaration { name }) => {
            object_has_exact_fields(node, &["kind", "name"])
                && node.get("name").and_then(node_string) == Some(name.as_str())
        }
        ("state-clause", D::StateClause { clause, index }) => {
            object_has_exact_fields(node, &["kind", "clause", "index"])
                && node.get("clause").and_then(node_string) == Some(clause)
                && node.get("index").and_then(node_usize) == Some(*index)
        }
        ("protocol-attempt", D::ProtocolAttempt { protocol, attempt }) => {
            object_has_exact_fields(node, &["kind", "protocol", "attempt"])
                && node.get("protocol").and_then(node_usize) == Some(*protocol)
                && node.get("attempt").and_then(node_usize) == Some(*attempt)
        }
        (
            "model-operation-clause",
            D::ModelOperationClause {
                operation,
                kind,
                position,
            },
        ) => {
            let clause = match kind {
                OperationClauseKind::Requires => "requires",
                OperationClauseKind::Ensures => "ensures",
            };
            object_has_exact_fields(node, &["kind", "operation", "clause", "position"])
                && node.get("operation").and_then(node_string) == Some(operation.as_str())
                && node.get("clause").and_then(node_string) == Some(clause)
                && node.get("position").and_then(node_usize) == Some(*position)
        }
        _ => false,
    }
}

fn object_has_exact_fields(node: NodeRef<'_>, expected: &[&str]) -> bool {
    let Node::Object(members) = node.node() else {
        return false;
    };
    members.len() == expected.len() && expected.iter().all(|name| node.get(name).is_some())
}

fn node_string(node: NodeRef<'_>) -> Option<&str> {
    match node.node() {
        Node::String(value) => Some(value),
        _ => None,
    }
}

fn node_usize(node: NodeRef<'_>) -> Option<usize> {
    match node.node() {
        Node::Number(number) => {
            let value = number.text().parse::<u64>().ok()?;
            (value <= 9_007_199_254_740_991)
                .then_some(())
                .and_then(|()| usize::try_from(value).ok())
        }
        Node::String(text) => {
            let value = parse_canonical_usize(text)?;
            (u64::try_from(value).ok()? > 9_007_199_254_740_991).then_some(value)
        }
        _ => None,
    }
}

fn parse_canonical_usize(value: &str) -> Option<usize> {
    if value.is_empty() || (value.len() > 1 && value.starts_with('0')) {
        return None;
    }
    value.bytes().try_fold(0_usize, |number, digit| {
        if !digit.is_ascii_digit() {
            return None;
        }
        number
            .checked_mul(10)?
            .checked_add(usize::from(digit - b'0'))
    })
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

    #[trace("FR-1059-AC-4")]
    #[test]
    fn borrowed_location_node_matches_only_a_checked_package_location() {
        let owner = Declaration::Body {
            function: "check".into(),
            index: 1,
        };
        let checked = Location::at(owner, &[2, 5, 3]);
        let candidate = ExpressionLocationWire::of(&checked);
        let mut bytes = Vec::new();
        let mut writer =
            filament_canonical::Writer::new(&mut bytes, filament_canonical::Limits::new(4096));
        writer.serialize(&candidate).unwrap();
        writer.finish().unwrap();
        let document = filament_canonical::read(&bytes, 4096).unwrap();
        let bounds = Bounds::new(crate::setting::default_value_limits(), Cancel::new());

        assert!(
            ExpressionLocationWire::matches_checked_node(document.root(), &checked, &bounds)
                .unwrap()
        );
        assert!(!ExpressionLocationWire::matches_checked_node(
            document.root(),
            &Location::at(
                Declaration::Body {
                    function: "check".into(),
                    index: 1,
                },
                &[3, 5, 2]
            ),
            &bounds
        )
        .unwrap());
    }
}
