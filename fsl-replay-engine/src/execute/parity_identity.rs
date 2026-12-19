// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-357, FR-358, FR-479: the obligation identity of a parity claim, the
//! structural triple of the claim node, its owning model and the occurrence
//! ordinal. There is no preimage digest: the operands and their domains are
//! carried by the claim, not folded into its identity.
//!
//! An operator-parity claim and a composite equality claim share the input
//! shape: the application node and its occurrence key, the obligation kind
//! and one argument per operand position, each an operand identity and a
//! domain (a range for a scalar, harness bounds for a composite).

use filament_exact::{IntegerInterval, NodeKey, Origin};
use fsl_foundation::bound::ProofBound;

use fsl_replay_spine::spine::call_site::value_identity::IdentityEncodeError;
use crate::scalar::OperandIdentity;
use fsl_package::{ObligationIdentity, ObligationIdentityError};
use ix_trace_rs::implements;

fn ordinal_of(origin: &Origin) -> Result<u32, IdentityEncodeError> {
    u32::try_from(origin.ordinal()).map_err(|_| IdentityEncodeError::IntegerBeyondEncoder {
        magnitude: i128::from(origin.ordinal()),
    })
}

/// A composite operand's harness bounds: one entry per domain key, ascending
/// by `DomainKey`'s structural order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoundEntries(Vec<ProofBound>);

impl BoundEntries {
    /// The bounds in ascending key order, refusing a repeated key.
    pub fn new(mut bounds: Vec<ProofBound>) -> Result<Self, IdentityEncodeError> {
        bounds.sort_by(|left, right| left.domain().cmp(right.domain()));
        if let Some(pair) = bounds
            .windows(2)
            .find(|pair| pair[0].domain() == pair[1].domain())
        {
            return Err(IdentityEncodeError::DuplicateKey {
                key: pair[0].domain().to_string(),
            });
        }
        Ok(Self(bounds))
    }

    /// The bounds, in ascending key order.
    pub fn entries(&self) -> &[ProofBound] {
        &self.0
    }
}

/// What an operand ranges over (ADR-013 O-09's `domain`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Domain {
    /// A scalar operand's inclusive integer range; an inline literal's is
    /// the singleton `(value, value)`.
    Range(IntegerInterval),
    /// A composite operand's harness bounds.
    Bounds(BoundEntries),
}

/// One argument of the preimage: an operand's identity and domain.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParityArgument {
    /// How the operand is named.
    pub identity: OperandIdentity,
    /// What the operand ranges over.
    pub domain: Domain,
}

/// ADR-013 O-09's parity preimage.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParityPreimage {
    /// The application node.
    pub node: NodeKey,
    /// The application node's occurrence key.
    pub occurrence: Origin,
    /// The CG `ObligationKind` wire string.
    pub obligation_kind: String,
    /// One argument per operand position, in operand order.
    pub arguments: Vec<ParityArgument>,
}

/// The identity of a parity claim: its application node, no owning model and
/// the occurrence's ordinal. A refusal is an error, never an identity.
pub fn parity_obligation(
    preimage: &ParityPreimage,
) -> Result<ObligationIdentity, IdentityEncodeError> {
    Ok(ObligationIdentity::new(
        preimage.node.clone(),
        None,
        ordinal_of(&preimage.occurrence)?,
    ))
}

/// FR-290-AC-13: the obligation identity of a process-provider item: the
/// tuple of its declared domains (the item's bounds), the occurrence's node,
/// role and ordinal, and the `process-provider` subject kind. A process item
/// has no CG obligation (ADR-029 PV-4 ruling 3), so FSL mints it.
#[implements("FR-290-AC-13")]
#[doc(hidden)]
pub fn process_provider_obligation(
    node: &NodeKey,
    occurrence: &Origin,
    bounds: &BoundEntries,
) -> Result<ObligationIdentity, IdentityEncodeError> {
    ObligationIdentity::process_provider(node.clone(), occurrence, bounds.entries()).map_err(
        |error| match error {
            ObligationIdentityError::DuplicateDomainKey => IdentityEncodeError::DuplicateKey {
                key: bounds
                    .entries()
                    .windows(2)
                    .find(|pair| pair[0].domain() == pair[1].domain())
                    .map_or_else(String::new, |pair| pair[0].domain().to_string()),
            },
            ObligationIdentityError::ClaimOrdinalOutOfRange { .. } => {
                IdentityEncodeError::IntegerBeyondEncoder {
                    magnitude: i128::from(occurrence.ordinal()),
                }
            }
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_semantic_value::bound::DomainKey;
    use fsl_foundation::bound::DomainKind;
    use fsl_foundation::bound::FiniteBound;
    use ix_trace_rs::trace;

    fn node() -> NodeKey {
        fsl_replay_base::test_support::fixture_node(0x11)
    }

    fn key(path: Vec<u32>) -> DomainKey {
        DomainKey::Node { node: node(), path }
    }

    /// Harness bounds order by `DomainKey`'s structural order, and a repeated
    /// key refuses.
    #[trace("TC-904", "FR-357-AC-19")]
    #[test]
    fn bound_entries_order_structurally_and_refuse_a_repeat() {
        let bound = |path: Vec<u32>| {
            ProofBound::new(
                key(path),
                Some(DomainKind::Collection),
                FiniteBound::cardinality(1),
            )
            .unwrap()
        };
        let entries =
            BoundEntries::new(vec![bound(vec![2]), bound(vec![10]), bound(vec![0])]).unwrap();
        let order: Vec<_> = entries
            .entries()
            .iter()
            .map(|entry| entry.domain().clone())
            .collect();
        assert_eq!(order, [key(vec![0]), key(vec![2]), key(vec![10])]);
        assert!(matches!(
            BoundEntries::new(vec![bound(vec![1]), bound(vec![1])]),
            Err(IdentityEncodeError::DuplicateKey { .. })
        ));
    }

    /// A parity claim's identity is its node, no model and its ordinal.
    #[trace("TC-904", "FR-357-AC-19")]
    #[test]
    fn a_parity_identity_is_the_structural_triple() {
        let preimage = ParityPreimage {
            node: node(),
            occurrence: {
                let bounds = fsl_replay_spine::route::test_bounds();
                let exec = fsl_replay_spine::route::route_exec(&bounds);
                let role = filament_exact::Role::construct(
                    "expression".to_owned(),
                    exec.bounds(),
                    exec.storage().budget(),
                )
                .expect("role");
                Origin::construct(role, 3, exec.bounds(), exec.storage().budget())
                    .expect("origin")
            },
            obligation_kind: "operator_parity".to_owned(),
            arguments: Vec::new(),
        };
        assert_eq!(
            parity_obligation(&preimage).unwrap(),
            ObligationIdentity::new(node(), None, 3)
        );
    }
}
