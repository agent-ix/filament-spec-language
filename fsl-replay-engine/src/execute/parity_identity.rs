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

use filament_exact::{Bounds, IntegerInterval, NodeKey, Origin, Stop, StorageBudget};
use fsl_foundation::bound::ProofBound;

use crate::scalar::OperandIdentity;
use fsl_package::{ObligationIdentity, ObligationIdentityError};
use fsl_replay_spine::spine::call_site::value_identity::IdentityEncodeError;
use ix_trace_rs::implements;

/// Why a parity identity was not built: the encoder's refusal, or a stop of
/// the caller's bounds while a refused key was rendered. The stop is the
/// caller's to carry; it is never an encoding refusal.
#[derive(Debug)]
pub enum ParityIdentityError {
    /// The encoder refused the preimage.
    Encode(IdentityEncodeError),
    /// The caller's bounds stopped.
    Stopped(Stop),
}

fn ordinal_of(origin: &Origin) -> Result<u32, IdentityEncodeError> {
    u32::try_from(origin.ordinal()).map_err(|_| IdentityEncodeError::IntegerBeyondEncoder {
        magnitude: i128::from(origin.ordinal()),
    })
}

/// A composite operand's harness bounds: one entry per domain key, ascending
/// by `DomainKey`'s structural order.
#[derive(Debug, Eq, PartialEq)]
pub struct BoundEntries(Vec<ProofBound>);

impl BoundEntries {
    /// The bounds in ascending key order, refusing a repeated key, which is
    /// rendered under the caller's bounds.
    pub fn new(
        mut entries: Vec<ProofBound>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ParityIdentityError> {
        entries.sort_by(|left, right| left.domain().cmp(right.domain()));
        if let Some(pair) = entries
            .windows(2)
            .find(|pair| pair[0].domain() == pair[1].domain())
        {
            let key = pair[0]
                .domain()
                .render(bounds, storage)
                .map_err(ParityIdentityError::Stopped)?;
            return Err(ParityIdentityError::Encode(
                IdentityEncodeError::DuplicateKey { key },
            ));
        }
        Ok(Self(entries))
    }

    /// The bounds, in ascending key order.
    pub fn entries(&self) -> &[ProofBound] {
        &self.0
    }
}

#[cfg(any(test, feature = "test-support"))]
impl BoundEntries {
    /// A checked fixture copy of these sorted proof bounds.
    ///
    /// ```no_run
    /// use fsl_replay_base::test_support::prelude::*;
    /// # let entries: fsl_replay_engine::execute::BoundEntries = todo!();
    /// let _copy = entries.fixture_copy();
    /// ```
    #[track_caller]
    pub fn fixture_copy(&self) -> Self {
        use fsl_replay_base::test_support::FixtureContext;

        let context = FixtureContext::new();
        let mut copied = Vec::new();
        copied
            .try_reserve_exact(self.0.len())
            .unwrap_or_else(|error| panic!("fixture bound entries reserve succeeds: {error}"));
        for entry in &self.0 {
            copied.push(
                entry
                    .checked_copy(context.bounds(), context.storage())
                    .unwrap_or_else(|stop| {
                        panic!("fixture proof bound copies within limits: {stop:?}")
                    }),
            );
        }
        Self(copied)
    }
}

/// What an operand ranges over (ADR-013 O-09's `domain`).
#[derive(Debug, Eq, PartialEq)]
pub enum Domain {
    /// A scalar operand's inclusive integer range; an inline literal's is
    /// the singleton `(value, value)`.
    Range(IntegerInterval),
    /// A composite operand's harness bounds.
    Bounds(BoundEntries),
}

/// One argument of the preimage: an operand's identity and domain.
#[derive(Debug, Eq, PartialEq)]
pub struct ParityArgument {
    /// How the operand is named.
    pub identity: OperandIdentity,
    /// What the operand ranges over.
    pub domain: Domain,
}

/// ADR-013 O-09's parity preimage.
#[derive(Debug, Eq, PartialEq)]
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
    entries: BoundEntries,
) -> Result<ObligationIdentity, IdentityEncodeError> {
    ObligationIdentity::process_provider(node.clone(), occurrence, entries.0).map_err(|error| {
        match error {
            // `BoundEntries::new` refused a repeated key with its rendering;
            // the entries moved into the encoder, which names none.
            ObligationIdentityError::DuplicateDomainKey => {
                IdentityEncodeError::DuplicateKey { key: String::new() }
            }
            ObligationIdentityError::ClaimOrdinalOutOfRange { .. } => {
                IdentityEncodeError::IntegerBeyondEncoder {
                    magnitude: i128::from(occurrence.ordinal()),
                }
            }
        }
    })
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
        let bounds = fsl_replay_spine::route::test_bounds();
        let exec = fsl_replay_spine::route::route_exec(&bounds);
        let bound = |path: Vec<u32>| {
            ProofBound::new(
                key(path),
                Some(DomainKind::Collection),
                FiniteBound::cardinality(1),
            )
            .unwrap()
        };
        let entries = BoundEntries::new(
            vec![bound(vec![2]), bound(vec![10]), bound(vec![0])],
            &bounds,
            exec.storage().budget(),
        )
        .unwrap();
        let order: Vec<_> = entries
            .entries()
            .iter()
            .map(|entry| entry.domain().clone())
            .collect();
        assert_eq!(order, [key(vec![0]), key(vec![2]), key(vec![10])]);
        assert!(matches!(
            BoundEntries::new(
                vec![bound(vec![1]), bound(vec![1])],
                &bounds,
                exec.storage().budget(),
            ),
            Err(ParityIdentityError::Encode(
                IdentityEncodeError::DuplicateKey { .. }
            ))
        ));
    }

    /// A parity claim's identity is its node, no model and its ordinal.
    #[trace("TC-904", "FR-357-AC-19")]
    #[test]
    fn a_parity_identity_is_the_structural_triple() {
        let bounds = fsl_replay_spine::route::test_bounds();
        let exec = fsl_replay_spine::route::route_exec(&bounds);
        let preimage = ParityPreimage {
            node: node(),
            occurrence: Origin::construct(
                filament_exact::Role::construct(
                    "expression".to_owned(),
                    &bounds,
                    exec.storage().budget(),
                )
                .expect("a fixture role"),
                3,
                &bounds,
                exec.storage().budget(),
            )
            .unwrap(),
            obligation_kind: "operator_parity".to_owned(),
            arguments: Vec::new(),
        };
        assert_eq!(
            parity_obligation(&preimage).unwrap(),
            ObligationIdentity::new(node(), None, 3)
        );
    }
}
