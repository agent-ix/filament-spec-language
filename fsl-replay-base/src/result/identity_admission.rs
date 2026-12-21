// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-funded structural identity reads and borrowed effective-owner joins.

use crate::result::CauseCodecError;
use filament_canonical::{Document, Node, NodeRef, ReservationRequest};
use filament_contract_model::CheckedTraversalBudget;
use filament_exact::{Bounds, EffectiveId, Stop, StorageBudget, StorageLease};
use fsl_foundation::budget::OutputAdmission;
use ix_trace_rs::implements;

/// Bounds and live storage for a canonical read or a checked identity join.
#[doc(hidden)]
pub struct IdentityAdmission<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    held: StorageLease,
    denied: Option<Stop>,
}
impl<'a> IdentityAdmission<'a> {
    #[doc(hidden)]
    pub fn new(
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self {
            bounds,
            storage,
            held: storage.reserve(0)?,
            denied: None,
        })
    }
    fn remember(&mut self, result: Result<(), Stop>) -> Result<(), filament_canonical::ReservationDenied> {
        result.map_err(|stop| {
            self.denied.get_or_insert(stop);
            filament_canonical::ReservationDenied
        })
    }
    #[doc(hidden)]
    pub fn stopped(&mut self) -> Result<(), CauseCodecError> {
        match self.denied.take() {
            Some(stop) => Err(CauseCodecError::Stopped(stop)),
            None => Ok(()),
        }
    }
}
impl filament_canonical::Reservation for IdentityAdmission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        let result = self.bounds.poll().and_then(|()| {
            let requested = self.held.bytes().checked_add(filament_exact::length_amount(bytes)).ok_or(
                Stop::Physical(filament_exact::PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                }),
            )?;
            self.held.resize(requested)
        });
        self.remember(result)
    }
    fn request(
        &mut self,
        event: ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        if let ReservationRequest::Capacity { bytes } = event {
            return self.reserve(bytes);
        }
        self.remember(self.bounds.poll())
    }
}
impl CheckedTraversalBudget for IdentityAdmission<'_> {
    type Error = CauseCodecError;
    fn bounds(&self) -> &Bounds {
        self.bounds
    }
    fn storage(&self) -> &StorageBudget {
        self.storage
    }
}

/// Canonical identity storage and its read reservation.
pub(crate) struct IdentityDocument {
    document: Document,
    _held: StorageLease,
}

impl IdentityDocument {
    pub(crate) fn root(&self) -> NodeRef<'_> {
        self.document.root()
    }
}

#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn identity_document(
    text: &str,
    canonical: bool,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<IdentityDocument, CauseCodecError> {
    let bound =
        u64::try_from(text.len()).map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?;
    let mut admission = IdentityAdmission::new(bounds, storage)?;
    let document =
        filament_canonical::read_with_reservation(text.as_bytes(), bound, &mut admission);
    admission.stopped()?;
    let document = document?;
    if canonical {
        // This checks the input's required canonical spelling, not identity equality.
        struct Compare<'a> {
            input: &'a [u8],
            offset: usize,
            equal: bool,
        }
        impl filament_canonical::Sink for Compare<'_> {
            fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
                let end = self.offset.saturating_add(bytes.len());
                self.equal &= self.input.get(self.offset..end) == Some(bytes);
                self.offset = end;
                Ok(())
            }
        }
        let mut comparison = Compare {
            input: text.as_bytes(),
            offset: 0,
            equal: true,
        };
        let encoded = filament_canonical::encode_with_reservation(
            &mut comparison,
            &document,
            filament_canonical::Limits::new(bound),
            &mut admission,
        );
        admission.stopped()?;
        encoded?;
        if !comparison.equal || comparison.offset != text.len() {
            return Err(CauseCodecError::Value("canonical_identity"));
        }
    }
    Ok(IdentityDocument { document, _held: admission.held })
}

/// The existing owner-chain JSON grammar, decoded as borrowed components.
/// No EffectiveId or hidden owner-chain capacity is allocated by this join.
#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn effective_matches_node(
    node: NodeRef<'_>,
    native: &EffectiveId,
    owner: &mut OutputAdmission,
    bounds: &Bounds,
) -> Result<bool, CauseCodecError> {
    owner
        .admit_projected_nodes(1)
        .map_err(CauseCodecError::OutputAdmission)?;
    let Node::Array(parts) = node.node() else {
        return Err(CauseCodecError::Shape("type"));
    };
    if parts.len() == 0 {
        return Err(CauseCodecError::Shape("type"));
    }
    let mut equal = parts.len() == native.owner_chain().len();
    for (index, part) in parts.enumerate() {
        bounds.poll()?;
        let (package, node) = effective_component(part, owner)?;
        if let Some(original) = native.owner_chain().get(index) {
            equal &= package == original.package() && node == original.node();
        } else {
            equal = false;
        }
    }
    Ok(equal)
}

#[cfg(test)]
#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn effective_nodes_equal(
    left: NodeRef<'_>,
    right: NodeRef<'_>,
    owner: &mut OutputAdmission,
) -> Result<bool, CauseCodecError> {
    owner
        .admit_projected_nodes(2)
        .map_err(CauseCodecError::OutputAdmission)?;
    let (Node::Array(left), Node::Array(right)) = (left.node(), right.node()) else {
        return Err(CauseCodecError::Shape("type"));
    };
    if left.len() == 0 || right.len() == 0 {
        return Err(CauseCodecError::Shape("type"));
    }
    let mut equal = left.len() == right.len();
    let mut left = left;
    let mut right = right;
    loop {
        match (left.next(), right.next()) {
            (None, None) => break,
            (left, right) => {
                let left = left
                    .map(|node| effective_component(node, owner))
                    .transpose()?;
                let right = right
                    .map(|node| effective_component(node, owner))
                    .transpose()?;
                match (left, right) {
                    (Some((lp, ln)), Some((rp, rn))) => {
                        equal &= lp == rp && ln == rn;
                    }
                    _ => equal = false,
                }
            }
        }
    }
    Ok(equal)
}

#[implements("FSpec-FR-331-AC-87")]
fn effective_component<'d>(
    part: NodeRef<'d>,
    owner: &mut OutputAdmission,
) -> Result<(&'d str, &'d str), CauseCodecError> {
    owner
        .admit_projected_nodes(1)
        .map_err(CauseCodecError::OutputAdmission)?;
    let Node::Object(members) = part.node() else {
        return Err(CauseCodecError::Shape("type"));
    };
    if members.len() != 2 {
        return Err(CauseCodecError::Shape("type"));
    }
    let string = |name| match part.get(name).map(|node| node.node()) {
        Some(Node::String(text)) => Some(text),
        _ => None,
    };
    Ok((
        string("package").ok_or(CauseCodecError::Shape("type"))?,
        string("node").ok_or(CauseCodecError::Shape("type"))?,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn borrowed_effective_join_keeps_grammar_and_original_output_owner() {
        let (bounds, storage) = (
            crate::test_support::fixture_bounds(),
            crate::test_support::fixture_storage(),
        );
        let source = r#"[{"package":"p","node":"Root"},{"package":"p","node":"member"}]"#;
        let native = crate::id_text::effective_from_text(
            source,
            &crate::id_text::WireLimits::new(bounds, storage),
        )
        .unwrap()
        .unwrap();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100_000,
            output_bytes: 100_000,
        });
        let document = identity_document(source, &mut owner, false, bounds, storage).unwrap();
        assert!(effective_matches_node(document.root(), &native, &mut owner).unwrap());
        let before = owner.work_units();
        assert!(effective_nodes_equal(document.root(), document.root(), &mut owner).unwrap());
        assert!(owner.work_units() > before);
        let other =
            identity_document(
                r#"[{"package":"p","node":"Other"}]"#,
                &mut owner,
                false,
                bounds,
                storage,
            ).unwrap();
        assert!(!effective_matches_node(other.root(), &native, &mut owner).unwrap());
        let malformed = identity_document(
            r#"[{"package":"p","node":"Root","extra":0}]"#,
            &mut owner,
            false,
            bounds,
            storage,
        )
        .unwrap();
        assert!(matches!(
            effective_matches_node(malformed.root(), &native, &mut owner),
            Err(CauseCodecError::Shape("type"))
        ));
        let mut denied = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 100_000,
        });
        assert!(matches!(
            effective_matches_node(document.root(), &native, &mut denied),
            Err(CauseCodecError::OutputAdmission(
                OutputAdmissionFailure::Work {
                    limit: 0,
                    consumed: 0,
                    ..
                }
            ))
        ));
    }
}
