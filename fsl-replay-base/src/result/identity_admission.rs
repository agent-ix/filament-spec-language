// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-funded structural identity reads and borrowed effective-owner joins.

use crate::result::CauseCodecError;
use filament_canonical::{Document, Node, NodeRef, ReservationRequest};
use filament_contract_model::{CheckedTraversalBudget, CheckedTraversalCharge};
use filament_exact::{EffectiveId, IntegerDecimalBudget};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use ix_trace_rs::implements;

#[doc(hidden)]
pub struct IdentityAdmission<'a> {
    pub(crate) owner: &'a mut OutputAdmission,
    denied: Option<OutputAdmissionFailure>,
}
impl<'a> IdentityAdmission<'a> {
    #[doc(hidden)]
    pub fn new(owner: &'a mut OutputAdmission) -> Self {
        Self {
            owner,
            denied: None,
        }
    }
    fn remember(&mut self, result: Result<(), OutputAdmissionFailure>) -> Result<(), ()> {
        result.map_err(|error| {
            self.denied = Some(error);
        })
    }
    #[doc(hidden)]
    pub fn stopped(&mut self) -> Result<(), CauseCodecError> {
        match self.denied.take() {
            Some(error) => Err(CauseCodecError::OutputAdmission(error)),
            None => Ok(()),
        }
    }
}
impl filament_canonical::Reservation for IdentityAdmission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        let result = self.owner.admit_output_materialization(bytes);
        self.remember(result)
            .map_err(|()| filament_canonical::ReservationDenied)
    }
    fn request(
        &mut self,
        event: ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        let result = match event {
            ReservationRequest::Work { units, .. } => self
                .owner
                .admit_work(u64::try_from(units).unwrap_or(u64::MAX)),
            ReservationRequest::Initialized { bytes, .. }
            | ReservationRequest::Capacity { bytes } => {
                self.owner.admit_output_materialization(bytes)
            }
            _ => return Err(filament_canonical::ReservationDenied),
        };
        self.remember(result)
            .map_err(|()| filament_canonical::ReservationDenied)
    }
}
impl CheckedTraversalBudget for IdentityAdmission<'_> {
    type Error = CauseCodecError;
    fn charge(&mut self, event: CheckedTraversalCharge) -> Result<(), Self::Error> {
        match event {
            CheckedTraversalCharge::Work { units, .. } => self.owner.admit_work(
                u64::try_from(units).map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?,
            ),
            CheckedTraversalCharge::Storage { footprint, .. } => {
                self.owner.admit_output_materialization(
                    usize::try_from(footprint.owned_bytes)
                        .map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?,
                )
            }
            CheckedTraversalCharge::AllocationReservation { bytes, .. } => {
                self.owner.admit_output_materialization(bytes)
            }
        }
        .map_err(CauseCodecError::OutputAdmission)
    }
}
impl filament_exact::Reservation for IdentityAdmission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        let result = self.owner.admit_output_materialization(bytes);
        self.remember(result)
            .map_err(|()| filament_exact::ReservationDenied)
    }
    #[implements("FSpec-FR-331-AC-87")]
    fn mechanical_work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        let result = self.owner.admit_work(units);
        self.remember(result)
            .map_err(|()| filament_exact::ReservationDenied)
    }
    #[implements("FSpec-FR-331-AC-87")]
    fn initialize_integer(
        &mut self,
        previous_limbs32: usize,
        initialized_limbs32: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        let result = self.owner.admit_value_funding(
            filament_exact::ValueFundingRequest::InitializeInteger {
                previous_limbs32,
                initialized_limbs32,
            },
        );
        self.remember(result)
            .map_err(|()| filament_exact::ReservationDenied)
    }
    #[implements("FR-226-AC-13")]
    fn initialize_payload(
        &mut self,
        retention: filament_exact::ValueRetention,
        bytes: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        let result = self.owner.admit_value_funding(
            filament_exact::ValueFundingRequest::InitializePayload {
                retention,
                initialized_bytes: bytes,
            },
        );
        self.remember(result)
            .map_err(|()| filament_exact::ReservationDenied)
    }
}
impl IntegerDecimalBudget for IdentityAdmission<'_> {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        let result = self.owner.admit_work(units);
        self.remember(result)
            .map_err(|()| filament_exact::ReservationDenied)
    }
}

#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn identity_document(
    text: &str,
    owner: &mut OutputAdmission,
    canonical: bool,
) -> Result<Document, CauseCodecError> {
    let bound =
        u64::try_from(text.len()).map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?;
    let mut admission = IdentityAdmission::new(owner);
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
        admission
            .owner
            .admit_work(bound)
            .map_err(CauseCodecError::OutputAdmission)?;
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
    Ok(document)
}

#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn text_equal(
    left: &str,
    right: &str,
    owner: &mut OutputAdmission,
) -> Result<bool, CauseCodecError> {
    let work = left
        .len()
        .checked_add(right.len())
        .and_then(|n| u64::try_from(n).ok())
        .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?;
    owner
        .admit_work(work)
        .map_err(CauseCodecError::OutputAdmission)?;
    Ok(left == right)
}

/// The existing owner-chain JSON grammar, decoded as borrowed components.
/// No EffectiveId or hidden owner-chain capacity is allocated by this join.
#[implements("FSpec-FR-331-AC-87")]
pub(crate) fn effective_matches_node(
    node: NodeRef<'_>,
    native: &EffectiveId,
    owner: &mut OutputAdmission,
) -> Result<bool, CauseCodecError> {
    owner
        .admit_work(1)
        .map_err(CauseCodecError::OutputAdmission)?;
    let Node::Array(parts) = node.node() else {
        return Err(CauseCodecError::Shape("type"));
    };
    if parts.len() == 0 {
        return Err(CauseCodecError::Shape("type"));
    }
    let mut equal = parts.len() == native.owner_chain().len();
    for (index, part) in parts.enumerate() {
        let (package, node) = effective_component(part, owner)?;
        if let Some(original) = native.owner_chain().get(index) {
            equal &= text_equal(package, original.package(), owner)?;
            equal &= text_equal(node, original.node(), owner)?;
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
        .admit_work(2)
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
        owner
            .admit_work(1)
            .map_err(CauseCodecError::OutputAdmission)?;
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
                        equal &= text_equal(lp, rp, owner)?;
                        equal &= text_equal(ln, rn, owner)?;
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
        .admit_work(1)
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
        let source = r#"[{"package":"p","node":"Root"},{"package":"p","node":"member"}]"#;
        let native = crate::id_text::effective_from_text(source).unwrap();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100_000,
            output_bytes: 100_000,
        });
        let document = identity_document(source, &mut owner, false).unwrap();
        assert!(effective_matches_node(document.root(), &native, &mut owner).unwrap());
        let before = owner.work_units();
        assert!(effective_nodes_equal(document.root(), document.root(), &mut owner).unwrap());
        assert!(owner.work_units() > before);
        let other =
            identity_document(r#"[{"package":"p","node":"Other"}]"#, &mut owner, false).unwrap();
        assert!(!effective_matches_node(other.root(), &native, &mut owner).unwrap());
        let malformed = identity_document(
            r#"[{"package":"p","node":"Root","extra":0}]"#,
            &mut owner,
            false,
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

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn numeric_identity_copy_and_normalization_keep_the_original_owner_denial() {
        use filament_exact::{Integer, IntegerReserveError, Rational, RationalReserveError};
        let value = Rational::new(Integer::from(1_i64), Integer::from(3_i64)).unwrap();
        let mut numeric_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100,
            output_bytes: 7,
        });
        let mut numeric = IdentityAdmission::new(&mut numeric_owner);
        assert!(matches!(
            value.try_clone_with_budget(&mut numeric),
            Err(IntegerReserveError::Denied)
        ));
        assert!(matches!(
            numeric.stopped(),
            Err(CauseCodecError::OutputAdmission(
                OutputAdmissionFailure::OutputBytes {
                    limit: 7,
                    consumed: 4,
                    requested: 4
                }
            ))
        ));
        assert_eq!(numeric_owner.output_bytes(), 4);
        let mut work_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 100,
        });
        let mut work = IdentityAdmission::new(&mut work_owner);
        assert!(matches!(
            Rational::new_reserved(&Integer::from(0_i64), &Integer::from(1_i64), &mut work),
            Err(RationalReserveError::Reserve(IntegerReserveError::Denied))
        ));
        assert!(matches!(
            work.stopped(),
            Err(CauseCodecError::OutputAdmission(
                OutputAdmissionFailure::Work {
                    limit: 0,
                    consumed: 0,
                    requested: 1
                }
            ))
        ));
        assert_eq!(work_owner.output_bytes(), 0);
        let mut admitted = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100,
            output_bytes: 100,
        });
        let actual = value
            .try_clone_with_budget(&mut IdentityAdmission::new(&mut admitted))
            .unwrap();
        assert_eq!(actual, value);
        assert_eq!(admitted.output_bytes(), 8);
        assert!(admitted.work_units() > 0);
    }
}
