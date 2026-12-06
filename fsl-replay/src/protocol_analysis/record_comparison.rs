// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed comparison of protocol record identities under the request owner.

use std::cell::RefCell;
use std::fmt::Write as _;

use filament_canonical::{Limits, Reservation, ReservationDenied, Sink};
use filament_contract_model::CheckedNodeId;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use ix_trace_rs::implements;

/// A protocol record comparison stopped before establishing equality.
#[derive(Debug, thiserror::Error)]
pub enum ProtocolRecordComparisonFailure {
    /// The same request owner refused work or temporary native storage.
    #[error("protocol record comparison admission refused: {0:?}")]
    Admission(OutputAdmissionFailure),
    /// The exact identity comparison preserved its native funding failure.
    #[error("protocol record identity comparison refused: {0:?}")]
    ValueFunding(filament_exact::ValueFundingError<OutputAdmissionFailure>),
    /// The original checked node could not be canonically visited.
    #[error("protocol record identity encoding refused: {0}")]
    Canonical(filament_canonical::Error),
}

struct Admission<'a> {
    owner: &'a mut OutputAdmission,
    stopped: Option<OutputAdmissionFailure>,
}

impl Admission<'_> {
    fn work(&mut self, units: usize) -> Result<(), ()> {
        self.owner
            .admit_work(u64::try_from(units).unwrap_or(u64::MAX))
            .map_err(|failure| {
                self.stopped = Some(failure);
            })
    }
}

struct CompareText<'a, 'owner> {
    expected: &'a [u8],
    offset: usize,
    equal: bool,
    admission: &'a RefCell<Admission<'owner>>,
}

impl Sink for CompareText<'_, '_> {
    #[implements("FR-574-AC-3", "FSpec-FR-145-AC-15")]
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        self.admission
            .borrow_mut()
            .work(bytes.len())
            .map_err(|()| filament_canonical::Error::ReservationDenied {
                requested: bytes.len(),
            })?;
        let end = self.offset.saturating_add(bytes.len());
        self.equal &= self.expected.get(self.offset..end) == Some(bytes);
        self.offset = end;
        Ok(())
    }
}

impl std::fmt::Write for CompareText<'_, '_> {
    #[implements("FR-574-AC-4", "FSpec-FR-145-AC-15")]
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        self.write_bytes(text.as_bytes())
            .map_err(|_| std::fmt::Error)
    }
}

struct NodeReservation<'a, 'owner>(&'a RefCell<Admission<'owner>>);

impl Reservation for NodeReservation<'_, '_> {
    #[implements("FR-574-AC-3", "FSpec-FR-145-AC-15")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        let mut admission = self.0.borrow_mut();
        admission
            .owner
            .admit_output_materialization(bytes)
            .map_err(|failure| {
                admission.stopped = Some(failure);
                ReservationDenied
            })
    }

    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), ReservationDenied> {
        use filament_canonical::ReservationRequest;
        match request {
            ReservationRequest::Capacity { bytes } => self.reserve(bytes),
            ReservationRequest::Work { units, .. } => self
                .0
                .borrow_mut()
                .work(units)
                .map_err(|()| ReservationDenied),
            ReservationRequest::Initialized { bytes, .. } => {
                let mut admission = self.0.borrow_mut();
                admission
                    .owner
                    .admit_output_materialization(bytes)
                    .map_err(|failure| {
                        admission.stopped = Some(failure);
                        ReservationDenied
                    })
            }
            _ => Err(ReservationDenied),
        }
    }
}

#[implements("FR-574-AC-3", "FSpec-FR-145-AC-15")]
pub(super) fn node_text_matches(
    node: &CheckedNodeId,
    text: &str,
    owner: &mut OutputAdmission,
) -> Result<bool, ProtocolRecordComparisonFailure> {
    let admission = RefCell::new(Admission {
        owner,
        stopped: None,
    });
    let mut comparison = CompareText {
        expected: text.as_bytes(),
        offset: 0,
        equal: true,
        admission: &admission,
    };
    let result = filament_canonical::encode_with_reservation(
        &mut comparison,
        node,
        Limits::new(u64::MAX),
        &mut NodeReservation(&admission),
    );
    if let Some(failure) = admission.borrow_mut().stopped.take() {
        return Err(ProtocolRecordComparisonFailure::Admission(failure));
    }
    result.map_err(ProtocolRecordComparisonFailure::Canonical)?;
    Ok(comparison.equal && comparison.offset == comparison.expected.len())
}

#[implements("FR-574-AC-4", "FSpec-FR-145-AC-15")]
pub(super) fn position_matches(
    position: usize,
    text: &str,
    owner: &mut OutputAdmission,
) -> Result<bool, ProtocolRecordComparisonFailure> {
    let admission = RefCell::new(Admission {
        owner,
        stopped: None,
    });
    let mut comparison = CompareText {
        expected: text.as_bytes(),
        offset: 0,
        equal: true,
        admission: &admission,
    };
    let formatted = write!(comparison, "{position}");
    if let Some(failure) = admission.borrow_mut().stopped.take() {
        return Err(ProtocolRecordComparisonFailure::Admission(failure));
    }
    debug_assert!(
        formatted.is_ok(),
        "the borrowed decimal sink only refuses admission"
    );
    Ok(comparison.equal && comparison.offset == comparison.expected.len())
}

#[implements("FR-574-AC-5", "FSpec-FR-145-AC-15")]
pub(super) fn text_matches(
    left: &str,
    right: &str,
    owner: &mut OutputAdmission,
) -> Result<bool, ProtocolRecordComparisonFailure> {
    owner
        .admit_work(1)
        .map_err(ProtocolRecordComparisonFailure::Admission)?;
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.bytes().zip(right.bytes()) {
        owner
            .admit_work(1)
            .map_err(ProtocolRecordComparisonFailure::Admission)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::protocol_analysis::{AssessedRoot, AssessedRootDraft};
    use crate::result::DecidingElement;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use ix_trace_rs::trace;

    fn owner(work_units: u64, output_bytes: u64) -> OutputAdmission {
        OutputAdmission::new(OutputAdmissionLimits {
            work_units,
            output_bytes,
        })
    }

    fn root() -> AssessedRoot {
        AssessedRoot::new(Some(AssessedRootDraft {
            observation: Some(crate::ObservationIdentity {
                authority: "authority".into(),
                identity: "observation".into(),
            }),
            object: Some(filament_exact::ObjectReference::new(
                crate::fixture_universe(1),
                crate::fixture_effective(2),
                filament_exact::ObjectId::new("object".into()).expect("authored object id"),
            )),
        }))
        .expect("complete assessed root")
    }

    fn node() -> CheckedNodeId {
        CheckedNodeId {
            package: "pkg".into(),
            path: vec![filament_contract_model::CheckedNodePathSegment::Name(
                "action".into(),
            )],
            ordinal: 3,
        }
    }

    #[test]
    #[trace(
        "FR-574-AC-2",
        "FR-574-AC-3",
        "FR-574-AC-4",
        "FR-574-AC-5",
        "FSpec-FR-145-AC-15"
    )]
    fn protocol_record_borrowed_comparison_preserves_every_root_and_shape_field() {
        let root = root();
        let node = node();
        let mut paid = owner(100_000, 100_000);
        let authentic = root.record(&node, 7).expect("producer record");
        assert!(root
            .record_matches_with_funding(&node, 7, &authentic, &mut paid)
            .expect("funded match"));
        let mutations: [fn(&mut crate::SeparatingWitnessRecord); 8] = [
            |r| r.index = Some(0),
            |r| r.trace_position = Some(crate::TracePosition::new("8".into())),
            |r| r.value_path.observation.authority.push('x'),
            |r| r.value_path.observation.identity.push('x'),
            |r| r.value_path.steps.push(crate::ValuePathStep::OptionValue),
            |r| {
                r.value_path.subject =
                    crate::ValuePathSubject::Population(crate::fixture_universe(1))
            },
            |r| r.deciding_element = DecidingElement::Value(filament_exact::Value::Boolean(true)),
            |r| {
                r.operands = Some([
                    filament_exact::Value::Boolean(true),
                    filament_exact::Value::Boolean(false),
                ])
            },
        ];
        for mutation in mutations {
            let mut record = root.record(&node, 7).expect("same producer root");
            mutation(&mut record);
            assert!(!root
                .record_matches_with_funding(&node, 7, &record, &mut paid)
                .expect("funded mismatch"));
        }
        assert!(!root
            .record_matches_with_funding(
                &CheckedNodeId { ordinal: 4, ..node },
                7,
                &authentic,
                &mut paid
            )
            .expect("different node"));
        let other_root = self::root();
        let different_object = filament_exact::ObjectReference::new(
            crate::fixture_universe(3),
            crate::fixture_effective(2),
            filament_exact::ObjectId::new("object".into()).unwrap(),
        );
        let mut record = other_root.record(&self::node(), 7).unwrap();
        record.value_path.subject = crate::ValuePathSubject::Object(different_object);
        assert!(!root
            .record_matches_with_funding(&self::node(), 7, &record, &mut paid)
            .expect("different object root"));
    }

    #[test]
    #[trace("FR-574-AC-3", "FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
    fn protocol_record_comparison_preserves_finite_owner_denial_and_cumulative_debit() {
        let root = root();
        let node = node();
        let record = root.record(&node, 7).unwrap();
        let mut denied = owner(0, 100_000);
        assert!(matches!(
            root.record_matches_with_funding(&node, 7, &record, &mut denied),
            Err(ProtocolRecordComparisonFailure::Admission(
                OutputAdmissionFailure::Work {
                    limit: 0,
                    consumed: 0,
                    requested: 1
                }
            ))
        ));
        let mut paid = owner(100_000, 100_000);
        assert!(root
            .record_matches_with_funding(&node, 7, &record, &mut paid)
            .unwrap());
        let first = paid.work_units();
        assert!(first > 1);
        assert!(root
            .record_matches_with_funding(&node, 7, &record, &mut paid)
            .unwrap());
        assert_eq!(paid.work_units(), first * 2);
        let mut bytes_denied = owner(100_000, 0);
        assert!(matches!(
            root.record_matches_with_funding(&node, 7, &record, &mut bytes_denied),
            Err(ProtocolRecordComparisonFailure::Admission(
                OutputAdmissionFailure::OutputBytes { limit: 0, .. }
            )) | Err(ProtocolRecordComparisonFailure::ValueFunding(
                filament_exact::ValueFundingError::Policy(OutputAdmissionFailure::OutputBytes {
                    limit: 0,
                    ..
                })
            ))
        ));
    }
}
