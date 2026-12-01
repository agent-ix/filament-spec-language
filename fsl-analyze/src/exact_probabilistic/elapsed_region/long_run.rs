// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-law cells for the producer's General elapsed region construction.
//!
//! Clock regions and difference-bound arithmetic stay in their existing owners.
//! A cell's immutable Fire control records its original race law, including ties
//! that a rounded corner does not preserve as literal endpoint ties.

use filament_exact::{IntegerDecimalBudget, Reservation};
use fsl_eval::simulation::model::ModelKeyError;
use fsl_replay::{
    GeneralLongRunControl, ProbabilityDocumentError, ProbabilityDocumentLimit,
    ProbabilityKeyAdmission,
};
use ix_trace_rs::implements;

use crate::zone_check::{Bound, Dbm};

/// A nonempty original source-law cell's closure, retaining its source label.
pub(super) struct LawCell {
    pub(super) bounds: Dbm,
    pub(super) fire: GeneralLongRunControl,
}

/// Close only an already nonempty strict source cell. The caller derives all
/// original guards, proposal windows and complete draw/post law before this
/// operation; neither the closure nor its corner establishes those premises.
#[implements("FR-196-AC-29", "FR-203-AC-29", "FR-204-AC-45")]
pub(super) fn close_law_cell(
    original: &Dbm,
    fire: GeneralLongRunControl,
    scalar_bits: u64,
    admission: &mut ProbabilityKeyAdmission<'_>,
) -> Result<Option<LawCell>, ProbabilityDocumentError> {
    admission
        .work(1)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    if original.is_empty() {
        return Ok(None);
    }
    if !matches!(fire, GeneralLongRunControl::Fire { .. }) {
        return Err(ProbabilityDocumentError::MalformedMember("state"));
    }
    let dimension = original.dim();
    let cells = dimension
        .checked_mul(dimension)
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    let cell_bytes = usize::try_from(scalar_bits.div_ceil(8))
        .ok()
        .and_then(|scalar| std::mem::size_of::<Bound>().checked_add(scalar))
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    let bytes = cells
        .checked_add(1)
        .and_then(|count| count.checked_mul(cell_bytes))
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    admission
        .reserve(bytes)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    let work = u64::try_from(cells).unwrap_or(u64::MAX).saturating_mul(3);
    admission
        .work(work)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
    let mut closed = Dbm::universe(dimension);
    for left in 0..dimension {
        for right in 0..dimension {
            admission
                .work(work)
                .map_err(|_| admission.refusal(ModelKeyError::Denied))?;
            let Bound::Finite { value, .. } = original
                .bound(left, right)
                .map_err(|_| ProbabilityDocumentError::Malformed)?
            else {
                continue;
            };
            check_scalar(value.bits(), scalar_bits)?;
            closed
                .constrain(left, right, Bound::le(value.clone()))
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            for row in 0..dimension {
                for column in 0..dimension {
                    if let Bound::Finite { value, .. } = closed
                        .bound(row, column)
                        .map_err(|_| ProbabilityDocumentError::Malformed)?
                    {
                        check_scalar(value.bits(), scalar_bits)?;
                    }
                }
            }
        }
    }
    Ok(Some(LawCell {
        bounds: closed,
        fire,
    }))
}

#[implements("FR-196-AC-29", "FR-204-AC-45")]
fn check_scalar(actual: u64, bound: u64) -> Result<(), ProbabilityDocumentError> {
    if actual > bound {
        Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::RationalBits,
            bound,
            actual,
        })
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{
        Cancel, EffectiveId, NodeKey, ObjectId, ObjectReference, OriginalDeclarationKey,
        PathSegment, UniverseId,
    };
    use fsl_replay::{DigitalTail, RegionKey, Schedule};
    use ix_trace_rs::trace;
    use serde_json::json;

    fn fire() -> GeneralLongRunControl {
        let unit = NodeKey::new("fixture", vec![PathSegment::Text("ms".into())], 0)
            .expect("unit identity");
        let ready = RegionKey {
            binding: None,
            discrete: serde_json::from_slice(include_bytes!(
                "../../../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
            ))
            .expect("original model key vector"),
            unit: json!([
                "declared",
                fsl_foundation::node_wire::node_key_to_json(&unit).unwrap()
            ]),
            scale: 1,
            clocks: Vec::new(),
            claim_clocks: Vec::new(),
            tail: DigitalTail::Running,
            monitor: Some(
                GeneralLongRunControl::Ready { held: true }
                    .to_json()
                    .unwrap(),
            ),
            accumulator: None,
            pending: None,
            corner: Some(fsl_replay::Corner {
                coordinates: Vec::new(),
                ticks_per_unit: 1,
            }),
        }
        .encode()
        .expect("complete original ready key");
        let receiver = ObjectReference::new(
            UniverseId::new(unit),
            EffectiveId::new(None, OriginalDeclarationKey::new("fixture", "receiver")),
            ObjectId::new("receiver").unwrap(),
        );
        let receiver: serde_json::Value = serde_json::from_str(
            &fsl_eval::simulation::model::reference_canonical_text(&receiver).unwrap(),
        )
        .unwrap();
        let schedule = |name| {
            Schedule::read_canonical(
                &serde_json::to_vec(&json!([{"package":"fixture","node":name},receiver,[]]))
                    .unwrap(),
            )
            .expect("existing Schedule owner")
        };
        GeneralLongRunControl::Fire {
            held: true,
            ready,
            given: vec![(schedule("G"), 1)],
            tie: vec![schedule("F")],
        }
    }

    fn close(original: &Dbm) -> Option<LawCell> {
        let cancel = Cancel::new();
        let mut meter = crate::exact_probabilistic::unbounded::default_refinement_meter(&cancel);
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
        close_law_cell(original, fire(), 64, &mut admission).expect("admitted cell arithmetic")
    }

    #[trace("FR-196-AC-29")]
    #[test]
    fn general_law_closure_does_not_invent_a_simultaneous_guard() {
        // p=M-x and q=M-y retain x<y as q-p<0. Requiring both
        // m-p=1 and m-q=1 contradicts that strict original relation.
        let mut cell = Dbm::universe(4);
        cell.constrain(2, 1, Bound::lt(0.into())).unwrap();
        for origin in [1, 2] {
            cell.constrain(3, origin, Bound::le(1.into())).unwrap();
            cell.constrain(origin, 3, Bound::le((-1).into())).unwrap();
        }
        assert!(cell.is_empty());
        assert!(
            close(&cell).is_none(),
            "an empty strict cell has no legal closure edge"
        );
    }

    #[trace("FR-196-AC-29")]
    #[test]
    fn general_law_closure_keeps_a_strict_free_winner_when_rounding_merges_delays() {
        let mut cell = Dbm::universe(2);
        cell.constrain(0, 1, Bound::lt(0.into())).unwrap();
        cell.constrain(1, 0, Bound::lt(1.into())).unwrap();
        assert!(!cell.is_empty());
        let closed = close(&cell).expect("the original interval is nonempty");
        assert_eq!(closed.bounds.bound(1, 0).unwrap(), &Bound::le(1.into()));
        assert_eq!(closed.bounds.bound(0, 1).unwrap(), &Bound::le(0.into()));
        let GeneralLongRunControl::Fire { given, tie, .. } = closed.fire else {
            panic!("the original source law stays a Fire label");
        };
        assert_eq!(given.len(), 1);
        assert_eq!(given[0].1, 1);
        assert_eq!(tie.len(), 1);
        assert_ne!(
            tie[0], given[0].0,
            "closure cannot recompute a literal endpoint tie"
        );
    }
}
