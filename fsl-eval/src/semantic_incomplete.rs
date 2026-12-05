// SPDX-License-Identifier: AGPL-3.0-or-later
//! Snapshot construction for the shared semantic incomplete result.

use std::collections::BTreeMap;

use filament_exact::{Charge, ChargePoint, Incomplete, Integer, Meter, ValueFundingRequest};
use filament_semantic_value::catalog::projection::{
    incomplete_fields_with_funding, ProjectionUnavailable,
};
use filament_semantic_value::incomplete::IncompleteCoded;
use ix_trace_rs::implements;

pub use fsl_foundation::semantic_incomplete::SemanticIncomplete;

/// A snapshot could not retain its original semantic fields.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SnapshotFailure {
    /// The live evaluation meter denied projected bytes or work.
    Incomplete(Incomplete),
    /// The native allocator could not reserve the projected field bytes.
    Allocation { requested: usize },
}

/// Copies the cause identity, occurrence and funded catalog fields at the
/// FSL evaluator boundary. Every native allocation and payload copy requested
/// by the cause is charged to the evaluation meter before it occurs.
#[implements("FR-090-AC-27")]
pub fn snapshot(
    cause: &dyn IncompleteCoded,
    meter: &mut Meter,
) -> Result<SemanticIncomplete, SnapshotFailure> {
    let mut before = |request| charge_projection_request(meter, request);
    let fields = match incomplete_fields_with_funding(cause, &mut before) {
        Ok(Ok(Some(fields))) => {
            let mut copied = BTreeMap::new();
            for (name, value) in fields.iter() {
                let bytes = name.len().saturating_add(value.len());
                charge_projection_bytes(meter, Integer::from(bytes))
                    .map_err(SnapshotFailure::Incomplete)?;
                copied.insert(name.to_owned(), value.to_owned());
            }
            Some(copied)
        }
        Ok(Ok(None)) | Ok(Err(ProjectionUnavailable)) => None,
        Err(filament_exact::IdentityCopyError::Policy(incomplete)) => {
            return Err(SnapshotFailure::Incomplete(incomplete));
        }
        Err(filament_exact::IdentityCopyError::Allocation { requested })
        | Err(filament_exact::IdentityCopyError::Capacity { requested }) => {
            return Err(SnapshotFailure::Allocation { requested });
        }
    };
    let code = cause.catalog_code();
    Ok(SemanticIncomplete {
        code: code.code().to_owned(),
        cause: code.cause().to_owned(),
        fields,
        occurrence_index: cause.occurrence_index(),
    })
}

#[implements("FR-090-AC-27")]
fn charge_projection_request(
    meter: &mut Meter,
    request: ValueFundingRequest,
) -> Result<(), Incomplete> {
    match request {
        ValueFundingRequest::Work { units } => {
            meter.charge(Charge::new(ChargePoint::TextResultRetain).work(Integer::from(units)))
        }
        ValueFundingRequest::InitializeInteger {
            initialized_limbs32,
            ..
        } => charge_projection_bytes(meter, Integer::from(initialized_limbs32.saturating_mul(4))),
        ValueFundingRequest::InitializePayload { initialized_bytes } => {
            charge_projection_bytes(meter, Integer::from(initialized_bytes))
        }
        ValueFundingRequest::Reserve { bytes } => {
            charge_projection_bytes(meter, Integer::from(bytes))
        }
    }
}

#[implements("FR-090-AC-27")]
fn charge_projection_bytes(meter: &mut Meter, bytes: Integer) -> Result<(), Incomplete> {
    meter.charge(
        Charge::new(ChargePoint::TextResultRetain)
            .work(Integer::zero())
            .exact_projection_bytes(bytes),
    )
}

#[cfg(test)]
mod tests {
    use super::{snapshot, SemanticIncomplete, SnapshotFailure};
    use filament_exact::{LimitKind, Meter, ScalarLimits};
    use filament_semantic_value::catalog::projection::{FieldFormatter, ProjectionFailure};
    use filament_semantic_value::catalog::CatalogCode;
    use filament_semantic_value::incomplete::IncompleteCoded;
    use ix_trace_rs::trace;

    #[derive(Debug)]
    struct FieldCause;

    impl IncompleteCoded for FieldCause {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("incomplete_population", "missing-required-artifact")
        }

        fn project_incomplete_fields(
            &self,
            output: &mut FieldFormatter<'_>,
        ) -> Result<Option<()>, ProjectionFailure> {
            output.text("member", "sender")?;
            Ok(Some(()))
        }
    }

    fn limits(projection_bytes: u64) -> ScalarLimits {
        ScalarLimits {
            projection_bytes,
            ..crate::test_support::scalar_limits()
        }
    }

    /// FR-090-AC-27: a funded snapshot preserves cause fields and identity.
    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    #[test]
    fn snapshot_preserves_fields_when_projection_bytes_are_funded() {
        let mut meter = Meter::new(limits(u64::MAX));
        let actual = snapshot(&FieldCause, &mut meter).expect("field projection is funded");
        assert_eq!(
            actual,
            SemanticIncomplete {
                code: "incomplete_population".to_owned(),
                cause: "missing-required-artifact".to_owned(),
                fields: Some([("member".to_owned(), "sender".to_owned())].into()),
                occurrence_index: None,
            }
        );
        assert!(meter.consumed(LimitKind::ProjectionBytes) > 0);
    }

    /// FR-090-AC-27: projection exhaustion remains the original typed meter incomplete.
    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    #[test]
    fn snapshot_returns_projection_incomplete_without_dropping_it() {
        let mut meter = Meter::new(limits(0));
        let error = snapshot(&FieldCause, &mut meter).expect_err("zero bytes denies fields");
        let SnapshotFailure::Incomplete(incomplete) = error else {
            panic!("expected meter incomplete, got {error:?}");
        };
        assert_eq!(incomplete.limit_kind, LimitKind::ProjectionBytes);
        assert_eq!(incomplete.limit, 0);
        assert_eq!(incomplete.consumed, 0);
        assert!(incomplete.next_charge > filament_exact::Integer::zero());
        assert_eq!(meter.consumed(LimitKind::ProjectionBytes), 0);
    }
}
