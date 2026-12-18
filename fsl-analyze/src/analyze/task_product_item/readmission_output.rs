// SPDX-License-Identifier: AGPL-3.0-or-later
//! Projection borrows the request's existing output owner after replay stopped.

use filament_exact::{Incomplete, IntegerDecimalBudget, Reservation, ReservationDenied};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_replay::{CauseCodecError, OutcomeDiagnostic, OutcomeItemError};
use ix_trace_rs::implements;

struct DecimalAdmission<'a> {
    owner: &'a mut OutputAdmission,
    denied: Option<OutputAdmissionFailure>,
}

impl Reservation for DecimalAdmission<'_> {
    #[implements("FR-237-AC-16")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.owner
            .admit_output_materialization(bytes)
            .map_err(|error| {
                self.denied = Some(error);
                ReservationDenied
            })
    }
}

impl IntegerDecimalBudget for DecimalAdmission<'_> {
    #[implements("FR-237-AC-16")]
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.owner.admit_work(units).map_err(|error| {
            self.denied = Some(error);
            ReservationDenied
        })
    }
}

#[implements("FR-237-AC-16")]
#[implements("FSpec-FR-272-AC-16", "FSpec-FR-272-AC-19")]
pub(in super::super) fn readmission_diagnostic(
    stop: &Incomplete,
    owner: &mut OutputAdmission,
) -> Result<OutcomeDiagnostic, OutcomeItemError> {
    let mut admission = DecimalAdmission {
        owner,
        denied: None,
    };
    let next = stop
        .next_charge
        .try_to_decimal_string_with_budget(usize::MAX, &mut admission);
    if let Some(error) = admission.denied {
        return Err(CauseCodecError::OutputAdmission(error).into());
    }
    let next = next.map_err(|error| match error {
        filament_exact::IntegerDecimalBudgetError::Decimal(
            filament_exact::IntegerDecimalError::Allocation { requested },
        ) => CauseCodecError::IncompleteProjectionNative(
            fsl_replay::IncompleteProjectionNativeFailure::Allocation { requested },
        ),
        _ => CauseCodecError::PathAdmissionSizeOverflow,
    })?;
    const STAGE: &str = "value-evaluation";
    const CONTRACT: &str = "filament.value.accounting/v2";
    // Map storage, owned field names/scalars and the diagnostic's fixed
    // strings. Decimal scratch/output was admitted above by the same owner.
    let bytes = 8 * (size_of::<(String, serde_json::Value)>() + 32)
        + size_of::<OutcomeDiagnostic>()
        + 128
        + next.len()
        + STAGE.len()
        + CONTRACT.len()
        + stop.limit_kind.as_str().len()
        + stop.charge_point.as_str().len();
    owner
        .admit_work(bytes as u64)
        .map_err(CauseCodecError::OutputAdmission)?;
    owner
        .admit_output_materialization(bytes)
        .map_err(CauseCodecError::OutputAdmission)?;
    // This is the ScalarLimitsV1 charge owner. The independently observed
    // readmission entry still contributes S8 to the outcome document.
    let details = serde_json::Map::from_iter([
        (
            "stage".to_owned(),
            serde_json::Value::String(STAGE.to_owned()),
        ),
        (
            "accounting_contract".to_owned(),
            serde_json::Value::String(CONTRACT.to_owned()),
        ),
        (
            "limit_kind".to_owned(),
            serde_json::Value::String(stop.limit_kind.as_str().to_owned()),
        ),
        ("limit".to_owned(), serde_json::Value::from(stop.limit)),
        (
            "consumed".to_owned(),
            serde_json::Value::from(stop.consumed),
        ),
        ("next_charge".to_owned(), serde_json::Value::String(next)),
        (
            "charge_point".to_owned(),
            serde_json::Value::String(stop.charge_point.as_str().to_owned()),
        ),
    ]);
    Ok(OutcomeDiagnostic::new(
        Some("insufficient-next-charge"),
        "resource_exhausted",
        None,
        "Task counterexample readmission stopped at its original accounting limit",
    )
    .with_details(Some(details)))
}
