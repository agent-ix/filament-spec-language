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
    let limit = fsl_replay::ModelCheckLimit::EvaluationMeter {
        counter: stop.limit_kind,
    };
    // Eight map entries, their owned names and scalar/string nodes, plus the
    // diagnostic's fixed strings. Decimal scratch/output was admitted above.
    let bytes = 8 * (size_of::<(String, serde_json::Value)>() + 32)
        + size_of::<OutcomeDiagnostic>()
        + 128
        + next.len()
        + limit.setting().len()
        + stop.charge_point.as_str().len();
    owner
        .admit_work(bytes as u64)
        .map_err(CauseCodecError::OutputAdmission)?;
    owner
        .admit_output_materialization(bytes)
        .map_err(CauseCodecError::OutputAdmission)?;
    let serde_json::Value::Object(details) = serde_json::json!({
        "stage": "S8",
        "limit": stop.limit_kind.as_str(),
        "setting": limit.setting(),
        "value": stop.limit,
        "consumed": stop.consumed,
        "next_charge": next,
        "charge_point": stop.charge_point.as_str(),
    }) else {
        unreachable!()
    };
    Ok(OutcomeDiagnostic::new(
        Some("limit-reached"),
        "stage_limit_exceeded",
        None,
        "Task counterexample readmission stopped at its original accounting limit",
    )
    .with_details(Some(details)))
}
