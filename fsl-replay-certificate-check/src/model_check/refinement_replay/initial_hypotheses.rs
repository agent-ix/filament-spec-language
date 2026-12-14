// SPDX-License-Identifier: AGPL-3.0-or-later
//! The concrete invariant antecedent of the selected SMT Initial query.

use filament_checked::model::refinement::CheckedRefinement;
use filament_checked::model::state_clause::CheckedStateClause;
use filament_exact::Cancel;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::{ConstraintValue, ExpansionLimit, ExpansionStop};
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::Code;
use fsl_package_base::CheckedPackage;
use fsl_replay_base::model_check::limits::meter_bound;

use super::{ModelCheckLimit, ReachedLimit, RefinementTraceSettlement, ReplayRefusal};

/// `None` admits this candidate; a reading without a true defined antecedent
/// cannot refute the Base query. Native interruptions remain interruptions.
pub(super) fn check(
    package: &CheckedPackage,
    refinement: &CheckedRefinement,
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    cancel: &Cancel,
    output: &mut OutputAdmission,
) -> Result<Option<RefinementTraceSettlement>, ReplayRefusal> {
    for clause in selected(package, refinement, cancel, output)? {
        super::super::replay::poll_cancel(cancel)?;
        match system.constraint_value_at(state, clause.identity()) {
            Ok(ConstraintValue::Holds) => {}
            Ok(ConstraintValue::Boundary | ConstraintValue::Undefined { .. }) => {
                // SMT asserts defined(H) and H: either reading excludes this
                // candidate, rather than witnessing a failed mapping query.
                super::super::replay::poll_cancel(cancel)?;
                return Ok(Some(RefinementTraceSettlement::Inconclusive(
                    super::no_value_cause(),
                )));
            }
            Ok(ConstraintValue::FamilyIncomplete(cause)) => {
                return Err(ReplayRefusal::FamilyIncomplete(cause));
            }
            Err(stop) => return stopped(system.meter(), system.max_candidates(), stop, cancel),
        }
    }
    Ok(None)
}

/// Retain exactly the checked SMT hypothesis rows, with stable name order.
fn selected<'a>(
    package: &'a CheckedPackage,
    refinement: &CheckedRefinement,
    cancel: &Cancel,
    output: &mut OutputAdmission,
) -> Result<Vec<&'a CheckedStateClause>, ReplayRefusal> {
    let mut rows: Vec<&CheckedStateClause> = Vec::new();
    let contexts = refinement.concrete_object_types();
    for clause in package.checked().state_clauses() {
        super::super::replay::poll_cancel(cancel)?;
        output
            .admit_work(1_u64.saturating_add(u64::try_from(contexts.len()).unwrap_or(u64::MAX)))
            .map_err(ReplayRefusal::OutputAdmission)?;
        if !clause.is_invariant() || !contexts.contains(clause.context()) {
            continue;
        }
        let requested = rows
            .len()
            .checked_add(1)
            .and_then(|length| length.checked_mul(std::mem::size_of::<&CheckedStateClause>()))
            .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
        output
            .admit_output_materialization(requested)
            .map_err(ReplayRefusal::OutputAdmission)?;
        rows.try_reserve_exact(1)
            .map_err(|_| ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested })?;
        rows.push(clause);
        let mut at = rows.len() - 1;
        while at > 0 {
            super::super::replay::poll_cancel(cancel)?;
            let units = u64::try_from(rows[at - 1].name().len())
                .unwrap_or(u64::MAX)
                .saturating_add(u64::try_from(rows[at].name().len()).unwrap_or(u64::MAX))
                .saturating_add(1);
            output
                .admit_work(units)
                .map_err(ReplayRefusal::OutputAdmission)?;
            if rows[at - 1].name() <= rows[at].name() {
                break;
            }
            rows.swap(at - 1, at);
            at -= 1;
        }
    }
    Ok(rows)
}

/// Preserve the first native refusal before observing a later cancellation.
fn stopped(
    meter: filament_exact::ScalarLimits,
    max_candidates: u64,
    stop: ExpansionStop,
    cancel: &Cancel,
) -> Result<Option<RefinementTraceSettlement>, ReplayRefusal> {
    if stop.allocation_requested.is_some() {
        return Err(ReplayRefusal::NativeExpansion(stop));
    }
    if stop.cause.code() == Code::Cancelled.as_str() {
        super::super::replay::poll_cancel(cancel)?;
        return Err(ReplayRefusal::NativeExpansion(stop));
    }
    let reached = if stop.cause.code() == Code::ResourceExhausted.as_str() {
        match stop.limit.as_ref() {
            Some(ExpansionLimit::EvaluationMeter(counter)) => ReachedLimit {
                limit: ModelCheckLimit::EvaluationMeter { counter: *counter },
                value: meter_bound(&meter, *counter),
            },
            Some(ExpansionLimit::MaxCandidates) => ReachedLimit {
                limit: ModelCheckLimit::MaxCandidates,
                value: max_candidates,
            },
            None => return Err(ReplayRefusal::NativeExpansion(stop)),
        }
    } else {
        return Err(ReplayRefusal::NativeExpansion(stop));
    };
    Ok(Some(RefinementTraceSettlement::Stopped(reached)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_semantic_value::catalog::CatalogCode;
    use ix_trace_rs::trace;

    #[trace("FR-1051-AC-43", "FR-1051-AC-44", "FR-286-AC-43")]
    #[test]
    fn first_hypothesis_native_failures_are_not_replaced_by_cancel_or_a_limit() {
        let cancel = Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let meter = filament_exact::ScalarLimits::default();
        let physical = stopped(meter, 19, ExpansionStop::allocation(123_457), &cancel);
        assert!(
            matches!(physical, Err(ReplayRefusal::NativeExpansion(native))
            if native.allocation_requested == Some(123_457) && native.limit.is_none()
                && native.cause == fsl_foundation::diagnostic::ALLOCATION_FAILED)
        );
        let cause = CatalogCode::new("runtime_invariant", "established-invariant-broken");
        let refused = stopped(
            meter,
            19,
            ExpansionStop {
                cause,
                limit: None,
                allocation_requested: None,
            },
            &cancel,
        );
        assert!(
            matches!(refused, Err(ReplayRefusal::NativeExpansion(native))
            if native.cause == cause && native.limit.is_none() && native.allocation_requested.is_none())
        );
    }

    #[trace("FR-1051-AC-43", "FR-1051-AC-44")]
    #[test]
    fn hypothesis_meter_stop_keeps_the_original_counter_and_nondefault_bound() {
        let mut meter = filament_exact::ScalarLimits::default();
        meter.work_units = 77;
        let cancel = Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let reading = stopped(
            meter,
            19,
            ExpansionStop {
                cause: CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
                limit: Some(ExpansionLimit::EvaluationMeter(
                    filament_exact::LimitKind::WorkUnits,
                )),
                allocation_requested: None,
            },
            &cancel,
        )
        .unwrap();
        assert!(matches!(
            reading,
            Some(RefinementTraceSettlement::Stopped(ReachedLimit {
                limit: ModelCheckLimit::EvaluationMeter {
                    counter: filament_exact::LimitKind::WorkUnits
                },
                value: 77,
            }))
        ));
    }
}
