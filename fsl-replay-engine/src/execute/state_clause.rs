// SPDX-License-Identifier: AGPL-3.0-or-later
//! Engine-side witness/separation helpers shared by replay and derivation.

use filament_eval::{CallFailure, FamilyOutcome};
use filament_exact::{Outcome, Stop};
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::StopClass;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::value::{CheckedPackageEvaluation, Separation, WitnessClaim};
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::source::Source;
use fsl_foundation::witness::SeparationStep;
use fsl_foundation::QualifiedName;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::observation::AdmittedObservations;
use ix_trace_rs::implements;

use crate::execute::ReplayRefusal;
use fsl_replay_base::result::{
    DecidingElement, SeparatingWitnessRecord, SeparationReason, SeparationRefusal, WitnessCheck,
    WitnessFailure,
};
use fsl_replay_spine::spine::{CallOutcome, CallRefusal};
use fsl_replay_spine::spine::call::convert_outcome;

#[doc(hidden)]
pub fn separating_records_equal_with_funding(
    left: &SeparatingWitnessRecord,
    right: &SeparatingWitnessRecord,
    owner: &mut OutputAdmission,
) -> Result<bool, ReplayRefusal> {
    let operands_equal = match (&left.operands, &right.operands) {
        (Some(left), Some(right)) => {
            fsl_replay_base::result::same_element(&left[0], &right[0])
                && fsl_replay_base::result::same_element(&left[1], &right[1])
        }
        (None, None) => true,
        _ => false,
    };
    if left.quantifier != right.quantifier
        || left.deciding_comparison != right.deciding_comparison
        || !operands_equal
        || left.decision_path != right.decision_path
        || left.deciding_element != right.deciding_element
        || left.index != right.index
        || left.trace_position != right.trace_position
    {
        return Ok(false);
    }
    fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
        &left.value_path,
        &right.value_path,
        owner,
    )
    .map_err(ReplayRefusal::RuntimeValuePathComparison)
}

/// FR-269: the witness check of a matching `record` whose separation check
/// ended `outcome`: it agrees when the check holds, disagrees naming the
/// failing step and reason when it fails, and `None` when a bound stopped
/// the check.
#[doc(hidden)]
pub fn settle_separation(
    outcome: SeparationOutcome,
    given: Option<&SeparatingWitnessRecord>,
    record: &SeparatingWitnessRecord,
    output_admission: &mut OutputAdmission,
) -> Result<Option<WitnessCheck>, ReplayRefusal> {
    match outcome {
        SeparationOutcome::Holds => Ok(Some(WitnessCheck::Agrees(Some(Box::new(
            clone_witness_with_funding(record, output_admission)?,
        ))))),
        SeparationOutcome::Failed(step, reason) => Ok(Some(WitnessCheck::Disagrees {
            given: given
                .map(|record| clone_witness_with_funding(record, output_admission))
                .transpose()?
                .map(Box::new),
            derived: Some(Box::new(clone_witness_with_funding(
                record,
                output_admission,
            )?)),
            failure: WitnessFailure::Separation { step, reason },
        })),
        SeparationOutcome::Exhausted => Ok(None),
    }
}

#[doc(hidden)]
pub fn clone_witness_with_funding(
    record: &SeparatingWitnessRecord,
    output_admission: &mut OutputAdmission,
) -> Result<SeparatingWitnessRecord, ReplayRefusal> {
    let path_step_bytes = record
        .value_path
        .steps
        .len()
        .saturating_mul(std::mem::size_of::<
            filament_semantic_value::value_path::ValuePathStep,
        >());
    let decision_path_bytes = record.decision_path.as_ref().map_or(0, |path| {
        path.len()
            .saturating_mul(std::mem::size_of::<OccurrenceKey>())
    });
    let operand_bytes = record.operands.as_ref().map_or(0, |operands| {
        fsl_replay_base::result::value_bytes(&operands[0])
            .saturating_add(fsl_replay_base::result::value_bytes(&operands[1]))
    });
    let requested = std::mem::size_of::<SeparatingWitnessRecord>()
        .saturating_add(record.measured_bytes())
        .saturating_add(path_step_bytes)
        .saturating_add(decision_path_bytes)
        .saturating_add(operand_bytes);
    output_admission
        .admit_output_materialization(requested)
        .map_err(|failure| {
            ReplayRefusal::RuntimeValuePathComparison(
                fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure::Admission(
                    failure,
                ),
            )
        })?;
    Ok(record.clone())
}

/// FR-268's separation check, settled: it holds, it fails at a step for a
/// reason (FR-269), or a bound stopped the check (`NoValue`).
#[derive(Clone, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub enum SeparationOutcome {
    /// Every step passed.
    Holds,
    /// The step failed, for the reason.
    Failed(SeparationStep, SeparationReason),
    /// A value, search or storage bound stopped the check during a step. It
    /// proves nothing about the record. A cancel or deadline stop is
    /// [`ReplayRefusal::Stopped`], never this outcome.
    Exhausted,
}

/// FR-268: run the separation check of `record` over the state clause
/// named `clause` and its admitted `observations` under `exec`, and
/// settle the answer: an `undefined` step evaluation as
/// `UndefinedEvaluation` naming the expression and its reason, a refused
/// one as its refusal record, a bound stop as
/// [`SeparationOutcome::Exhausted`].
#[doc(hidden)]
pub fn separate(
    package: &fsl_package::CheckedPackage,
    clause: &str,
    observations: &AdmittedObservations,
    record: &SeparatingWitnessRecord,
    sources: &[Source],
    exec: &Exec,
    output_admission: &mut OutputAdmission,
) -> Result<SeparationOutcome, ReplayRefusal> {
    let fault = |invariant| ReplayRefusal::Fault(InternalFault::new("replay", invariant));
    if record.deciding_comparison.is_some() {
        return separate_comparison(
            package,
            clause,
            observations,
            record,
            exec,
            output_admission,
        );
    }
    // A state clause's record always carries its index (ADR-031 SW-5);
    // a record without one names no element to check.
    let Some(index) = record.index else {
        return Ok(SeparationOutcome::Failed(
            SeparationStep::Element,
            SeparationReason::Unmet,
        ));
    };
    let qualified =
        QualifiedName::unqualified(clause, exec.bounds(), exec.storage().budget())
            .map_err(|error| {
                super::name_refusal(error, exec, "replay", "state-clause-name-qualifies")
            })?;
    // A state clause's record always names its quantifier and a kernel value.
    let (Some(quantifier), DecidingElement::Value(element)) =
        (&record.quantifier, &record.deciding_element)
    else {
        return Ok(SeparationOutcome::Failed(
            SeparationStep::Element,
            SeparationReason::Unmet,
        ));
    };
    let claim = WitnessClaim {
        quantifier,
        element,
        index,
        value_path: &record.value_path,
    };
    let separation = match package.check_separation(&qualified, observations, claim, exec) {
        Ok(separation) => separation,
        Err(CallFailure::Fault(fault)) => return Err(ReplayRefusal::Fault(fault)),
        // Separation evaluates the checked package through the interpreter;
        // it has no host-body registration path.
        Err(CallFailure::Body(_)) => unreachable!("separation registers no host bodies"),
        Err(CallFailure::Storage { parameter, failure }) => {
            return Err(ReplayRefusal::Storage {
                position: parameter,
                failure,
            });
        }
        // The clause was resolved by name and admitted for that clause.
        Err(CallFailure::Input(_)) => {
            return Err(fault("separation-check-over-the-admitted-clause"));
        }
        // This state-clause path selects no protocol node or supplied binder;
        // checked-package protocol admission cannot be produced here.
        Err(CallFailure::Admission(_)) => {
            return Err(fault("separation-check-has-no-protocol-slot-admission"));
        }
        // The caller's handle stopped the check: no separation was decided.
        Err(CallFailure::Cancelled(cause)) => {
            return Err(super::stop_refusal(
                Stop::Cancelled { cause },
                exec,
                "replay",
                "cancellation-has-a-stop-record",
            ));
        }
        // Clause separation admits no supplied-value argument: the admission
        // phase never runs here.
        Err(CallFailure::Supplied(_) | CallFailure::UnsupportedHelper(_)) => {
            return Err(fault("separation-check-runs-no-supplied-phase"));
        }
        // Only a prepared entry on another backend or a prepare limit
        // returns these, and the checked interpreter returns neither.
        Err(CallFailure::Unsupported(_) | CallFailure::Limit(_)) => {
            return Err(fault("interpreter-returns-no-prepare-refusal"));
        }
    };
    match separation {
        Separation::Holds => Ok(SeparationOutcome::Holds),
        Separation::Unmet(step) => Ok(SeparationOutcome::Failed(step, SeparationReason::Unmet)),
        Separation::Stopped(step, evaluation) => {
            stopped_reason(*evaluation, package.checker_record(), sources).map(
                |reason| match reason {
                    Some(reason) => SeparationOutcome::Failed(step, reason),
                    None => SeparationOutcome::Exhausted,
                },
            )
        }
    }
}

/// FR-268's comparison-record separation check. It re-evaluates the pure
/// claim over the admitted observation and compares the derived path, both
/// operands and the comparison result to the record.
fn separate_comparison(
    package: &fsl_package::CheckedPackage,
    clause: &str,
    observations: &AdmittedObservations,
    record: &SeparatingWitnessRecord,
    exec: &Exec,
    output_admission: &mut OutputAdmission,
) -> Result<SeparationOutcome, ReplayRefusal> {
    let failed = |step| SeparationOutcome::Failed(step, SeparationReason::Unmet);
    if record.quantifier.is_some()
        || record.index.is_some()
        || record.trace_position.is_some()
        || record.operands.is_none()
        || record
            .decision_path
            .as_ref()
            .is_none_or(|path| path.is_empty())
    {
        return Ok(failed(SeparationStep::Quantifier));
    }
    let name = QualifiedName::unqualified(clause, exec.bounds(), exec.storage().budget())
        .map_err(|error| {
            super::name_refusal(error, exec, "replay", "state-clause-name-qualifies")
        })?;
    let evaluation = match package.evaluate_clause(&name, observations, exec) {
        Ok(evaluation) => evaluation,
        Err(CallFailure::Fault(fault)) => return Err(ReplayRefusal::Fault(fault)),
        Err(CallFailure::Cancelled(cause)) => {
            return Err(super::stop_refusal(
                Stop::Cancelled { cause },
                exec,
                "replay",
                "cancellation-has-a-stop-record",
            ));
        }
        Err(_) => return Ok(failed(SeparationStep::Domain)),
    };
    if let FamilyOutcome::Evaluated(Outcome::Stopped(stop)) = &evaluation.evaluation.outcome {
        match stop {
            // The caller's handle stopped the check: no separation was decided.
            Stop::Cancelled { .. } => {
                return Err(super::stop_refusal(
                    stop.clone(),
                    exec,
                    "replay",
                    "cancellation-has-a-stop-record",
                ));
            }
            Stop::ValueLimit { .. } | Stop::Physical(_) => {
                return Ok(SeparationOutcome::Exhausted);
            }
            Stop::Semantic(_) => {}
        }
    }
    let Some(declaration) = package.checked().state_clause(clause) else {
        return Err(ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "separation-check-resolves-state-clause",
        )));
    };
    let derived = crate::model_check::derivation::derive_separating_witness(
        package.checker_record(),
        declaration,
        &evaluation,
    )
    .map_err(ReplayRefusal::Fault)?;
    let Some(expected) = derived.and_then(|derived| derived.record) else {
        return Ok(failed(SeparationStep::Domain));
    };
    if record.deciding_comparison != expected.deciding_comparison
        || record.decision_path != expected.decision_path
    {
        return Ok(failed(SeparationStep::Quantifier));
    }
    if !fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
        &record.value_path,
        &expected.value_path,
        output_admission,
    )
    .map_err(ReplayRefusal::RuntimeValuePathComparison)?
    {
        return Ok(failed(SeparationStep::Quantifier));
    }
    let (Some(given_operands), Some(expected_operands)) = (&record.operands, &expected.operands)
    else {
        return Ok(failed(SeparationStep::Element));
    };
    if !fsl_replay_base::result::same_element(&given_operands[0], &expected_operands[0])
        || !fsl_replay_base::result::same_element(&given_operands[1], &expected_operands[1])
    {
        return Ok(failed(SeparationStep::Element));
    }
    if record.deciding_element != expected.deciding_element {
        return Ok(failed(SeparationStep::Body));
    }
    Ok(SeparationOutcome::Holds)
}

/// FR-269: why a separation-check evaluation that completed no value
/// fails its step; `None` for an exhausted meter, which is not a witness
/// failure.
#[implements("FR-090-AC-27")]
#[doc(hidden)]
pub fn stopped_reason(
    evaluation: filament_eval::Evaluation,
    graph: &SourceCheckedGraph,
    sources: &[Source],
) -> Result<Option<SeparationReason>, ReplayRefusal> {
    let fault = |invariant| ReplayRefusal::Fault(InternalFault::new("replay", invariant));
    let location = evaluation.location.clone();
    let outcome =
        convert_outcome(evaluation, graph, sources).map_err(|refusal| match *refusal {
            fsl_replay_spine::spine::RunRefusal::Fault(fault) => ReplayRefusal::Fault(fault),
            _ => fault("separation-evaluation-maps-to-an-outcome"),
        })?;
    Ok(match outcome {
        CallOutcome::FamilyIncomplete(cause) => {
            return Err(ReplayRefusal::FamilyIncomplete(Box::new(cause)));
        }
        // A cancel or deadline stop decided nothing and is the replay's own
        // stop; a bound stop leaves the separation undecided.
        CallOutcome::Incomplete(incomplete)
            if incomplete.record.cause.class() == StopClass::Interrupted =>
        {
            return Err(ReplayRefusal::Stopped(incomplete.record));
        }
        CallOutcome::Incomplete(_)
        | CallOutcome::RelationshipIncomplete(_)
        | CallOutcome::RelationshipLimit(_) => None,
        CallOutcome::Undefined { reason, .. } => Some(SeparationReason::UndefinedEvaluation {
            expression: location.ok_or_else(|| fault("undefined-evaluation-is-located"))?,
            cause: reason.to_owned(),
        }),
        CallOutcome::Refused(refusal) => {
            Some(SeparationReason::Refused(separation_refusal(refusal)))
        }
        CallOutcome::Completed(_) => return Err(fault("stopped-evaluation-completes-no-value")),
    })
}

/// Convert one evaluated-call refusal to its public separation record.
/// Shared by the separation check and the FR-269 derivation entry so both
/// preserve the same code, cause and fields.
#[doc(hidden)]
pub fn separation_refusal(refusal: CallRefusal) -> SeparationRefusal {
    let (code, fields) = match refusal {
        CallRefusal::Record { code, fields, .. } => (code, fields),
        CallRefusal::Family { code, .. } => (code, std::collections::BTreeMap::new()),
    };
    SeparationRefusal {
        code: code.code().to_owned(),
        cause: code.cause().to_owned(),
        fields: fields
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value))
            .collect(),
    }
}

#[cfg(test)]
mod witness_funding_tests;
