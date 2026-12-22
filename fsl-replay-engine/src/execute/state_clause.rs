// SPDX-License-Identifier: AGPL-3.0-or-later
//! Engine-side witness/separation helpers shared by replay and derivation.

use filament_eval::{CallFailure, FamilyOutcome};
use filament_exact::{Outcome, Stop};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::value::{CheckedPackageEvaluation, Separation, WitnessClaim};
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::source::Source;
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::witness::SeparationStep;
use fsl_foundation::{QualifiedName, QualifiedNameError};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::observation::AdmittedObservations;
use ix_trace_rs::implements;

use crate::execute::ReplayRefusal;
use fsl_replay_base::result::{
    DecidingElement, SeparatingWitnessRecord, SeparationReason, SeparationRefusal, WitnessCheck,
    WitnessFailure,
};
use fsl_replay_spine::spine::call::convert_outcome;
use fsl_replay_spine::spine::{CallOutcome, CallRefusal};

#[doc(hidden)]
pub fn separating_records_equal_with_funding(
    left: &SeparatingWitnessRecord,
    right: &SeparatingWitnessRecord,
    ctx: &EvalContext<'_>,
    owner: &mut OutputAdmission,
) -> Result<bool, ReplayRefusal> {
    let operands_equal = match (&left.operands, &right.operands) {
        (Some(left), Some(right)) => same_operands(left, right, ctx)?,
        (None, None) => true,
        _ => false,
    };
    let w = WireLimits {
        bounds: ctx.bounds(),
        storage: ctx.builder(),
    };
    let elements_equal = left
        .deciding_element
        .same_as(&right.deciding_element, &w)
        .map_err(|stop| super::stop_refusal(ctx, stop))?;
    if left.quantifier != right.quantifier
        || left.deciding_comparison != right.deciding_comparison
        || !operands_equal
        || left.decision_path != right.decision_path
        || !elements_equal
        || left.index != right.index
        || left.trace_position != right.trace_position
    {
        return Ok(false);
    }
    fsl_foundation::runtime_value_path::runtime_value_path_equal(
        &left.value_path,
        &right.value_path,
        ctx.bounds(),
        ctx.builder(),
        owner,
    )
    .map_err(ReplayRefusal::RuntimeValuePathComparison)
}

/// Whether two operand pairs are the same elements, under the route's
/// bounds and storage; a stop of the comparison is carried.
fn same_operands(
    left: &[filament_exact::Value; 2],
    right: &[filament_exact::Value; 2],
    ctx: &EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    let w = WireLimits {
        bounds: ctx.bounds(),
        storage: ctx.builder(),
    };
    let same = |left, right| {
        fsl_replay_base::result::same_element(left, right, &w)
            .map_err(|stop| super::stop_refusal(ctx, stop))
    };
    Ok(same(&left[0], &right[0])? && same(&left[1], &right[1])?)
}

/// FR-269: the witness check of a matching `record` whose separation check
/// ended `outcome`: it agrees when the check holds, disagrees naming the
/// failing step and reason when it fails, and the stop carried as
/// [`ReplayRefusal::Stopped`] when a limit or cancellation ended it.
#[doc(hidden)]
pub fn settle_separation(
    outcome: SeparationOutcome,
    given: Option<&SeparatingWitnessRecord>,
    record: &SeparatingWitnessRecord,
    ctx: &EvalContext<'_>,
    output_admission: &mut OutputAdmission,
) -> Result<WitnessCheck, ReplayRefusal> {
    match outcome {
        SeparationOutcome::Holds => Ok(WitnessCheck::Agrees(Some(Box::new(
            clone_witness_with_funding(record, ctx, output_admission)?,
        )))),
        SeparationOutcome::Failed(step, reason) => Ok(WitnessCheck::Disagrees {
            given: given
                .map(|record| clone_witness_with_funding(record, ctx, output_admission))
                .transpose()?
                .map(Box::new),
            derived: Some(Box::new(clone_witness_with_funding(
                record,
                ctx,
                output_admission,
            )?)),
            failure: WitnessFailure::Separation { step, reason },
        }),
        SeparationOutcome::Stopped(stop) => Err(ReplayRefusal::Stopped(stop)),
    }
}

#[doc(hidden)]
pub fn clone_witness_with_funding(
    record: &SeparatingWitnessRecord,
    ctx: &EvalContext<'_>,
    output_admission: &mut OutputAdmission,
) -> Result<SeparatingWitnessRecord, ReplayRefusal> {
    ctx.bounds()
        .poll()
        .map_err(|stop| super::stop_refusal(ctx, stop))?;
    output_admission
        .admit_projected_nodes(1)
        .map_err(ReplayRefusal::OutputAdmission)?;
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
    let _held = ctx
        .builder()
        .reserve(filament_exact::length_amount(requested))
        .map_err(|stop| super::stop_refusal(ctx, stop))?;
    copy_witness(record, ctx.bounds(), ctx.builder()).map_err(|stop| super::stop_refusal(ctx, stop))
}

/// A copy of `path` under the caller's bounds: a map key is a kernel value.
fn copy_value_path(
    path: &filament_semantic_value::value_path::RuntimeValuePath,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_semantic_value::value_path::RuntimeValuePath, Stop> {
    use filament_semantic_value::value_path::ValuePathStep;
    let mut steps = Vec::with_capacity(path.steps.len());
    for step in &path.steps {
        bounds.poll()?;
        steps.push(match step {
            ValuePathStep::Field(name) => ValuePathStep::Field(name.clone()),
            ValuePathStep::OptionValue => ValuePathStep::OptionValue,
            ValuePathStep::Member(name) => ValuePathStep::Member(name.clone()),
            ValuePathStep::Index(index) => ValuePathStep::Index(*index),
            ValuePathStep::MapKey(key) => ValuePathStep::MapKey(key.checked_copy(bounds, storage)?),
            ValuePathStep::Reference(reference) => ValuePathStep::Reference(reference.clone()),
        });
    }
    Ok(filament_semantic_value::value_path::RuntimeValuePath {
        observation: path.observation.clone(),
        subject: path.subject.clone(),
        steps,
    })
}

/// A copy of `record` under the caller's bounds and storage.
///
/// # Errors
/// The kernel stop of a copied value or path.
pub fn copy_witness(
    record: &SeparatingWitnessRecord,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<SeparatingWitnessRecord, filament_exact::Stop> {
    let operands = match &record.operands {
        Some([left, right]) => Some([
            left.checked_copy(bounds, storage)?,
            right.checked_copy(bounds, storage)?,
        ]),
        None => None,
    };
    Ok(SeparatingWitnessRecord {
        quantifier: record.quantifier.clone(),
        deciding_comparison: record.deciding_comparison.clone(),
        operands,
        decision_path: record.decision_path.clone(),
        deciding_element: match &record.deciding_element {
            DecidingElement::Value(value) => {
                DecidingElement::Value(value.checked_copy(bounds, storage)?)
            }
            DecidingElement::Protocol(text) => DecidingElement::Protocol(text.clone()),
        },
        index: record.index,
        value_path: copy_value_path(&record.value_path, bounds, storage)?,
        trace_position: record.trace_position.clone(),
    })
}

/// FR-268's separation check, settled: it holds, it fails at a step for a
/// reason (FR-269), or a limit or cancellation stopped it.
#[derive(Clone, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub enum SeparationOutcome {
    /// Every step passed.
    Holds,
    /// The step failed, for the reason.
    Failed(SeparationStep, SeparationReason),
    /// A value limit or cancellation stopped a step: the carried stop.
    Stopped(Box<StopRecord>),
}

/// FR-268: run the separation check of `record` over the state clause
/// named `clause` and its admitted `observations`, under `ctx`, and settle
/// the answer: an `undefined` step evaluation as `UndefinedEvaluation` naming
/// the expression and its reason, a refused one as its refusal record, a
/// limit or cancellation as [`SeparationOutcome::Stopped`].
#[doc(hidden)]
pub fn separate(
    package: &fsl_package::CheckedPackage,
    clause: &str,
    observations: &AdmittedObservations,
    record: &SeparatingWitnessRecord,
    sources: &[Source],
    ctx: &mut EvalContext<'_>,
    output_admission: &mut OutputAdmission,
) -> Result<SeparationOutcome, ReplayRefusal> {
    let fault = |invariant| ReplayRefusal::Fault(InternalFault::new("replay", invariant));
    if record.deciding_comparison.is_some() {
        return separate_comparison(package, clause, observations, record, ctx, output_admission);
    }
    // A state clause's record always carries its index (ADR-031 SW-5);
    // a record without one names no element to check.
    let Some(index) = record.index else {
        return Ok(SeparationOutcome::Failed(
            SeparationStep::Element,
            SeparationReason::Unmet,
        ));
    };
    let qualified = QualifiedName::unqualified(clause, ctx.bounds(), ctx.builder()).map_err(
        |error| match error {
            QualifiedNameError::Stopped(stop) => super::stop_refusal(ctx, stop),
            QualifiedNameError::Invalid(_) => fault("state-clause-name-qualifies"),
        },
    )?;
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
    let separation = match package.check_separation(&qualified, observations, claim, ctx) {
        Ok(separation) => separation,
        Err(CallFailure::Fault(fault)) => return Err(ReplayRefusal::Fault(fault)),
        // Separation evaluates the checked package through the interpreter;
        // it has no host-body registration path.
        Err(CallFailure::Body(_)) => unreachable!("separation registers no host bodies"),
        Err(CallFailure::Storage { stop, .. }) => return Err(super::stop_refusal(ctx, stop)),
        Err(CallFailure::Stopped(stop)) => {
            return Err(ReplayRefusal::NativeExpansion(
                fsl_eval::simulation::ExpansionFailure::Stopped(*stop),
            ));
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
        Err(CallFailure::Cancelled(cause)) => {
            return Err(super::stop_refusal(ctx, Stop::Cancelled { cause }));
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
            stopped_reason(*evaluation, package.checker_record(), sources, ctx).map(|reason| {
                match reason {
                    Ok(reason) => SeparationOutcome::Failed(step, reason),
                    Err(stop) => SeparationOutcome::Stopped(stop),
                }
            })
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
    ctx: &mut EvalContext<'_>,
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
    let name = QualifiedName::unqualified(clause, ctx.bounds(), ctx.builder()).map_err(
        |error| match error {
            QualifiedNameError::Stopped(stop) => super::stop_refusal(ctx, stop),
            QualifiedNameError::Invalid(_) => {
                ReplayRefusal::Fault(InternalFault::new("replay", "state-clause-name-qualifies"))
            }
        },
    )?;
    let mut evaluation = match package.evaluate_clause(&name, observations, ctx) {
        Ok(evaluation) => evaluation,
        Err(CallFailure::Fault(fault)) => return Err(ReplayRefusal::Fault(fault)),
        Err(CallFailure::Stopped(stop)) => {
            return Err(ReplayRefusal::NativeExpansion(
                fsl_eval::simulation::ExpansionFailure::Stopped(*stop),
            ));
        }
        Err(_) => return Ok(failed(SeparationStep::Domain)),
    };
    if let FamilyOutcome::Evaluated(Outcome::Stopped(stop)) = &evaluation.evaluation.outcome {
        if !matches!(stop, Stop::Semantic(_)) {
            return match ctx.portable_stop(stop.clone(), evaluation.evaluation.stop.as_deref()) {
                Ok(record) => Ok(SeparationOutcome::Stopped(record)),
                Err(not_a_stop) => Err(ReplayRefusal::ValueMaterialization(not_a_stop.0)),
            };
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
        &mut evaluation,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|error| match error {
        crate::model_check::derivation::DerivationError::Fault(fault) => {
            ReplayRefusal::Fault(fault)
        }
        crate::model_check::derivation::DerivationError::Stopped(stop) => {
            super::stop_refusal(ctx, stop)
        }
    })?;
    let Some(expected) = derived.and_then(|derived| derived.record) else {
        return Ok(failed(SeparationStep::Domain));
    };
    if record.deciding_comparison != expected.deciding_comparison
        || record.decision_path != expected.decision_path
    {
        return Ok(failed(SeparationStep::Quantifier));
    }
    if !fsl_foundation::runtime_value_path::runtime_value_path_equal(
        &record.value_path,
        &expected.value_path,
        ctx.bounds(),
        ctx.builder(),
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
    if !same_operands(given_operands, expected_operands, ctx)? {
        return Ok(failed(SeparationStep::Element));
    }
    let w = WireLimits {
        bounds: ctx.bounds(),
        storage: ctx.builder(),
    };
    let same_element = record
        .deciding_element
        .same_as(&expected.deciding_element, &w)
        .map_err(|stop| super::stop_refusal(ctx, stop))?;
    if !same_element {
        return Ok(failed(SeparationStep::Body));
    }
    Ok(SeparationOutcome::Holds)
}

/// FR-269: why a separation-check evaluation that completed no value
/// fails its step, or, for a value limit or cancellation, which is not a
/// witness failure, the carried stop.
#[implements("FR-090-AC-27")]
#[doc(hidden)]
pub fn stopped_reason(
    evaluation: filament_eval::Evaluation,
    graph: &SourceCheckedGraph,
    sources: &[Source],
    ctx: &EvalContext<'_>,
) -> Result<Result<SeparationReason, Box<StopRecord>>, ReplayRefusal> {
    let fault = |invariant| ReplayRefusal::Fault(InternalFault::new("replay", invariant));
    let location = evaluation.location.clone();
    let outcome =
        convert_outcome(evaluation, graph, sources, ctx.route()).map_err(
            |refusal| match *refusal {
                fsl_replay_spine::spine::RunRefusal::Fault(fault) => ReplayRefusal::Fault(fault),
                fsl_replay_spine::spine::RunRefusal::KernelStop(stop) => {
                    ReplayRefusal::ValueMaterialization(stop)
                }
                _ => fault("separation-evaluation-maps-to-an-outcome"),
            },
        )?;
    Ok(match outcome {
        CallOutcome::FamilyIncomplete(cause) => {
            return Err(ReplayRefusal::FamilyIncomplete(Box::new(cause)));
        }
        CallOutcome::Incomplete(incomplete) => Err(Box::new(incomplete.stop)),
        // A state clause's separation admits no relationship.
        CallOutcome::RelationshipIncomplete(_) | CallOutcome::RelationshipLimit(_) => {
            return Err(fault("separation-check-admits-no-relationship"));
        }
        CallOutcome::Undefined { reason, .. } => Ok(SeparationReason::UndefinedEvaluation {
            expression: location.ok_or_else(|| fault("undefined-evaluation-is-located"))?,
            cause: reason.to_owned(),
        }),
        CallOutcome::Refused(refusal) => Ok(SeparationReason::Refused(separation_refusal(refusal))),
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
