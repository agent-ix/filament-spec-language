// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-265 (ADR-031 SW-1 to SW-4, SW-9): derive a state clause's settlement
//! basis and, when that basis is decisive, its one separating witness
//! record, from its S6a evaluation. The FR-109 clause run
//! (`spine::check_clause`) and the FR-122 replay
//! (`replay_state_clause`) both call [`derive_separating_witness`],
//! so producer and replay derive the record the same way.


use super::CarriedStop;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::location::ExpressionLocation;
use fsl_semantics::model::intake::ModelPackageInput;


use fsl_replay_base::result::SeparatingWitnessRecord;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_engine::execute::separation_refusal;
use fsl_replay_base::result::SeparationRefusal;
use fsl_replay_spine::spine::{CallOutcome, CallValue};
use crate::spine::clause::ClauseDisposition;
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;
use fsl_replay_certificate_check::request::ReplayRequest;
use fsl_replay_base::result::StateClauseCounterexample;
use fsl_replay_base::witness::WitnessEnvelope;
use fsl_foundation::Code;
use fsl_semantics::model::observation::OutOfRange;
use std::borrow::Cow;

/// FR-269's refusal from the public state-clause witness derivation entry.
/// Each variant retains its typed cause and request locus.
#[derive(Debug, thiserror::Error)]
pub enum DerivationRefusal {
    /// FR-122 refused before the clause evaluation settled.
    #[error(transparent)]
    Replay(#[from] ReplayRefusal),
    /// FR-106 admitted an out-of-range integer in the post snapshot.
    #[error("invalid_runtime_input/invalid-value at /family_payload/observation")]
    RangeViolation(Vec<OutOfRange>),
    /// The replay executor or S6a evaluator reached a broken invariant.
    #[error("runtime_invariant: {0:?}")]
    Fault(InternalFault),
    /// The state-clause evaluation returned a catalog refusal.
    #[error("{} / {} at /family_payload/observation", .0.code, .0.cause)]
    Refused(SeparationRefusal),
    /// The evaluation meter ran out before the clause completed.
    #[error("resource_exhausted/insufficient-next-charge at /family_payload/observation")]
    Exhausted,
    /// The clause's evaluation ended undefined.
    #[error("undefined_expression/{cause} at /family_payload/observation: {expression:?}")]
    Undefined {
        /// The expression where evaluation became undefined.
        expression: ExpressionLocation,
        /// The native undefined cause.
        cause: &'static str,
        /// The scanner's scalar index when the cause is malformed-number.
        detail: Option<fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail>,
    },
    /// The clause evaluated true, so the supplied observation is not a counterexample.
    #[error("invalid_runtime_input/invalid-value at /family_payload/observation")]
    NotRefuted,
}

impl DerivationRefusal {
    /// The catalog code for this refusal.
    pub fn code(&self) -> &str {
        match self {
            Self::Replay(refusal) => refusal.code().as_str(),
            Self::RangeViolation(_) | Self::NotRefuted => Code::InvalidRuntimeInput.as_str(),
            Self::Fault(_) => Code::RuntimeInvariant.as_str(),
            Self::Refused(refusal) => &refusal.code,
            Self::Exhausted => Code::ResourceExhausted.as_str(),
            Self::Undefined { .. } => Code::UndefinedExpression.as_str(),
        }
    }

    /// The catalog cause, when this refusal has one.
    pub fn cause(&self) -> Option<&str> {
        match self {
            Self::Replay(refusal) => refusal.cause(),
            Self::RangeViolation(_) | Self::NotRefuted => Some("invalid-value"),
            Self::Fault(_) => None,
            Self::Refused(refusal) => Some(&refusal.cause),
            Self::Exhausted => Some("insufficient-next-charge"),
            Self::Undefined { cause, .. } => Some(cause),
        }
    }

    /// The wire pointer associated with this refusal, when one exists.
    pub fn pointer(&self) -> Option<Cow<'static, str>> {
        match self {
            Self::Replay(refusal) => refusal.pointer(),
            Self::Fault(_) => None,
            Self::RangeViolation(_)
            | Self::Refused(_)
            | Self::Exhausted
            | Self::Undefined { .. }
            | Self::NotRefuted => Some(Cow::Borrowed("/family_payload/observation")),
        }
    }
}

/// FR-269 (ADR-031 SW-9): re-run a state clause's replay front half and
/// derive its decisive witness without reading the payload's `witness`.
/// The clause's evaluation and witness derivation are shared with
/// [`super::state_clause_replay::replay_state_clause`] through `prepare_state_clause`.
pub(crate) fn derive_state_clause_witness(
    request: ReplayRequest,
    packages: &ModelPackageInput,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    replay_limits: ReplayLimits,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<Option<SeparatingWitnessRecord>, DerivationRefusal> {
    let bounds = ctx.bounds();
    let mut prepared = super::state_clause_replay::prepare_state_clause(
        request,
        packages,
        envelope,
        replay_limits,
        bounds,
        ctx,
    )?;
    let range_violations = prepared
        .check
        .observations
        .as_ref()
        .and_then(|observations| observations.post.as_ref())
        .map(|post| post.out_of_range.clone())
        .unwrap_or_default();
    // A stop the check carried is the derivation's refusal, never a
    // witness or its absence, except a bound reached after admission found a
    // range violation: that violation is reported first (FR-269-AC-8).
    if let Some(stop) = prepared.check.report.disposition.take_stop(&ctx) {
        return Err(match stop {
            Ok(record)
                if !range_violations.is_empty()
                    && !fsl_foundation::stop_record::is_interruption(&record) =>
            {
                DerivationRefusal::RangeViolation(range_violations)
            }
            Ok(record) => DerivationRefusal::Replay(ReplayRefusal::Stopped(record)),
            Err(refusal) => match *refusal {
                fsl_replay_spine::spine::RunRefusal::Fault(fault) => {
                    DerivationRefusal::Fault(fault)
                }
                refusal => DerivationRefusal::Replay(ReplayRefusal::PackageEvidence(Box::new(
                    refusal,
                ))),
            },
        });
    }
    let check = prepared.check;
    classify_with_range_violations(
        range_violations,
        check.report.disposition,
        check.report.witness,
        check.stopped_call,
    )
}

fn classify_clause_outcome(
    mut disposition: ClauseDisposition,
    witness: Option<SeparatingWitnessRecord>,
    stopped_call: Option<ExpressionLocation>,
) -> Result<Option<SeparatingWitnessRecord>, DerivationRefusal> {
    match &mut disposition {
        ClauseDisposition::Admit(_) | ClauseDisposition::SnapshotAdmission { .. } => {
            Err(DerivationRefusal::Replay(ReplayRefusal::Admission(
                disposition
                    .take_admission()
                    .expect("matched admission disposition"),
            )))
        }
        ClauseDisposition::EvaluateFault(_) => Err(DerivationRefusal::Fault(
            disposition.take_fault().expect("matched fault disposition"),
        )),
        ClauseDisposition::Evaluate(_) => match disposition
            .take_evaluation()
            .expect("matched evaluation disposition")
        {
            CallOutcome::Completed(CallValue::Boolean(false)) => Ok(witness),
            CallOutcome::Completed(CallValue::Boolean(true)) => Err(DerivationRefusal::NotRefuted),
            CallOutcome::Completed(_) => Err(DerivationRefusal::Fault(InternalFault::new(
                "replay",
                "state-clause-completes-a-boolean",
            ))),
            CallOutcome::Refused(refusal) => {
                Err(DerivationRefusal::Refused(separation_refusal(refusal)))
            }
            // FR-269-AC-7: a bounded evaluation keeps its stop record.
            CallOutcome::Incomplete(incomplete) => Err(DerivationRefusal::Replay(
                ReplayRefusal::Stopped(Box::new(incomplete.stop)),
            )),
            CallOutcome::FamilyIncomplete(_)
            | CallOutcome::RelationshipIncomplete(_)
            | CallOutcome::RelationshipLimit(_) => Err(DerivationRefusal::Exhausted),
            CallOutcome::Undefined {
                reason,
                location,
                detail,
                ..
            } => location.map_or_else(
                || {
                    Err(DerivationRefusal::Fault(InternalFault::new(
                        "replay",
                        "undefined-evaluation-is-located",
                    )))
                },
                |inner| {
                    // TC-3121 row 5: an undefined result inside a called
                    // body names the clause expression that ended undefined,
                    // the clause's call, keeping the body's cause.
                    Err(DerivationRefusal::Undefined {
                        expression: stopped_call.unwrap_or(inner),
                        cause: reason,
                        detail,
                    })
                },
            ),
        },
        ClauseDisposition::MissingName { .. } => Err(DerivationRefusal::Fault(InternalFault::new(
            "replay",
            "state-clause-resolved-by-name",
        ))),
        ClauseDisposition::UseSource { .. }
        | ClauseDisposition::ConsumingSlot { .. }
        | ClauseDisposition::Compile(_)
        | ClauseDisposition::UnknownLanguage { .. }
        | ClauseDisposition::ExtractionClauseCount { .. }
        | ClauseDisposition::NotAPredicate { .. }
        | ClauseDisposition::ArgumentRefusal(_)
        | ClauseDisposition::Temporal(_)
        | ClauseDisposition::PackageAdmission(_)
        | ClauseDisposition::TemporalRefusal(_)
        | ClauseDisposition::TraceRefused(_)
        | ClauseDisposition::ProgressContradiction(_)
        | ClauseDisposition::FrameViolation(_)
        | ClauseDisposition::OperationContractViolation(_)
        | ClauseDisposition::TemporalValuation(_) => Err(DerivationRefusal::Fault(
            InternalFault::new("replay", "clause-check-reports-admission-or-evaluation"),
        )),
    }
}

fn classify_with_range_violations(
    range_violations: Vec<OutOfRange>,
    disposition: ClauseDisposition,
    witness: Option<SeparatingWitnessRecord>,
    stopped_call: Option<ExpressionLocation>,
) -> Result<Option<SeparatingWitnessRecord>, DerivationRefusal> {
    if !range_violations.is_empty() {
        return Err(DerivationRefusal::RangeViolation(range_violations));
    }
    classify_clause_outcome(disposition, witness, stopped_call)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// TC-3121: an evaluator invariant fault remains the typed internal
    /// fault rather than becoming a missing witness or a replay refusal.
    #[ix_trace_rs::trace("TC-3121", "FR-269-AC-8")]
    #[test]
    fn in_crate_fault_disposition_remains_a_derivation_fault() {
        let fault = InternalFault::new("S6a", "checked-program-invariant");
        let error = classify_clause_outcome(ClauseDisposition::EvaluateFault(fault), None, None)
            .expect_err("an in-crate fault is a typed derivation refusal");
        assert_eq!(error.code(), Code::RuntimeInvariant.as_str());
        assert!(matches!(error, DerivationRefusal::Fault(_)));
    }

    /// TC-3121: an admitted range violation takes precedence over a clause
    /// evaluator fault, while the same fault without a range violation stays
    /// a runtime-invariant refusal.
    #[ix_trace_rs::trace("TC-3121", "FR-269-AC-8")]
    #[test]
    fn range_violation_precedes_an_in_crate_fault() {
        let fault = InternalFault::new("S6a", "checked-program-invariant");
        let observed = filament_exact::StorageBox::admitted(
            filament_exact::Integer::from(-1_i64),
            &fsl_replay_spine::route::test_bounds(),
            &filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 24),
        )
        .expect("the fixture observation fits storage");
        let object_type = fsl_replay_base::test_support::fixture_effective(31);
        let bounds = fsl_replay_spine::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            1 << 24,
        );
        let range_violation = OutOfRange {
            object: fsl_replay_base::test_support::fixture_object_reference(
                fsl_replay_base::test_support::fixture_universe(1),
                object_type.clone(),
                "child",
            ),
            field: filament_semantic_value::declaration::FieldRef::new(
                object_type,
                "versionNumber",
            ),
            index: None,
            range: filament_exact::StorageBox::admitted(
                filament_exact::IntegerInterval::construct(
                filament_exact::Integer::from(0_i64),
                filament_exact::Integer::from(1000_i64),
                &bounds,
                &storage,
            )
                .unwrap(),
                &bounds,
                &storage,
            )
            .expect("the fixture interval fits storage"),
            observed,
            steps: Vec::new(),
        };
        let error = classify_with_range_violations(
            vec![range_violation.clone()],
            ClauseDisposition::EvaluateFault(fault),
            None,
            None,
        )
        .expect_err("range admission takes precedence over clause evaluation");
        assert!(matches!(
            error,
            DerivationRefusal::RangeViolation(violations) if violations == vec![range_violation]
        ));
    }

    /// TC-3121: the undefined evaluator outcome keeps its native cause and
    /// source expression location at the derivation boundary.
    #[ix_trace_rs::trace("TC-3121", "FR-269-AC-7")]
    #[test]
    fn undefined_disposition_keeps_location_and_cause() {
        let location = ExpressionLocation::at(
            filament_semantic_value::location::ExpressionOwner::StateClause {
                clause: "UndefinedDivision".to_owned(),
                index: 0,
            },
            &[0],
        );
        let error = classify_clause_outcome(
            ClauseDisposition::Evaluate(CallOutcome::Undefined {
                reason: "division-by-zero",
                detail: None,
                operation: None,
                location: Some(location.clone()),
            }),
            None,
            None,
        )
        .expect_err("an undefined evaluation has no witness");
        assert_eq!(error.code(), Code::UndefinedExpression.as_str());
        assert_eq!(error.cause(), Some("division-by-zero"));
        assert!(matches!(
            error,
            DerivationRefusal::Undefined { expression, cause, detail: None }
                if expression == location && cause == "division-by-zero"
        ));
    }

    /// TC-3121 row 5: an undefined result inside a called function's body
    /// names the clause's call that ended undefined and keeps the body's
    /// cause.
    #[ix_trace_rs::trace("TC-3121", "FR-269-AC-7", "FSpec-FR-478-AC-13")]
    #[test]
    fn undefined_inside_a_called_body_names_the_clause_call() {
        let inner = ExpressionLocation::at(
            filament_semantic_value::location::ExpressionOwner::Body {
                function: "u".to_owned(),
                index: 0,
            },
            &[0],
        );
        let call = ExpressionLocation::at(
            filament_semantic_value::location::ExpressionOwner::StateClause {
                clause: "UndefinedDomain".to_owned(),
                index: 0,
            },
            &[0, 0],
        );
        let error = classify_clause_outcome(
            ClauseDisposition::Evaluate(CallOutcome::Undefined {
                reason: "malformed-number",
                operation: Some("filament.op.string.to_integer"),
                detail: Some(
                    fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail {
                        scalar_index: fsl_foundation::scalar_wire::U64String(3),
                    },
                ),
                location: Some(inner),
            }),
            None,
            Some(call.clone()),
        )
        .expect_err("an undefined evaluation has no witness");
        assert!(matches!(
            error,
            DerivationRefusal::Undefined { expression, cause, detail: Some(detail) }
                if expression == call && cause == "malformed-number" && detail.scalar_index.0 == 3
        ));
    }
}
