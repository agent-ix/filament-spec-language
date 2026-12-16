// SPDX-License-Identifier: AGPL-3.0-or-later
//! The native frame selection over an admitted package and its original model bindings.

use filament_checked::model::operation::OperationLookup;
use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_eval::FamilyOutcome;
use filament_exact::{Cancel, Meter, ScalarLimits, Value};
use filament_semantic_value::location::{ExpressionOwner, OperationClauseKind};
use fsl_eval::simulation::model::{PackageModelInput, PendingPackageForm};
use fsl_foundation::{Source, SourceIdentity};
use fsl_package::input_preparation::{InputPreparation, InputPreparationFailure};
use fsl_package::BarePackage;
use fsl_replay_spine::spine::call::convert_outcome_resolving;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::OperationMemberRecord;
use fsl_semantics::model::intake::{type_identity_segment, ModelPackageInput};
use fsl_semantics::model::observation::{
    admit_prepared_frame_invocation, AdmittedInvocation, DocumentRef, FrameFacts,
    ObservationLimits, OperationFacts, Provisions,
};
use ix_trace_rs::implements;

use super::{
    frame_disposition, settle_frame_fields, undecided_report, CallOutcome, CallValue,
    ClauseDisposition, ClauseRunReport, ClauseRunUsage, OperationContractViolation, OperationName,
    RunBinding, RunRefusal,
};

/// A frame run against a package whose handoff attests the model aliases.
pub struct PackageFrameRun<'a, 'p> {
    /// The admitted checked package and its witnesses.
    pub package: &'a BarePackage<'p>,
    /// The caller-supplied domains authenticated at package admission.
    pub packages: &'a ModelPackageInput,
    /// The original model normalization limits.
    pub model_limits: ModelNormalizationLimits,
    /// The authored selection.
    pub operation: &'a OperationName,
    /// The selected invocation and its observation provision.
    pub invocation: &'a DocumentRef,
    /// The original observation documents.
    pub provisions: Provisions<'a>,
    /// The caller's observation limits.
    pub observation_limits: ObservationLimits,
    /// The caller's evaluation limits.
    pub accounting: ScalarLimits,
    /// Explicit source provision for diagnostic rendering.
    pub sources: &'a [Source],
    /// The original cancellation token.
    pub cancel: &'a Cancel,
}

/// A package frame could not be prepared from the admitted facts.
#[derive(Debug, thiserror::Error)]
pub enum PackageFrameFailure {
    /// The original model input preparation stop.
    #[error(transparent)]
    Model(#[from] Box<PendingPackageForm>),
    /// A selected operation's declared contract has no corresponding projection.
    #[error("the package holds no checked {kind:?} clause at position {position}")]
    MissingContract {
        /// Whether the unavailable clause is a precondition or postcondition.
        kind: OperationClauseKind,
        /// Its authored index, including clauses of other languages.
        position: usize,
    },
}

/// Run the source frame semantics over the handoff's carried operation.
///
/// # Errors
/// The original package or budget failure, or a missing required contract fact.
#[implements("FR-1039-AC-19")]
pub fn run_package_frame(
    request: &PackageFrameRun<'_, '_>,
    budget: &mut NativeJoinBudget,
) -> Result<ClauseRunReport, PackageFrameFailure> {
    let report = |disposition| {
        let mut report = undecided_report(disposition);
        report.binding = Some(Box::new(RunBinding::of_admitted_package(
            request.package.package(),
        )));
        report
    };
    let missing = || {
        report(ClauseDisposition::MissingName {
            name: request.operation.to_string(),
        })
    };
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "native-run-frame",
    };
    let mut preparation = InputPreparation::new(Some(budget), request.cancel, locus);
    let Some(identity) = request
        .package
        .model_for_alias(&request.operation.model, &mut preparation)
        .map_err(preparation_failure)?
    else {
        return Ok(missing());
    };
    let model = PackageModelInput::of_with_native_budget(
        request.package,
        request.packages,
        request.model_limits,
        request.cancel,
        Some(budget),
    )
    .map_err(Box::new)?;
    let input = model.input();
    let mut preparation = InputPreparation::new(Some(budget), request.cancel, locus);
    let Some(context) = find_context(
        &model,
        identity,
        &request.operation.object,
        &mut preparation,
    )
    .map_err(preparation_failure)?
    else {
        return Ok(missing());
    };
    let name = request.operation.operation.as_str();
    let OperationLookup::Declared {
        declaring,
        operation,
    } = input.operations.resolve(input.types, context.clone(), name)
    else {
        return Ok(missing());
    };
    let Some(owner) = model
        .refinement_model()
        .declaration_key_with_work(&declaring, &mut |work| preparation.work(work.into()))
        .map_err(preparation_failure)?
    else {
        return Ok(missing());
    };
    let Some(frame) = model
        .operation_frame(owner, name, &mut preparation)
        .map_err(Box::new)?
    else {
        return Ok(missing());
    };
    let facts = FrameFacts {
        context,
        frame,
        operation: OperationFacts {
            declaring,
            declaration: operation.clone(),
        },
    };
    let admitted = match admit_prepared_frame_invocation(
        model.refinement_model(),
        input.types,
        &facts,
        request.model_limits,
        &request.provisions,
        request.invocation,
        request.observation_limits,
    ) {
        Ok(admitted) => admitted,
        Err(failure) => return Ok(report(ClauseDisposition::Admit(failure))),
    };
    let mut meter = Meter::new(request.accounting).with_cancel(request.cancel.clone());
    let mut result = report(frame_disposition(
        fsl_eval::value::bare_evaluate_frame(
            request.package,
            input.operations,
            &facts.frame,
            &admitted,
        ),
        |evaluation| convert_outcome_resolving(evaluation, |_| None, request.sources),
    ));
    if matches!(
        result.disposition,
        ClauseDisposition::Evaluate(CallOutcome::Completed(CallValue::Boolean(true)))
    ) {
        for view in &model.refinement_model().views {
            preparation
                .work(view.view.domain_package().records.len() as u128)
                .map_err(preparation_failure)?;
        }
        let declaration = model.refinement_model().operation_declaration(owner, name);
        if let Some(declaration) = declaration {
            if let Some(disposition) = run_contracts(
                request,
                &model,
                declaration,
                &admitted,
                &mut preparation,
                &mut meter,
            )?
            {
                result.disposition = disposition;
            }
        }
    }
    result.usage = ClauseRunUsage::from_meter(&meter, admitted.usage);
    settle_frame_fields(&mut result, Some(&admitted));
    Ok(result)
}

fn preparation_failure(
    failure: fsl_package::input_preparation::InputPreparationStop,
) -> Box<PendingPackageForm> {
    Box::new(InputPreparationFailure::from(failure).into())
}

fn find_context(
    model: &PackageModelInput<'_>,
    identity: &str,
    object: &filament_exact::Identifier,
    preparation: &mut InputPreparation<'_>,
) -> Result<Option<filament_exact::EffectiveId>, fsl_package::input_preparation::InputPreparationStop>
{
    for view in &model.refinement_model().views {
        let selected = &view.view.domain_package().model_selection.identity;
        preparation.work((selected.len().min(identity.len()) as u128) + 1)?;
        if selected != identity {
            continue;
        }
        for (key, effective) in view.view.type_identities() {
            preparation.work((key.node.len() as u128) + 1)?;
            if key.package == identity
                && type_identity_segment(&key.package, &key.node) == Some(object.as_str())
            {
                return Ok(Some(effective.clone()));
            }
        }
    }
    Ok(None)
}

#[implements("FR-1039-AC-19", "FR-702-AC-1", "FR-702-AC-2")]
fn run_contracts(
    request: &PackageFrameRun<'_, '_>,
    model: &PackageModelInput<'_>,
    declaration: &OperationMemberRecord,
    admitted: &AdmittedInvocation<'_>,
    preparation: &mut InputPreparation<'_>,
    meter: &mut Meter,
) -> Result<Option<ClauseDisposition>, PackageFrameFailure> {
    for (kind, clauses) in [
        (OperationClauseKind::Requires, &declaration.requires),
        (OperationClauseKind::Ensures, &declaration.ensures),
    ] {
        for source in clauses.iter().filter(|clause| clause.is_filament()) {
            let mut selected = None;
            for clause in model.imported_clauses() {
                preparation.work(1).map_err(preparation_failure)?;
                if clause.kind == kind && clause.position == source.position {
                    preparation
                        .work(clause.operation.node.len() as u128)
                        .map_err(preparation_failure)?;
                    if clause.operation == declaration.key {
                        selected = Some(clause);
                        break;
                    }
                }
            }
            let selected = selected.ok_or(PackageFrameFailure::MissingContract {
                kind,
                position: source.position,
            })?;
            let evaluation = match model.evaluate_imported_clause(
                selected,
                admitted.operation_contract_observations(),
                meter,
            ) {
                Ok(evaluation) => evaluation,
                Err(fault) => return Ok(Some(ClauseDisposition::EvaluateFault(fault))),
            };
            match evaluation.outcome {
                FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(Value::Boolean(
                    true,
                ))) => {
                    continue;
                }
                FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(Value::Boolean(
                    false,
                ))) => {
                    return Ok(Some(ClauseDisposition::OperationContractViolation(
                        OperationContractViolation {
                            operation: declaration.key.clone(),
                            operation_name: request.operation.operation.as_str().to_owned(),
                            kind,
                            position: source.position,
                            artifact: source.artifact.clone(),
                            span: source.span,
                            origin: ExpressionOwner::ModelOperationClause {
                                operation: declaration.key.node.clone(),
                                kind,
                                position: source.position,
                            },
                            member: fsl_semantics::model::operation::operation_clause_member_fields(
                                kind,
                                source.position,
                            ),
                        },
                    )));
                }
                _ => {}
            }
            let projection = selected.clause.projection();
            let clause_source = fsl_cst::diagnostic::read_source(
                SourceIdentity::new(&source.clause.package, &source.clause.node),
                &source.clause.node,
                source.text.as_bytes(),
                source.text.len(),
            )
            .ok();
            let available = match &evaluation.location {
                Some(location)
                    if matches!(
                        location.origin,
                        ExpressionOwner::ModelOperationClause { .. }
                    ) =>
                {
                    clause_source.as_slice()
                }
                _ => request.sources,
            };
            let outcome = convert_outcome_resolving(
                evaluation,
                |location| {
                    projection
                        .source_at_location(request.package, location)
                        .ok()
                        .flatten()
                },
                available,
            );
            return Ok(Some(match outcome {
                Ok(outcome) => ClauseDisposition::Evaluate(outcome),
                Err(refusal) => match *refusal {
                    RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
                    other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
                },
            }));
        }
    }
    Ok(None)
}
