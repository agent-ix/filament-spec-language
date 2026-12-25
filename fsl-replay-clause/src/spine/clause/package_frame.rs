// SPDX-License-Identifier: AGPL-3.0-or-later
//! The native frame selection over an admitted package and its original model bindings.

use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_eval::FamilyOutcome;
use filament_exact::{Cancel, StorageBudget, Value};
use filament_semantic_value::location::{ExpressionOwner, OperationClauseKind};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{PackageModelInput, PendingPackageForm};
use fsl_foundation::{Source, SourceIdentity};
use fsl_package::input_preparation::{InputPreparation, InputPreparationFailure};
use fsl_package::BarePackage;
use fsl_replay_spine::spine::call::convert_outcome_resolving;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::OperationMemberRecord;
use fsl_semantics::model::intake::{type_identity_segment, ModelPackageInput};
use fsl_semantics::model::observation::{
    admit_prepared_frame_invocation, AdmittedInvocation, DocumentRef, ObservationLimits, Provisions,
};
use ix_trace_rs::implements;

use super::{
    frame_disposition, settle_frame_report, undecided_report, CallOutcome, CallValue,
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
    pub accounting: filament_exact::ValueLimits,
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
/// The original package refusal or caller stop, or a missing required contract fact.
#[implements("FR-1039-AC-19")]
pub fn run_package_frame(
    request: &PackageFrameRun<'_, '_>,
    storage: &StorageBudget,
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
    // The run is its own route root: its value limits and the caller's cancel.
    let bounds = fsl_replay_spine::route::route_bounds(request.accounting, request.cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    // The run's value limits bound its admission and evaluation, not the
    // reading of the package's own model, which the package's limits bound.
    let model_bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        request.cancel,
    );
    let mut preparation = InputPreparation::new(ctx.bounds(), ctx.builder(), locus);
    let Some(identity) = request
        .package
        .model_for_alias(&request.operation.model, &mut preparation)
        .map_err(preparation_failure)?
    else {
        return Ok(missing());
    };
    let model = PackageModelInput::of_bounded(
        request.package,
        request.packages,
        request.model_limits,
        &model_bounds,
        storage,
    )
    .map_err(Box::new)?;
    let input = model.input();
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
    let Some(frame) = model
        .operation_frame(context, name, &model_bounds, ctx.builder())
        .map_err(Box::new)?
    else {
        return Ok(missing());
    };
    let admitted = match admit_prepared_frame_invocation(
        model.refinement_model(),
        input.types,
        frame.facts(),
        request.model_limits,
        &request.provisions,
        request.invocation,
        request.observation_limits,
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(admitted) => admitted,
        Err(failure) => {
            return Ok(report(super::admission_disposition(
                &ctx,
                failure,
                ClauseDisposition::Admit,
            )))
        }
    };
    let mut result = report(frame_disposition(
        frame.evaluate(&admitted, &ctx),
        &ctx,
        |evaluation| convert_outcome_resolving(evaluation, |_| None, request.sources, ctx.route()),
    ));
    if matches!(
        result.disposition,
        ClauseDisposition::Evaluate(CallOutcome::Completed(CallValue::Boolean(true)))
    ) {
        {
            let mut preparation = InputPreparation::new(ctx.bounds(), ctx.builder(), locus);
            for view in &model.refinement_model().views {
                preparation
                    .poll()
                    .map_err(preparation_failure)?;
            }
        }
        let declaration = model
            .refinement_model()
            .operation_declaration(frame.owner(), name);
        if let Some(declaration) = declaration {
            if let Some(disposition) =
                run_contracts(request, &model, declaration, &admitted, locus, &mut ctx)?
            {
                result.disposition = disposition;
            }
        }
    }
    result.usage = ClauseRunUsage::from_admission(admitted.usage);
    settle_frame_report(&mut result, Some(&admitted), &ctx);
    Ok(result)
}

fn preparation_failure(
    failure: fsl_package::input_preparation::InputPreparationStop,
) -> Box<PendingPackageForm> {
    Box::new(InputPreparationFailure::from(failure).into())
}

fn find_context<'a>(
    model: &'a PackageModelInput<'_>,
    identity: &str,
    object: &filament_exact::Identifier,
    preparation: &mut InputPreparation<'_>,
) -> Result<Option<&'a filament_exact::EffectiveId>, fsl_package::input_preparation::InputPreparationStop>
{
    for view in &model.refinement_model().views {
        let selected = &view.view.domain_package().model_selection.identity;
        preparation.poll()?;
        if selected != identity {
            continue;
        }
        for (key, effective) in view.view.type_identities() {
            preparation.poll()?;
            if key.package == identity
                && type_identity_segment(&key.package, &key.node) == Some(object.as_str())
            {
                return Ok(Some(effective));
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
    locus: NativeJoinLocus,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ClauseDisposition>, PackageFrameFailure> {
    for (kind, clauses) in [
        (OperationClauseKind::Requires, &declaration.requires),
        (OperationClauseKind::Ensures, &declaration.ensures),
    ] {
        for source in clauses.iter().filter(|clause| clause.is_filament()) {
            let mut selected = None;
            let mut preparation = InputPreparation::new(ctx.bounds(), ctx.builder(), locus);
            for clause in model.imported_clauses() {
                preparation.poll().map_err(preparation_failure)?;
                if clause.kind == kind && clause.position == source.position {
                    preparation
                        .poll()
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
                ctx,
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
            // A stop while resolving a locus is the run's outcome, never a
            // missing locus.
            let region_stop = std::cell::RefCell::new(None);
            let outcome = convert_outcome_resolving(
                evaluation,
                |location| match projection.source_at_location(
                    request.package,
                    location,
                    ctx.bounds(),
                    ctx.builder(),
                ) {
                    Ok(region) => region,
                    Err(failure) => {
                        if let fsl_package::OccurrenceSourceRefusal::Stopped(stop) = failure {
                            region_stop.borrow_mut().get_or_insert(stop);
                        }
                        None
                    }
                },
                available,
                ctx.route(),
            );
            return Ok(Some(match (region_stop.into_inner(), outcome) {
                (Some(stop), _) => super::stopped_disposition(ctx, stop),
                (None, Ok(outcome)) => ClauseDisposition::Evaluate(outcome),
                (None, Err(refusal)) => match *refusal {
                    RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
                    other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
                },
            }));
        }
    }
    Ok(None)
}
