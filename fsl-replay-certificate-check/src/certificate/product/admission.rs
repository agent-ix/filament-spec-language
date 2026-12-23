// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read the selected hyper clause or relation from its authenticated owner.
use crate::certificate::subject::{CheckedProductSubject, SubjectPackage};
use crate::execute::ReplayRefusal;
use crate::model_check::replay::stop_refusal;
use crate::trace_refusal::ModelTraceRefusal;
use filament_checked::model::hyper::CheckedHyperClause;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::PendingClauseForm;
use fsl_package_read::BareClauseRefusal;
use ix_trace_rs::implements;

fn shape_error(reason: &'static str) -> ReplayRefusal {
    ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::HyperShape { reason }))
}

#[implements("FR-1051-AC-4")]
fn same_owner(left: SubjectPackage<'_>, right: SubjectPackage<'_>) -> bool {
    match (left, right) {
        (
            SubjectPackage::Source { package: left, .. },
            SubjectPackage::Source { package: right, .. },
        ) => std::ptr::eq(left, right),
        (SubjectPackage::Package(left), SubjectPackage::Package(right)) => {
            std::ptr::eq(left, right)
        }
        _ => false,
    }
}

/// The checked hyper clause a product subject selects: the source owner's
/// own, or the one an admitted package owner reads for it. It has no Clone,
/// so a read clause is held, never copied.
pub enum HyperClause<'a> {
    /// The source owner's checked clause.
    Borrowed(&'a CheckedHyperClause),
    /// The clause an admitted package owner read.
    Owned(Box<CheckedHyperClause>),
}

impl core::ops::Deref for HyperClause<'_> {
    type Target = CheckedHyperClause;

    fn deref(&self) -> &CheckedHyperClause {
        match self {
            Self::Borrowed(clause) => clause,
            Self::Owned(clause) => clause,
        }
    }
}

#[implements("FR-1051-AC-4")]
pub(crate) fn hyper_clause<'a>(
    request: &CheckedProductSubject<'a>,
    ctx: &EvalContext<'_>,
) -> Result<HyperClause<'a>, ReplayRefusal> {
    let first = request
        .subjects
        .first()
        .ok_or_else(|| shape_error("no hyper subject"))?;
    if request
        .subjects
        .iter()
        .any(|subject| !same_owner(first.package, subject.package))
    {
        return Err(shape_error(
            "hyper subject belongs to another checked owner",
        ));
    }
    let clause = match first.package {
        SubjectPackage::Source { package, .. } => {
            let clause = package
                .checked()
                .hyper_clauses()
                .iter()
                .find(|clause| clause.occurrence() == Some(&request.claim))
                .ok_or_else(|| shape_error("claim does not select a checked hyper clause"))?;
            HyperClause::Borrowed(clause)
        }
        SubjectPackage::Package(owner) => {
            let (clause, _) = owner
                .hyper_clause_with_source(
                    &request.claim,
                    request.position_limit,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|failure| match failure {
                    PendingClauseForm::Read(BareClauseRefusal::Stopped(stop)) => {
                        stop_refusal(ctx, stop)
                    }
                    failure => pending_refusal(request, &failure),
                })?;
            HyperClause::Owned(Box::new(clause))
        }
    };
    if request.subjects.len() != clause.identity().aliases().len() {
        return Err(shape_error(
            "hyper subject count differs from its checked aliases",
        ));
    }
    Ok(clause)
}

/// The refusal of a package clause that did not read: its pending fact, or
/// no admitted clause.
fn pending_refusal(
    request: &CheckedProductSubject<'_>,
    failure: &PendingClauseForm,
) -> ReplayRefusal {
    match failure.pending_fact() {
        Some((fact, node)) => {
            ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::PendingClauseForm {
                clause_node: request.claim.node().clone(),
                fact,
                node: node.clone(),
            }))
        }
        None => shape_error("claim does not select an admitted hyper clause"),
    }
}

#[implements("FR-1051-AC-4", "FR-179-AC-2")]
pub(crate) fn relation_descriptor(
    request: &CheckedProductSubject<'_>,
    ctx: &EvalContext<'_>,
) -> Result<fsl_eval::simulation::model::ModelRelationDescriptor, ReplayRefusal> {
    use fsl_eval::simulation::model::ModelRelationDescriptor;
    use fsl_package_read::analysis_view::AnalysisView;
    let first = request
        .subjects
        .first()
        .ok_or_else(|| shape_error("no relation subject"))?;
    if request
        .subjects
        .iter()
        .any(|subject| !same_owner(first.package, subject.package))
    {
        return Err(shape_error(
            "relation subject belongs to another checked owner",
        ));
    }
    let relation = match first.package {
        SubjectPackage::Source { package, .. } => {
            let selected = package
                .checked()
                .step_relations()
                .iter()
                .find(|relation| relation.occurrence() == Some(&request.claim))
                .ok_or_else(|| shape_error("claim does not select a checked relation"))?;
            ModelRelationDescriptor::of_source(package, selected, ctx.bounds(), ctx.builder())
                .map_err(|failure| match failure {
                    fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                        stop_refusal(ctx, stop)
                    }
                    fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => {
                        ReplayRefusal::Stopped(Box::new(record))
                    }
                    fsl_semantics::model::observation::AdmissionFailure::Refused(_)
                    | fsl_semantics::model::observation::AdmissionFailure::Incomplete(_)
                    | fsl_semantics::model::observation::AdmissionFailure::Fault(_) => {
                        shape_error("checked relation does not admit")
                    }
                })?
        }
        SubjectPackage::Package(owner) => {
            let package = owner.package();
            let mut found = None;
            for row in package.claim_names() {
                let key = package
                    .node_key(&row.declaration, ctx.bounds(), ctx.builder())
                    .map_err(|stop| stop_refusal(ctx, stop))?;
                if key.as_ref() == Some(request.claim.node())
                    && row.occurrence.ordinal == request.claim.origin().ordinal()
                    && row.occurrence.role == filament_contract_model::CheckedOccurrenceRole::Claim
                {
                    found = Some(row);
                    break;
                }
            }
            let row =
                found.ok_or_else(|| shape_error("claim does not select an admitted relation"))?;
            let selected = fsl_package_read::analysis_view::ClaimOccurrence {
                declaration: row.declaration.clone(),
                occurrence: row.occurrence.clone(),
            };
            let form = package
                .model_relation_form(&selected, ctx.bounds(), ctx.builder())
                .map_err(|refusal| match refusal {
                    fsl_package_read::model_relation_form::ModelRelationFormRefusal::Stopped(
                        stop,
                    ) => stop_refusal(ctx, stop),
                    _ => shape_error("admitted relation form does not read"),
                })?;
            ModelRelationDescriptor::of_package(package, &form, ctx.bounds(), ctx.builder())
                .map_err(|_| shape_error("admitted relation execution bindings do not read"))?
        }
    };
    if relation.aliases().len() != request.subjects.len() {
        return Err(shape_error(
            "relation subject count differs from its checked aliases",
        ));
    }
    Ok(relation)
}
