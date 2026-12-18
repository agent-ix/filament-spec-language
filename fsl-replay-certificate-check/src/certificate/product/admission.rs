// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read the selected hyper clause or relation from its authenticated owner.
use crate::certificate::subject::{CheckedProductSubject, SubjectPackage};
use crate::execute::ReplayRefusal;
use crate::trace_refusal::ModelTraceRefusal;
use filament_checked::model::hyper::CheckedHyperClause;
use ix_trace_rs::implements;
use std::borrow::Cow;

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

#[implements("FR-1051-AC-4")]
pub(crate) fn hyper_clause<'a>(
    request: &CheckedProductSubject<'a>,
) -> Result<Cow<'a, CheckedHyperClause>, ReplayRefusal> {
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
            Cow::Borrowed(clause)
        }
        SubjectPackage::Package(owner) => {
            let (clause, _) = owner
                .hyper_clause_with_source(&request.claim, request.position_limit)
                .map_err(|failure| match failure.pending_fact() {
                    Some((fact, node)) => {
                        ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::PendingClauseForm {
                            clause_node: request.claim.node().clone(),
                            fact,
                            node: node.clone(),
                        }))
                    }
                    None => shape_error("claim does not select an admitted hyper clause"),
                })?;
            Cow::Owned(clause)
        }
    };
    if request.subjects.len() != clause.identity().aliases().len() {
        return Err(shape_error(
            "hyper subject count differs from its checked aliases",
        ));
    }
    Ok(clause)
}

#[implements("FR-1051-AC-4", "FR-179-AC-2")]
pub(crate) fn relation_descriptor(
    request: &CheckedProductSubject<'_>,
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
            ModelRelationDescriptor::of_source(package, selected).map_err(ReplayRefusal::Fault)?
        }
        SubjectPackage::Package(owner) => {
            let package = owner.package();
            let row = package
                .claim_names()
                .iter()
                .find(|row| {
                    package.node_key(&row.declaration).as_ref() == Some(request.claim.node())
                        && row.occurrence.ordinal == request.claim.origin().ordinal()
                        && row.occurrence.role
                            == filament_contract_model::CheckedOccurrenceRole::Claim
                })
                .ok_or_else(|| shape_error("claim does not select an admitted relation"))?;
            let selected = fsl_package_read::analysis_view::ClaimOccurrence {
                declaration: row.declaration.clone(),
                occurrence: row.occurrence.clone(),
            };
            let form = package
                .model_relation_form(&selected)
                .map_err(|_| shape_error("admitted relation form does not read"))?;
            ModelRelationDescriptor::of_package(package, &form)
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
