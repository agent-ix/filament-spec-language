// SPDX-License-Identifier: AGPL-3.0-or-later
//! S4 production and wire emission for FSL verification plans (FR-753).

use alloc::{string::String, vec};
use filament_contract_model::CheckedOccurrence;
use fsl_semantics::check::claim_reads_clock;
use ix_trace_rs::implements;

use crate::verification_plan::{
    self, VerificationPlan, VerificationPlanClaim, VerificationPlanDeclarationKey,
    VerificationPlanEdge, VerificationPlanIdentity, VerificationPlanMethod, VerificationPlanNode,
    VerificationPlanSource, VerificationPlanSourceLocation, VERIFICATION_PLAN_FORMAT,
};
use crate::CheckedPackage;
use fsl_package_base::EmitRefusal;

/// Write the native plan wire shape without traversing recursive identities
/// through their generic Serde implementations.
///
/// # Errors
///
/// Returns the JSON writer's error for a fixed-depth scalar or metadata field.
#[implements("FR-753-AC-3", "FR-356-AC-14")]
pub fn write_verification_plan(plan: &VerificationPlan) -> Result<Vec<u8>, serde_json::Error> {
    verification_plan::native::write(plan)
}

/// Emit each checked plan as its own `filament.verification-plan/v1`
/// document, retaining all package and declaration bindings from S3.
///
/// # Errors
///
/// [`clock_claim_unnamed`] when a step names a clock-reading probability
/// claim: no plan is written.
#[implements("FR-254-AC-17")]
#[implements("FR-753-AC-3", "FR-356-AC-14")]
pub fn emit_verification_plans(
    package: &CheckedPackage,
) -> Result<Vec<VerificationPlan>, EmitRefusal> {
    let graph = package.checker_record();
    if graph
        .verification_plans()
        .iter()
        .flat_map(|plan| &plan.steps)
        .any(|step| {
            graph
                .checked()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name() == step.claim.name)
                .is_some_and(claim_reads_clock)
        })
    {
        return Err(clock_claim_unnamed());
    }
    Ok(package
        .checker_record()
        .verification_plans()
        .iter()
        .enumerate()
        .map(|(plan_index, plan)| {
            let source = package
                .checker_record()
                .verification_plan_source(&plan.name.name)
                .unwrap_or_else(|| package.checker_record().source());
            VerificationPlan {
                format: VERIFICATION_PLAN_FORMAT.into(),
                package: package.checked().package_name().into(),
                plan: VerificationPlanIdentity {
                    name: plan.name.name.clone(),
                    qualified_name: vec![plan.name.name.clone()],
                    source_location: VerificationPlanSourceLocation {
                        source: VerificationPlanSource {
                            authority: source.authority().into(),
                            identity: source.identity().into(),
                        },
                        start: plan.span.start as u64,
                        end: plan.span.end as u64,
                    },
                },
                profile: plan.profile.alias.clone(),
                nodes: plan
                    .steps
                    .iter()
                    .enumerate()
                    .map(|(step_index, step)| {
                        let (node, origin) = claim_site(
                            package,
                            &step.claim.name,
                            &step.claim.segments,
                            &step.method.name,
                            source,
                        )
                        .expect("S3 accepted this plan claim");
                        let key = package
                            .checker_record()
                            .verification_plan_domain_key(plan_index, step_index)
                            .expect("S3 accepted and resolved this model domain");
                        VerificationPlanNode {
                            name: step.name.name.clone(),
                            claim: VerificationPlanClaim {
                                node: verification_plan::native::from_structural(
                                    &crate::wire_id::structural_id(&node),
                                ),
                                occurrence: CheckedOccurrence {
                                    role: serde_json::from_value(serde_json::Value::String(
                                        origin.role().as_str().into(),
                                    ))
                                    .expect("an occurrence role is a checked occurrence role"),
                                    ordinal: origin.ordinal(),
                                },
                            },
                            method: method_semantics(&step.method.name, step.bound.is_some()),
                            domain: VerificationPlanDeclarationKey {
                                package: key.package.clone(),
                                node: key.node.clone(),
                            },
                            bound: step.bound.clone(),
                        }
                    })
                    .collect(),
                edges: plan
                    .steps
                    .iter()
                    .flat_map(|step| {
                        step.depends.iter().map(|dependency| VerificationPlanEdge {
                            from: step.name.name.clone(),
                            to: dependency.name.clone(),
                            edge_type: "requires".into(),
                        })
                    })
                    .collect(),
            }
        })
        .collect())
}

/// The refusal of an output that would name a clock-reading probability
/// claim by the key its source was checked at. The package writer rekeys the
/// claim's timed-model nodes and with them the claim, so the package holds no
/// node of that key.
#[implements("FR-254-AC-17")]
pub fn clock_claim_unnamed() -> EmitRefusal {
    fsl_package_base::EmitRefusal::RequirementNotEmitted {
        kind: "probabilistic-satisfaction",
        shape: "clock-reading claim named outside its package",
    }
}

/// The checked node and claim occurrence of the claim S3 resolved by `name`
/// (FSpec FR-192 "Source form"): a temporal clause, a state clause, a
/// state-graph, hybrid, hyper, refinement or probabilistic claim.
#[implements("FSpec-FR-192-AC-13", "FSpec-FR-192-AC-14")]
fn claim_site(
    package: &CheckedPackage,
    claim_name: &str,
    claim_segments: &[String],
    method: &str,
    source: &fsl_foundation::source::provenance::RawSourceRef,
) -> Option<(filament_exact::NodeKey, filament_exact::Origin)> {
    let graph = package.checker_record();
    if let [qualifier, imported_name] = claim_segments {
        let imported = graph.imported_graph_for_source(source, qualifier)?;
        return claim_site_in_graph(imported, imported_name);
    }
    if method == "model_based_test" {
        if let [model, object, operation] = claim_segments {
            let model = filament_exact::Identifier::new(model.clone()).ok()?;
            let object = filament_exact::Identifier::new(object.clone()).ok()?;
            let operation = filament_exact::Identifier::new(operation.clone()).ok()?;
            let selection = graph.resolve_operation(&model, &object, &operation)?;
            let (_, frame) = graph.operation_frame(&selection)?;
            return Some((frame.frame(), frame.frame_origin().clone()));
        }
    }
    claim_site_in_graph(graph, claim_name)
}

fn claim_site_in_graph(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    name: &str,
) -> Option<(filament_exact::NodeKey, filament_exact::Origin)> {
    let split = |key: &filament_semantic_value::provenance::OccurrenceKey| {
        (key.node().clone(), key.origin().clone())
    };
    if let Some(clause) = graph
        .checked()
        .temporal_clauses()
        .iter()
        .find(|clause| clause.clause().name() == name)
    {
        return Some((clause.identity().clone(), clause.claim().clone()));
    }
    if let Some(clause) = graph.checked().state_clause(name) {
        return Some((clause.identity().clone(), clause.claim().clone()));
    }
    if let Some(site) = graph
        .hybrid_claim_sites()
        .iter()
        .find(|site| site.name == name)
    {
        return Some((site.identity.clone(), site.claim.clone()));
    }
    if let Some(callable) = graph.checked().functions().callable(name) {
        return graph
            .occurrences()
            .find(|(node, _, _)| node == callable.identity())
            .map(|(node, origin, _)| (node, origin));
    }
    graph
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == name)
        .and_then(|claim| claim.occurrence())
        .or_else(|| {
            graph
                .checked()
                .hyper_clauses()
                .iter()
                .find(|clause| clause.name() == name)
                .and_then(|clause| clause.occurrence())
        })
        .or_else(|| {
            graph
                .checked()
                .refinements()
                .iter()
                .zip(graph.refinement_facts())
                .find(|(refinement, _)| refinement.name() == name)
                .and_then(|(_, facts)| facts.requirement_occurrence())
        })
        .or_else(|| {
            graph
                .checked()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name() == name)
                .and_then(|claim| claim.occurrence())
        })
        .map(split)
}

#[ix_trace_rs::string_edge]
fn method_semantics(name: &str, bounded: bool) -> VerificationPlanMethod {
    let (kind, evidence_kind) = match name {
        "model_check" => ("temporal-satisfaction", vec!["proof", "refutation"]),
        "contract_check" => ("operation-contract", vec!["proof", "refutation"]),
        "value_check" => ("value-validity", vec!["proof", "refutation"]),
        "probabilistic_exact" => ("probabilistic-satisfaction", vec!["exact"]),
        "probabilistic_statistical" => ("probabilistic-satisfaction", vec!["statistical"]),
        "hybrid_solver" => ("temporal-satisfaction", vec!["solver-result"]),
        "schedulability" => ("schedulability", vec!["proof", "refutation"]),
        "model_based_test" => ("temporal-satisfaction", vec!["tested", "refutation"]),
        "simulate" => ("temporal-satisfaction", vec!["simulation-runs"]),
        "replay" => ("finite-replay", vec!["replay-disposition"]),
        _ => unreachable!("S3 admits only the closed verification method vocabulary"),
    };
    VerificationPlanMethod {
        name: name.into(),
        kind: kind.into(),
        extent: if bounded { "bounded" } else { "unbounded" }.into(),
        evidence_kind: evidence_kind.into_iter().map(Into::into).collect(),
    }
}
