// SPDX-License-Identifier: AGPL-3.0-or-later
//! S4 production and wire emission for FSL verification plans (FR-753).

use alloc::{string::String, vec, vec::Vec};
use core::marker::PhantomData;
use filament_contract_model::{CheckedNodeId, CheckedNodePathSegment, CheckedOccurrence};
use filament_exact::{Bounds, Identifier, SemanticStop, Stop, StorageBudget};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use fsl_semantics::check::claim_reads_clock;
use ix_trace_rs::implements;
use serde::Serialize;
use serde_json::ser::{CompactFormatter, Formatter};

use crate::verification_plan::{
    VerificationPlan, VerificationPlanClaim, VerificationPlanDeclarationKey, VerificationPlanEdge,
    VerificationPlanIdentity, VerificationPlanMethod, VerificationPlanNode,
    VerificationPlanNodeIdentity, VerificationPlanPathSegment, VerificationPlanSource,
    VerificationPlanSourceLocation, VERIFICATION_PLAN_FORMAT,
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
    write_native(plan)
}

/// Emit each checked plan as its own `filament.verification-plan/v1`
/// document, retaining all package and declaration bindings from S3.
///
/// # Errors
///
/// [`clock_claim_unnamed`] when a step names a clock-reading probability
/// claim: no plan is written. The caller's stop when `bounds` or `storage`
/// stops a lookup.
#[implements("FR-254-AC-17")]
#[implements("FR-753-AC-3", "FR-356-AC-14")]
pub fn emit_verification_plans(
    package: &CheckedPackage,
    bounds: &Bounds,
    storage: &StorageBudget,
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
    package
        .checker_record()
        .verification_plans()
        .iter()
        .enumerate()
        .map(
            |(plan_index, plan)| -> Result<VerificationPlan, EmitRefusal> {
                let source = package
                    .checker_record()
                    .verification_plan_source(&plan.name.name)
                    .unwrap_or_else(|| package.checker_record().source());
                Ok(VerificationPlan {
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
                        .map(
                            |(step_index, step)| -> Result<VerificationPlanNode, EmitRefusal> {
                                let (node, origin) = claim_site(
                                    package,
                                    &step.claim.name,
                                    &step.claim.segments,
                                    &step.method.name,
                                    source,
                                    bounds,
                                    storage,
                                )?
                                .ok_or(EmitRefusal::ProtocolResultInvariant)?;
                                let key = package
                                    .checker_record()
                                    .verification_plan_domain_key(plan_index, step_index)
                                    .ok_or(EmitRefusal::ProtocolResultInvariant)?;
                                Ok(VerificationPlanNode {
                                    name: step.name.name.clone(),
                                    claim: VerificationPlanClaim {
                                        node: from_structural(&crate::wire_id::structural_id(
                                            &node,
                                        ))?,
                                        occurrence: CheckedOccurrence {
                                            role: serde_json::from_value(
                                                serde_json::Value::String(
                                                    origin.role().as_str().into(),
                                                ),
                                            )
                                            .map_err(|_| EmitRefusal::ProtocolResultInvariant)?,
                                            ordinal: origin.ordinal(),
                                        },
                                    },
                                    method: method_semantics(
                                        &step.method.name,
                                        step.bound.is_some(),
                                    ),
                                    domain: VerificationPlanDeclarationKey {
                                        package: key.package.clone(),
                                        node: key.node.clone(),
                                    },
                                    bound: step.bound.clone(),
                                })
                            },
                        )
                        .collect::<Result<Vec<_>, _>>()?,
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
                })
            },
        )
        .collect()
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<(filament_exact::NodeKey, filament_exact::Origin)>, Stop> {
    let graph = package.checker_record();
    if let [qualifier, imported_name] = claim_segments {
        let Some(imported) = graph.imported_graph_for_source(source, qualifier) else {
            return Ok(None);
        };
        return claim_site_in_graph(imported, imported_name, bounds, storage);
    }
    if method == "model_based_test" {
        if let [model, object, operation] = claim_segments {
            let identifier =
                |text: &String| match Identifier::construct(text.clone(), bounds, storage) {
                    Ok(identifier) => Ok(Some(identifier)),
                    Err(Stop::Semantic(SemanticStop::InvalidIdentifier)) => Ok(None),
                    Err(stop) => Err(stop),
                };
            let (Some(model), Some(object), Some(operation)) = (
                identifier(model)?,
                identifier(object)?,
                identifier(operation)?,
            ) else {
                return Ok(None);
            };
            let Some(selection) = graph.resolve_operation(&model, &object, &operation) else {
                return Ok(None);
            };
            let Some((_, frame)) = graph.operation_frame(&selection, bounds, storage)? else {
                return Ok(None);
            };
            return Ok(Some((frame.frame(), frame.frame_origin().clone())));
        }
    }
    claim_site_in_graph(graph, claim_name, bounds, storage)
}

fn claim_site_in_graph(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    name: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<(filament_exact::NodeKey, filament_exact::Origin)>, Stop> {
    let split = |key: &filament_semantic_value::provenance::OccurrenceKey| {
        (key.node().clone(), key.origin().clone())
    };
    if let Some(clause) = graph
        .checked()
        .temporal_clauses()
        .iter()
        .find(|clause| clause.clause().name() == name)
    {
        return Ok(Some((clause.identity().clone(), clause.claim().clone())));
    }
    if let Some(clause) = graph.checked().state_clause(name) {
        return Ok(Some((clause.identity().clone(), clause.claim().clone())));
    }
    if let Some(site) = graph
        .hybrid_claim_sites()
        .iter()
        .find(|site| site.name == name)
    {
        return Ok(Some((site.identity.clone(), site.claim.clone())));
    }
    if let Some(callable) = graph.checked().functions().callable(name) {
        return Ok(graph
            .occurrences(bounds, storage)?
            .find(|(node, _, _)| node == callable.identity())
            .map(|(node, origin, _)| (node, origin)));
    }
    Ok(graph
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
        .map(split))
}

#[ix_trace_rs::string_edge]
#[implements("FR-753-AC-8")]
fn method_semantics(name: &str, bounded: bool) -> VerificationPlanMethod {
    VerificationPlanMethod::named(name, bounded)
        .expect("S3 admits only the closed verification method vocabulary")
}

#[implements("FR-753-AC-3", "FR-356-AC-14")]
pub(crate) fn from_structural(
    identity: &CheckedNodeId,
) -> Result<VerificationPlanNodeIdentity, EmitRefusal> {
    fold(&mut StructuralIdentity(PhantomData), identity)?
        .ok_or(EmitRefusal::ProtocolResultInvariant)
}

struct StructuralIdentity<'a>(PhantomData<&'a CheckedNodeId>);

impl<'a> Fold for StructuralIdentity<'a> {
    type Node = &'a CheckedNodeId;
    type Frame = &'a CheckedNodeId;
    type Out = Option<VerificationPlanNodeIdentity>;
    type Err = EmitRefusal;

    #[implements("FR-753-AC-3", "FR-356-AC-14")]
    fn enter(
        &mut self,
        identity: Self::Node,
        children: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, Self::Out>, EmitRefusal> {
        for segment in &identity.path {
            match segment {
                CheckedNodePathSegment::Name(_) => {}
                CheckedNodePathSegment::Node(node) => children.push(node.as_ref()),
                CheckedNodePathSegment::Index(_)
                | CheckedNodePathSegment::Operand(_)
                | CheckedNodePathSegment::Dependency { .. } => {
                    return Err(EmitRefusal::ProtocolResultInvariant);
                }
            }
        }
        Ok(Entered::Open(identity))
    }

    #[implements("FR-753-AC-3", "FR-356-AC-14")]
    fn exit(
        &mut self,
        identity: Self::Frame,
        children: &mut [Self::Out],
    ) -> Result<Self::Out, EmitRefusal> {
        let mut children = children.iter_mut();
        let mut path = Vec::with_capacity(identity.path.len());
        for segment in &identity.path {
            match segment {
                CheckedNodePathSegment::Name(name) => {
                    path.push(VerificationPlanPathSegment::Name(name.to_string()));
                }
                CheckedNodePathSegment::Node(_) => {
                    let child = children
                        .next()
                        .and_then(Option::take)
                        .ok_or(EmitRefusal::ProtocolResultInvariant)?;
                    path.push(VerificationPlanPathSegment::Node(Box::new(child)));
                }
                CheckedNodePathSegment::Index(_)
                | CheckedNodePathSegment::Operand(_)
                | CheckedNodePathSegment::Dependency { .. } => {
                    return Err(EmitRefusal::ProtocolResultInvariant);
                }
            }
        }
        Ok(Some(VerificationPlanNodeIdentity {
            package: identity.package.to_string(),
            path,
            ordinal: identity.ordinal,
        }))
    }
}

#[implements("FR-753-AC-3", "FR-356-AC-14")]
fn write_native(plan: &VerificationPlan) -> Result<Vec<u8>, serde_json::Error> {
    let mut text = PlanWriter {
        bytes: Vec::new(),
        marker: PhantomData,
    };
    let mut formatter = CompactFormatter;
    formatter
        .begin_object(&mut text.bytes)
        .map_err(serde_json::Error::io)?;
    text.field("format", &plan.format, true)?;
    text.field("package", &plan.package, false)?;
    text.field("plan", &plan.plan, false)?;
    text.field("profile", &plan.profile, false)?;
    text.key("nodes", false)?;
    formatter
        .begin_array(&mut text.bytes)
        .map_err(serde_json::Error::io)?;
    for (index, node) in plan.nodes.iter().enumerate() {
        formatter
            .begin_array_value(&mut text.bytes, index == 0)
            .map_err(serde_json::Error::io)?;
        formatter
            .begin_object(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        text.field("name", &node.name, true)?;
        text.key("claim", false)?;
        formatter
            .begin_object(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        text.key("node", true)?;
        fold(&mut text, PlanAction::Identity(&node.claim.node))?;
        formatter
            .end_object_value(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        text.field("occurrence", &node.claim.occurrence, false)?;
        formatter
            .end_object(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        formatter
            .end_object_value(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        text.field("method", &node.method, false)?;
        text.field("domain", &node.domain, false)?;
        if let Some(bound) = &node.bound {
            text.field("bound", bound, false)?;
        }
        formatter
            .end_object(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        formatter
            .end_array_value(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
    }
    formatter
        .end_array(&mut text.bytes)
        .map_err(serde_json::Error::io)?;
    formatter
        .end_object_value(&mut text.bytes)
        .map_err(serde_json::Error::io)?;
    text.field("edges", &plan.edges, false)?;
    formatter
        .end_object(&mut text.bytes)
        .map_err(serde_json::Error::io)?;
    Ok(text.bytes)
}

enum PlanAction<'a> {
    Identity(&'a VerificationPlanNodeIdentity),
    Segment(&'a VerificationPlanPathSegment, bool),
}

enum PlanFrame {
    Identity(u64),
    Element,
}

struct PlanWriter<'a> {
    bytes: Vec<u8>,
    marker: PhantomData<&'a ()>,
}

impl PlanWriter<'_> {
    #[implements("FR-753-AC-3", "FR-356-AC-14")]
    fn key(&mut self, name: &str, first: bool) -> Result<(), serde_json::Error> {
        let mut formatter = CompactFormatter;
        formatter
            .begin_object_key(&mut self.bytes, first)
            .map_err(serde_json::Error::io)?;
        serde_json::to_writer(&mut self.bytes, name)?;
        formatter
            .end_object_key(&mut self.bytes)
            .map_err(serde_json::Error::io)?;
        formatter
            .begin_object_value(&mut self.bytes)
            .map_err(serde_json::Error::io)
    }

    #[implements("FR-753-AC-3", "FR-356-AC-14")]
    fn field<T: Serialize + ?Sized>(
        &mut self,
        name: &str,
        value: &T,
        first: bool,
    ) -> Result<(), serde_json::Error> {
        self.key(name, first)?;
        serde_json::to_writer(&mut self.bytes, value)?;
        CompactFormatter
            .end_object_value(&mut self.bytes)
            .map_err(serde_json::Error::io)
    }
}

impl<'a> Fold for PlanWriter<'a> {
    type Node = PlanAction<'a>;
    type Frame = PlanFrame;
    type Out = ();
    type Err = serde_json::Error;

    #[implements("FR-753-AC-3", "FR-356-AC-14")]
    fn enter(
        &mut self,
        node: Self::Node,
        children: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, ()>, serde_json::Error> {
        let mut formatter = CompactFormatter;
        match node {
            PlanAction::Identity(identity) => {
                formatter
                    .begin_object(&mut self.bytes)
                    .map_err(serde_json::Error::io)?;
                self.field("package", &identity.package, true)?;
                self.key("path", false)?;
                formatter
                    .begin_array(&mut self.bytes)
                    .map_err(serde_json::Error::io)?;
                children.extend(
                    identity
                        .path
                        .iter()
                        .enumerate()
                        .map(|(index, segment)| PlanAction::Segment(segment, index == 0)),
                );
                Ok(Entered::Open(PlanFrame::Identity(identity.ordinal)))
            }
            PlanAction::Segment(segment, first) => {
                formatter
                    .begin_array_value(&mut self.bytes, first)
                    .map_err(serde_json::Error::io)?;
                match segment {
                    VerificationPlanPathSegment::Name(name) => {
                        serde_json::to_writer(&mut self.bytes, name)?
                    }
                    VerificationPlanPathSegment::Node(node) => {
                        children.push(PlanAction::Identity(node))
                    }
                }
                Ok(Entered::Open(PlanFrame::Element))
            }
        }
    }

    #[implements("FR-753-AC-3", "FR-356-AC-14")]
    fn exit(&mut self, frame: Self::Frame, _children: &mut [()]) -> Result<(), serde_json::Error> {
        let mut formatter = CompactFormatter;
        match frame {
            PlanFrame::Identity(ordinal) => {
                formatter
                    .end_array(&mut self.bytes)
                    .map_err(serde_json::Error::io)?;
                formatter
                    .end_object_value(&mut self.bytes)
                    .map_err(serde_json::Error::io)?;
                self.field("ordinal", &ordinal, false)?;
                formatter
                    .end_object(&mut self.bytes)
                    .map_err(serde_json::Error::io)
            }
            PlanFrame::Element => formatter
                .end_array_value(&mut self.bytes)
                .map_err(serde_json::Error::io),
        }
    }
}
