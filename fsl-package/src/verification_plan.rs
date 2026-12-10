// SPDX-License-Identifier: AGPL-3.0-or-later
//! S4 emission and strict reading for FSL verification plans (FR-753).

use alloc::{boxed::Box, collections::BTreeSet, string::String, vec, vec::Vec};
use core::{convert::Infallible, fmt, marker::PhantomData};
use filament_contract_model::CheckedOccurrence;
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use serde::{Deserialize, Serialize};

use crate::{CheckedPackage, EmitRefusal};
use fsl_semantics::check::claim_reads_clock;
use ix_trace_rs::implements;

mod native;

/// Write the native plan wire shape without traversing recursive identities
/// through their generic Serde implementations.
///
/// # Errors
///
/// Returns the JSON writer's error for a fixed-depth scalar or metadata field.
#[implements("FR-753-AC-3", "FR-356-AC-14")]
pub fn write_verification_plan(plan: &VerificationPlan) -> Result<Vec<u8>, serde_json::Error> {
    native::write(plan)
}

/// The wire format identifier for an emitted verification plan.
pub const VERIFICATION_PLAN_FORMAT: &str = "filament.verification-plan/v1";

/// One source-ordered verification plan bound to its checked package.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationPlan {
    /// The wire format identifier.
    pub format: String,
    /// The checked package identity that owns this plan.
    pub package: String,
    /// Plan declaration identity and source location.
    pub plan: VerificationPlanIdentity,
    /// The selected profile alias.
    pub profile: String,
    /// The plan's steps in source order.
    pub nodes: Vec<VerificationPlanNode>,
    /// Prerequisite edges, from dependent step to prerequisite step.
    pub edges: Vec<VerificationPlanEdge>,
}

/// Plan name, package-local qualified name, and declaration location.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationPlanIdentity {
    /// Authored name.
    pub name: String,
    /// Declaring scopes followed by the plan name.
    pub qualified_name: Vec<String>,
    /// Source document and half-open byte interval.
    pub source_location: VerificationPlanSourceLocation,
}

/// Source position of the plan declaration.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationPlanSourceLocation {
    /// Source document identity.
    pub source: VerificationPlanSource,
    /// Inclusive start byte.
    pub start: u64,
    /// Exclusive end byte.
    pub end: u64,
}

/// Source document identity.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationPlanSource {
    /// Source authority.
    pub authority: String,
    /// Source identity.
    pub identity: String,
}

/// One checked plan step.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationPlanNode {
    /// The step's authored name.
    pub name: String,
    /// Bound checked clause identity and claim occurrence.
    pub claim: VerificationPlanClaim,
    /// Method semantics negotiated from FR-192's closed method vocabulary.
    pub method: VerificationPlanMethod,
    /// The resolved domain declaration key.
    pub domain: VerificationPlanDeclarationKey,
    /// The optional finite method bound.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bound: Option<String>,
}

/// A clause node identity and its claim occurrence in the checked package.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationPlanClaim {
    /// Structural checked node identity.
    pub node: VerificationPlanNodeIdentity,
    /// Claim occurrence role and stable ordinal.
    pub occurrence: CheckedOccurrence,
}

/// Recursive structural node identity emitted by S4 before package graph
/// indexing. Its shape is deliberately distinct from the indexed checked
/// package node ID consumed by the package reader.
///
/// `Clone`, `PartialEq`, `Debug` and `Drop` walk a nested identity from a heap
/// stack, so an identity nested to any depth uses constant native stack for
/// them. `Debug` always writes the compact `{:?}` form: it ignores `{:#?}` and the
/// debug-hex flags, so it equals the derived output only for plain `{:?}`.
#[derive(Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationPlanNodeIdentity {
    /// Owning checked package identity.
    pub package: String,
    /// Structural path segments.
    pub path: Vec<VerificationPlanPathSegment>,
    /// Position among nodes sharing the package and path.
    pub ordinal: u64,
}

impl VerificationPlanNodeIdentity {
    /// Compare a native structural identity without projecting either owner
    /// through recursive generic serialization.
    #[implements("FR-753-AC-5", "FR-356-AC-14")]
    pub fn matches_structural(&self, identity: &filament_contract_model::CheckedNodeId) -> bool {
        use filament_contract_model::CheckedNodePathSegment;
        let mut pending = vec![(self, identity)];
        while let Some((left, right)) = pending.pop() {
            if left.package != right.package.as_ref()
                || left.ordinal != right.ordinal
                || left.path.len() != right.path.len()
            {
                return false;
            }
            for (left, right) in left.path.iter().zip(&right.path).rev() {
                match (left, right) {
                    (
                        VerificationPlanPathSegment::Name(left),
                        CheckedNodePathSegment::Name(right),
                    ) if left == right.as_ref() => {}
                    (
                        VerificationPlanPathSegment::Node(left),
                        CheckedNodePathSegment::Node(right),
                    ) => {
                        pending.push((left.as_ref(), right.as_ref()));
                    }
                    _ => return false,
                }
            }
        }
        true
    }
}

impl Drop for VerificationPlanNodeIdentity {
    /// Moves every nested identity onto one heap stack and drops each with its
    /// path already taken, so dropping a deep identity never recurses.
    fn drop(&mut self) {
        filament_walk::drop_children(self, |identity, out| {
            for segment in identity.path.drain(..) {
                if let VerificationPlanPathSegment::Node(nested) = segment {
                    out.push(*nested);
                }
            }
        });
    }
}

/// Clones an identity bottom-up: an exit rebuilds its path from the clones
/// its nested identities left.
struct CloneIdentities<'i>(PhantomData<&'i VerificationPlanNodeIdentity>);

impl<'i> Fold for CloneIdentities<'i> {
    type Node = &'i VerificationPlanNodeIdentity;
    type Frame = &'i VerificationPlanNodeIdentity;
    type Out = VerificationPlanNodeIdentity;
    type Err = Infallible;

    fn enter(
        &mut self,
        identity: &'i VerificationPlanNodeIdentity,
        kids: &mut Kids<'_, '_, &'i VerificationPlanNodeIdentity>,
    ) -> Result<Entered<&'i VerificationPlanNodeIdentity, VerificationPlanNodeIdentity>, Infallible>
    {
        kids.extend(identity.path.iter().filter_map(|segment| match segment {
            VerificationPlanPathSegment::Node(nested) => Some(&**nested),
            VerificationPlanPathSegment::Name(_) => None,
        }));
        Ok(Entered::Open(identity))
    }

    fn exit(
        &mut self,
        identity: &'i VerificationPlanNodeIdentity,
        built: &mut [VerificationPlanNodeIdentity],
    ) -> Result<VerificationPlanNodeIdentity, Infallible> {
        let mut built = built.iter_mut().map(|nested| {
            core::mem::replace(
                nested,
                VerificationPlanNodeIdentity {
                    package: String::new(),
                    path: Vec::new(),
                    ordinal: 0,
                },
            )
        });
        let path = identity
            .path
            .iter()
            .filter_map(|segment| match segment {
                VerificationPlanPathSegment::Name(name) => {
                    Some(VerificationPlanPathSegment::Name(name.clone()))
                }
                VerificationPlanPathSegment::Node(_) => built
                    .next()
                    .map(|nested| VerificationPlanPathSegment::Node(Box::new(nested))),
            })
            .collect();
        Ok(VerificationPlanNodeIdentity {
            package: identity.package.clone(),
            path,
            ordinal: identity.ordinal,
        })
    }
}

impl Clone for VerificationPlanNodeIdentity {
    fn clone(&self) -> Self {
        match fold(&mut CloneIdentities(PhantomData), self) {
            Ok(identity) => identity,
            Err(never) => match never {},
        }
    }
}

impl PartialEq for VerificationPlanNodeIdentity {
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            if left.package != right.package
                || left.ordinal != right.ordinal
                || left.path.len() != right.path.len()
            {
                return false;
            }
            for pair in left.path.iter().zip(&right.path) {
                match pair {
                    (
                        VerificationPlanPathSegment::Name(left),
                        VerificationPlanPathSegment::Name(right),
                    ) if left == right => {}
                    (
                        VerificationPlanPathSegment::Node(left),
                        VerificationPlanPathSegment::Node(right),
                    ) => pending.push((left, right)),
                    _ => return false,
                }
            }
        }
        true
    }
}

/// What [`VerificationPlanNodeIdentity`]'s `Debug` still has to write.
enum DebugStep<'i> {
    Identity(&'i VerificationPlanNodeIdentity),
    Text(&'static str),
    /// A `Debug`-formatted leaf: a name or the package.
    Name(&'i str),
    Ordinal(u64),
}

impl fmt::Debug for VerificationPlanNodeIdentity {
    /// Writes the shape `#[derive(Debug)]` gives the identity, from a heap
    /// stack.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut pending = vec![DebugStep::Identity(self)];
        while let Some(step) = pending.pop() {
            match step {
                DebugStep::Text(text) => out.write_str(text)?,
                DebugStep::Name(name) => write!(out, "{name:?}")?,
                DebugStep::Ordinal(ordinal) => write!(out, "{ordinal:?}")?,
                DebugStep::Identity(identity) => {
                    out.write_str("VerificationPlanNodeIdentity { package: ")?;
                    write!(out, "{:?}, path: [", identity.package)?;
                    pending.push(DebugStep::Text(" }"));
                    pending.push(DebugStep::Ordinal(identity.ordinal));
                    pending.push(DebugStep::Text("], ordinal: "));
                    for (index, segment) in identity.path.iter().enumerate().rev() {
                        match segment {
                            VerificationPlanPathSegment::Name(name) => {
                                pending.push(DebugStep::Text(")"));
                                pending.push(DebugStep::Name(name));
                                pending.push(DebugStep::Text("Name("));
                            }
                            VerificationPlanPathSegment::Node(nested) => {
                                pending.push(DebugStep::Text(")"));
                                pending.push(DebugStep::Identity(nested));
                                pending.push(DebugStep::Text("Node("));
                            }
                        }
                        if index > 0 {
                            pending.push(DebugStep::Text(", "));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// One structural path segment of a plan-bound checked node.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum VerificationPlanPathSegment {
    /// Authored or derived name segment.
    Name(String),
    /// Operand node structural identity.
    Node(Box<VerificationPlanNodeIdentity>),
}

/// Method identity and FR-290 semantics.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationPlanMethod {
    /// Closed method name.
    pub name: String,
    /// FR-290 method kind.
    pub kind: String,
    /// FR-290 extent classification.
    pub extent: String,
    /// Evidence kinds the method can produce for the selected claim.
    pub evidence_kind: Vec<String>,
}

/// Resolved checked declaration key for a plan domain.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationPlanDeclarationKey {
    /// Domain package identity.
    pub package: String,
    /// Checked declaration node identity.
    pub node: String,
}

/// A `requires` edge in a verification plan graph.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationPlanEdge {
    /// The dependent step.
    pub from: String,
    /// The prerequisite step.
    pub to: String,
    /// Always `requires`.
    #[serde(rename = "type")]
    pub edge_type: String,
}

/// An S4 plan emission or strict-reader refusal.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum VerificationPlanRefusal {
    /// The supplied document is malformed or violates the plan graph shape.
    #[error("invalid verification plan document: {reason}")]
    InvalidDocument {
        /// Parsing or validation failure.
        reason: String,
    },
    /// The document is bound to a different checked package.
    #[error("verification plan package identity mismatch: expected {expected:?}, got {actual:?}")]
    PackageIdentityMismatch {
        /// Identity of the package being executed.
        expected: String,
        /// Identity carried by the plan document.
        actual: String,
    },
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
                                node: native::from_structural(
                                    &fsl_semantics::check::wire_id::structural_id(&node),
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
    EmitRefusal::RequirementNotEmitted {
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

/// Read and validate a plan document before any coordinator can execute it.
/// Unknown fields, an unsupported format, malformed graph edges and a package
/// identity mismatch are refused.
#[ix_trace_rs::string_edge]
#[implements("FR-753-AC-5")]
pub fn read_verification_plan(
    package: &CheckedPackage,
    document: &[u8],
) -> Result<VerificationPlan, VerificationPlanRefusal> {
    let plan = native::read(document)?;
    validate_verification_plan(package, &plan)?;
    Ok(plan)
}

/// Re-admit a typed verification plan before executing any step, using the
/// same format, package identity and graph checks as the document reader.
#[implements("FR-753-AC-5")]
pub fn validate_verification_plan(
    package: &CheckedPackage,
    plan: &VerificationPlan,
) -> Result<(), VerificationPlanRefusal> {
    if plan.format != VERIFICATION_PLAN_FORMAT {
        return Err(VerificationPlanRefusal::InvalidDocument {
            reason: alloc::format!("unsupported format {:?}", plan.format),
        });
    }
    let expected = package.checked().package_name();
    if plan.package != expected {
        return Err(VerificationPlanRefusal::PackageIdentityMismatch {
            expected: expected.into(),
            actual: plan.package.clone(),
        });
    }
    validate_graph(plan)
}

#[ix_trace_rs::string_edge]
#[implements("FR-753-AC-5")]
fn validate_graph(plan: &VerificationPlan) -> Result<(), VerificationPlanRefusal> {
    let mut names = BTreeSet::new();
    for node in &plan.nodes {
        if node.name.is_empty() || !names.insert(node.name.as_str()) {
            return Err(VerificationPlanRefusal::InvalidDocument {
                reason: alloc::format!("empty or duplicate node name {:?}", node.name),
            });
        }
    }
    let mut edges = BTreeSet::new();
    for edge in &plan.edges {
        if edge.edge_type != "requires"
            || !names.contains(edge.from.as_str())
            || !names.contains(edge.to.as_str())
            || edge.from == edge.to
            || !edges.insert((edge.from.as_str(), edge.to.as_str()))
        {
            return Err(VerificationPlanRefusal::InvalidDocument {
                reason: alloc::format!("invalid requires edge {:?} -> {:?}", edge.from, edge.to),
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod stack_safety {
    use super::*;
    use crate::term_scan::deep::{on_small_stack, DEPTH};
    use alloc::format;
    use ix_trace_rs::trace;

    /// The derived-trait form the identity had before its walks became
    /// iterative; the names match so `Debug` prints the same text.
    mod derived {
        #[derive(Clone, Debug, Eq, PartialEq)]
        pub(super) struct VerificationPlanNodeIdentity {
            pub package: String,
            pub path: Vec<VerificationPlanPathSegment>,
            pub ordinal: u64,
        }

        #[derive(Clone, Debug, Eq, PartialEq)]
        pub(super) enum VerificationPlanPathSegment {
            Name(String),
            Node(Box<VerificationPlanNodeIdentity>),
        }
    }

    fn mirror(identity: &VerificationPlanNodeIdentity) -> derived::VerificationPlanNodeIdentity {
        derived::VerificationPlanNodeIdentity {
            package: identity.package.clone(),
            path: identity
                .path
                .iter()
                .map(|segment| match segment {
                    VerificationPlanPathSegment::Name(name) => {
                        derived::VerificationPlanPathSegment::Name(name.clone())
                    }
                    VerificationPlanPathSegment::Node(nested) => {
                        derived::VerificationPlanPathSegment::Node(Box::new(mirror(nested)))
                    }
                })
                .collect(),
            ordinal: identity.ordinal,
        }
    }

    fn leaf(package: &str, ordinal: u64) -> VerificationPlanNodeIdentity {
        VerificationPlanNodeIdentity {
            package: package.to_owned(),
            path: vec![VerificationPlanPathSegment::Name("n\"x".to_owned())],
            ordinal,
        }
    }

    fn sample() -> VerificationPlanNodeIdentity {
        VerificationPlanNodeIdentity {
            package: "p".to_owned(),
            path: vec![
                VerificationPlanPathSegment::Name("a".to_owned()),
                VerificationPlanPathSegment::Node(Box::new(VerificationPlanNodeIdentity {
                    package: "q".to_owned(),
                    path: vec![
                        VerificationPlanPathSegment::Node(Box::new(leaf("r", 3))),
                        VerificationPlanPathSegment::Name("b".to_owned()),
                    ],
                    ordinal: 2,
                })),
                VerificationPlanPathSegment::Node(Box::new(leaf("s", 4))),
            ],
            ordinal: 1,
        }
    }

    /// An ordinary identity clones, compares and formats as the derives did.
    #[test]
    fn identity_traits_match_the_derived_forms() {
        let identity = sample();
        let copy = identity.clone();
        assert_eq!(copy, identity);
        assert_eq!(format!("{identity:?}"), format!("{:?}", mirror(&identity)));
        let mut changed = sample();
        if let VerificationPlanPathSegment::Node(nested) = &mut changed.path[2] {
            nested.ordinal = 5;
        }
        let empty = VerificationPlanNodeIdentity {
            package: String::new(),
            path: Vec::new(),
            ordinal: 0,
        };
        for other in [changed, empty, leaf("p", 1)] {
            assert_eq!(identity == other, mirror(&identity) == mirror(&other));
            assert_ne!(identity, other);
            assert_eq!(format!("{other:?}"), format!("{:?}", mirror(&other)));
        }
        assert_eq!(
            VerificationPlanPathSegment::Node(Box::new(leaf("r", 3))),
            VerificationPlanPathSegment::Node(Box::new(leaf("r", 3)))
        );
    }

    fn deep_identity(depth: usize) -> VerificationPlanNodeIdentity {
        (0..depth).fold(leaf("p", 0), |inner, level| VerificationPlanNodeIdentity {
            package: "p".to_owned(),
            path: vec![
                VerificationPlanPathSegment::Name("a".to_owned()),
                VerificationPlanPathSegment::Node(Box::new(inner)),
            ],
            ordinal: level as u64,
        })
    }

    /// FR-356-AC-8: a 1,000,000-deep identity drops on a 512 KiB stack.
    #[trace("FR-356-AC-8")]
    #[test]
    fn identity_drops_a_deep_nest_on_a_small_stack() {
        on_small_stack(|| drop(deep_identity(1_000_000)));
    }

    /// Clone, compare and format take a 100,000-deep identity on a 512 KiB
    /// stack.
    #[test]
    fn identity_clones_compares_and_formats_a_deep_nest_on_a_small_stack() {
        on_small_stack(|| {
            let identity = deep_identity(DEPTH);
            let copy = identity.clone();
            assert_eq!(copy, identity);
            assert_ne!(deep_identity(DEPTH + 1), identity);
            let text = format!("{identity:?}");
            assert!(text.starts_with(
                "VerificationPlanNodeIdentity { package: \"p\", path: [Name(\"a\"), Node("
            ));
            assert_eq!(
                text.matches("VerificationPlanNodeIdentity {").count(),
                DEPTH + 1
            );
        });
    }

    /// A document nested past serde_json's own recursion limit is refused
    /// with an error, not read recursively, on a 512 KiB stack.
    #[test]
    fn identity_deserialize_refuses_depth_past_the_parser_limit() {
        on_small_stack(|| {
            let open = r#"{"package":"p","path":["#;
            let close = r#"],"ordinal":0}"#;
            let text = format!("{}{}", open.repeat(DEPTH), close.repeat(DEPTH));
            assert!(serde_json::from_str::<VerificationPlanNodeIdentity>(&text).is_err());
        });
    }
}
