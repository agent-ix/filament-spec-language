// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared verification-plan records used by the package reader and writer.

use alloc::{boxed::Box, string::String, vec, vec::Vec};
use core::{convert::Infallible, fmt, marker::PhantomData};
use filament_contract_model::CheckedOccurrence;
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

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

impl VerificationPlanMethod {
    /// The closed linked-plan method metadata for a supplied or absent bound.
    #[ix_trace_rs::string_edge]
    #[implements("FR-753-AC-8")]
    pub fn named(name: &str, bounded: bool) -> Option<Self> {
        let (kind, evidence): (&str, &[&str]) = match name {
            "model_check" | "schedulability" => (
                if name == "schedulability" {
                    "schedulability"
                } else {
                    "temporal-satisfaction"
                },
                &["proof", "refutation"],
            ),
            "contract_check" => ("operation-contract", &["proof", "refutation"]),
            "value_check" => ("value-validity", &["proof", "refutation"]),
            "probabilistic_exact" => ("probabilistic-satisfaction", &["exact"]),
            "probabilistic_statistical" => ("probabilistic-satisfaction", &["statistical"]),
            "hybrid_solver" => ("temporal-satisfaction", &["solver-result"]),
            "model_based_test" => ("temporal-satisfaction", &["tested", "refutation"]),
            "simulate" => ("temporal-satisfaction", &["simulation-runs"]),
            "replay" => ("finite-replay", &["replay-disposition"]),
            _ => return None,
        };
        Some(Self {
            name: name.into(),
            kind: kind.into(),
            extent: if bounded { "bounded" } else { "unbounded" }.into(),
            evidence_kind: evidence.iter().map(|value| (*value).into()).collect(),
        })
    }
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
