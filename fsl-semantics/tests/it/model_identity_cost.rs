// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1024 and TC-195 N12/N13 (FR-081-AC-11, NFR-012): the retained facts
//! and the work units of normalization follow closed formulas that are linear
//! in effective types and direct supertype edges, however many ancestor
//! paths the shape has.
//!
//! The fact and work-unit figures are computed here independently of the
//! code under test.

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use fsl_semantics::model::accounting::{ModelNormalizationLimits, NormalizationLimitKind};
use fsl_semantics::model::domain_package::{DomainPackage, DomainPackageRecord, ObjectTypeRecord};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::normalize::{normalize_with_meter, NormalizeOutcome};
use ix_trace_rs::trace;

/// One object type and its direct supertypes, by node name.
struct Node {
    name: String,
    parents: Vec<String>,
}

fn node_key(name: &str) -> DeclarationKey {
    DeclarationKey::fixture(format!("ix://test/orders/{name}"))
}

fn package(nodes: &[Node]) -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("n01"),
        nodes
            .iter()
            .map(|node| {
                DomainPackageRecord::ObjectType(ObjectTypeRecord {
                    key: node_key(&node.name),
                    interface_features: None,
                    abstract_type: false,
                    supertypes: node.parents.iter().map(|parent| node_key(parent)).collect(),
                })
            })
            .collect(),
    )
}

/// `T0` to `T<edges>`, each generalizing the one before.
fn chain(edges: usize, width: usize) -> Vec<Node> {
    (0..=edges)
        .map(|at| Node {
            name: format!("T{at:0width$}"),
            parents: if at == 0 {
                Vec::new()
            } else {
                vec![format!("T{:0width$}", at - 1)]
            },
        })
        .collect()
}

/// A width-2 ladder: layer `i` is `T<i>a`, `T<i>b`, each generalizing both
/// types of layer `i - 1`.
fn ladder(layers: usize, width: usize) -> Vec<Node> {
    let mut nodes = Vec::new();
    for layer in 0..layers {
        for side in ["a", "b"] {
            nodes.push(Node {
                name: format!("T{layer:0width$}{side}"),
                parents: if layer == 0 {
                    Vec::new()
                } else {
                    ["a", "b"]
                        .iter()
                        .map(|parent| format!("T{:0width$}{parent}", layer - 1))
                        .collect()
                },
            });
        }
    }
    nodes
}

/// `count` types, each generalizing the previous `fan` (or fewer).
fn dense(count: usize, fan: usize, width: usize) -> Vec<Node> {
    (0..count)
        .map(|at| Node {
            name: format!("T{at:0width$}"),
            parents: (at.saturating_sub(fan)..at)
                .map(|parent| format!("T{parent:0width$}"))
                .collect(),
        })
        .collect()
}

fn edges(nodes: &[Node]) -> u64 {
    nodes
        .iter()
        .map(|node| u64::try_from(node.parents.len()).expect("count fits"))
        .sum()
}

struct Counters {
    facts: u64,
    work_units: u64,
    declarations: u64,
}

fn counters(nodes: &[Node]) -> Counters {
    let (outcome, meter) =
        crate::kernel::normalize_with_meter(&package(nodes), ModelNormalizationLimits::default());
    match outcome {
        NormalizeOutcome::Completed(_) => {}
        other => panic!("the shape completes at the defaults, got {other:?}"),
    }
    Counters {
        facts: meter.consumed(NormalizationLimitKind::DerivationFacts),
        work_units: meter.consumed(NormalizationLimitKind::WorkUnits),
        declarations: meter.consumed(NormalizationLimitKind::EffectiveDeclarations),
    }
}

fn assert_closed_formulas(nodes: &[Node]) {
    let types = u64::try_from(nodes.len()).expect("count fits");
    let edges = edges(nodes);
    let counters = counters(nodes);
    assert_eq!(counters.declarations, types);
    assert_eq!(counters.facts, types + edges, "types plus edges");
    assert_eq!(counters.work_units, 3 * types + 2 * edges, "3V + 2E");
}

/// TC-1024 steps 1 to 4: chains, a 500-layer ladder whose paths are
/// exponential, and 1,000 types with ten parents each.
#[trace(
    "FSpec-TC-1024",
    "FSpec-FR-081-AC-11",
    "FSpec-TC-195",
    "FSpec-FR-150-AC-14"
)]
#[test]
fn cost_follows_closed_formulas() {
    for edges in [10, 100, 1000] {
        assert_closed_formulas(&chain(edges, 1));
    }
    assert_closed_formulas(&ladder(500, 1));
    assert_closed_formulas(&dense(1000, 10, 1));
}
