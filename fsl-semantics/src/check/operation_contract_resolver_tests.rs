// SPDX-License-Identifier: AGPL-3.0-or-later
//! Literal reference-resolution controls for the emission-scoped index.

use super::*;
use crate::check::{
    claims::RequirementRecord,
    references::ModelReferences,
    state_clause::{CheckedOperationFrame, ClauseOperation, PopulationDomain},
    Capability,
};
use crate::family::{ClaimExtent, Requirements};
use crate::model::{domain_package::OperationEffect, operation::OperationDeclaration};
use filament_exact::{Origin, OriginalDeclarationKey, PathSegment, Role, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use ix_trace_rs::trace;

fn graph() -> FslCheckedGraph {
    crate::check::depth_forms::declarations(crate::check::depth_forms::Form::Add, 0)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("the checked scalar fixture")
}

fn node(name: &str) -> NodeKey {
    NodeKey::new("resolver", vec![PathSegment::Text(name.into())], 0).unwrap()
}

fn identity(package: &str) -> EffectiveId {
    EffectiveId::new(None, OriginalDeclarationKey::new(package, "Object"))
}

fn frame(declaring: EffectiveId, name: &str, anchor: &str) -> CheckedOperationFrame {
    CheckedOperationFrame {
        operation: ClauseOperation {
            declaring,
            declaration: OperationDeclaration::new(
                name,
                Vec::new(),
                None,
                OperationEffect::default(),
            ),
        },
        anchor: node(anchor),
        frame: node("frame"),
        frame_origin: Origin::new(Role::new("generated"), 0),
    }
}

fn record(graph: &mut FslCheckedGraph, name: &str, references: ModelReferences) -> OccurrenceKey {
    let key = OccurrenceKey::new(node(name), Origin::new(Role::new("claim"), 0));
    graph.requirements = std::mem::take(&mut graph.requirements)
        .extended([(
            key.clone(),
            RequirementRecord::unguarded(
                Requirements::new(Capability::OperationContract, ClaimExtent::Bounded),
                ValueType::Boolean,
                node("Boolean"),
                references,
            ),
        )])
        .expect("distinct literal requirement occurrences");
    key
}

fn fault(invariant: &'static str) -> InternalFault {
    InternalFault::new("check.item-operation-contract-references", invariant)
}

#[test]
#[trace("FSpec-FR-825-AC-3")]
fn construction_and_unrequested_items_leave_all_tables_unbuilt() {
    let graph = graph();
    let resolver = graph.operation_contract_reference_resolver();
    let absent = OccurrenceKey::new(node("absent"), Origin::new(Role::new("claim"), 0));
    assert_eq!(resolver.resolve(&absent), None);
    assert!(resolver.objects.get().is_none());
    assert!(resolver.populations.get().is_none());
    assert!(resolver.operations.get().is_none());
}

#[test]
#[trace("FSpec-FR-825-AC-3")]
fn first_missing_object_stays_missing_but_population_skips_it() {
    let mut graph = graph();
    let shared = identity("shared");
    let first = DeclarationKey::fixture("a");
    let later = DeclarationKey::fixture("b");
    let owner = DeclarationKey::fixture("0-owner");
    graph.object_types.insert(first, shared.clone());
    graph.object_types.insert(later.clone(), shared.clone());
    graph.object_nodes.insert(later, node("later-object"));
    graph.owner_types.insert(owner.clone(), shared.clone());
    graph.object_nodes.insert(owner, node("owner"));
    let object = record(
        &mut graph,
        "object",
        ModelReferences::new([shared.clone()].into(), [], None),
    );
    let population = record(
        &mut graph,
        "population",
        ModelReferences::new(
            BTreeSet::new(),
            [PopulationDomain {
                object: shared.clone(),
                ordinal: 2,
                maximum: Some(7),
            }],
            None,
        ),
    );
    let resolver = graph.operation_contract_reference_resolver();
    assert_eq!(
        resolver.resolve(&object),
        Some(Err(fault("referenced-object-has-a-model-node")))
    );
    assert!(resolver.operations.get().is_none());
    assert!(resolver.populations.get().is_none());
    assert_eq!(
        resolver.resolve(&population),
        Some(Ok(CheckedOperationContractReferences {
            operation: None,
            model_objects: Vec::new(),
            populations: vec![CheckedOperationPopulation {
                member_type: node("later-object"),
                ordinal: 2,
                maximum: Some(7)
            }],
        }))
    );
    assert_eq!(
        graph.item_operation_contract_references(&object),
        Some(Err(fault("referenced-object-has-a-model-node")))
    );
}

#[test]
#[trace("FSpec-FR-825-AC-3")]
fn object_table_precedes_owner_table_and_duplicate_frames_keep_first_full_identity() {
    let mut graph = graph();
    let a = identity("package-a");
    let b = identity("package-b");
    let object = DeclarationKey::fixture("z-object");
    let owner = DeclarationKey::fixture("a-owner");
    graph.object_types.insert(object.clone(), a.clone());
    graph.owner_types.insert(owner.clone(), a.clone());
    graph.object_nodes.insert(object, node("object-wins"));
    graph.object_nodes.insert(owner, node("owner-loses"));
    graph.operation_frames = vec![
        frame(b.clone(), "step", "foreign"),
        frame(a.clone(), "step", "first"),
        frame(a.clone(), "step", "duplicate"),
        frame(a.clone(), "other", "other"),
    ];
    let key = record(
        &mut graph,
        "selected",
        ModelReferences::new([a.clone()].into(), [], Some((a.clone(), "step".into()))),
    );
    let resolver = graph.operation_contract_reference_resolver();
    assert_eq!(
        resolver.resolve(&key),
        Some(Ok(CheckedOperationContractReferences {
            operation: Some(node("first")),
            model_objects: vec![node("object-wins")],
            populations: Vec::new()
        }))
    );
    assert_eq!(resolver.operation(&b, "step"), Some(&node("foreign")));
    assert_eq!(resolver.operation(&a, "other"), Some(&node("other")));
    assert_eq!(
        resolver.operation(&identity("absent-package"), "step"),
        None
    );
}

#[test]
#[trace("FSpec-FR-825-AC-3")]
fn sorted_results_and_object_then_operation_then_population_refusals_are_literal() {
    let mut graph = graph();
    let a = identity("a");
    let z = identity("z");
    let missing = identity("missing");
    for (name, identity, target) in [("a", a.clone(), "z-node"), ("z", z.clone(), "a-node")] {
        let declaration = DeclarationKey::fixture(name);
        graph.object_types.insert(declaration.clone(), identity);
        graph.object_nodes.insert(declaration, node(target));
    }
    let sorted = record(
        &mut graph,
        "sorted",
        ModelReferences::new(
            [a.clone(), z.clone()].into(),
            [
                PopulationDomain {
                    object: a.clone(),
                    ordinal: 9,
                    maximum: None,
                },
                PopulationDomain {
                    object: z,
                    ordinal: 4,
                    maximum: Some(5),
                },
            ],
            None,
        ),
    );
    let object_error = record(
        &mut graph,
        "object-error",
        ModelReferences::new(
            [missing.clone()].into(),
            [PopulationDomain {
                object: missing.clone(),
                ordinal: 0,
                maximum: None,
            }],
            Some((missing.clone(), "step".into())),
        ),
    );
    let operation_error = record(
        &mut graph,
        "operation-error",
        ModelReferences::new(
            [a.clone()].into(),
            [PopulationDomain {
                object: missing.clone(),
                ordinal: 0,
                maximum: None,
            }],
            Some((missing.clone(), "step".into())),
        ),
    );
    let population_error = record(
        &mut graph,
        "population-error",
        ModelReferences::new(
            [a].into(),
            [PopulationDomain {
                object: missing,
                ordinal: 0,
                maximum: None,
            }],
            None,
        ),
    );
    let resolver = graph.operation_contract_reference_resolver();
    assert_eq!(
        resolver.resolve(&object_error),
        Some(Err(fault("referenced-object-has-a-model-node")))
    );
    assert!(resolver.operations.get().is_none());
    assert_eq!(
        resolver.resolve(&operation_error),
        Some(Err(fault("referenced-operation-has-an-operation-anchor")))
    );
    assert!(resolver.populations.get().is_none());
    assert_eq!(
        resolver.resolve(&population_error),
        Some(Err(fault(
            "referenced-population-member-type-has-a-model-node"
        )))
    );
    assert_eq!(
        resolver.resolve(&sorted),
        Some(Ok(CheckedOperationContractReferences {
            operation: None,
            model_objects: vec![node("a-node"), node("z-node")],
            populations: vec![
                CheckedOperationPopulation {
                    member_type: node("a-node"),
                    ordinal: 4,
                    maximum: Some(5)
                },
                CheckedOperationPopulation {
                    member_type: node("z-node"),
                    ordinal: 9,
                    maximum: None
                }
            ],
        }))
    );
}
