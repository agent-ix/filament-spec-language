// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-383-AC-25: a caller-funded large recursion group survives S4 and the
//! complete I2 read without a native-stack or group-size ceiling.

use super::*;
use filament_semantic_value::checking::CheckMode;

#[trace("FR-383-AC-25")]
#[test]
fn a_100000_node_cycle_emits_and_reads_back_under_supplied_limits() {
    let (bounds, storage) = crate::emit::tests::execution();
    let _heavy = crate::heavy_test::heavy_test();
    const RECORDS: usize = 50_000;
    let names: Vec<String> = (0..RECORDS).map(|index| format!("Node{index}")).collect();
    let keys: Vec<NodeKey> = names
        .iter()
        .map(|name| {
            crate::emit::tests::node_key(
                "pkg",
                vec![filament_exact::PathSegment::Text(name.clone())],
                0,
            )
        })
        .collect();
    let records = (0..RECORDS).map(|index| {
        CompositeDeclaration::new(
            keys[index].clone(),
            names[index].clone(),
            CompositeShape::Record(vec![FieldDeclaration::new(
                "next",
                ValueType::collection(
                    CollectionType::new(
                        CollectionKind::Sequence,
                        ValueType::Composite(keys[(index + 1) % RECORDS].clone()),
                        None,
                    ),
                    &bounds,
                    &storage,
                )
                .expect("a sequence type"),
                Presence::Required,
            )]),
        )
    });
    let types = crate::emit::tests::type_environment(records, []);
    let limits = CheckingLimits::new(500_000);
    let mut declarations = PackageDeclarations::new(
        source(),
        "pkg",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = types;
    let checked = declarations
        .check(
            CheckMode::Linked,
            limits,
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| {
            panic!(
                "caller budget admits the cycle; checker returned {} refusals",
                refusals.len()
            )
        });
    let group_size = checked
        .semantic_graph()
        .nodes()
        .filter(|node| node.recursion().is_some())
        .count();
    assert_eq!(group_size, 100_000, "the graph holds the full cyclic group");

    let package = CheckedPackage::link(checked);
    let source = package.checker_record().source().clone();
    let regions =
        move |_: &Location| Some(SourceRegion::new(source.clone(), 0, TEXT.len() as u64).unwrap());
    let emission = crate::emit(
        &package,
        &crate::EmitRequest::new(derived_ceiling(&package, 1 << 32)).regions(&regions),
    )
    .expect("the package emits under its derived ceilings");
    assert!(emission.omitted().is_empty());
    let wire = wire(&emission);
    let limits = V2ReadLimits::fixture()
        .with_artifact_bytes(usize::MAX)
        .with_nodes(500_000)
        .with_edges(1_000_000)
        .with_occurrences(500_000)
        .with_work(u64::MAX);
    let read = read_v2(
        emission.package().bytes(),
        library(),
        limits,
        &read_evidence(&emission),
    );
    assert!(matches!(read, Read::Verified { .. }), "I2 read: {read:?}");
    assert!(
        wire["semantic_graph"]["nodes"]
            .as_array()
            .is_some_and(|nodes| nodes.len() >= 100_000),
        "the wire holds at least 100,000 nodes"
    );
}
