// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_exact::{
    Bounds, NodeKey, ObjectId, ObjectReference, PathSegment, StorageBudget, StorageClass,
    UniverseId,
};
use ix_trace_rs::trace;

use super::{admitted_reference, same_object_reference, ObjectEnvironment};

fn assert_matches_linear(environment: &ObjectEnvironment, requested: &ObjectReference) {
    let expected = environment
        .references()
        .iter()
        .find(|reference| same_object_reference(reference, requested));
    let actual = admitted_reference(environment, requested);
    match (actual, expected) {
        (Some(actual), Some(expected)) => assert!(std::ptr::eq(actual, expected)),
        (None, None) => {}
        _ => panic!("the lower bound and linear search select different references"),
    }
}

fn reference(
    root: NodeKey,
    object_type: u8,
    object: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> ObjectReference {
    ObjectReference::construct(
        UniverseId::construct(root, bounds, storage).unwrap(),
        crate::test_ids::effective_id([object_type]),
        ObjectId::construct(object.to_owned(), bounds, storage).unwrap(),
        bounds,
        storage,
    )
    .unwrap()
}

#[test]
#[trace("FR-106-AC-12", "FR-1077-AC-1")]
fn admitted_reference_lower_bound_keeps_first_equal_and_empty_or_absent() {
    let (bounds, storage) = crate::test_support::context();
    let at = |universe, object_type, object| {
        reference(
            crate::test_ids::node_key([universe]),
            object_type,
            object,
            &bounds,
            &storage,
        )
    };
    let empty = ObjectEnvironment::default();
    assert_matches_linear(&empty, &at(1, 2, "b"));
    let environment = empty.with_references(vec![
        at(2, 2, "b"),
        at(1, 2, "d"),
        at(1, 2, "b"),
        at(1, 3, "b"),
        at(1, 2, "b"),
    ]);
    for (universe, object_type, object) in [
        (1, 2, "b"),
        (1, 2, "d"),
        (1, 3, "b"),
        (2, 2, "b"),
        (0, 2, "b"),
        (1, 1, "b"),
        (1, 2, "a"),
        (1, 2, "c"),
        (3, 2, "b"),
    ] {
        assert_matches_linear(&environment, &at(universe, object_type, object));
    }
}

#[test]
#[trace("FR-106-AC-12", "FR-389-AC-13")]
fn admitted_reference_lower_bound_compares_deep_distinct_keys_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let bounds = Bounds::new(
                crate::test_support::value_limits(),
                filament_exact::Cancel::new(),
            );
            let storage = StorageBudget::new(StorageClass::Builder, 1 << 26);
            let node = |path| {
                NodeKey::construct("example".to_owned(), path, 0, &bounds, &storage).unwrap()
            };
            let branch = |leaf: &str| {
                let mut root = node(vec![PathSegment::Text(leaf.to_owned())]);
                for _ in 0..4096 {
                    root = node(vec![PathSegment::Node(root)]);
                }
                root
            };
            let at = |leaf| {
                reference(
                    node(vec![
                        PathSegment::Node(branch("common")),
                        PathSegment::Node(branch(leaf)),
                    ]),
                    2,
                    "member",
                    &bounds,
                    &storage,
                )
            };
            let environment =
                ObjectEnvironment::default().with_references(vec![at("z"), at("a"), at("a")]);
            assert_matches_linear(&environment, &at("a"));
            assert_matches_linear(&environment, &at("m"));
            assert_matches_linear(&environment, &at("z"));
        })
        .unwrap()
        .join()
        .unwrap();
}
