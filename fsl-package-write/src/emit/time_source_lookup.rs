// SPDX-License-Identifier: AGPL-3.0-or-later
//! Time-source preparation using the producer's shared structural keys.

use super::*;
use filament_exact::{Bounds, StorageBudget};
use ix_trace_rs::implements;

pub(super) type TimedClockPlaces = HashMap<
    NodeKey,
    Result<fsl_package_read::CheckedClockPlace, fsl_package_read::TimedModelError>,
>;

/// A clock place read that did not end in a shape defect: the caller's stop
/// stays its stop, and a canonical codec refusal keeps its own text.
fn clock_place_refusal(failure: fsl_package_read::TimedModelReadFailure) -> EmitRefusal {
    use fsl_package_read::TimedModelReadFailure as Failure;
    match failure {
        Failure::Stopped(stop) => EmitRefusal::from(stop),
        Failure::Preparation(failure) => match failure.stop() {
            Some(stop) => EmitRefusal::from(stop.clone()),
            None => encoding(failure),
        },
        Failure::Shape(_) => EmitRefusal::TimedModelWriterInvariant(
            "a clock place shape defect is kept with its node",
        ),
    }
}

pub(super) struct TimeSourceLookup {
    pub(super) keys: StructuralKeys,
    pub(super) existing_node_ids: HashSet<NodeKey>,
    pub(super) clock_place_nodes: TimedClockPlaces,
}

impl TimeSourceLookup {
    #[implements("FR-356-AC-5", "FSpec-FR-322-AC-120")]
    pub(super) fn new<'k>(
        ids: &StructuralIds,
        nodes: &[CheckedSemanticNodeV2],
        requested_places: impl IntoIterator<Item = &'k NodeKey>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, EmitRefusal> {
        let requested: HashSet<_> = requested_places.into_iter().cloned().collect();
        let mut lookup = Self {
            keys: ids.key_reader(),
            existing_node_ids: HashSet::with_capacity(nodes.len()),
            clock_place_nodes: HashMap::with_capacity(requested.len()),
        };
        // Every tag contributes to duplicate suppression. Only projection
        // work is filtered, and replacement follows the original node order.
        for node in nodes {
            let key = admitted_key(&mut lookup.keys, &node.node_id, bounds, storage)?;
            if requested.contains(&key) {
                let place = match fsl_package_read::internal::read::project_clock_place(
                    node, bounds, storage,
                ) {
                    Ok(place) => Ok(place),
                    Err(fsl_package_read::TimedModelReadFailure::Shape(shape)) => Err(shape),
                    Err(other) => return Err(clock_place_refusal(other)),
                };
                lookup.clock_place_nodes.insert(key.clone(), place);
            }
            lookup.existing_node_ids.insert(key);
        }
        Ok(lookup)
    }
}

#[implements("FSpec-FR-322-AC-120")]
pub(super) fn projected_clock_places<'k>(
    requested: impl IntoIterator<Item = &'k NodeKey>,
    places: &TimedClockPlaces,
) -> Result<Vec<fsl_package_read::CheckedClockPlace>, EmitRefusal> {
    requested
        .into_iter()
        .map(|key| {
            places
                .get(key)
                .ok_or(EmitRefusal::TimedModelWriterInvariant(
                    "a clock place S3 wrote is emitted",
                ))?
                .clone()
                .map_err(|error| EmitRefusal::TimedModelWriterInvariant(error.invariant()))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn key(ordinal: u64, leaf: &str) -> NodeKey {
        let mut key = crate::emit::tests::node_key("pkg", vec![PathSegment::Text(leaf.into())], 0);
        for _ in 0..4 {
            key = crate::emit::tests::node_key("pkg", vec![PathSegment::Node(key)], 0);
        }
        crate::emit::tests::node_key("pkg", vec![PathSegment::Node(key)], ordinal)
    }

    fn node(id: CheckedNodeId, place: bool) -> CheckedSemanticNodeV2 {
        CheckedSemanticNodeV2 {
            owner_model: None,
            check_mode: None,
            semantic_type: id.clone(),
            node_id: id.clone(),
            schema_version: GRAPH_V2.into(),
            node_tag: if place { "timed_model" } else { "expression" }.into(),
            semantic_form: if place { "clock_place" } else { "not" }.into(),
            dependencies: vec![],
            occurrences: vec![],
            recursion_group: None,
            declaration: None,
            owner: None,
            body: CheckedTerm::aggregate(vec![
                CheckedTerm::binding("model", CheckedTerm::reference(id)),
                CheckedTerm::binding("path", CheckedTerm::aggregate(vec![])),
                CheckedTerm::binding("resolved_path", CheckedTerm::aggregate(vec![])),
            ]),
        }
    }

    fn old_dependency_order(nodes: &mut [CheckedSemanticNodeV2]) -> Result<(), EmitRefusal> {
        let (bounds, storage) = crate::emit::tests::execution();
        let graph = crate::wire_id::WireGraph::new(
            nodes.iter().map(|node| &node.node_id),
            &bounds,
            &storage,
        )
        .map_err(|_| EmitRefusal::TimedModelWriterInvariant("the writer's graph ids resolve"))?;
        for node in nodes {
            let Ok(mut keyed) = node
                .dependencies
                .iter()
                .map(|id| {
                    graph
                        .key(id, &bounds, &storage)
                        .map(|key| (key, id.clone()))
                })
                .collect::<Result<Vec<_>, _>>()
            else {
                continue;
            };
            keyed.sort_by(|(left, _), (right, _)| left.cmp(right));
            node.dependencies = keyed.into_iter().map(|(_, id)| id).collect();
        }
        Ok(())
    }

    fn operand_pointer(id: &CheckedNodeId) -> *const CheckedNodeId {
        let filament_contract_model::CheckedNodePathSegment::Node(operand) = &id.path[0] else {
            panic!("a nested fixture identity")
        };
        std::sync::Arc::as_ptr(operand)
    }

    #[trace("FSpec-FR-322-AC-266")]
    #[test]
    fn source_dependency_order_matches_wire_oracle_and_keeps_alias_order_and_bad_lists() {
        let (bounds, storage) = crate::emit::tests::execution();
        let ids = StructuralIds::default();
        let a = ids.id(&key(0, "a"));
        let b = ids.id(&key(0, "b"));
        let alias_one = StructuralIds::default().id(&key(0, "a"));
        let alias_two = StructuralIds::default().id(&key(0, "a"));
        let foreign = StructuralIds::default().id(&crate::emit::tests::node_key(
            "foreign",
            vec![PathSegment::Text("x".into())],
            0,
        ));
        let missing = StructuralIds::default().id(&key(0, "missing"));
        let bad = CheckedNodeId {
            package: "".into(),
            path: vec![filament_contract_model::CheckedNodePathSegment::Name(
                "bad".into(),
            )],
            ordinal: 0,
        };
        let mut malformed = node(ids.id(&key(0, "bad-holder")), false);
        malformed.dependencies = vec![b.clone(), a.clone(), bad];
        let mut valid = node(ids.id(&key(0, "good-holder")), false);
        valid.dependencies = vec![
            b.clone(),
            alias_one.clone(),
            alias_two.clone(),
            missing,
            foreign,
        ];
        let original = vec![node(a.clone(), false), node(b, false), malformed, valid];
        let mut expected = original.clone();
        old_dependency_order(&mut expected).unwrap();
        let mut actual = original.clone();
        order_source_dependencies(
            &ids,
            &mut actual,
            EmitRefusal::TimedModelWriterInvariant,
            &bounds,
            &storage,
        )
        .unwrap();
        assert_eq!(actual, expected);
        assert_eq!(
            actual[2].dependencies, original[2].dependencies,
            "the reversed valid prefix is not partly sorted"
        );
        assert_ne!(
            actual[3].dependencies, original[3].dependencies,
            "the next valid list still sorts"
        );
        let aliases: Vec<_> = actual[3]
            .dependencies
            .iter()
            .filter(|id| **id == a)
            .map(operand_pointer)
            .collect();
        assert_eq!(
            aliases,
            vec![operand_pointer(&alias_one), operand_pointer(&alias_two)],
            "equal aliases keep original allocations and order"
        );
    }

    #[trace("FSpec-FR-322-AC-266")]
    #[test]
    fn dependency_graph_validation_precedes_mutation_and_wire_indices_resolve_before_sort() {
        let (bounds, storage) = crate::emit::tests::execution();
        use filament_contract_model::CheckedNodePathSegment as Segment;
        let ids = StructuralIds::default();
        let a = ids.id(&key(0, "a"));
        let b = ids.id(&key(0, "b"));
        let mut holder = node(ids.id(&key(0, "holder")), false);
        holder.dependencies = vec![b.clone(), a];
        let mut invalid = vec![
            holder,
            node(
                CheckedNodeId {
                    package: "".into(),
                    path: vec![Segment::Name("bad".into())],
                    ordinal: 0,
                },
                false,
            ),
        ];
        let before = invalid.clone();
        assert!(matches!(
            order_source_dependencies(
                &ids,
                &mut invalid,
                EmitRefusal::TimedModelWriterInvariant,
                &bounds,
                &storage
            ),
            Err(EmitRefusal::TimedModelWriterInvariant(
                "the writer's graph ids resolve"
            ))
        ));
        assert_eq!(invalid, before);
        let mut old = before.clone();
        assert!(old_dependency_order(&mut old).is_err());
        assert_eq!(old, before);

        let leaf = |name: &str| CheckedNodeId {
            package: "pkg".into(),
            path: vec![Segment::Name(name.into())],
            ordinal: 0,
        };
        let indexed = |at| CheckedNodeId {
            package: "pkg".into(),
            path: vec![Segment::Index(at)],
            ordinal: 0,
        };
        let mut holder = node(leaf("holder"), false);
        holder.dependencies = vec![indexed(0), indexed(1)];
        let mut wired = vec![node(leaf("z"), false), node(leaf("a"), false), holder];
        order_dependencies(
            &mut wired,
            EmitRefusal::TimedModelWriterInvariant,
            &bounds,
            &storage,
        )
        .unwrap();
        assert_eq!(
            wired[2].dependencies,
            vec![indexed(1), indexed(0)],
            "resolved name order flips raw index order"
        );
    }

    fn dependency_pass_allocations(depth: usize) -> (allocation_counter::AllocationInfo, u64) {
        let (bounds, storage) = crate::emit::tests::execution();
        let ids = StructuralIds::default();
        let mut current =
            crate::emit::tests::node_key("pkg", vec![PathSegment::Text("leaf".into())], 0);
        let mut held = vec![ids.id(&current)];
        for _ in 0..depth {
            current = crate::emit::tests::node_key(
                "pkg",
                vec![PathSegment::Text("not".into()), PathSegment::Node(current)],
                0,
            );
            held.push(ids.id(&current));
        }
        let mut nodes: Vec<_> = held
            .iter()
            .enumerate()
            .map(|(at, id)| {
                let mut node = node(id.clone(), false);
                if at >= 2 {
                    node.dependencies = vec![held[at - 1].clone(), held[0].clone()];
                }
                node
            })
            .collect();
        for node in &nodes[2..] {
            assert_ne!(node.dependencies[0], held[0]);
        }
        let mut result = Ok(());
        let observed = allocation_counter::measure(|| {
            result = order_source_dependencies(
                &ids,
                &mut nodes,
                EmitRefusal::TimedModelWriterInvariant,
                &bounds,
                &storage,
            );
        });
        result.expect("the full production dependency pass succeeds");
        for (at, node) in nodes.iter().enumerate().skip(2) {
            assert_eq!(
                node.dependencies,
                vec![held[0].clone(), held[at - 1].clone()],
                "every fixed-width reversed list actually changes order"
            );
        }
        (observed, 2 * (depth as u64 - 1))
    }

    #[trace("FSpec-FR-322-AC-266")]
    #[test]
    fn source_dependency_pass_allocation_per_dependency_stays_bounded_with_depth() {
        let (small, small_edges) = dependency_pass_allocations(256);
        let (large, large_edges) = dependency_pass_allocations(512);
        eprintln!("whole dependency pass: depth256 bytes={} allocations={} edges={}; depth512 bytes={} allocations={} edges={}", small.bytes_total, small.count_total, small_edges, large.bytes_total, large.count_total, large_edges);
        assert!(
            small.bytes_total > 0 && small.count_total > 0,
            "the whole real pass allocated"
        );
        assert!(
            large.bytes_total as u128 * small_edges as u128 * 10
                <= small.bytes_total as u128 * large_edges as u128 * 11,
            "bytes per dependency grow with depth: {}/{} then {}/{}",
            small.bytes_total,
            small_edges,
            large.bytes_total,
            large_edges
        );
        assert!(
            large.count_total as u128 * small_edges as u128 * 10
                <= small.count_total as u128 * large_edges as u128 * 11,
            "allocations per dependency grow with depth: {}/{} then {}/{}",
            small.count_total,
            small_edges,
            large.count_total,
            large_edges
        );
    }

    #[trace("FSpec-FR-322-AC-120")]
    #[test]
    fn lookup_matches_ordered_oracle_for_nested_aliases_and_duplicate_results() {
        let (bounds, storage) = crate::emit::tests::execution();
        let ids = StructuralIds::default();
        let requested = key(7, "leaf");
        // A separate materializer gives equal nested IDs independent allocations.
        let independent = StructuralIds::default().id(&key(7, "leaf"));
        let original = ids.id(&requested);
        let ordinal_miss = key(8, "leaf");
        let operand_miss = key(7, "different");
        let absent = key(9, "absent");
        for last_is_place in [false, true] {
            let nodes = vec![
                node(original.clone(), !last_is_place),
                node(ids.id(&ordinal_miss), false),
                node(ids.id(&operand_miss), false),
                node(independent.clone(), last_is_place),
            ];
            let old_members: BTreeSet<_> = nodes.iter().map(|node| node.node_id.clone()).collect();
            let old_places: BTreeMap<_, _> = nodes
                .iter()
                .map(|node| {
                    (
                        node.node_id.clone(),
                        fsl_package_read::internal::read::project_clock_place(
                            node, &bounds, &storage,
                        )
                        .map_err(|failure| match failure {
                            fsl_package_read::TimedModelReadFailure::Shape(shape) => shape,
                            other => panic!("an uncancelled clock place read: {other:?}"),
                        }),
                    )
                })
                .collect();
            let mut lookup =
                TimeSourceLookup::new(&ids, &nodes, [&requested, &absent], &bounds, &storage)
                    .unwrap();
            assert_eq!(lookup.existing_node_ids.len(), old_members.len());
            for query in [&requested, &ordinal_miss, &operand_miss, &absent] {
                let query_id = StructuralIds::default().id(query);
                let recovered =
                    admitted_key(&mut lookup.keys, &query_id, &bounds, &storage).unwrap();
                assert_eq!(
                    lookup.existing_node_ids.contains(&recovered),
                    old_members.contains(&query_id)
                );
            }
            assert_eq!(
                lookup.clock_place_nodes.len(),
                1,
                "unqueried nodes are not projected"
            );
            assert_eq!(
                lookup.clock_place_nodes.get(&requested),
                old_places.get(&original)
            );
            assert!(!lookup.clock_place_nodes.contains_key(&absent));
            let result =
                projected_clock_places([&requested, &requested], &lookup.clock_place_nodes);
            if last_is_place {
                let expected = old_places[&original].clone().unwrap();
                assert_eq!(result.unwrap(), vec![expected.clone(), expected]);
            } else {
                let error = result.unwrap_err();
                assert!(
                    matches!(error, EmitRefusal::TimedModelWriterInvariant(message)
                    if message == fsl_package_read::TimedModelError::ClockPlaceReferenceHasWrongForm.invariant())
                );
            }
            let missing_first =
                projected_clock_places([&absent, &requested], &lookup.clock_place_nodes)
                    .unwrap_err();
            assert!(matches!(
                missing_first,
                EmitRefusal::TimedModelWriterInvariant("a clock place S3 wrote is emitted")
            ));
            if !last_is_place {
                let wrong_first =
                    projected_clock_places([&requested, &absent], &lookup.clock_place_nodes)
                        .unwrap_err();
                assert!(
                    matches!(wrong_first, EmitRefusal::TimedModelWriterInvariant(message)
                    if message == fsl_package_read::TimedModelError::ClockPlaceReferenceHasWrongForm.invariant())
                );
            }
        }
    }

    #[trace("FSpec-FR-322-AC-120", "FR-093-CON-2")]
    #[test]
    fn full_membership_suppresses_cross_tag_scalar_duplicates_and_next_snapshot_sees_appends() {
        let (bounds, storage) = crate::emit::tests::execution();
        let ids = StructuralIds::default();
        let existing = key(0, "existing");
        let appended = key(0, "appended");
        let mut nodes = vec![node(ids.id(&existing), false)];
        let mut source_map = vec![];
        let mut first = TimeSourceLookup::new(&ids, &nodes, [], &bounds, &storage).unwrap();
        let region = CheckedSourceRegion {
            source: CheckedSourceRef {
                authority: "a".into(),
                identity: "u".into(),
            },
            start: 0,
            end: 1,
        };
        for requested in [&existing, &appended, &appended] {
            push_scalar_type_indexed(
                &mut nodes,
                &mut source_map,
                &mut first.existing_node_ids,
                &mut first.keys,
                ScalarTypeNode {
                    id: &StructuralIds::default().id(requested),
                    form: "integer",
                    region: &region,
                },
                Admission {
                    bounds: &bounds,
                    storage: &storage,
                },
            )
            .unwrap();
        }
        assert_eq!(
            nodes.len(),
            2,
            "an existing expression also suppresses the scalar ID"
        );
        assert_eq!(source_map.len(), 1);
        assert_eq!(source_map[0].node_id, ids.id(&appended));
        assert_eq!(source_map[0].regions, vec![region]);
        drop(first);
        let second = TimeSourceLookup::new(&ids, &nodes, [&appended], &bounds, &storage).unwrap();
        assert!(second.existing_node_ids.contains(&appended));
        assert!(
            second.clock_place_nodes[&appended].is_err(),
            "the second snapshot includes the first pass's scalar append"
        );
    }
}
