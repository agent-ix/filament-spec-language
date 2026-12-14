// SPDX-License-Identifier: AGPL-3.0-or-later
//! Time-source preparation using the producer's shared structural keys.

use super::*;
use ix_trace_rs::implements;

pub(super) type TimedClockPlaces = HashMap<
    NodeKey,
    Result<fsl_package_read::CheckedClockPlace, fsl_package_read::TimedModelError>,
>;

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
            let key = admitted_key(&mut lookup.keys, &node.node_id)?;
            if requested.contains(&key) {
                lookup.clock_place_nodes.insert(
                    key.clone(),
                    fsl_package_read::internal::read::project_clock_place(node),
                );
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
        let mut key = NodeKey::new("pkg", vec![PathSegment::Text(leaf.into())], 0).unwrap();
        for _ in 0..4 {
            key = NodeKey::new("pkg", vec![PathSegment::Node(key)], 0).unwrap();
        }
        NodeKey::new("pkg", vec![PathSegment::Node(key)], ordinal).unwrap()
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

    #[trace("FSpec-FR-322-AC-120", "FR-093-CON-2")]
    #[test]
    fn lookup_matches_ordered_oracle_for_nested_aliases_and_duplicate_results() {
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
                        fsl_package_read::internal::read::project_clock_place(node),
                    )
                })
                .collect();
            let mut lookup = TimeSourceLookup::new(&ids, &nodes, [&requested, &absent]).unwrap();
            assert_eq!(lookup.existing_node_ids.len(), old_members.len());
            for query in [&requested, &ordinal_miss, &operand_miss, &absent] {
                let query_id = StructuralIds::default().id(query);
                let recovered = admitted_key(&mut lookup.keys, &query_id).unwrap();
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
        let ids = StructuralIds::default();
        let existing = key(0, "existing");
        let appended = key(0, "appended");
        let mut nodes = vec![node(ids.id(&existing), false)];
        let mut source_map = vec![];
        let mut first = TimeSourceLookup::new(&ids, &nodes, []).unwrap();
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
                &StructuralIds::default().id(requested),
                "integer",
                &region,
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
        let second = TimeSourceLookup::new(&ids, &nodes, [&appended]).unwrap();
        assert!(second.existing_node_ids.contains(&appended));
        assert!(
            second.clock_place_nodes[&appended].is_err(),
            "the second snapshot includes the first pass's scalar append"
        );
    }
}
