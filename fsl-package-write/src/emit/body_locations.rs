// SPDX-License-Identifier: AGPL-3.0-or-later
//! Captured function-body locations in canonical relative form (FSpec FR-322).
//! Source locations come from the checked tree; relative encoding follows the
//! emitted graph's walk, including every reach through composite values.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use filament_contract_model::{
    CheckedBindingNameKind, CheckedBodyLocation, CheckedBodyLocationOrigin,
    CheckedBodySemanticLocation, CheckedDispatchCandidateTable, CheckedNodeId, CheckedNodeKind,
    CheckedNodeTag, CheckedSelectedFunctionName, CheckedSemanticNodeV2, CheckedTerm,
    ExpressionForm, ValueForm,
};
use filament_exact::NodeKey;
use filament_semantic_value::location::ExpressionOwner as Origin;
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

use super::location_paths::Paths;
use super::protocol_locations::{applications_at, ordered, term_rows, PendingRow};
use super::{Admission, EmitRefusal};
#[cfg(test)]
use filament_contract_model::CheckedKeyOrdinal;

fn body(node: &CheckedSemanticNodeV2) -> Option<&CheckedTerm> {
    let CheckedTerm::Aggregate { members, .. } = &node.body else {
        return None;
    };
    members.iter().find_map(|member| match member {
        CheckedTerm::Binding { name, value, .. } if name.kind() == CheckedBindingNameKind::Body => {
            Some(value.as_ref())
        }
        _ => None,
    })
}

/// The kind a node this emitter wrote spells, decoded by Contract IR's
/// vocabulary. An emitted node is not yet an admitted one, so the producer
/// cannot ask a package for it.
pub(super) fn written_kind(node: &CheckedSemanticNodeV2) -> Option<CheckedNodeKind> {
    CheckedNodeKind::decode(
        CheckedNodeTag::from_wire(&node.node_tag)?,
        &node.semantic_form,
    )
}

fn is_term(node: &CheckedSemanticNodeV2) -> bool {
    matches!(written_kind(node), Some(CheckedNodeKind::Expression(form))
        if form != ExpressionForm::Reference)
        && !matches!(&node.body, CheckedTerm::Application { operation, .. }
            if operation.identity().is_some_and(|identity| matches!(identity,
                "filament.op.control.let" | "filament.op.control.if" | "filament.op.control.case")))
}

/// FSpec FR-322-AC-659's named producer correction: map entries participate
/// in the body walk, matching Contract IR's cursor.
fn is_map_value_walk_node(node: &CheckedSemanticNodeV2) -> bool {
    written_kind(node) == Some(CheckedNodeKind::Value(ValueForm::MapValue))
}

/// The local nodes followed by FSpec FR-322's function-body location walk:
/// the producer's own copy of the rule, which Contract IR's reader checks.
#[implements("FSpec-FR-322-AC-539", "FSpec-FR-322-AC-540", "FSpec-FR-322-AC-659")]
fn is_walk_node(node: &CheckedSemanticNodeV2) -> bool {
    is_map_value_walk_node(node)
        || matches!(
            written_kind(node),
            Some(
                CheckedNodeKind::Expression(_)
                    | CheckedNodeKind::Value(
                        ValueForm::RecordValue | ValueForm::TupleValue | ValueForm::OptionValue
                    )
            )
        )
}

/// References encountered in stored member / ascending tuple order. Atomic
/// values and parameters end a reach; composite values expose their children.
#[implements("FSpec-FR-322-AC-540")]
fn references<'a>(
    term: &'a CheckedTerm,
    nodes: &BTreeMap<&CheckedNodeId, &'a CheckedSemanticNodeV2>,
    package: &str,
    owner: &str,
) -> Vec<&'a CheckedSemanticNodeV2> {
    let mut pending = vec![term];
    let mut found = Vec::new();
    while let Some(term) = pending.pop() {
        match term {
            CheckedTerm::Reference { target } => {
                if target.package.as_ref() != package && target.package.as_ref() != owner {
                    continue;
                }
                if let Some(node) = nodes.get(target) {
                    if is_walk_node(node) {
                        found.push(*node);
                    }
                }
            }
            CheckedTerm::Application { arguments, .. } => pending.extend(arguments.iter().rev()),
            CheckedTerm::Aggregate { members, .. } => pending.extend(members.iter().rev()),
            CheckedTerm::Binding { value, .. } => pending.push(value),
            _ => {}
        }
    }
    found
}

/// Every captured row, in the wire's (application, occurrence, term ordinal)
/// order, with deltas computed in each function's actual body-walk order.
#[ix_trace_rs::string_edge]
#[implements(
    "FSpec-FR-322-AC-540",
    "FSpec-FR-322-AC-541",
    "FSpec-FR-322-AC-543",
    "FSpec-FR-322-AC-678"
)]
pub(super) fn checked_body_locations(
    graph: &SourceCheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    nodes: &[CheckedSemanticNodeV2],
    dispatch_tables: &[CheckedDispatchCandidateTable],
    source_keys: &super::SourceDeclarationKeys,
    meter: &mut super::OutputSteps,
    admission: Admission<'_>,
) -> Result<
    (
        Vec<CheckedBodySemanticLocation>,
        Vec<CheckedSelectedFunctionName>,
    ),
    EmitRefusal,
> {
    let Admission { bounds, storage } = admission;
    let nodes: BTreeMap<_, _> = nodes.iter().map(|node| (&node.node_id, node)).collect();
    let package = graph.checked().package_name();
    let selected: BTreeSet<_> = dispatch_tables
        .iter()
        .flat_map(|table| &table.candidates)
        .flat_map(|candidate| {
            std::iter::once(&candidate.operation_body).chain(&candidate.effective_precondition)
        })
        .collect();
    let with_body: BTreeSet<_> = nodes
        .values()
        .filter(|node| {
            node.node_tag.as_ref() == "function"
                && (node.node_id.package.as_ref() == package || selected.contains(&node.node_id))
                && body(node).is_some()
        })
        .map(|node| &node.node_id)
        .collect();
    let mut functions = Vec::new();
    let mut index = 0;
    while let Some(state) = graph.checked().functions().function_state(index) {
        if let Some(id) = graph
            .function_identity_at(index)
            .and_then(|identity| emitted_node_ids.get(&identity))
            .filter(|id| with_body.contains(id))
        {
            functions.push((
                id,
                state.name().to_owned(),
                index,
                state.body(),
                Origin::Body {
                    function: state.name().to_owned(),
                    index,
                },
            ));
        }
        index += 1;
    }
    let origins = functions.iter().map(|function| &function.4).collect();
    let applications = applications_at(graph, &origins, bounds, storage)?;
    let mut pending = Vec::new();
    let mut selected_names = Vec::new();

    meter.section(|writer| {
        for (id, name, index, root, origin) in &functions {
            let emitted_name = if id.package.as_ref() == package {
                super::emitted_function_name(name, source_keys)
            } else {
                selected_names.push(CheckedSelectedFunctionName {
                    function: (*id).clone(),
                    name: name.clone().into(),
                });
                name.clone()
            };
            let mut paths = Paths::default();
            let mut captured = Vec::new();
            term_rows(
                graph,
                *root,
                &applications,
                emitted_node_ids,
                &mut captured,
                &|at, _, _| (&at.origin == origin).then(|| (name.clone(), at.clone())),
                true,
            )?;
            let captured = ordered(captured, |application, occurrence, ordinal, location| {
                (application, occurrence, ordinal, location)
            });
            let mut by_application: BTreeMap<_, Vec<_>> = BTreeMap::new();
            for (application, occurrence, _, location) in &captured {
                by_application
                    .entry(application)
                    .or_default()
                    .push((occurrence, location));
            }
            let mut visits: BTreeMap<&CheckedNodeId, usize> = BTreeMap::new();
            let mut previous = 0;
            // The body binding is a reference leaf, so the walk starts only
            // at a node it would follow from anywhere else (FSpec FR-322
            // "body walk").
            let mut walk = match nodes.get(id).and_then(|node| body(node)) {
                Some(root @ CheckedTerm::Reference { .. }) => {
                    references(root, &nodes, package, &id.package)
                }
                _ => Vec::new(),
            };
            while let Some(node) = walk.pop() {
                if is_term(node) {
                    let rank = visits.entry(&node.node_id).or_default();
                    let candidates = by_application
                        .get(&node.node_id)
                        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
                    // Sharing through distinct value parents can reach a captured
                    // application again. Retain that application's genuine last
                    // capture; the new visit gets its own term coordinate.
                    let (occurrence, location) = candidates
                        .get(*rank)
                        .or_else(|| candidates.last())
                        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
                    *rank += 1;
                    let current = paths.intern(location);
                    let (up, down) = paths
                        .delta(previous, current)
                        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
                    previous = current;
                    let location = CheckedBodyLocation {
                        origin: CheckedBodyLocationOrigin::FunctionBody {
                            function: (*id).clone(),
                            name: emitted_name.clone().into(),
                            index: u64::try_from(*index)
                                .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?,
                        },
                        up,
                        down,
                    };
                    let row = CheckedBodySemanticLocation {
                        application: node.node_id.clone(),
                        occurrence: (*occurrence).clone(),
                        term_ordinal: 0,
                        location,
                    };
                    writer.push(&row)?;
                    pending.push(PendingRow {
                        application: row.application,
                        occurrence: row.occurrence,
                        origin_name: name.clone(),
                        visit: pending.len(),
                        location: row.location,
                    });
                }
                walk.extend(
                    references(&node.body, &nodes, package, &id.package)
                        .into_iter()
                        .rev(),
                );
            }
        }
        Ok(())
    })?;
    let rows = ordered(
        pending,
        |application, occurrence, term_ordinal, location| CheckedBodySemanticLocation {
            application,
            occurrence,
            term_ordinal,
            location,
        },
    );
    // Each row was charged with term ordinal zero; its ordinal's further
    // digits are bytes the package also carries.
    let digits = rows.iter().fold(0_u64, |total, row| {
        total.saturating_add(u64::from(row.term_ordinal.checked_ilog10().unwrap_or(0)))
    });
    meter.charge_bytes(digits)?;
    selected_names.sort_unstable_by(|left, right| left.function.cmp(&right.function));
    Ok((rows, selected_names))
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_contract_model::{read_checked_package, CheckedPackageDispatchResult};
    use filament_semantic_value::location::ExpressionLocation as Location;
    use ix_trace_rs::trace;

    #[ix_trace_rs::trace("FSpec-FR-322-AC-510")]
    #[test]
    fn compact_paths_use_the_longest_prefix_even_for_independent_chains() {
        let root = Location::root(Origin::Expression);
        let mut paths = Paths::default();
        let first = paths.intern(&Location::at(Origin::Expression, &[2, 4, 6]));
        let second = paths.intern(&Location::at(Origin::Expression, &[2, 4, 8, 1]));
        assert_eq!(
            paths.delta(first, second),
            Some((
                1,
                vec![CheckedKeyOrdinal::Safe(8), CheckedKeyOrdinal::Safe(1)]
            ))
        );
        assert_eq!(paths.delta(second, second), Some((0, vec![])));
        let ancestor = paths.intern(&root.child(2));
        assert_eq!(paths.delta(second, ancestor), Some((3, vec![])));
        let empty = paths.intern(&root);
        assert_eq!(paths.delta(ancestor, empty), Some((1, vec![])));
    }

    #[trace("FR-531-AC-39", "FSpec-FR-322-AC-510", "FSpec-FR-322-AC-513")]
    #[test]
    fn same_bound_ieee_ordering_keeps_shared_equality_body_visits() {
        let (bounds, storage) = crate::emit::tests::execution();
        let (_, checked) = super::super::tests::package_from_text(
            "function f using v(): Boolean pure {\n\
             let one: Float64[nearest-even] = float64(bits: 0x3ff0000000000000) in one <= one }",
        );
        let emission = super::super::emit(
            &checked,
            &crate::EmitRequest::new(crate::checked::EmitLimits::new(1 << 20)),
        )
        .unwrap();
        let package = match read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("shared IEEE ordering must admit: {other:?}"),
        };
        let rows = &package.checked_term_data().unwrap().body_locations;
        assert_eq!(rows.len(), 7, "each lowered term retains its visit");
        let equality = package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| {
                matches!(&node.body, CheckedTerm::Application { operation, .. }
                if operation.identity() == Some("filament.op.ieee.numeric_equal"))
            })
            .expect("the three equality checks share one application");
        let equality_rows: Vec<_> = rows
            .iter()
            .filter(|row| row.application == equality.node_id)
            .collect();
        assert_eq!(equality_rows.len(), 3);
        assert_eq!(
            equality_rows
                .iter()
                .map(|row| (&row.occurrence, row.term_ordinal))
                .collect::<BTreeSet<_>>()
                .len(),
            3,
            "the shared identity keeps each genuine occurrence"
        );
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &rows[0].location.origin;
        let mut cursor = package
            .body_locations_with_native_budget(function, &bounds, &storage)
            .unwrap();
        let mut paths = Vec::new();
        while let Some(view) = cursor.next_location().unwrap() {
            paths.push(view.path.to_vec());
        }
        assert_eq!(paths, vec![vec![CheckedKeyOrdinal::Safe(1)]; 7]);
    }

    #[ix_trace_rs::trace("FR-531-AC-39", "FSpec-FR-322-AC-510", "FSpec-FR-322-AC-513")]
    #[test]
    fn compact_composite_bodies_keep_each_shared_application_reach() {
        let (bounds, storage) = crate::emit::tests::execution();
        let (_, checked) = super::super::tests::package_from_text(
            "record Pair { left: Integer; right: Integer; }\n\
             function pair using v(x: Integer): Pair pure { Pair { right: x - 1, left: x - 1 } }\n",
        );
        let emission = super::super::emit(
            &checked,
            &crate::EmitRequest::new(crate::checked::EmitLimits::new(1 << 20)),
        )
        .unwrap();
        let package = match read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("composite body must read with all reaches: {other:?}"),
        };
        let rows = &package.checked_term_data().unwrap().body_locations;
        assert_eq!(rows.len(), 2, "the record itself contributes no row");
        assert_eq!(
            rows[0].application, rows[1].application,
            "both source positions share the arithmetic application"
        );
        assert_ne!(
            (&rows[0].occurrence, rows[0].term_ordinal),
            (&rows[1].occurrence, rows[1].term_ordinal)
        );
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &rows[0].location.origin;
        let mut cursor = package
            .body_locations_with_native_budget(function, &bounds, &storage)
            .unwrap();
        let mut paths = Vec::new();
        while let Some(view) = cursor.next_location().unwrap() {
            paths.push(view.path.to_vec());
        }
        assert_eq!(paths.len(), 2);
        assert_eq!(
            paths,
            vec![
                vec![CheckedKeyOrdinal::Safe(1)],
                vec![CheckedKeyOrdinal::Safe(0)]
            ],
            "stored record field order retains each source field's captured position"
        );
        let wire: serde_json::Value = serde_json::from_slice(emission.package().bytes()).unwrap();
        for row in wire["checked_term_data"]["body_locations"]
            .as_array()
            .unwrap()
        {
            assert!(row["location"].get("path").is_none());
            assert!(row["location"].get("up").is_some());
            assert!(row["location"].get("down").is_some());
        }
    }
    #[ix_trace_rs::trace("FR-531-AC-39", "FSpec-FR-322-AC-510", "FSpec-FR-322-AC-513")]
    #[test]
    fn compact_tuple_body_walks_two_distinct_record_parents() {
        let (bounds, storage) = crate::emit::tests::execution();
        let (_, checked) = super::super::tests::package_from_text(
            "record Cell { n: Integer; tag: Integer; }\n\
             tuple Pair(Cell, Cell);\n\
             function pair using v(x: Integer): Pair pure { Pair(Cell { n: x - 1, tag: 0 }, Cell { n: x - 1, tag: 1 }) }\n",
        );
        let emission = super::super::emit(
            &checked,
            &crate::EmitRequest::new(crate::checked::EmitLimits::new(1 << 20)),
        )
        .unwrap();
        let package = match read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("nested composite bodies must retain both reaches: {other:?}"),
        };
        let rows = &package.checked_term_data().unwrap().body_locations;
        assert_eq!(
            rows.len(),
            2,
            "neither the tuple nor its records contributes a row"
        );
        assert_eq!(rows[0].application, rows[1].application);
        assert_eq!(
            package
                .resolved_graph()
                .nodes
                .iter()
                .filter(|node| {
                    written_kind(node) == Some(CheckedNodeKind::Value(ValueForm::RecordValue))
                })
                .count(),
            2,
            "different tags keep two genuine record-value parents"
        );
        assert_eq!(
            package
                .resolved_graph()
                .nodes
                .iter()
                .filter(|node| {
                    written_kind(node) == Some(CheckedNodeKind::Value(ValueForm::TupleValue))
                })
                .count(),
            1
        );
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &rows[0].location.origin;
        let mut cursor = package
            .body_locations_with_native_budget(function, &bounds, &storage)
            .unwrap();
        let mut paths = Vec::new();
        while let Some(view) = cursor.next_location().unwrap() {
            paths.push(view.path.to_vec());
        }
        assert_eq!(
            paths,
            vec![
                vec![CheckedKeyOrdinal::Safe(0), CheckedKeyOrdinal::Safe(0)],
                vec![CheckedKeyOrdinal::Safe(1), CheckedKeyOrdinal::Safe(0)]
            ]
        );
    }

    #[ix_trace_rs::trace(
        "FR-531-AC-39",
        "FSpec-FR-322-AC-490",
        "FSpec-FR-322-AC-540",
        "FSpec-FR-322-AC-541"
    )]
    #[test]
    fn option_value_body_roots_and_payloads_preserve_body_location_rows() {
        let (bounds, storage) = crate::emit::tests::execution();
        let (_, checked) = super::super::tests::package_from_text(
            "function literal using v(): Option<Integer> pure { Some(3) }\n\
             function plus using v(x: Integer): Option<Integer> pure { Some(x + 1) }\n",
        );
        let emission = super::super::emit(
            &checked,
            &crate::EmitRequest::new(crate::checked::EmitLimits::new(1 << 20)),
        )
        .unwrap();
        let package = match read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("an option-value body root must read back: {other:?}"),
        };
        let nodes = &package.resolved_graph().nodes;
        let functions: Vec<_> = nodes
            .iter()
            .filter(|node| node.node_tag.as_ref() == "function")
            .collect();
        assert_eq!(functions.len(), 2);
        for function in &functions {
            let Some(CheckedTerm::Reference { target }) = body(function) else {
                panic!("a function body is a reference: {function:?}");
            };
            let root = nodes
                .iter()
                .find(|node| node.node_id == *target)
                .expect("the body root is local");
            assert!(
                written_kind(root) == Some(CheckedNodeKind::Value(ValueForm::OptionValue)),
                "{root:?}"
            );
        }
        let rows = &package.checked_term_data().unwrap().body_locations;
        let add = nodes
            .iter()
            .find(|node| {
                matches!(&node.body, CheckedTerm::Application { operation, .. }
                    if operation.identity() == Some("filament.op.integer.add"))
            })
            .expect("Some(x + 1) has one integer addition");
        let addition_rows = rows
            .iter()
            .filter(|row| row.application == add.node_id)
            .collect::<Vec<_>>();
        assert_eq!(addition_rows.len(), 1, "the addition has one body row");
        let row = addition_rows[0];
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &row.location.origin;
        let plus = functions
            .iter()
            .find(|candidate| candidate.node_id == *function)
            .expect("the addition row belongs to a function");
        let literal = functions
            .iter()
            .find(|candidate| candidate.node_id != plus.node_id)
            .expect("Some(3) has no application row");
        assert!(
            !rows.iter().any(|row| matches!(
                &row.location.origin,
                CheckedBodyLocationOrigin::FunctionBody { function, .. }
                    if function == &literal.node_id
            )),
            "literal function {:?} has no row; rows: {:?}",
            literal.node_id,
            rows.iter()
                .map(|row| (&row.application, &row.location.origin))
                .collect::<Vec<_>>()
        );
        assert!(add.occurrences.contains(&row.occurrence));
        assert_eq!(row.term_ordinal, 0);
        let mut cursor = package
            .body_locations_with_native_budget(function, &bounds, &storage)
            .unwrap();
        let mut paired_views = 0;
        while let Some(view) = cursor.next_location().unwrap() {
            if *view.row == *row {
                paired_views += 1;
                assert_eq!(view.row.occurrence, row.occurrence);
                assert_eq!(view.row.term_ordinal, row.term_ordinal);
                assert_eq!(view.path, [CheckedKeyOrdinal::Safe(0)]);
            }
        }
        assert_eq!(
            paired_views, 1,
            "the cursor returns the paired addition row"
        );
    }

    #[ix_trace_rs::trace("FR-531-AC-39", "FSpec-FR-322-AC-510")]
    #[test]
    fn compact_deep_body_stores_linear_delta_entries() {
        const TERMS: usize = 128;
        let (_, checked) = super::super::tests::package_from_text(&format!(
            "function f using v(x: Integer): Integer pure {{ {}x }}\n",
            "x + ".repeat(TERMS),
        ));
        let emission = super::super::emit(
            &checked,
            &crate::EmitRequest::new(crate::checked::EmitLimits::new(1 << 20)),
        )
        .unwrap();
        let package = match read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("the compact deep body must read: {other:?}"),
        };
        let rows = &package.checked_term_data().unwrap().body_locations;
        assert_eq!(rows.len(), TERMS);
        let entries: usize = rows.iter().map(|row| row.location.down.len()).sum();
        assert_eq!(
            entries,
            TERMS - 1,
            "each nested checker link is stored once"
        );
        assert!(rows.iter().all(|row| row.location.up == 0));
    }

    /// FSpec FR-322-AC-274: a recursion-group member is keyed under its group's
    /// declaration path. A query or collection term in a group still gets its
    /// body-location rows, and both the strict reader and FSL's I2 read admit
    /// the package.
    #[ix_trace_rs::trace("FSpec-FR-146-AC-1", "FSpec-FR-322-AC-274")]
    #[test]
    fn recursion_group_queries_and_collections_keep_their_body_location_rows() {
        // Each case names the group's one declared member, whose path its
        // anonymous members carry; a group of two has a producer-chosen path.
        const CASES: &[(&str, Option<&str>, &str)] = &[
            (
                "forall",
                Some("a"),
                "function a using v(n: Int[0, 9], s: Sequence<Int[0, 9]>[0, 4]): Boolean pure \
                 decreases(n) { forall(x in s: if n > 0 then a(n - 1, s) else true) }",
            ),
            (
                "exists across a mutual pair",
                None,
                "function a using v(n: Int[0, 9], s: Sequence<Int[0, 9]>[0, 4]): Boolean pure \
                 decreases(n) { if n > 0 then exists(x in s: b(n - 1, s)) else true }\n\
                 function b using v(n: Int[0, 9], s: Sequence<Int[0, 9]>[0, 4]): Boolean pure \
                 decreases(n) { if n > 0 then a(n - 1, s) else false }",
            ),
            (
                "count",
                Some("a"),
                "type C = Int[0, 4];\n\
                 function a using v(n: Int[0, 9], s: Sequence<Int[0, 9]>[0, 4]): Boolean pure \
                 decreases(n) { if n > 0 then count<C>(x in s: a(n - 1, s)) > 0 else true }",
            ),
            (
                "collection literal",
                Some("a"),
                "function len using v(s: Sequence<Integer>[0, 4]): Integer pure { 0 }\n\
                 function a using v(n: Int[0, 9]): Integer pure decreases(n) \
                 { if n > 0 then len(sequence[a(n - 1), a(n - 1)]) else 0 }",
            ),
        ];
        for (case, declared, declarations) in CASES {
            let (_, checked) = super::super::tests::package_from_text(declarations);
            let emission = super::super::emit(
                &checked,
                &crate::EmitRequest::new(crate::checked::EmitLimits::new(1 << 20)),
            )
            .unwrap_or_else(|refusal| panic!("{case} emits: {refusal:?}"));
            let package = match read_checked_package(
                emission.package().bytes(),
                fsl_package_base::V2ReadLimits::fixture().for_ir(),
                emission.evidence(),
            ) {
                CheckedPackageDispatchResult::AdmittedV2(package) => package,
                other => panic!("{case} must read: {other:?}"),
            };
            let read = super::super::tests::read_back(&emission);
            assert!(
                matches!(read, crate::read::Read::Verified { .. }),
                "{case}: {read:?}"
            );
            let rows = &package.checked_term_data().unwrap().body_locations;
            let wire = super::super::tests::wire(&emission);
            let terms: Vec<&serde_json::Value> = super::super::tests::nodes(&wire)
                .iter()
                .filter(|node| {
                    matches!(
                        node["body"]["operator"].as_str(),
                        Some("quantify" | "collection")
                    )
                })
                .collect();
            assert!(!terms.is_empty(), "{case} holds a query or collection term");
            for term in terms {
                assert!(
                    term.get("recursion_group").is_some(),
                    "{case}: the term is a group member: {term}"
                );
                if let Some(declared) = declared {
                    assert_eq!(
                        term["node_id"]["path"],
                        serde_json::json!([declared]),
                        "{case}"
                    );
                }
                assert!(
                    rows.iter().any(|row| {
                        serde_json::to_value(&row.application).unwrap() == term["node_id"]
                    }),
                    "{case}: no body-location row for {}",
                    term["body"]
                );
            }
        }
    }
}
