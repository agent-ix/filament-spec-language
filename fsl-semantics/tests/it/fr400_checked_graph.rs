// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400: what the checker puts in the checked graph it builds.

use std::sync::Arc;

use fsl_semantics::check::BodyTerm;
use fsl_semantics::source::NodeTag;
use ix_trace_rs::trace;

use crate::imported_call::{admitted_library, compile, HEADER};

const F: &str = "function f using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";

/// FR-400-AC-62: the projection answers what the semantic graph node answers,
/// holds no other key and keeps the semantic graph's order.
#[trace("FR-400-AC-62")]
#[test]
fn the_projection_matches_every_semantic_node() {
    let graph = compile(
        &format!(
            "{HEADER}{F}function g using v(x: Int[0, 9]): Boolean pure \
             {{ if x = 0 then f(x) else not f(0) }}\n"
        ),
        Vec::new(),
    )
    .expect("the unit checks");
    let projected: Vec<_> = graph.checked().semantic_graph().nodes().collect();
    let semantic: Vec<_> = graph.semantic_graph().nodes().collect();
    assert_eq!(projected.len(), semantic.len());
    let mut values = 0;
    let mut applications = 0;
    let mut functions = 0;
    for ((key, found), node) in projected.into_iter().zip(semantic) {
        assert_eq!(key, &node.key());
        assert_eq!(found.is_value_node(), node.node_tag() == NodeTag::Value);
        let operator = match node.body() {
            BodyTerm::Application(application) => Some(application.operator),
            _ => None,
        };
        assert_eq!(found.application(), operator);
        assert_eq!(
            found.function_parameters().map(<[_]>::to_vec),
            node.function_parameters()
        );
        values += usize::from(found.is_value_node());
        applications += usize::from(operator.is_some());
        functions += usize::from(found.function_parameters().is_some());
    }
    assert!(values > 0 && applications > 0);
    assert_eq!(functions, 2);
}

/// FR-400-AC-68: an importer's scope view shares the imported record's graph;
/// a clone keeps the identity and an equal graph checked apart has another.
#[trace("FR-400-AC-68")]
#[test]
fn an_imported_graph_is_the_imported_record_s_graph() {
    let library = admitted_library("test/geometry", F, &["f"]).expect("the library checks");
    let imported = Arc::clone(&library.graph);
    let importer = compile(
        &format!(
            "{HEADER}import \"test/geometry\" as g;\n\
             function caller using v(y: Int[0, 9]): Boolean pure {{ g::f(y) }}\n"
        ),
        vec![library],
    )
    .expect("the importer checks");
    let seen = importer
        .checked()
        .scope()
        .imported_graphs()
        .next()
        .expect("one import");
    assert!(seen.shares_checked_owner_with(imported.checked()));
    assert!(imported
        .checked()
        .shares_checked_owner_with(&imported.checked().as_ref().clone()));
    let apart = compile(&format!("{HEADER}{F}"), Vec::new()).expect("the library checks");
    assert!(!seen.shares_checked_owner_with(apart.checked()));
}
