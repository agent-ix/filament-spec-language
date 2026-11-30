// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind FR-400-AC-4's checked-term compile-fail examples to the test matrix.

use ix_trace_rs::trace;

fn doctest_blocks(relative: &str) -> Vec<(String, String)> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(relative);
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    let mut blocks = Vec::new();
    let mut open: Option<(String, String)> = None;
    for line in text.lines() {
        let Some(doc) = line.strip_prefix("///") else {
            continue;
        };
        let doc = doc.trim();
        match (&mut open, doc.strip_prefix("```")) {
            (None, Some(info)) => open = Some((info.to_owned(), String::new())),
            (Some(_), Some(_)) => blocks.extend(open.take()),
            (Some((_, body)), None) => {
                body.push_str(doc);
                body.push('\n');
            }
            (None, None) => {}
        }
    }
    blocks
}

fn assert_compile_fail_pair(
    blocks: &[(String, String)],
    failure_code: &str,
    failed_type: &str,
    positive_path: &str,
) {
    assert!(
        blocks.iter().any(|(info, body)| {
            info == &format!("compile_fail,{failure_code}") && body.contains(failed_type)
        }),
        "missing `{failure_code}` compile-fail example for {failed_type}"
    );
    assert!(
        blocks
            .iter()
            .any(|(info, body)| info == "no_run" && body.contains(positive_path)),
        "missing positive no_run pair naming {positive_path}"
    );
}

#[test]
#[trace("FR-400-AC-4")]
fn checked_term_privacy_examples_are_paired_and_matrix_bound() {
    let graph = doctest_blocks("src/check/mod.rs");
    assert_compile_fail_pair(
        &graph,
        "E0451",
        "CheckedGraph { graph_identity:",
        "use fsl_semantics::CheckedGraph;",
    );

    let ir = doctest_blocks("src/check/ir.rs");
    assert_compile_fail_pair(
        &ir,
        "E0451",
        "CheckedBody { data:",
        "use fsl_semantics::check::CheckedBody;",
    );
    assert_compile_fail_pair(
        &ir,
        "E0451",
        "Node { kind, value_type:",
        "use fsl_semantics::check::Node;",
    );
    assert_compile_fail_pair(
        &ir,
        "E0616",
        "node.value_type =",
        "use fsl_semantics::check::Node;",
    );

    let selection = doctest_blocks("src/check/state_clause.rs");
    assert_compile_fail_pair(
        &selection,
        "E0451",
        "OperationSelection {",
        "use fsl_semantics::check::OperationSelection;",
    );
}
