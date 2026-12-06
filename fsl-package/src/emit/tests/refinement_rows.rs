// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-1102: the checked-package V2 writer takes IR's source-correspondence
//! argument. A package with no refinement step row writes no
//! `refinement_step_rows` member, which is what the reader admits as absent;
//! an empty array would be a different, refused shape.

use super::admission_corpus::config_version_unit;
use super::*;
use filament_semantic_value::checking::CheckMode;

#[test]
fn a_package_without_a_refinement_writes_no_step_row_member() {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = fsl_model_intake::package_input([document]).unwrap();
    let text = String::from(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = \"example/config-version\";\n\
         function noop using v(): Boolean pure { true }\n",
    );
    let graph = assemble_with_models(text.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let wire = wire(&emission);
    assert!(
        wire.get("refinement_step_rows").is_none(),
        "an absent member, not an empty array: {:?}",
        wire.get("refinement_step_rows")
    );
}

#[test]
#[trace("FR-1064-AC-10", "FSpec-FR-322-AC-667")]
fn an_induction_declaration_emits_a_typed_public_node() {
    let text = b"language \"ix:native\" edition \"1-draft\";\n\
        predicate Holds(x: Integer): Boolean { true }\n\
        predicate IsBase(x: Integer): Boolean { x = 0 }\n\
        predicate Extends(a: Integer, b: Integer): Boolean { b = a + 1 }\n\
        function Measure(x: Integer): Integer pure { x }\n\
        induction I of Holds { base IsBase; step Extends; order Measure; }\n";
    let inputs = fsl_model_intake::package_input(std::iter::empty::<&[u8]>()).unwrap();
    let graph = assemble_with_models(text, &inputs)
        .unwrap()
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap();
    let emission = emit_checked(&CheckedPackage::link(graph)).unwrap();
    assert!(matches!(read_back(&emission), Read::Verified { .. }));
    let document = wire(&emission);
    let nodes = document["semantic_graph"]["nodes"].as_array().unwrap();
    let induction = nodes
        .iter()
        .find(|node| node["semantic_form"] == "induction")
        .expect("public package carries the admitted induction");
    assert_eq!(induction["node_tag"], "relation");
    assert_eq!(induction["declaration"]["qualified_name"], json!(["I"]));
    assert_eq!(
        induction["body"]["members"]
            .as_array()
            .unwrap()
            .iter()
            .map(|member| member["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["property", "base", "step", "order"]
    );
    for (binding, expected) in induction["body"]["members"]
        .as_array()
        .unwrap()
        .iter()
        .zip(["Holds", "IsBase", "Extends", "Measure"])
    {
        let target = nodes
            .iter()
            .find(|node| node["node_id"] == binding["value"]["target"])
            .unwrap();
        assert_eq!(target["declaration"]["qualified_name"], json!([expected]));
    }
    let id = &induction["node_id"];
    assert_eq!(induction["semantic_type"], *id);
    let row = document["source_map"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["node_id"] == *id)
        .unwrap();
    let region = &row["regions"][0];
    assert_eq!(
        &text[region["start"].as_u64().unwrap() as usize..region["end"].as_u64().unwrap() as usize],
        b"induction I of Holds { base IsBase; step Extends; order Measure; }"
    );
}
