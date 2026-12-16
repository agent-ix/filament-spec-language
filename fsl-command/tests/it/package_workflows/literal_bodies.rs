// SPDX-License-Identifier: AGPL-3.0-or-later
//! Previously supported native literals remain executable through reached helpers.

use super::*;

#[trace("FR-1039-AC-20", "FSpec-FR-190-AC-10")]
#[test]
fn text_and_json_literal_helpers_keep_source_package_refutation_and_replay() {
    let program = format!(
        r#"{PROGRAM}
function TextPiece using v(x: Int[0,1]): Text[0,8; nfc] pure {{
  if x = 0 then Text("é") else Text("b")
}}
function ConsumeText using v(t: Text[0,8; nfc], x: Int[0,1]): Boolean pure {{ x = 0 }}
function TextClaim using v(x: Int[0,1]): Boolean pure {{ ConsumeText(TextPiece(x), x) }}
function JsonPiece using v(x: Int[0,1]): JsonObject pure {{
  if x = 0 then JsonObject("1.5") else JsonObject("1e+30")
}}
function ConsumeJson using v(t: JsonObject, x: Int[0,1]): Boolean pure {{ x = 0 }}
function JsonClaim using v(x: Int[0,1]): Boolean pure {{ ConsumeJson(JsonPiece(x), x) }}
"#
    );
    let directory = fixture_with_program(&program);
    let root = directory.path();
    let mut expected = Vec::new();
    for clause in ["TextClaim", "JsonClaim"] {
        let request = json!({"model_based_test":{"clause":clause,"seed":7,"max_cases":20}});
        let result = run(root, false, request.clone(), &BTreeMap::new());
        assert_eq!(result.0, 10, "{clause}: source result");
        assert_eq!(result.1["model_based_test"]["result"], "refuted");
        assert_eq!(
            result.1["model_based_test"]["counterexample"]["values"][0]["value"],
            json!({"type":"integer","value":"1"})
        );
        expected.push((clause, request, result));
    }
    std::fs::remove_file(root.join("program.native")).unwrap();
    for (clause, request, expected) in expected {
        let actual = run(root, true, request.clone(), &BTreeMap::new());
        assert_eq!(actual.0, expected.0, "{clause}: package result");
        assert_json_equal(
            &actual.1["model_based_test"],
            &expected.1["model_based_test"],
        );
        let replay = run(root, true, request, &BTreeMap::new());
        assert_eq!(replay.0, actual.0);
        assert_json_equal(&replay.1["model_based_test"], &actual.1["model_based_test"]);
    }
}
