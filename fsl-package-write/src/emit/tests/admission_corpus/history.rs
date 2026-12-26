// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission corpus for refinement history rows.

use super::*;

/// FSpec FR-322-AC-300/AC-667 and FR-1064-AC-10: regions emitted for
/// declarations in a plain secondary unit keep that unit's byte offsets even
/// when the primary unit is embedded in a document.
#[trace("FSpec-FR-322-AC-300", "FSpec-FR-322-AC-667", "FR-1064-AC-10")]
#[test]
fn package_regions_follow_secondary_unit_owners_beside_an_embedded_primary() {
    let header = "language \"ix:native\" edition \"1-draft\";\n\
                  profile v = \"filament.value.complete/v1\";\n\
                  profile inf = \"filament.temporal.infinite-trace/v1\";\n";
    let primary = format!(
        "{header}\
         profile m = \"filament.model.complete/v1\";\n\
         model A = \"example/owner-abstract\";\n\
         pre PrimaryClaim using m on A::Lifecycle::tick {{ true }}\n\
         predicate Holds(x: Integer): Boolean {{ true }}\n\
         predicate IsBase(x: Integer): Boolean {{ x = 0 }}\n\
         predicate Extends(a: Integer, b: Integer): Boolean {{ b = a + 1 }}\n\
         function Measure(x: Integer): Integer pure {{ x }}\n"
    );
    let owner = format!(
        "{header}\
         profile t = \"filament.temporal.complete/v1\";\n\
         model A = \"example/owner-abstract\";\n\
         model C = \"example/owner-concrete\";\n\
         dimension Time; unit ms : Time = rational(1, 1);\n\
         object O {{ n: Int[0,9]; }}\n\
         time O dense unit ms;\n\
         taskset Tasks {{ task command periodic 10 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo; }}\n\
         schedulable OwnerClaim on Tasks under fixed_priority;\n\
         induction I of Holds {{ base IsBase; step Extends; order Measure; }}\n\
         refinement R using inf abstract A concrete C {{}}\n"
    );
    let abstract_document = super::state_machine_document("example/owner-abstract");
    let concrete_document = super::state_machine_document("example/owner-concrete");
    let units = [("a-primary", primary.as_str()), ("b-owner", owner.as_str())];
    let mut declarations = super::super::clock_places::assemble_units_with_models(
        &units,
        &[abstract_document.as_slice(), concrete_document.as_slice()],
    )
    .expect("the source units and selected models assemble");

    use fsl_foundation::source_map::{Layout, Segment, SourceMap};
    let opening = "# primary wrapper\n```ix:native\n";
    let prefix = opening.len();
    let original = fsl_foundation::source::Source::read(
        fsl_foundation::SourceIdentity::new("agent-ix", "a-wrapper"),
        "primary.md",
        format!("{opening}{primary}```\n").as_bytes(),
        primary.len() + 128,
    )
    .expect("the wrapper source reads");
    let body = fsl_foundation::source::Source::read(
        fsl_foundation::SourceIdentity::new("agent-ix", "a-primary"),
        "program.native",
        primary.as_bytes(),
        primary.len() + 1,
    )
    .expect("the primary body source reads");
    let body_region = fsl_foundation::Span {
        start: prefix,
        end: prefix + primary.len(),
    };
    declarations.embedding = Some(std::sync::Arc::new(
        SourceMap::verify(
            original,
            body,
            body_region,
            vec![Segment {
                body: fsl_foundation::Span {
                    start: 0,
                    end: primary.len(),
                },
                original: body_region,
            }],
            Layout::default(),
            1,
        )
        .expect("the primary embedding verifies"),
    ));
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the multi-unit package checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let document = wire(&emission);
    let secondary_source = json!({"authority":"agent-ix", "identity":"b-owner"});
    let wrapper_source = json!({"authority":"agent-ix", "identity":"a-wrapper"});

    let [claim] = document["schedulability_claims"].as_array().unwrap().as_slice() else {
        panic!("one schedulability claim is emitted");
    };
    let claim_map = document["source_map"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["node_id"] == claim["declaration"] && entry["role"] == "claim")
        .expect("the schedulability claim has a source-map entry");
    assert_eq!(claim_map["regions"][0]["source"], secondary_source);

    for form in ["induction", "refinement"] {
        let node = document["semantic_graph"]["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|node| node["semantic_form"] == form)
            .unwrap_or_else(|| panic!("the {form} declaration is emitted"));
        let entry = document["source_map"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["node_id"] == node["node_id"])
            .unwrap_or_else(|| panic!("the {form} declaration has a source-map entry"));
        assert_eq!(entry["regions"][0]["source"], secondary_source, "{form}");
        let start = entry["regions"][0]["start"].as_u64().unwrap() as usize;
        let end = entry["regions"][0]["end"].as_u64().unwrap() as usize;
        assert_eq!(&owner[start..end], match form {
            "induction" => "induction I of Holds { base IsBase; step Extends; order Measure; }",
            "refinement" => "refinement R using inf abstract A concrete C {}",
            _ => unreachable!(),
        });
    }

    let claim_name = document["claim_names"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["name"] == "OwnerClaim")
        .expect("the schedulability declaration name is emitted");
    assert_eq!(claim_name["declaration_region"]["source"], secondary_source);
    let claim_start = claim_name["declaration_region"]["start"].as_u64().unwrap() as usize;
    let claim_end = claim_name["declaration_region"]["end"].as_u64().unwrap() as usize;
    assert_eq!(&owner[claim_start..claim_end], "schedulable OwnerClaim on Tasks under fixed_priority;");

    let primary_name = document["claim_names"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["name"] == "PrimaryClaim")
        .expect("the embedded-primary declaration name is emitted");
    assert_eq!(primary_name["declaration_region"]["source"], wrapper_source);
    let primary_start = primary_name["declaration_region"]["start"].as_u64().unwrap() as usize;
    let primary_end = primary_name["declaration_region"]["end"].as_u64().unwrap() as usize;
    let primary_declaration = "pre PrimaryClaim using m on A::Lifecycle::tick { true }";
    assert_eq!(primary_end - primary_start, primary_declaration.len());
    assert_eq!(
        &format!("{opening}{primary}```\n")[primary_start..primary_end],
        primary_declaration
    );

    let refinement_name = document["claim_names"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["name"] == "R")
        .expect("the secondary refinement declaration name is emitted");
    assert_eq!(refinement_name["declaration_region"]["source"], secondary_source);
    let refinement_start = refinement_name["declaration_region"]["start"].as_u64().unwrap() as usize;
    let refinement_end = refinement_name["declaration_region"]["end"].as_u64().unwrap() as usize;
    assert_eq!(
        &owner[refinement_start..refinement_end],
        "refinement R using inf abstract A concrete C {}"
    );
}

/// FR-901-AC-1 (TC-2540): every row form FSpec FR-322 "Refinement row
/// expressions" defines is written, so a refinement with a `history` row,
/// a whole-population row or a `seq` row checks and emits; none refuses
/// `RefinementNotEmitted`.
#[trace("TC-2540", "FR-901-AC-1")]
#[test]
fn history_population_and_seq_rows_emit() {
    let step = "step C::ConfigVersion::attemptUpdate -> A::ConfigVersion::attemptUpdate(self);";
    let object = |field: &str| {
        format!(
            "population A::config_history from C::config_history;\n\
             object A::ConfigVersion from C::ConfigVersion {{ {field} }}"
        )
    };
    let cases = [
        (
            format!(
                "{MAPS}\n{step}\nhistory C::ConfigVersion.last : Int[0, 1] = 0 \
                 {{ on C::ConfigVersion::attemptUpdate : 0; }}"
            ),
            vec!["attemptUpdate"],
        ),
        (
            object("versionNumber = count(s in C::config_history where s.versionNumber = 1);"),
            Vec::new(),
        ),
        (
            object(
                "versionNumber = if size(seq(i in 0 .. 1: i)) = 2 then self.versionNumber \
                 else self.versionNumber;",
            ),
            Vec::new(),
        ),
    ];
    for (rows, operations) in cases {
        let (emitted, _) = emit_rows(&rows, &operations);
        assert!(
            !emitted.emission.package().bytes().is_empty(),
            "{rows}: the refinement is written"
        );
    }
}

/// The refusals of `unit` over `documents`, which must not check.
fn history_refusals(
    unit: &str,
    documents: &[Vec<u8>],
) -> Vec<fsl_semantics::check::SemanticCheckRefusal> {
    let packages = crate::emit::tests::model_input(documents.iter().map(Vec::as_slice)).unwrap();
    assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .map(|_| ())
        .expect_err("the unit refuses")
}

const HISTORY_STEP: &str =
    "step C::ConfigVersion::attemptUpdate -> A::ConfigVersion::attemptUpdate(self);";

/// FR-901-AC-1 (TC-2540): an initial that is not a present option, an absent
/// option included, is an inline `literal` term typed at the history's node,
/// and a present-option initial is a reference to an `option_value` node of
/// that type (FSpec FR-375 `histories`); each package is admitted by the
/// strict reader, and the refinement body holds the `histories` row.
#[trace("TC-2540", "FR-901-AC-1")]
#[test]
fn history_initials_of_each_literal_form_are_written() {
    for (declared, initial, update, inline) in [
        ("Int[0, 1]", "0", "0", Some(("integer", json!("0")))),
        ("Boolean", "false", "false", Some(("boolean", json!(false)))),
        (
            "Text[0, 8; nfc]",
            "\"boot\"",
            "self.last",
            Some(("text", json!("boot"))),
        ),
        (
            "Rational[0, 10; 1, 2]",
            "rational(1, 2)",
            "self.last",
            Some(("rational", json!("1/2"))),
        ),
        (
            "Decimal[0, 1000; 0, 2; nearest-even]",
            "decimal(150, 1)",
            "self.last",
            Some(("decimal", json!("15.0"))),
        ),
        (
            "Option<Int[0, 1]>",
            "none",
            "none",
            Some(("none", Value::Null)),
        ),
        ("Option<Int[0, 1]>", "0", "none", None),
    ] {
        let rows = format!(
            "{MAPS}\n{HISTORY_STEP}\nhistory C::ConfigVersion.last : {declared} = {initial} \
             {{ on C::ConfigVersion::attemptUpdate : {update}; }}"
        );
        let (emitted, _) = emit_rows(&rows, &["attemptUpdate"]);
        let node = refinement_node(&emitted.emission);
        let histories = node["body"]["histories"].as_array().expect("histories");
        assert_eq!(histories.len(), 1, "{declared}: {histories:?}");
        assert_eq!(histories[0]["name"], "last", "{declared}");
        let term = &histories[0]["initial"];
        match inline {
            Some((value_kind, value)) => {
                assert_eq!(
                    *term,
                    json!({
                        "term": "literal",
                        "type": histories[0]["type"],
                        "value_kind": value_kind,
                        "value": value,
                    }),
                    "{declared} = {initial}"
                );
            }
            None => {
                assert_eq!(term["term"], "reference", "{declared} = {initial}");
                let wire = wire(&emitted.emission);
                let node_of = |target: &Value| {
                    nodes(&wire)
                        .iter()
                        .find(|node| node["node_id"] == *target)
                        .expect("the referenced node")
                };
                let target = node_of(&term["target"]);
                assert_eq!(target["semantic_form"], "option_value", "{target}");
                assert_eq!(target["semantic_type"], histories[0]["type"], "{target}");
                let member = &target["body"]["members"][0];
                assert_eq!(member["name"], "value", "{target}");
                let payload = node_of(&member["value"]["target"]);
                assert_eq!(payload["semantic_form"], "literal", "{payload}");
                assert_eq!(payload["body"]["value"], "0", "{payload}");
            }
        }
        assert_eq!(
            histories[0]["updates"].as_array().map(Vec::len),
            Some(1),
            "{declared}"
        );
        let admitted = read(&emitted);
        assert!(admitted.is_ok(), "{declared}: {admitted:?}");
    }
}

/// FR-901-AC-2 and FSpec FR-322 "History read" (TC-2540): a row that reads a
/// history field (`self.last` in an update) is the application
/// `filament.op.refinement.history` over the receiver, typed at the history's
/// node; the package reads back, and emitting twice gives the same bytes.
#[trace("TC-2540", "FR-901-AC-2")]
#[test]
fn a_history_read_is_a_refinement_history_application_and_reads_back() {
    let rows = format!(
        "{MAPS}\n{HISTORY_STEP}\nhistory C::ConfigVersion.last : Int[0, 1] = 0 \
         {{ on C::ConfigVersion::attemptUpdate : self.last; }}"
    );
    let (emitted, _) = emit_rows(&rows, &["attemptUpdate"]);
    let wire = wire(&emitted.emission);
    let reads: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.refinement.history")
        .collect();
    assert_eq!(reads.len(), 1, "one history-read node: {reads:?}");
    let member = &reads[0]["body"]["operation"]["member"];
    assert_eq!(member["kind"], "history");
    assert_eq!(member["name"], "last");
    assert_eq!(
        reads[0]["body"]["arguments"].as_array().map(Vec::len),
        Some(1)
    );
    let node = refinement_node(&emitted.emission);
    assert_eq!(
        reads[0]["body"]["result_type"],
        node["body"]["histories"][0]["type"]
    );
    let admitted = read(&emitted);
    assert!(
        admitted.is_ok(),
        "the history read reads back: {admitted:?}"
    );
    let (again, _) = emit_rows(&rows, &["attemptUpdate"]);
    assert_eq!(
        emitted.emission.package().bytes(),
        again.emission.package().bytes(),
        "emission is deterministic"
    );
}

/// FR-901-AC-3 (TC-2541): two refinements of one unit declaring the same
/// history refer to one history-read node, and the concrete type's
/// declaration node declares no field `last`.
#[trace("TC-2541", "FR-901-AC-3")]
#[test]
fn two_refinements_declaring_one_history_share_one_history_read_node() {
    let rows = format!(
        "{MAPS}\n{HISTORY_STEP}\nhistory C::ConfigVersion.last : Int[0, 1] = 0 \
         {{ on C::ConfigVersion::attemptUpdate : self.last; }}"
    );
    let (mut unit, documents) = rows_refinement(&rows, &["attemptUpdate"]);
    unit.push_str(&format!(
        "refinement R2 using inf abstract A concrete C {{\n{rows}\n}}\n"
    ));
    let package = modelled_with_documents(&unit, &documents, Vec::new());
    let emission = emit_checked(&package).expect("both refinements emit");
    let wire = wire(&emission);
    let refinements = nodes(&wire)
        .iter()
        .filter(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .count();
    assert_eq!(refinements, 2);
    let reads = nodes(&wire)
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.refinement.history")
        .count();
    assert_eq!(reads, 1, "one history-read node for both refinements");
    for node in nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "object_type")
    {
        assert!(
            !node.to_string().contains("\"last\""),
            "no object type declares the history field: {node}"
        );
    }
}

/// FR-901-AC-4 (TC-2541): a history update that is ill-typed refuses at S3
/// with its FR-138 cause; nothing is written and no refusal is
/// `not-yet-implemented`.
#[trace("TC-2541", "FR-901-AC-4")]
#[test]
fn an_ill_typed_history_update_refuses_at_s3_not_as_not_yet_implemented() {
    let rows = format!(
        "{MAPS}\n{HISTORY_STEP}\nhistory C::ConfigVersion.last : Int[0, 1] = 0 \
         {{ on C::ConfigVersion::attemptUpdate : true; }}"
    );
    let (unit, documents) = rows_refinement(&rows, &["attemptUpdate"]);
    let found = history_refusals(&unit, &documents);
    assert!(!found.is_empty());
    for refusal in &found {
        assert_eq!(
            refusal.cause.code(),
            fsl_foundation::Code::IllTyped,
            "{refusal:?}"
        );
        assert_ne!(
            refusal.cause.cause(),
            Some("not-yet-implemented"),
            "{refusal:?}"
        );
    }
}

/// FR-901-AC-4 (TC-2541): the strict reader refuses a history row whose
/// `concrete_type` names a node that is not an object type, at that row.
#[trace("TC-2541", "FR-901-AC-4")]
#[test]
fn the_reader_refuses_a_history_row_whose_concrete_type_is_not_an_object_type() {
    let rows = format!(
        "{MAPS}\n{HISTORY_STEP}\nhistory C::ConfigVersion.last : Int[0, 1] = 0 \
         {{ on C::ConfigVersion::attemptUpdate : 0; }}"
    );
    let (emitted, _) = emit_rows(&rows, &["attemptUpdate"]);
    let wire = wire(&emitted.emission);
    let position = nodes(&wire)
        .iter()
        .position(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .expect("one refinement relation node");
    assert_eq!(refinement_verdict(&emitted, &wire, position), "admitted");
    let mut bad = wire.clone();
    let scalar_type =
        bad["semantic_graph"]["nodes"][position]["body"]["histories"][0]["type"].clone();
    bad["semantic_graph"]["nodes"][position]["body"]["histories"][0]["concrete_type"] = scalar_type;
    let verdict = refinement_verdict(&emitted, &bad, position);
    assert!(
        verdict.contains(&format!(
            "/semantic_graph/nodes/{position}/body/histories/0/concrete_type"
        )),
        "{verdict}"
    );
}
