// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-898 finite trace populations through the native analyze request.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, counter_request_with, label, request_members, Workspace,
};

const POPULATION: &str = "population";
pub(crate) const OBS_RUN_NAME: &str = r#"{"node":"Obs","package":"analyze-unit"}"#;
const OTHER_RUN_NAME: &str = r#"{"node":"Other","package":"analyze-unit"}"#;

fn run_items(
    ws: &Workspace,
    source: &str,
    items: Value,
    traces: Value,
) -> crate::analyze_cli_support::Run {
    let path = write_items(ws, source, items, traces, "population.json");
    let run = analyze(&path);
    assert!(
        run.item(0).is_object(),
        "a finite hyper request returns an item: {}",
        run.document()
    );
    run
}

fn write_items(
    ws: &Workspace,
    source: &str,
    items: Value,
    traces: Value,
    file: &str,
) -> std::path::PathBuf {
    let mut request = request_members(Some(items));
    request["documents"] = json!([
        {"file": "start.json"},
        {"file": file, "identity": {"authority": "test", "identity": POPULATION}}
    ]);
    request["clocks"] = json!({
        "t": {"kind": "event_position", "sequence_authority": "obs"}
    });
    let path = counter_request_with(ws, "", request);
    ws.write("program.fsl", source.as_bytes());
    ws.write(file, traces.to_string().as_bytes());
    path
}

fn unit(body: &str) -> String {
    let header = crate::counter::unit_text("");
    let header = header.replace(
        "model M = \"test/counter\";\n",
        "profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
         model M = \"test/counter\";\n",
    );
    format!("{header}{}{body}\n", crate::counter::CONTRACT)
}

fn request(ws: &Workspace, clause: &str, traces: Value) -> crate::analyze_cli_support::Run {
    let source = unit(&format!(
        "record Obs {{ inp: Int[0, 3]; res: Int[0, 3]; }}\n{clause}"
    ));
    run_items(
        ws,
        &source,
        json!([{
            "claim": "Det",
            "kind": "temporal-satisfaction",
            "traces": {"authority": "test", "identity": POPULATION}
        }]),
        traces,
    )
}

fn population(closure: &str, traces: Value) -> Value {
    json!({
        "format": "filament.trace-population/1",
        "record_type": "Obs",
        "closure": closure,
        "traces": traces,
    })
}

fn trace(identity: &str, states: &[(u64, u64)]) -> Value {
    json!({
        "identity": identity,
        "states": states
            .iter()
            .map(|(inp, res)| canonical_state(OBS_RUN_NAME, &inp.to_string(), &res.to_string()))
            .collect::<Vec<_>>(),
    })
}

pub(crate) fn canonical_state(record_name: &str, inp: &str, res: &str) -> Value {
    json!({
        "type": "record",
        "name": record_name,
        "fields": [
            {"name": "inp", "value": {"type": "integer", "value": inp}},
            {"name": "res", "value": {"type": "integer", "value": res}},
        ]
    })
}

fn canonical_trace(identity: &str, states: Vec<Value>) -> Value {
    json!({"identity": identity, "states": states})
}

fn assert_invalid_at(run: &crate::analyze_cli_support::Run, pointer: &str) {
    let document = run.document();
    let item = run.item(0);
    assert_eq!(
        item["record"]["cause"]["code"], "invalid_runtime_input",
        "{document}"
    );
    let diagnostics = item["diagnostics"].as_array().expect("item diagnostics");
    assert_eq!(diagnostics.len(), 1, "{document}");
    let diagnostic = &diagnostics[0];
    assert_eq!(diagnostic["code"], "invalid_runtime_input", "{document}");
    assert_eq!(diagnostic["cause"], "invalid-value", "{document}");
    assert!(
        diagnostic["message"]
            .as_str()
            .is_some_and(|message| !message.is_empty()),
        "{document}"
    );
    assert_eq!(diagnostic["locus"]["kind"], "document", "{document}");
    assert_eq!(
        diagnostic["locus"]["document"]["authority"], "test",
        "{document}"
    );
    assert_eq!(
        diagnostic["locus"]["document"]["identity"], POPULATION,
        "{document}"
    );
    assert_eq!(diagnostic["locus"]["path"], "population.json", "{document}");
    assert_eq!(diagnostic["locus"]["pointer"], pointer, "{document}");
    assert_eq!(diagnostic["locus"]["object"], Value::Null, "{document}");
    let member = pointer
        .rsplit('/')
        .next()
        .filter(|member| !member.is_empty())
        .map(|member| member.replace("~1", "/").replace("~0", "~"));
    assert_eq!(
        diagnostic["locus"]["member"],
        member.map(Value::String).unwrap_or(Value::Null),
        "{document}"
    );
    assert_eq!(
        item["record"]["diagnostic"],
        json!({
            "code":"invalid_runtime_input", "cause":"invalid-value", "detail":{"path":pointer}
        }),
        "{document}"
    );
}

const DET: &str = "hyper Det using ep over t in Obs bounded 3 \
    forall trace a forall trace b { (a.inp = b.inp) implies (a.res = b.res) }";

/// FR-898-AC-3: the checked clause settles closed trace populations.
#[trace("TC-2535", "FR-898-AC-3")]
#[test]
fn closed_population_proves_and_replays_a_joint_position_refutation() {
    let ws = Workspace::new("finite-hyper-closed");
    let held = request(
        &ws,
        DET,
        population(
            "closed",
            json!([
                trace("a", &[(0, 0), (1, 1)]),
                trace("b", &[(0, 0), (1, 1)]),
                trace("c", &[(2, 2), (3, 3)]),
            ]),
        ),
    );
    assert_eq!(label(&held.item(0)), "proved");

    let ws = Workspace::new("finite-hyper-refuted");
    let refuted = request(
        &ws,
        DET,
        population(
            "closed",
            json!([
                trace("a", &[(0, 0), (1, 0)]),
                trace("b", &[(0, 0), (1, 1)]),
                trace("c", &[(2, 2), (3, 3)]),
            ]),
        ),
    );
    let item = refuted.item(0);
    assert_eq!(label(&item), "refuted");
    assert_eq!(item["checking"], "not-checked");
    assert_eq!(item["axes"]["settlement"], "engine-finding");
    assert!(item.get("replay").is_none());
    assert!(item["counterexample"]["false_tuples"]
        .as_array()
        .is_some_and(|tuples| {
            tuples
                .iter()
                .any(|tuple| tuple["traces"] == json!(["a", "b"]) && tuple["position"] == 1)
        }));

    let mut request: Value =
        serde_json::from_slice(&std::fs::read(ws.path("analyze.json")).unwrap()).unwrap();
    request["request"]["evidence"] = json!("checked");
    let path = ws.write("checked.json", &serde_json::to_vec(&request).unwrap());
    let replayed = analyze(&path);
    let replayed = replayed.item(0);
    assert_eq!(label(&replayed), "refuted");
    assert_eq!(replayed["checking"], "checked");
    assert_eq!(replayed["counterexample"], item["counterexample"]);
    assert_eq!(replayed["replay"]["reproduced"], true);
    assert_eq!(replayed["replay"]["target"]["hyperproperty"], "Det");
}

/// FR-898-AC-4: quantifier order matters; an open population never proves,
/// and a population beyond the declared bound requires that bound.
#[trace("TC-2535", "FR-898-AC-4", "FSpec-FR-739-AC-2")]
#[test]
fn quantifier_order_open_prefix_and_population_bound_settle() {
    let clauses = "hyper ForallExists using ep over t in Obs bounded 3 \
         forall trace a exists trace b { a.res = b.inp }\n\
         hyper ExistsForall using ep over t in Obs bounded 3 \
         exists trace b forall trace a { a.res = b.inp }";
    let ws = Workspace::new("finite-hyper-prefix-order");
    let source = unit(&format!(
        "record Obs {{ inp: Int[0, 3]; res: Int[0, 3]; }}\n{clauses}"
    ));
    let items = json!([
        {"claim": "ForallExists", "kind": "temporal-satisfaction", "traces": {"authority": "test", "identity": POPULATION}},
        {"claim": "ExistsForall", "kind": "temporal-satisfaction", "traces": {"authority": "test", "identity": POPULATION}}
    ]);
    let ordered = run_items(
        &ws,
        &source,
        items,
        population(
            "closed",
            json!([trace("a", &[(0, 1)]), trace("b", &[(1, 0)]),]),
        ),
    );
    assert_eq!(label(&ordered.item(0)), "proved");
    assert_eq!(label(&ordered.item(1)), "refuted");

    let ws = Workspace::new("finite-hyper-open");
    let open = request(
        &ws,
        DET,
        population(
            "open",
            json!([trace("a", &[(0, 0)]), trace("b", &[(0, 0)])]),
        ),
    );
    assert_eq!(label(&open.item(0)), "inconclusive");

    let ws = Workspace::new("finite-hyper-open-refuted");
    let open_refuted = request(
        &ws,
        DET,
        population(
            "open",
            json!([
                trace("a", &[(0, 0), (1, 0)]),
                trace("b", &[(0, 0), (1, 1)]),
                trace("c", &[(2, 2), (3, 3)]),
            ]),
        ),
    );
    let item = open_refuted.item(0);
    assert_eq!(label(&item), "refuted");
    assert!(item.get("replay").is_none());
    assert_eq!(
        item["counterexample"]["false_tuples"],
        json!([
            {"traces": ["a", "b"], "position": 1}
        ])
    );

    let ws = Workspace::new("finite-hyper-bound");
    let over_bound = request(
        &ws,
        DET,
        population(
            "closed",
            json!([
                trace("a", &[(0, 0)]),
                trace("b", &[(0, 0)]),
                trace("c", &[(1, 1)]),
                trace("d", &[(1, 1)])
            ]),
        ),
    );
    let item = over_bound.item(0);
    assert_eq!(item["record"]["settled_by"], "disposition");
    assert_eq!(item["record"]["diagnostic"]["code"], "requires_bound");
    assert_eq!(item["record"]["diagnostic"]["cause"], "requires-bound");
    assert_eq!(item["record"]["diagnostic"]["detail"]["bound"], 3);
    assert_eq!(item["record"]["diagnostic"]["detail"]["found"], 4);
}

/// FSpec FR-739-AC-3: a repeated trace identity in a finite population is
/// refused at `/traces/1/identity`, whether or not the records match; the
/// population is never folded.
#[trace("TC-2535", "FR-898-AC-8", "FSpec-FR-739-AC-3", "FSpec-FR-520-AC-15")]
#[test]
fn repeated_trace_identities_are_refused_whether_or_not_records_match() {
    let ws = Workspace::new("finite-hyper-identical-duplicate");
    let identical = request(
        &ws,
        DET,
        population(
            "closed",
            json!([trace("a", &[(0, 0)]), trace("a", &[(0, 0)])]),
        ),
    );
    assert_invalid_at(&identical, "/traces/1/identity");

    let ws = Workspace::new("finite-hyper-conflicting-duplicate");
    let conflicting = request(
        &ws,
        DET,
        population(
            "closed",
            json!([trace("a", &[(0, 0)]), trace("a", &[(0, 1)])]),
        ),
    );
    assert_invalid_at(&conflicting, "/traces/1/identity");
}

/// The public file request supplies provenance that a bytes-only library
/// provision lacks. The two diagnostics otherwise identify the same defect.
#[trace("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3", "FR-898-AC-8")]
#[test]
fn duplicate_trace_retains_only_the_supplied_population_path() {
    let ws = Workspace::new("finite-hyper-caller-path");
    let file = "inputs/population.json";
    let identity = json!({"authority": "test", "identity": POPULATION});
    let path = write_items(
        &ws,
        &unit(&format!(
            "record Obs {{ inp: Int[0, 3]; res: Int[0, 3]; }}\n{DET}"
        )),
        json!([{"claim":"Det", "kind":"temporal-satisfaction", "traces":identity}]),
        population(
            "closed",
            json!([trace("a", &[(0, 0)]), trace("a", &[(0, 0)])]),
        ),
        file,
    );
    let run = analyze(&path);
    assert_eq!(run.exit, 20, "{}", run.document());
    let check = |document: Value, expected: Value| {
        let item = &document["items"][0];
        assert_eq!(item["record"]["result"], "declined", "{document}");
        assert_eq!(item["record"]["cause"]["code"], "invalid_runtime_input");
        assert_eq!(document["diagnostics"], json!([]));
        assert_eq!(
            item["diagnostics"],
            json!([{
                "code":"invalid_runtime_input", "cause":"invalid-value", "details":null,
                "message":"trace identity is duplicated",
                "locus":{"kind":"document", "document":identity, "path":expected,
                    "pointer":"/traces/1/identity","object":null,"member":"identity"}
            }])
        );
        assert_eq!(
            item["record"]["diagnostic"],
            json!({
                "code":"invalid_runtime_input", "cause":"invalid-value",
                "detail":{"path":"/traces/1/identity"}
            })
        );
    };
    check(run.document(), json!(file));
    check(bytes_only(&path), Value::Null);
}

fn bytes_only(path: &std::path::Path) -> Value {
    use fsl_analyze::analyze::document::{analyze_document, resolve_items, AnalyzeRun};
    use fsl_analyze::analyze::{Engines, SourceProvision};
    let input = fsl_command::command::prepare_analyze(path, Default::default())
        .expect("native intake")
        .into_input();
    let model = crate::counter::document(false);
    let source = input.source.source().text();
    let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new();
    let packages =
        fsl_model_intake::package_input([model.as_slice()], fixture.bounds(), fixture.storage())
            .expect("counter");
    let graph = crate::shared_world::declarations(
        source,
        &crate::shared_world::UnitSource {
            authority: "test",
            identity: "analyze-unit",
            path: "program.fsl",
        },
        "analyze-unit",
        &packages,
        crate::shared_world::OperationClauses::Parsed,
        Vec::new(),
    )
    .expect("the unit assembles")
    .check(
        filament_semantic_value::checking::CheckMode::Linked,
        Default::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("the unit checks");
    let package = fsl_package::CheckedPackage::link(graph);
    let binding = input.subject.binding(&packages, &input.documents);
    let engines = Engines::fsl().expect("engines");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry.register(descriptor.clone()).expect("registration");
    }
    let selections = input.items.expect("explicit items");
    let label = package.checker_record().source();
    let items = resolve_items(
        &package,
        &input.subject,
        Some(&selections),
        &registry,
        std::slice::from_ref(label),
        &binding,
        &input.limits,
        &mut crate::route::TestRoot::new().exec(),
    );
    crate::analyze_cli_support::analyze_document_for_test(
        AnalyzeRun {
            package: &package,
            binding,
            provision: SourceProvision::single(label, source.as_bytes()),
            items,
            engines: &engines,
            limits: input.limits,
            certification: Default::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: None,
            source_observation: None,
            selections: &selections,
        },
        &mut crate::analyze_cli_support::Fr290,
        &filament_exact::Cancel::new(),
    )
    .expect("native result")
    .0
}

/// FR-898-AC-5: a tuple missing an aligned state remains inconclusive.
#[trace("TC-2535", "FR-898-AC-5")]
#[test]
fn missing_aligned_record_is_inconclusive() {
    let ws = Workspace::new("finite-hyper-incomplete");
    let clause = "hyper Det using ep over t in Obs bounded 3 \
        forall trace a forall trace b { a.res = b.res }";
    let run = request(
        &ws,
        clause,
        population(
            "closed",
            json!([trace("a", &[(0, 0)]), trace("b", &[(0, 0), (1, 1)]),]),
        ),
    );
    assert_eq!(label(&run.item(0)), "inconclusive");
}

/// FR-898-AC-8 (FSpec FR-739-AC-1): finite populations admit canonical tagged
/// records of the declared type and reject malformed states and repeated IDs
/// at their input pointers.
#[trace(
    "TC-2535",
    "FR-898-AC-8",
    "FSpec-FR-739-AC-1",
    "FSpec-FR-739-AC-3",
    "FSpec-FR-520-AC-15"
)]
#[test]
fn canonical_trace_records_and_identity_errors_are_admitted_at_their_pointers() {
    let ws = Workspace::new("finite-hyper-canonical-record");
    let canonical = request(
        &ws,
        DET,
        population(
            "closed",
            json!([
                canonical_trace("a", vec![canonical_state(OBS_RUN_NAME, "0", "0")]),
                canonical_trace("b", vec![canonical_state(OBS_RUN_NAME, "0", "1")]),
            ]),
        ),
    );
    let item = canonical.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert!(item.get("replay").is_none(), "{item}");

    let ws = Workspace::new("finite-hyper-canonical-duplicate-id");
    let repeated = request(
        &ws,
        DET,
        population(
            "closed",
            json!([
                canonical_trace("a", vec![canonical_state(OBS_RUN_NAME, "0", "0")]),
                canonical_trace("a", vec![canonical_state(OBS_RUN_NAME, "0", "0")]),
            ]),
        ),
    );
    assert_invalid_at(&repeated, "/traces/1/identity");

    let ws = Workspace::new("finite-hyper-canonical-extra-field");
    let mut bad_fields = canonical_state(OBS_RUN_NAME, "0", "0");
    bad_fields["fields"]
        .as_array_mut()
        .expect("canonical fields")
        .push(json!({"name": "unexpected", "value": {"type": "integer", "value": "0"}}));
    let invalid = request(
        &ws,
        DET,
        population("closed", json!([canonical_trace("a", vec![bad_fields])])),
    );
    assert_invalid_at(&invalid, "/traces/0/states/0/fields");

    let ws = Workspace::new("finite-hyper-canonical-wrong-record-type");
    let mut wrong_type = canonical_state(OBS_RUN_NAME, "0", "0");
    wrong_type["name"] = json!(OTHER_RUN_NAME);
    let invalid = request(
        &ws,
        DET,
        population("closed", json!([canonical_trace("a", vec![wrong_type])])),
    );
    assert_invalid_at(&invalid, "/traces/0/states/0/name");

    let ws = Workspace::new("finite-hyper-canonical-wrong-field-type");
    let mut wrong_field_type = canonical_state(OBS_RUN_NAME, "0", "0");
    wrong_field_type["fields"][0]["value"] = json!({"type": "boolean", "value": false});
    let invalid = request(
        &ws,
        DET,
        population(
            "closed",
            json!([canonical_trace("a", vec![wrong_field_type])]),
        ),
    );
    assert_invalid_at(&invalid, "/traces/0/states/0/fields/0/value");

    let ws = Workspace::new("finite-hyper-canonical-out-of-bounds");
    let invalid = request(
        &ws,
        DET,
        population(
            "closed",
            json!([canonical_trace(
                "a",
                vec![canonical_state(OBS_RUN_NAME, "4", "0")]
            )]),
        ),
    );
    assert_invalid_at(&invalid, "/traces/0/states/0/fields/0/value");

    let ws = Workspace::new("finite-hyper-canonical-empty-trace");
    let empty = request(
        &ws,
        DET,
        population("closed", json!([canonical_trace("a", vec![])])),
    );
    assert_invalid_at(&empty, "/traces/0/states");
}
