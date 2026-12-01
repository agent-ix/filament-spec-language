// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1391: the `analyze` row.

use fsl_conformance::{OutcomeKind, Verb};
use ix_trace_rs::trace;

use crate::support::{
    assert_no_counterexample, assert_one_formula_counterexample, diagnostic, outcome_of, written,
};

/// The one backend the case's one record names.
fn backend_of(outcome: &fsl_conformance::CaseOutcome) -> String {
    let [record] = outcome.records() else {
        panic!("one record: {:?}", outcome.records());
    };
    record
        .backend()
        .map(|id| id.as_str().to_owned())
        .expect("a named engine")
}

/// Each of `analyze`'s applicable cells returns its kind: the EN-5 item
/// `proved`, the EN-1 item `refuted` and `incomplete` under `max_states` 1,
/// the binding refusal, the unsupported clause item, and the cancelled EN-4
/// item. FR-564-AC-4 is not tagged here: its `ItemCounterexample` for the
/// `refuted` cell is not produced yet, so the AC stays open.
#[trace("TC-1391")]
#[test]
fn analyze_returns_each_reachable_kind() {
    let proved = outcome_of(Verb::Analyze, OutcomeKind::Success);
    assert_eq!(proved.exit_code(), 0);
    let item = &written(&proved)["items"][0];
    assert_eq!(item["result"], "proved");
    assert_eq!(backend_of(&proved), "en-5");
    assert_no_counterexample(&proved);

    let refuted = outcome_of(Verb::Analyze, OutcomeKind::Violation);
    assert_eq!(refuted.exit_code(), 10);
    let item = &written(&refuted)["items"][0];
    assert_eq!(item["result"], "refuted");
    assert_eq!(backend_of(&refuted), "en-1");
    assert_one_formula_counterexample(&refuted);

    let incomplete = outcome_of(Verb::Analyze, OutcomeKind::Incomplete);
    assert_eq!(incomplete.exit_code(), 22);
    let item = &written(&incomplete)["items"][0];
    assert_eq!(item["result"], "incomplete");
    assert_eq!(backend_of(&incomplete), "en-1");
    assert_eq!(item["cause"]["limit"], "max_states");
    assert_no_counterexample(&incomplete);

    let refusal = outcome_of(Verb::Analyze, OutcomeKind::Refusal);
    assert_eq!(refusal.exit_code(), 20);
    assert_eq!(written(&refusal)["items"], serde_json::json!([]));
    assert_eq!(
        diagnostic(&refusal),
        (
            "invalid_runtime_input".to_owned(),
            Some("wrong-role-mapping".to_owned())
        )
    );

    let unsupported = outcome_of(Verb::Analyze, OutcomeKind::Unsupported);
    assert_eq!(unsupported.exit_code(), 21);
    assert_eq!(written(&unsupported)["items"][0]["result"], "unsupported");
    // FR-281-AC-3 and FR-286: the item carries the disposition's diagnostic
    // naming the claim kind, and no cause.
    let item = &written(&unsupported)["items"][0];
    assert!(item.get("cause").is_none(), "{item}");
    assert_eq!(item["diagnostic"]["code"], "unsupported_projection");
    assert_eq!(
        item["diagnostic"]["cause"],
        "unsupported-requested-capability"
    );
    assert_eq!(
        item["diagnostic"]["detail"]["kind"],
        "temporal-satisfaction"
    );
    assert!(written(&unsupported)["diagnostics"]
        .as_array()
        .is_none_or(Vec::is_empty));

    for (kind, source) in [
        (OutcomeKind::Timeout, "deadline"),
        (OutcomeKind::Cancellation, "requested"),
    ] {
        let outcome = outcome_of(Verb::Analyze, kind);
        assert_eq!(outcome.exit_code(), 22);
        let item = &written(&outcome)["items"][0];
        assert_eq!(item["result"], "incomplete");
        assert_eq!(
            item["cause"],
            serde_json::json!({"kind": "cancelled", "source": source})
        );
    }
}

/// The FSpec FR-290 settlement the driver's `negotiate_*` gives an item, as
/// a test double: one candidate `supported`, none `unsupported`.
struct OneCandidate;

impl fsl_analyze::analyze::document::Negotiate for OneCandidate {
    fn negotiate(
        &self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::Disposition,
        Option<fsl_analyze::analyze::Diagnostic>,
    ) {
        use fsl_analyze::analyze::{Diagnostic, Payload};
        use fsl_route::routing::Disposition;
        match candidates {
            fsl_route::CandidateOutcome::Candidates(set) if set.candidates().len() == 1 => {
                (Disposition::Supported(set.candidates()[0].clone()), None)
            }
            _ => (
                Disposition::Unsupported,
                Some(Diagnostic {
                    code: fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                    payload: Payload::Kind(item.kind),
                }),
            ),
        }
    }
}

/// The Counter-step subject of FR-564 with the holding clause `Q` beside
/// `P`, written with a `native-analyze/1` request of `items` and the extra
/// request members `extra`; the analyze document and its exit code under
/// `cancel`.
fn analyze_wire(
    items: serde_json::Value,
    extra: serde_json::Value,
    cancel: &filament_exact::Cancel,
) -> (serde_json::Value, u8) {
    let source = format!(
        "{}temporal Q using t0 over (c: M::Counter) clock \"model-steps\" on origin \
         {{ always holds(c.value <= 3) }}\n",
        std::str::from_utf8(include_bytes!("../../cases/counter-step.native")).expect("UTF-8")
    );
    analyze_source_wire(&source, items, extra, cancel)
        .unwrap_or_else(|refusal| panic!("the request is admitted: {refusal}"))
}

/// Run a source-authored unit through the public `native-analyze/1` command
/// adapter over the Counter fixture. A command refusal is returned in its
/// typed outcome document so compile-time failures remain observable.
fn analyze_source_wire(
    source: &str,
    items: serde_json::Value,
    extra: serde_json::Value,
    cancel: &filament_exact::Cancel,
) -> Result<(serde_json::Value, u8), serde_json::Value> {
    analyze_source_wire_with_model(
        source,
        include_bytes!("../../cases/counter-step-package.json"),
        items,
        extra,
        cancel,
    )
}

/// [`analyze_source_wire`] with a caller-supplied semantic model package.
fn analyze_source_wire_with_model(
    source: &str,
    model: &[u8],
    items: serde_json::Value,
    extra: serde_json::Value,
    cancel: &filament_exact::Cancel,
) -> Result<(serde_json::Value, u8), serde_json::Value> {
    let dir = tempfile::tempdir().expect("a scratch directory");
    std::fs::write(dir.path().join("unit.native"), source).expect("the unit");
    std::fs::write(dir.path().join("package.json"), model).expect("the package");
    let mut models = vec![
        serde_json::json!({"format": "semantic-ir/2.0.0", "source": {
            "file": "package.json", "authority": "test", "identity": "counter-step-package",
            "document": "Package", "formal_revision": 1
        }}),
    ];
    if source.contains("model Spec = \"test/counter-spec\";") {
        let abstract_model = std::str::from_utf8(model)
            .expect("the semantic package is UTF-8")
            .replace("test/counter-step", "test/counter-spec");
        std::fs::write(dir.path().join("spec-package.json"), abstract_model)
            .expect("the abstract package");
        models.push(serde_json::json!({"format": "semantic-ir/2.0.0", "source": {
            "file": "spec-package.json", "authority": "test", "identity": "counter-spec-package",
            "document": "Package", "formal_revision": 1
        }}));
        let abstract_snapshot =
            std::str::from_utf8(include_bytes!("../../cases/counter-step-v0.json"))
                .expect("the abstract snapshot is UTF-8")
                .replace("test/counter-step", "test/counter-spec")
                .replace("counter-step", "counter-spec")
                .replace("\"identity\":\"v0\"", "\"identity\":\"spec-start-one\"");
        std::fs::write(dir.path().join("spec-v0.json"), abstract_snapshot)
            .expect("the abstract snapshot");
    }
    let snapshot = if source.contains("protocol SB") {
        serde_json::json!({"format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "v0"},
        "observation": "current", "model": {"identity": "test/counter-step"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [
            {"population": "ix://test/counter-step/cells", "complete": true,
                "objects": [
                    {"key": "x", "type": "ix://test/counter-step/Cell",
                        "fields": {"id": {"integer": "0"}, "x": {"integer": "0"},
                            "y": {"integer": "0"}}},
                    {"key": "y", "type": "ix://test/counter-step/Cell",
                        "fields": {"id": {"integer": "1"}, "x": {"integer": "0"},
                            "y": {"integer": "0"}}}]},
            {"population": "ix://test/counter-step/cores", "complete": true,
                "objects": [{"key": "core", "type": "ix://test/counter-step/Core",
                        "fields": {"r1": {"integer": "3"}, "r2": {"integer": "3"}}}]}
        ]})
        .to_string()
    } else {
        std::str::from_utf8(include_bytes!("../../cases/counter-step-v0.json"))
            .expect("the snapshot is UTF-8")
            .to_owned()
    };
    std::fs::write(dir.path().join("v0.json"), snapshot).expect("the snapshot");
    let mut documents = vec![serde_json::json!({"file": "v0.json"})];
    if source.contains("model Spec = \"test/counter-spec\";") {
        documents.push(serde_json::json!({"file": "spec-v0.json"}));
    }
    let mut request = serde_json::json!({
        "program": {"source": {"file": "unit.native", "authority": "test",
            "identity": "counter-step", "document": "CounterStep", "formal_revision": 1}},
        "models": models,
        "documents": documents,
        "items": items,
    });
    for (name, value) in extra.as_object().expect("members") {
        request[name] = value.clone();
    }
    let path = dir.path().join("analyze.json");
    std::fs::write(
        &path,
        serde_json::json!({"format": "native-analyze/1", "request": request}).to_string(),
    )
    .expect("the request");
    match fsl_command::command::analyze(&path, &OneCandidate, cancel) {
        Ok(result) => Ok((result.value.as_value().clone(), result.exit_code)),
        Err(error) => Err(serde_json::to_value(
            error.outcome_document(fsl_replay::Operation::Analyze),
        )
        .expect("a typed analyze refusal is JSON")),
    }
}

/// The Counter fixture with the bounded `setTo(n)` operation used to make
/// strong fairness observably different from weak fairness.
fn counter_with_set_to() -> Vec<u8> {
    let mut model: serde_json::Value =
        serde_json::from_slice(include_bytes!("../../cases/counter-step-package.json"))
            .expect("the Counter package is JSON");
    let counter = model["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://test/counter-step/Counter")
        .expect("the Counter type");
    let mut operation = counter["operations"][0].clone();
    operation["identity"] = serde_json::json!("ix://test/counter-step/Counter/setTo");
    operation["name"] = serde_json::json!("setTo");
    operation["params"] = serde_json::json!([{
        "identity": "ix://test/counter-step/Counter/setTo/n",
        "name": "n",
        "typeRef": "ix://test/counter-step/Level",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": "ix://test/counter-step/spec",
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}}
    }]);
    counter["operations"]
        .as_array_mut()
        .expect("operations")
        .push(operation);
    serde_json::to_vec(&model).expect("the extended Counter package is JSON")
}

/// The Counter model with a dense clock place reset by `inc`.
fn counter_with_clock() -> Vec<u8> {
    let mut model: serde_json::Value =
        serde_json::from_slice(include_bytes!("../../cases/counter-step-package.json"))
            .expect("the Counter package is JSON");
    let counter = model["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://test/counter-step/Counter")
        .expect("the Counter type");
    counter["fields"]
        .as_array_mut()
        .expect("fields")
        .push(serde_json::json!({
            "identity": "ix://test/counter-step/Counter/x",
            "name": "x",
            "typeRef": "ix://filament/native/Clock",
            "presence": "required",
            "nullable": false,
            "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
            "origin": {"generated": {"generatorIdentity": "ix://test/counter-step/Counter/x",
                "generatorVersion": "1.0.0", "inputIdentities": ["ix://test/counter-step/Counter/x"]}}
        }));
    let inc = counter["operations"]
        .as_array_mut()
        .expect("operations")
        .first_mut()
        .expect("inc");
    inc["frame"]["modifies"]
        .as_array_mut()
        .expect("modified fields")
        .push(serde_json::json!("ix://test/counter-step/Counter/x"));
    serde_json::to_vec(&model).expect("the timed Counter package is JSON")
}

/// A two-cell store-buffering model represented in the same semantic IR
/// package format as the source Counter fixture.
fn store_buffering_package() -> Vec<u8> {
    fn origin(identity: &str) -> serde_json::Value {
        serde_json::json!({"generated": {"generatorIdentity": identity,
            "generatorVersion": "1.0.0", "inputIdentities": [identity]}})
    }
    fn field(owner: &str, name: &str) -> serde_json::Value {
        let identity = format!("ix://test/counter-step/{owner}/{name}");
        serde_json::json!({"identity": identity, "name": name,
            "typeRef": "ix://test/counter-step/Level", "presence": "required",
            "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin(&identity)})
    }
    fn operation(
        owner: &str,
        name: &str,
        parameter: Option<&str>,
        modified: &str,
    ) -> serde_json::Value {
        let identity = format!("ix://test/counter-step/{owner}/{name}");
        let params = parameter.map_or_else(Vec::new, |name| {
            let param = format!("{identity}/{name}");
            vec![serde_json::json!({"identity": param, "name": name,
                "typeRef": "ix://test/counter-step/Cell", "presence": "required",
                "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": origin(&param)})]
        });
        serde_json::json!({"identity": identity, "name": name, "params": params,
            "pre": [], "post": [], "origin": {"source": {
                "sourceIdentity": "ix://test/counter-step/spec", "path": "spec.fspec",
                "startLine": 1, "startColumn": 1}},
            "frame": {"modifies": [],
                "modifies_receiver": [format!("ix://test/counter-step/{owner}/{modified}")],
                "creates": [], "deletes": []}})
    }

    let mut model: serde_json::Value =
        serde_json::from_slice(include_bytes!("../../cases/counter-step-package.json"))
            .expect("the Counter package is JSON");
    let counter = model["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://test/counter-step/Counter")
        .expect("Counter type");
    let mut cell = counter.clone();
    cell["identity"] = serde_json::json!("ix://test/counter-step/Cell");
    cell["displayName"] = serde_json::json!("Cell");
    cell["fields"] =
        serde_json::json!([field("Cell", "id"), field("Cell", "x"), field("Cell", "y")]);
    cell["operations"] = serde_json::json!([
        operation("Cell", "setX", None, "x"),
        operation("Cell", "setY", None, "y")
    ]);
    let mut core = counter.clone();
    core["identity"] = serde_json::json!("ix://test/counter-step/Core");
    core["displayName"] = serde_json::json!("Core");
    core["fields"] = serde_json::json!([field("Core", "r1"), field("Core", "r2")]);
    core["operations"] = serde_json::json!([
        operation("Core", "readX", Some("c"), "r1"),
        operation("Core", "readY", Some("c"), "r2")
    ]);
    let counter = model["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://test/counter-step/Counter")
        .expect("Counter type");
    *counter = cell;
    model["types"].as_array_mut().expect("types").push(core);
    model["populations"] = serde_json::json!([
        {"identity": "ix://test/counter-step/cells", "displayName": "cells",
            "kind": {"module": "test/counter-step", "name": "population"},
            "members": ["ix://test/counter-step/Cell"], "extent": "closed",
            "origin": origin("ix://test/counter-step/cells")},
        {"identity": "ix://test/counter-step/cores", "displayName": "cores",
            "kind": {"module": "test/counter-step", "name": "population"},
            "members": ["ix://test/counter-step/Core"], "extent": "closed",
            "origin": origin("ix://test/counter-step/cores")}
    ]);
    serde_json::to_vec(&model).expect("the store-buffering package is JSON")
}

/// FR-628-AC-1 (TC-1391): source compilation reaches the state-graph engine;
/// the four-state Counter graph proves reachability of value 3 and refutes
/// reachability of a value above its declared bound with a replayed witness.
#[trace("TC-1391", "FR-628-AC-1")]
#[test]
fn source_analyze_state_graph_cell() {
    let source = format!(
        "{}\npossible ReachThree using v over (c: M::Counter) {{ c.value = 3 }}\n\
         possible Never using v over (c: M::Counter) {{ c.value > 3 }}\n",
        std::str::from_utf8(include_bytes!("../../cases/counter-step.native")).expect("UTF-8")
    )
    .replace(
        "profile v = \"filament.value.complete/v1\";",
        "profile v = \"filament.model.complete/v1\";",
    );
    let (document, exit) = analyze_source_wire(
        &source,
        serde_json::json!([{"claim": "ReachThree"}, {"claim": "Never"}]),
        serde_json::json!({}),
        &filament_exact::Cancel::new(),
    )
    .unwrap_or_else(|refusal| panic!("source state-graph items are admitted: {refusal}"));
    let items = document["items"].as_array().expect("two items");
    assert_eq!(items.len(), 2, "{document}");
    assert_eq!(items[0]["record"]["result"], "proved", "{document}");
    assert_eq!(items[0]["exploration"]["states"], "4", "{document}");
    assert_eq!(items[1]["record"]["result"], "refuted", "{document}");
    assert_eq!(items[1]["replay"]["reproduced"], true, "{document}");
    assert_eq!(exit, 10);

    let ill_typed = source.replace("c.value = 3", "c.value = true");
    let refusal = analyze_source_wire(
        &ill_typed,
        serde_json::json!([{"claim": "ReachThree"}]),
        serde_json::json!({}),
        &filament_exact::Cancel::new(),
    )
    .expect_err("an ill-typed source is refused before the engine runs");
    assert_eq!(refusal["category"], "refusal", "{refusal}");
    assert_eq!(refusal["diagnostics"][0]["code"], "ill_typed", "{refusal}");
}

/// FR-631-AC-1 (TC-1391): the source hyper route proves equality over every
/// pair of traces and refutes an always-zero property with both trace
/// witnesses. The Counter transitions make the compared values diverge.
#[trace("TC-1391", "FR-631-AC-1")]
#[test]
fn source_analyze_hyper_cell() {
    let source = format!(
        "{}\n\
         hyper Equal using inf over behaviours (c: M::Counter) \
         forall trace a of M forall trace b of M {{ \
             always holds(c.value @ a = c.value @ b) }}\n\
         hyper AlwaysZero using inf over behaviours (c: M::Counter) \
         forall trace a of M forall trace b of M {{ \
             always holds(c.value @ a = 0 and c.value @ b = 0) }}\n",
        std::str::from_utf8(include_bytes!("../../cases/counter-step.native")).expect("UTF-8")
    )
    .replace(
        "profile v = \"filament.value.complete/v1\";",
        "profile v = \"filament.model.complete/v1\";\nprofile inf = \"filament.temporal.infinite-trace/v1\";",
    );
    let (document, exit) = analyze_source_wire(
        &source,
        serde_json::json!([{"claim": "Equal"}, {"claim": "AlwaysZero"}]),
        serde_json::json!({}),
        &filament_exact::Cancel::new(),
    )
    .unwrap_or_else(|refusal| panic!("source hyper items are admitted: {refusal}"));
    let items = document["items"].as_array().expect("two items");
    assert!(items.len() >= 2, "{document}");
    assert_eq!(items[0]["record"]["result"], "proved", "{document}");
    assert_eq!(items[1]["record"]["result"], "refuted", "{document}");
    assert!(
        items[1]["counterexample"]["traces"]
            .as_array()
            .is_some_and(|traces| traces.len() >= 2),
        "the refutation carries a pair of traces: {document}"
    );
    assert_eq!(items[1]["replay"]["reproduced"], true, "{document}");
    assert_eq!(exit, 10);

    let ill_typed = source.replace("c.value @ a = c.value @ b", "c.value @ a = true");
    let refusal = analyze_source_wire(
        &ill_typed,
        serde_json::json!([{"claim": "Equal"}]),
        serde_json::json!({}),
        &filament_exact::Cancel::new(),
    )
    .expect_err("an ill-typed hyper source is refused before the engine runs");
    assert_eq!(refusal["category"], "refusal", "{refusal}");
    assert_eq!(refusal["diagnostics"][0]["code"], "ill_typed", "{refusal}");
}

/// FR-627-AC-2, AC-3 (TC-1391): source analysis refutes the liveness claim
/// without fairness and under weak fairness, while strong fairness proves
/// the same claim. The counterexample is a replayed lasso.
#[trace("TC-1391", "FR-627-AC-2")]
#[trace("TC-1391", "FR-627-AC-3")]
#[test]
fn source_analyze_strong_fairness_cell() {
    let source = format!(
        "{}\n\
         pre Free using v on M::Counter::setTo {{ self.value = 0 and n >= 1 and n <= 2 }}\n\
         post Takes using v on M::Counter::setTo {{ self.value = n }}\n\
         pre Held using v on M::Counter::inc {{ self.value != 0 }}\n\
         post Frees using v on M::Counter::inc {{ self.value = 0 }}\n\
         temporal NoFair using t0 over (c: M::Counter) clock \"model-steps\" \
         on origin {{ always eventually holds(c.value = 1) }}\n\
         temporal WeakEach using t0 over (c: M::Counter) clock \"model-steps\" \
         on origin {{ fair weak each M::Counter::setTo; \
         always eventually holds(c.value = 1) }}\n\
         temporal StrongEach using t0 over (c: M::Counter) clock \"model-steps\" \
         on origin {{ fair strong each M::Counter::setTo; \
         always eventually holds(c.value = 1) }}\n",
        std::str::from_utf8(include_bytes!("../../cases/counter-step.native")).expect("UTF-8")
    )
    .replace(
        "profile v = \"filament.value.complete/v1\";",
        "profile v = \"filament.model.complete/v1\";",
    );
    let (document, exit) = analyze_source_wire_with_model(
        &source,
        &counter_with_set_to(),
        serde_json::json!([
            {"claim": "NoFair"},
            {"claim": "WeakEach"},
            {"claim": "StrongEach"}
        ]),
        serde_json::json!({}),
        &filament_exact::Cancel::new(),
    )
    .unwrap_or_else(|refusal| {
        panic!("source fairness items are admitted after QSL-2790: {refusal}")
    });

    let items = document["items"].as_array().expect("three items");
    assert_eq!(items.len(), 3, "{document}");
    for refuted in [&items[0], &items[1]] {
        assert_eq!(refuted["record"]["result"], "refuted", "{document}");
        assert!(
            !refuted["counterexample"]["loop"]
                .as_array()
                .expect("a lasso loop")
                .is_empty(),
            "{document}"
        );
        assert_eq!(refuted["replay"]["reproduced"], true, "{document}");
    }
    assert_eq!(items[2]["record"]["result"], "proved", "{document}");
    assert_eq!(
        items[2]["record"]["certification"], "certified",
        "{document}"
    );
    assert_eq!(exit, 10);

    let ill_typed = source.replace("n >= 1", "n >= true");
    let refusal = analyze_source_wire_with_model(
        &ill_typed,
        &counter_with_set_to(),
        serde_json::json!([{"claim": "StrongEach"}]),
        serde_json::json!({}),
        &filament_exact::Cancel::new(),
    )
    .expect_err("an ill-typed fairness source is refused before the engine runs");
    assert_eq!(refusal["category"], "refusal", "{refusal}");
    assert_eq!(refusal["diagnostics"][0]["code"], "ill_typed", "{refusal}");
}

/// FR-630-AC-1 (TC-1391): source analysis proves the identity refinement and
/// refutes a mapping that diverges after the first concrete step, replaying
/// the failing step from the checked source.
#[trace("TC-1391", "FR-630-AC-1")]
#[test]
fn source_analyze_refinement_cell() {
    let source = format!(
        "{}\n\
         refinement Same using t0 abstract Spec concrete M {{\n\
             population Spec::counters from M::counters;\n\
             object Spec::Counter from M::Counter {{ value = self.value; }}\n\
             step M::Counter::inc -> Spec::Counter::inc(self);\n\
         }}\n\
         refinement Diverges using t0 abstract Spec concrete M {{\n\
             population Spec::counters from M::counters;\n\
             object Spec::Counter from M::Counter {{ \
                 value = if self.value = 0 then 1 else self.value; }}\n\
             step M::Counter::inc -> Spec::Counter::inc(self);\n\
         }}\n",
        std::str::from_utf8(include_bytes!("../../cases/counter-step.native")).expect("UTF-8")
    )
    .replace(
        "profile v = \"filament.value.complete/v1\";",
        "profile v = \"filament.model.complete/v1\";",
    )
    .replace(
        "model M = \"test/counter-step\";",
        "model M = \"test/counter-step\";\nmodel Spec = \"test/counter-spec\";",
    );
    let (document, exit) = analyze_source_wire(
        &source,
        serde_json::json!([
            {"claim": "Same", "kind": "refinement", "temporal": {"item_kind": "refinement"}},
            {"claim": "Diverges", "kind": "refinement", "temporal": {"item_kind": "refinement",
                "abstract_subject": {"identity": "test/counter-spec", "initial_states": [
                    {"authority": "test", "identity": "spec-start-one"}]}}}
        ]),
        serde_json::json!({}),
        &filament_exact::Cancel::new(),
    )
    .unwrap_or_else(|refusal| panic!("source refinement items are admitted: {refusal}"));
    let items = document["items"].as_array().expect("two items");
    assert_eq!(items.len(), 2, "{document}");
    assert_eq!(items[0]["record"]["result"], "proved", "{document}");
    assert_eq!(
        items[0]["record"]["certification"], "certified",
        "{document}"
    );
    assert_eq!(items[1]["record"]["result"], "refuted", "{document}");
    assert_eq!(
        items[1]["counterexample"]["steps"].as_array().map(Vec::len),
        Some(2),
        "{document}"
    );
    assert_eq!(
        items[1]["counterexample"]["refinement_failure"]["kind"], "AbstractStepRejected",
        "{document}"
    );
    assert_eq!(items[1]["replay"]["reproduced"], true, "{document}");
    assert_eq!(exit, 10);

    let ill_typed = source.replace("value = self.value;", "value = self.missing;");
    let refusal = analyze_source_wire(
        &ill_typed,
        serde_json::json!([{"claim": "Same", "kind": "refinement",
            "temporal": {"item_kind": "refinement"}}]),
        serde_json::json!({}),
        &filament_exact::Cancel::new(),
    )
    .expect_err("an ill-typed refinement source is refused before the engine runs");
    assert_eq!(refusal["category"], "refusal", "{refusal}");
    assert_eq!(refusal["diagnostics"][0]["code"], "ill_typed", "{refusal}");
}

/// FR-632-AC-1 (TC-1391): source analysis routes a dense-time claim through
/// EN-6 and returns a certified zone verdict. The ill-typed temporal body is
/// rejected at compilation before a zone search begins.
#[trace("TC-1391", "FR-632-AC-1")]
#[test]
fn source_analyze_zones_cell() {
    let source = format!(
        "{}\n\
         temporal Within using tt over (c: M::Counter) clock \"model-time\" \
         on origin {{ always [0 ms, 3 ms] holds(c.value <= 3) }}\n",
        std::str::from_utf8(include_bytes!("../../cases/counter-step.native")).expect("UTF-8")
    )
    .replace(
        "profile v = \"filament.value.complete/v1\";",
        "profile v = \"filament.model.complete/v1\";\nprofile t = \"filament.temporal.complete/v1\";\nprofile tt = \"filament.temporal.timed/v1\";",
    )
    .replace(
        "model M = \"test/counter-step\";",
        "model M = \"test/counter-step\";\ndimension Time;\nunit ms : Time = rational(1, 1);\ntime M dense unit ms;",
    )
    .replace(
        "post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }",
        "post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 and self.x = 0 ms }",
    );
    let model = counter_with_clock();
    let (document, exit) = analyze_source_wire_with_model(
        &source,
        &model,
        serde_json::json!([{"claim": "Within"}]),
        serde_json::json!({}),
        &filament_exact::Cancel::new(),
    )
    .unwrap_or_else(|refusal| panic!("source timed item is admitted: {refusal}"));
    let item = &document["items"][0];
    assert_eq!(item["record"]["result"], "proved", "{document}");
    assert_eq!(
        item["record"]["basis"]["type"], "zone-certified",
        "{document}"
    );
    assert_eq!(item["record"]["certification"], "certified", "{document}");
    assert_eq!(
        item["request"]["candidates"]["backends"][0], "en-6",
        "{document}"
    );
    assert_eq!(exit, 0);

    let ill_typed = source.replace("c.value <= 3", "c.value <= true");
    let refusal = analyze_source_wire_with_model(
        &ill_typed,
        &model,
        serde_json::json!([{"claim": "Within"}]),
        serde_json::json!({}),
        &filament_exact::Cancel::new(),
    )
    .expect_err("an ill-typed timed source is refused before the zone engine runs");
    assert_eq!(refusal["category"], "refusal", "{refusal}");
    assert_eq!(refusal["diagnostics"][0]["code"], "ill_typed", "{refusal}");
}

/// FR-629-AC-1 (TC-1589): source analysis proves the store-buffering claim
/// under SC and refutes it under TSO with a replayed counterexample.
#[trace("TC-1589", "FR-629-AC-1")]
#[test]
fn source_analyze_tso_cell() {
    let header = std::str::from_utf8(include_bytes!("../../cases/counter-step.native"))
        .expect("UTF-8")
        .split("pre CanInc")
        .next()
        .expect("the model header");
    let source = format!(
        "{}\n\
         pre IsX using v on M::Cell::setX {{ self.id = 0 }}\n\
         post StoreX using v on M::Cell::setX {{ self.x = 1 }}\n\
         pre IsY using v on M::Cell::setY {{ self.id = 1 }}\n\
         post StoreY using v on M::Cell::setY {{ self.y = 1 }}\n\
         pre ReadsX using v on M::Core::readX {{ c.id = 0 }}\n\
         post ReadX using v on M::Core::readX {{ self.r1 = pre(c.x) }}\n\
         pre ReadsY using v on M::Core::readY {{ c.id = 1 }}\n\
         post ReadY using v on M::Core::readY {{ self.r2 = pre(c.y) }}\n\
         protocol SB using pp over (k: M::Core) on origin {{\n\
           role w on M::Cell; role c on M::Core;\n\
           run parallel Both {{\n\
             branch left sequence L {{\n\
               attempt Sx by w on M::Cell::setX ordering relaxed contracts [IsX, StoreX] \
                 as (writtenX: Boolean) {{ true }};\n\
               attempt Ly by c on M::Core::readY ordering relaxed contracts [ReadsY, ReadY] \
                 as (loadedY: Boolean) {{ true }};\n\
             }}\n\
             branch right sequence R {{\n\
               attempt Sy by w on M::Cell::setY ordering relaxed contracts [IsY, StoreY] \
                 as (writtenY: Boolean) {{ true }};\n\
               attempt Lx by c on M::Core::readX ordering relaxed contracts [ReadsX, ReadX] \
                 as (loadedX: Boolean) {{ true }};\n\
             }}\n\
           }} join all [left, right];\n\
           finish Done as (done: Boolean) {{ done }};\n\
         }}\n\
         temporal NoBothZero using t0 over (k: M::Core) clock \"model-steps\" \
           on origin {{ always holds(not (k.r1 = 0 and k.r2 = 0)) }}\n",
        header.replace(
            "profile v = \"filament.value.complete/v1\";",
            "profile v = \"filament.model.complete/v1\";\nprofile pp = \"filament.protocol.finite-global/v1\";",
        )
    );
    let model = store_buffering_package();
    let analyze = |memory: &str| {
        analyze_source_wire_with_model(
            &source,
            &model,
            serde_json::json!([{"claim": "NoBothZero"}]),
            serde_json::json!({
                "subject": {"protocol": {"protocol": "SB",
                    "over": {"reference": {"population": "ix://test/counter-step/cores",
                        "key": "core"}},
                    "roles": {
                        "w": {"type": "model-binding", "selection": "test/counter-step"},
                        "c": {"type": "model-binding", "selection": "test/counter-step"}
                    }}},
                "memory": [{"parallel": "SB::Both", "model": memory}]
            }),
            &filament_exact::Cancel::new(),
        )
        .unwrap_or_else(|refusal| panic!("the source store-buffering item is admitted: {refusal}"))
    };
    let (sc, sc_exit) = analyze("sc");
    let sc_item = &sc["items"][0];
    assert_eq!(sc_item["record"]["result"], "proved", "{sc}");
    assert_eq!(sc_exit, 0);

    let (tso, tso_exit) = analyze("tso");
    let tso_item = &tso["items"][0];
    assert_eq!(tso_item["record"]["result"], "refuted", "{tso_item}");
    assert_eq!(tso_item["replay"]["reproduced"], true, "{tso}");
    assert!(tso_item["counterexample"].is_object(), "{tso}");
    assert_eq!(tso_exit, 10);

    let ill_typed = source.replace("k.r1 = 0", "k.r1 = true");
    let refusal = analyze_source_wire_with_model(
        &ill_typed,
        &model,
        serde_json::json!([{"claim": "NoBothZero"}]),
        serde_json::json!({
            "subject": {"protocol": {"protocol": "SB",
                "over": {"reference": {"population": "ix://test/counter-step/cores",
                    "key": "core"}},
                "roles": {
                    "w": {"type": "model-binding", "selection": "test/counter-step"},
                    "c": {"type": "model-binding", "selection": "test/counter-step"}
                }}},
            "memory": [{"parallel": "SB::Both", "model": "tso"}]
        }),
        &filament_exact::Cancel::new(),
    )
    .expect_err("an ill-typed TSO source is refused before the engine runs");
    assert_eq!(refusal["category"], "refusal", "{refusal}");
    assert_eq!(refusal["diagnostics"][0]["code"], "ill_typed", "{refusal}");
}

/// FR-620, FR-621 (TC-1391's wire cells): the `analyze` row's holds,
/// refuted, incomplete, timeout and cancelled cells read from a
/// `native-analyze/1` document through the command adapter, each with its
/// FR-285 exit code and its FR-621 item.
#[trace("TC-1391")]
#[trace("TC-1581", "FR-621-AC-1")]
#[trace("TC-1581", "FR-621-AC-2")]
#[trace("TC-1581", "FR-621-AC-3")]
#[test]
fn analyze_wire_cells_return_each_kind() {
    let none = serde_json::json!({});
    let live = filament_exact::Cancel::new;
    let (holds, exit) = analyze_wire(serde_json::json!([{"claim": "Q"}]), none.clone(), &live());
    assert_eq!(exit, 0, "{holds}");
    assert_eq!(holds["items"][0]["record"]["result"], "proved");
    assert_eq!(holds["items"][0]["certificate"]["accepted"], true);

    let (refuted, exit) = analyze_wire(serde_json::json!([{"claim": "P"}]), none.clone(), &live());
    assert_eq!(exit, 10, "{refuted}");
    let item = &refuted["items"][0];
    assert_eq!(item["record"]["result"], "refuted");
    assert_eq!(item["counterexample"]["kind"], "formula");
    assert_eq!(item["replay"]["reproduced"], true);

    let (incomplete, exit) = analyze_wire(
        serde_json::json!([{"claim": "P", "temporal": {"limits": {"max_states": 1}}}]),
        none.clone(),
        &live(),
    );
    assert_eq!(exit, 22, "{incomplete}");
    assert_eq!(incomplete["items"][0]["record"]["result"], "incomplete");
    assert_eq!(
        incomplete["items"][0]["record"]["cause"]["limit"],
        "max_states"
    );
    assert!(incomplete["items"][0].get("counterexample").is_none());

    let (timeout, exit) = analyze_wire(
        serde_json::json!([{"claim": "Q"}]),
        serde_json::json!({"deadline_ms": 0}),
        &live(),
    );
    assert_eq!(exit, 22, "{timeout}");
    assert_eq!(
        timeout["items"][0]["record"]["cause"],
        serde_json::json!({"kind": "cancelled", "source": "deadline"})
    );

    let cancel = live();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let (cancelled, exit) = analyze_wire(serde_json::json!([{"claim": "Q"}]), none, &cancel);
    assert_eq!(exit, 22, "{cancelled}");
    assert_eq!(
        cancelled["items"][0]["record"]["cause"],
        serde_json::json!({"kind": "cancelled", "source": "requested"})
    );
}

/// FR-633-AC-1, FR-281-AC-23 (TC-1391's task-set cell): the `analyze` row's
/// cell over a task set runs `schedulable CtlFp on Ctl under fixed_priority;`
/// on EN-7, which `Engines::fsl()` registers, and settles it `proved` in
/// closed form with its recomputation certified.
#[trace("TC-1391")]
#[trace("TC-1593", "FR-633-AC-1")]
#[trace("TC-1580", "FR-281-AC-23")]
#[test]
fn analyze_cell_over_a_task_set_proves_on_en7() {
    let case = fsl_conformance::task_set_case();
    let outcome = fsl_conformance::run_case(&case).expect("the task-set case runs");
    assert_eq!(outcome.exit_code(), case.expected_exit);
    assert_eq!(backend_of(&outcome), "en-7");
    let [record] = outcome.records() else {
        panic!("one record: {:?}", outcome.records());
    };
    assert_eq!(
        record.value(),
        &fsl_replay::TerminalValue::Proved {
            basis: fsl_replay::ProofBasis::ClosedForm {
                analysis: fsl_replay::ClosedFormAnalysis::FixedPriorityRta,
            },
            certification: fsl_replay::Certification::Certified,
        }
    );
    assert_eq!(written(&outcome)["items"][0]["result"], "proved");
    assert_no_counterexample(&outcome);
}
