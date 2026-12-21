// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940-AC-65, FR-940-AC-66: a program request that selects a repeat's loop
//! proof settles over the one strict read-back of the program's own emission,
//! through the package settlement a package selection reaches. A unit whose
//! emission only its graph survives, and a protocol the package program does
//! not build, settle the same item over the checked source.

use crate::fill::CellStarts as _;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze_with_unused_temporal, label, request_over, Workspace};

/// The parts-saga example binds a precondition and a postcondition on
/// different operations. Each bounds group must identify its authored claim.
#[trace("FSpec-FR-322-AC-676")]
#[test]
fn part_flow_untimed_compiles_and_admits_both_protocol_contracts() {
    use filament_contract_model::{
        CheckedPackageDispatchResult, CheckedPackageEvidence, CheckedPackageReadLimits,
    };
    use fsl_command::command::{compile, CompileRequest};

    // Use the vendored source and the matching example model from the command
    // fixtures. The model shared by the broader protocol corpus differs.
    let source = include_bytes!("../../../tests/corpus/protocol/protocol-compiles.native");
    let model: &[u8] = include_bytes!(
        "../../../fsl-command/tests/fixtures/internal-failure-routes/parts-saga/model/parts-saga.semantic-ir.json"
    );
    let ws = Workspace::new("part-flow-untimed");
    ws.write("part-flow-untimed.fsl", source);
    ws.write("parts-saga.semantic-ir.json", model);
    let mut request: Value = serde_json::from_slice(include_bytes!(
        "../../../tests/corpus/protocol/protocol-compiles.request.json"
    ))
    .unwrap();
    request["request"]["program"]["source"]["file"] = json!("part-flow-untimed.fsl");
    request["request"]["models"][0]["source"]["file"] = json!("parts-saga.semantic-ir.json");
    let path = ws.write("compile.json", &serde_json::to_vec(&request).unwrap());
    let compiled = compile(&CompileRequest::new(&path))
        .unwrap_or_else(|error| panic!("PartFlow compiles: {error}"));

    let bytes = compiled.package_bytes();
    let wire: Value = serde_json::from_slice(bytes).unwrap();
    let mut evidence = CheckedPackageEvidence::new();
    evidence
        .insert_domain_package_document("example/parts", model)
        .expect("the genuine parts-saga model is evidence");
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new();
    let read = filament_contract_model::read_checked_package_bounded(
        bytes,
        CheckedPackageReadLimits::bounded(),
        &evidence,
        fixture.bounds(),
        fixture.storage(),
    );
    let CheckedPackageDispatchResult::AdmittedV2(package) = read else {
        panic!("PartFlow strictly admits: {read:?}");
    };
    for name in ["MachineFree", "MachineReleased"] {
        let claim = package
            .claim_name_for_path(&[name])
            .expect("authored contract");
        assert!(
            package
                .clause_population_bounds(&claim.declaration, &claim.occurrence)
                .is_some(),
            "the exact authored {name} occurrence carries its bounds group"
        );
    }
}

/// A protocol `P` whose `Main` sequence is `run`, with the item `kind` over
/// `claim`.
fn request(ws: &Workspace, run: &str, claim: &str, kind: &str) -> std::path::PathBuf {
    request_with_model(ws, run, claim, kind, &crate::fill::document())
}

/// The `fill` model with a self-referential `next` relationship for a proof
/// containing the source-supported, package-unreadable `reaches` operation.
fn model_with_next_relationship() -> Vec<u8> {
    let mut document: Value =
        serde_json::from_slice(&crate::fill::document()).expect("fill model JSON");
    let cell = document["types"]
        .as_array_mut()
        .expect("model types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://test/fill/Cell")
        .expect("Cell type");
    let multiplicity = json!({
        "lower": 0, "upper": 1, "ordered": false, "unique": true,
    });
    cell["relationships"] = json!([{
        "identity": "ix://test/fill/relationship/Cell-next-Cell",
        "category": "structural", "composite": false,
        "direction": "source-to-target",
        "origin": {"source": {"sourceIdentity": "ix://test/fill/spec",
            "path": "model.fspec", "startLine": 1, "startColumn": 1}},
        "sourceEnd": {"type": "ix://test/fill/Cell", "role": "next",
            "multiplicity": multiplicity},
        "targetEnd": {"type": "ix://test/fill/Cell", "role": "previous",
            "multiplicity": multiplicity}
    }]);
    serde_json::to_vec(&document).expect("encode fill model with next")
}

fn request_with_model(
    ws: &Workspace,
    run: &str,
    claim: &str,
    kind: &str,
    model: &[u8],
) -> std::path::PathBuf {
    let function = "function f using v(x: Boolean, y: Boolean): Boolean pure { x and not y }\n";
    let body =
        crate::fill::contracts("self.v = 0") + function + &crate::fill::protocol("P", "", run, "d");
    let mut documents = crate::fill::documents();
    let start = documents.start("s0", &[("c", 0)]);
    if model != crate::fill::document() {
        // `reaches` reads a complete relationship extent from the current
        // observation. An absent extent is undecidable and makes the source
        // proof fail before we can compare the two routes.
        let snapshot = documents
            .snapshots
            .get_mut(&start)
            .expect("the initial snapshot is provisioned");
        let mut document: Value = serde_json::from_slice(snapshot).expect("snapshot JSON");
        document["relationships"] = json!([{
            "relationship": "ix://test/fill/relationship/Cell-next-Cell",
            "complete": true,
            "instances": []
        }]);
        *snapshot = serde_json::to_vec(&document).expect("encode complete relationship extent");
    }
    request_over(
        ws,
        &crate::fill::unit_text(&body),
        model,
        &documents.snapshots.into_values().collect::<Vec<_>>(),
        json!({"invocation": {"authority": "test", "identity": "loop-analysis",
        "revision_namespace": "test", "revision": "1"},
        "subject": {"protocol": {"protocol": "P",
        "over": {"reference": {"population": "ix://test/fill/cells", "key": "c"}},
        "roles": {"w": {"type": "model-binding", "selection": "test/fill"}}}},
        "items": [{"claim": claim, "temporal": {"item_kind": kind}}]}),
    )
}

/// A repeat item whose own subject explicitly selects another declared
/// protocol. The source resolver settles that item as an unknown claim; the
/// package route must leave it there without reading the emitted package.
fn request_with_other_item_protocol(
    ws: &Workspace,
    run: &str,
    claim: &str,
    kind: &str,
) -> std::path::PathBuf {
    let function = "function f using v(x: Boolean, y: Boolean): Boolean pure { x and not y }\n";
    let protocols =
        crate::fill::protocol("P", "", run, "d") + &crate::fill::protocol("Q", "", run, "d");
    let body = crate::fill::contracts("self.v = 0") + function + &protocols;
    let mut documents = crate::fill::documents();
    documents.start("s0", &[("c", 0)]);
    request_over(
        ws,
        &crate::fill::unit_text(&body),
        &crate::fill::document(),
        &documents.snapshots.into_values().collect::<Vec<_>>(),
        json!({"invocation": {"authority": "test", "identity": "loop-analysis",
        "revision_namespace": "test", "revision": "1"},
        "subject": {"protocol": {"protocol": "P",
        "over": {"reference": {"population": "ix://test/fill/cells", "key": "c"}},
        "roles": {"w": {"type": "model-binding", "selection": "test/fill"}}}},
        "items": [{"claim": claim, "temporal": {"item_kind": kind,
        "subject": {"protocol": {"protocol": "Q",
        "over": {"reference": {"population": "ix://test/fill/cells", "key": "c"}},
        "roles": {"w": {"type": "model-binding", "selection": "test/fill"}}}}}}]}),
    )
}

fn touch(node: &str) -> String {
    touch_binding(node, "t")
}

fn touch_binding(node: &str, binder: &str) -> String {
    crate::fill::attempt(node, "touch", "TouchPre", binder, "true")
}

/// A bounded repeat with the loop proof `invariant` / variant `1`.
fn bounded_repeat(invariant: &str) -> String {
    format!(
        "sequence Main {{ repeat Retry by w visible () max 1 invariant {{ {invariant} }} \
         variant {{ 1 }} while {{ true }} sequence Body {{ {} }} \
         exhausted sequence Exhausted {{ }} }}",
        touch("Touch")
    )
}

/// An unbounded repeat with a loop proof, which a termination item names.
fn unbounded_repeat() -> String {
    format!(
        "sequence Main {{ repeat Retry by w visible () invariant {{ true }} \
         variant {{ 1 }} while {{ true }} sequence Body {{ {} }} }}",
        touch("Touch")
    )
}

/// A repeat without a loop proof: no `loop-invariant` item exists for it.
fn repeat_without_proof() -> String {
    format!(
        "sequence Main {{ repeat Retry by w visible () max 1 while {{ true }} \
         sequence Body {{ {} }} exhausted sequence Exhausted {{ }} }}",
        touch("Touch")
    )
}

/// A predicate join before a repeat with a loop proof: the package program
/// refuses the join, so the item stays with the source settlement.
fn predicate_join_then_repeat() -> String {
    format!(
        "sequence Main {{ parallel Both {{ branch a {} branch b {} }} \
         join predicate(f) [a, b] outstanding cancel; \
         repeat Retry by w visible () max 1 invariant {{ true }} variant {{ 1 }} \
         while {{ true }} sequence Body {{ {} }} exhausted sequence Exhausted {{ }} }}",
        touch_binding("TA", "ta"),
        touch_binding("TB", "tb"),
        touch("Touch")
    )
}

/// Each case, with a clock supplied (complete emission) and without (only the
/// graph survives, which the source settlement runs): the two items are equal.
/// Both routes start one strict read on a complete emission, so the count
/// does not tell them apart: the predicate-join case keeps the source result,
/// which the package program would refuse.
#[trace("FR-940-AC-65", "FR-940-AC-66")]
#[test]
fn loop_proof_items_settle_over_the_program_read_back() {
    // (case, run, claim, kind, result); an empty result is only compared with the source route
    let cases: [(&str, String, &str, &str, &str); 6] = [
        (
            "invariant-true",
            bounded_repeat("true"),
            "P::Main::Retry",
            "loop-invariant",
            "proved",
        ),
        (
            "invariant-false",
            bounded_repeat("false"),
            "P::Main::Retry",
            "loop-invariant",
            "refuted",
        ),
        (
            "termination",
            unbounded_repeat(),
            "P::Main::Retry",
            "loop-termination",
            "",
        ),
        // The source settlement names a bounded repeat inapplicable to
        // termination; the gate leaves it there.
        (
            "termination-of-a-bounded-repeat",
            bounded_repeat("true"),
            "P::Main::Retry",
            "loop-termination",
            "",
        ),
        (
            "repeat-without-a-proof",
            repeat_without_proof(),
            "P::Main::Retry",
            "loop-invariant",
            "",
        ),
        (
            "predicate-join",
            predicate_join_then_repeat(),
            "P::Main::Retry",
            "loop-invariant",
            "proved",
        ),
    ];
    for (case, run, claim, kind, expected) in &cases {
        let complete_ws = Workspace::new(&format!("loop-read-back-{case}-complete"));
        let path = request(&complete_ws, run, claim, kind);
        let (complete, complete_reads) = analyze_with_unused_temporal(&complete_ws, &path, true);
        assert_eq!(
            complete_reads,
            1,
            "{case}: one strict read on a complete emission: {}",
            complete.document()
        );
        if !expected.is_empty() {
            assert_eq!(
                complete.item(0)["record"]["result"].as_str(),
                Some(*expected),
                "{case}: {}",
                complete.document()
            );
        }

        let graph_ws = Workspace::new(&format!("loop-read-back-{case}-graph-only"));
        let path = request(&graph_ws, run, claim, kind);
        let (graph_only, graph_only_reads) = analyze_with_unused_temporal(&graph_ws, &path, false);
        assert_eq!(
            graph_only_reads, 0,
            "{case}: no admitted read, the source graph settles"
        );
        if complete.item(0)["record"]["result"] == "refuted" {
            // A refuted item replays its counterexample over the emitted
            // package. With only the graph retained, the unavailable emission
            // keeps its native missing-selection refusal instead of issuing a
            // proof result from a counterexample that could not be replayed.
            let item = graph_only.item(0);
            assert_eq!(item["category"], "refusal", "{case}: {item}");
            assert_eq!(item["accounting"]["settled_by"], "disposition");
            assert_eq!(item["record"]["settled_by"], "disposition");
            assert!(item["record"]["result"].is_null(), "{case}: {item}");
            let diagnostic = &item["record"]["diagnostic"];
            assert_eq!(diagnostic["code"], "missing_declaration", "{case}: {item}");
            assert_eq!(diagnostic["cause"], "missing-selection", "{case}: {item}");
            let reason = diagnostic["detail"]["reason"]
                .as_str()
                .expect("native selection reason");
            assert!(
                reason.contains("bounded temporal rule `Unused`"),
                "{case}: {item}"
            );
            assert!(
                reason.contains("no selected clock configuration"),
                "{case}: {item}"
            );
            continue;
        }
        assert_eq!(graph_only.exit, complete.exit, "{case}");
        for member in ["record", "counterexample", "replay", "exploration"] {
            assert_eq!(
                graph_only.item(0)[member],
                complete.item(0)[member],
                "{case}: {member}: {}",
                graph_only.document()
            );
        }
    }
}

/// FR-940-AC-65/66: a repeat proof using source-supported `reaches` cannot be
/// projected from the admitted package, so the item settles over checked
/// source. Repeat proofs have no `self` slot, so this uses protocol input `k`
/// as the reference endpoint. The emitted operation mirrors the reachability
/// term in `fsl-package`'s `reachability` fixture.
#[trace("FR-940-AC-65", "FR-940-AC-66")]
#[test]
fn unreadable_repeat_reachability_proof_stays_on_source_route() {
    let run_text = bounded_repeat("not reaches(k, k, next)");
    let model = model_with_next_relationship();

    let package_ws = Workspace::new("loop-read-back-unreadable-reaches-package");
    let path = request_with_model(
        &package_ws,
        &run_text,
        "P::Main::Retry",
        "loop-invariant",
        &model,
    );
    let (package, package_reads) = analyze_with_unused_temporal(&package_ws, &path, true);
    assert_ne!(
        package.document()["category"],
        "refusal",
        "the reaches fixture reaches analysis admission: {}",
        package.document()
    );
    assert_eq!(
        package_reads,
        1,
        "one strict read precedes the unsupported reaches projection: {}",
        package.document()
    );
    assert_eq!(label(&package.item(0)), "proved", "{}", package.document());

    let source_ws = Workspace::new("loop-read-back-unreadable-reaches-source");
    let path = request_with_model(
        &source_ws,
        &run_text,
        "P::Main::Retry",
        "loop-invariant",
        &model,
    );
    let (source, source_reads) = analyze_with_unused_temporal(&source_ws, &path, false);
    assert_eq!(
        source_reads,
        0,
        "the graph-only program emission keeps settlement on source: {}",
        source.document()
    );
    assert_eq!(source.item(0)["record"], package.item(0)["record"]);
    for member in ["counterexample", "replay", "exploration"] {
        assert_eq!(source.item(0)[member], package.item(0)[member], "{member}");
    }
}

/// FR-940-AC-65/66: a per-item subject that binds another protocol keeps the
/// source route's unknown-claim result and does not start the loop-proof
/// read-back.
#[trace("FR-940-AC-65", "FR-940-AC-66")]
#[test]
fn loop_proof_item_with_a_different_temporal_protocol_stays_on_source_route() {
    let ws = Workspace::new("loop-read-back-other-item-protocol");
    let path = request_with_other_item_protocol(
        &ws,
        &bounded_repeat("true"),
        "P::Main::Retry",
        "loop-invariant",
    );
    let (run, reads) = analyze_with_unused_temporal(&ws, &path, true);
    // The shared attempt-call/read path accounts for the one strict read;
    // the mismatched item subject leaves its loop proof on source.
    assert_eq!(
        reads,
        1,
        "one shared strict read; the mismatched loop item stays on source: {}",
        run.document()
    );
    assert_eq!(
        run.item(0)["record"]["diagnostic"]["code"],
        "invalid_capability",
        "{}",
        run.document()
    );
    assert_eq!(
        run.item(0)["record"]["diagnostic"]["cause"],
        "unknown-claim",
        "{}",
        run.document()
    );
}
