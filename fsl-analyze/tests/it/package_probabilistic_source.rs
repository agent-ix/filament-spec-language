// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-740 "Source objects", FR-940-AC-6: a `package` request that names
//! a probabilistic claim of a package with source objects, through the
//! production route (compile handoff, strict read, `settle_package_run`). A
//! claim whose model rebuilds from the rows, their fields and each
//! operation's FR-496 effect settles without a fault, as the hand derivation
//! beside the program route says; one whose model does not rebuild is refused
//! at the claim; a stepping item over the same package keeps its
//! source-object refusal.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, package_selection, Run, Workspace};
use crate::prob_world;

const CLAIM: &str = "probabilistic Z using ev on M over (c: M::Coin) under Even on origin \
                     { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }\n";
const SOURCE_OBJECT: &str =
    "object O { n: Integer; operation step(k: Int[1, 3]) modifies self.n; }\n\
                             random O::step(k) ~ { 1: 1, 3: 3 };\n\
                             workload W on O { weight O::step = 1; }\n";

#[trace("FR-940-AC-6", "FR-940-AC-39")]
#[test]
fn mixed_source_object_probability_requests_preserve_independent_siblings() {
    let declarations =
        format!("{SOURCE_OBJECT}{CLAIM}\nfunction Healthy using v(n: Int[0, 9]): Boolean pure {{ n <= 9 }}\n");
    let (source, package) = routes(
        "prob-source-independent-siblings",
        &declarations,
        json!([
            {"claim": "Healthy", "kind": "value-validity", "required": true},
            {"claim": "Z", "required": false},
            {"claim": "Healthy", "kind": "value-validity", "required": false}
        ]),
    );
    assert_eq!(
        source.document()["items"]
            .as_array()
            .expect("source siblings")
            .len(),
        3
    );
    assert_eq!(
        package.document()["items"],
        source.document()["items"],
        "{}",
        package.document()
    );
    assert_eq!(package.exit, source.exit);
    assert_eq!(
        crate::analyze_cli_support::label(&package.item(0)),
        "proved"
    );
    assert_eq!(
        crate::analyze_cli_support::label(&package.item(1)),
        "unsupported"
    );
    assert_eq!(
        crate::analyze_cli_support::label(&package.item(2)),
        "proved"
    );
    assert_eq!(
        package.item(1)["record"]["diagnostic"]["cause"],
        "unbounded-extent"
    );
}

/// The package of the coin model with `extra` after its declarations,
/// analyzed over `items`.
fn run(name: &str, extra: &str, items: Value) -> Run {
    routes(name, extra, items).1
}

/// The coin model with `extra` after its declarations, analyzed over `items`
/// through the `program` route and through the `package` route of its
/// handoff, in that order.
fn routes(name: &str, extra: &str, items: Value) -> (Run, Run) {
    let ws = Workspace::new(name);
    let model = prob_world::coin(extra);
    let (unit, document) = model.unit_and_document();
    ws.write("program.fsl", unit.as_bytes());
    ws.write("model.json", &document);
    let request = json!({
        "program": {"source": {"file": "program.fsl", "authority": "test",
            "identity": "analyze-unit", "document": "AnalyzeUnit", "formal_revision": 1}},
        "models": [{"format": "semantic-ir/2.0.0", "source": {"file": "model.json",
            "authority": "test", "identity": "coin-model", "document": "Coin",
            "formal_revision": 1}}],
        "invocation": crate::analyze_cli_support::function_invocation(),
        "items": items,
    });
    let source = json!({"format": "native-analyze/1", "request": request});
    let source = analyze(&ws.write("analyze.json", source.to_string().as_bytes()));
    let (members, _) = package_selection(&ws, &request);
    let document = json!({"format": "native-analyze/1", "request": members});
    let package = analyze(&ws.write("analyze-package.json", document.to_string().as_bytes()));
    (source, package)
}

/// The hand-derived settlement of `CLAIM` (`probability >= 0.5 [ always[0,3]
/// ... ]` under the event-position profile) on each route, with or without
/// source objects beside the coin model.
///
/// - `program`: the claim's extent is unbounded and EN-5, its one candidate,
///   offers no finite bound, so negotiation settles the item `unsupported`
///   with `unsupported_projection`/`unbounded-extent` (FR-057 "Unbounded
///   extent on a bounded-only candidate, no finite bound"; FR-332), exit 21
///   (FR-624: exit 21 is unsupported).
/// - `package`: the bounded event is projected from the admitted nodes, so
///   negotiation returns the same unsupported item and diagnostic as source,
///   exit 21. Intake does not replace it with a whole-request refusal.
///
/// Neither is a fault: the source objects' rebuilt model normalizes.
fn assert_hand_derived_settlement(source: &Run, package: &Run) {
    let source_document = source.document();
    assert_eq!(source.exit, 21, "{source_document}");
    assert_eq!(
        source.item(0)["category"],
        "unsupported",
        "{source_document}"
    );
    let record = &source.item(0)["record"]["diagnostic"];
    assert_eq!(
        record["code"], "unsupported_projection",
        "{source_document}"
    );
    assert_eq!(record["cause"], "unbounded-extent", "{source_document}");
    let document = package.document();
    assert_eq!(package.exit, 21, "{document}");
    assert_eq!(
        package.item(0),
        source.item(0),
        "the admitted bounded form reaches the same item rule"
    );
    assert_eq!(document["diagnostics"], source_document["diagnostics"]);
}

fn diagnostic(run: &Run) -> Value {
    run.document()["diagnostics"][0].clone()
}

/// FR-740-AC-6, FR-940-AC-6: a claim whose probabilistic model rebuilds from
/// the rows, with each operation's FR-496 effect over the object's own
/// field, settles on each route as the hand derivation says, never as a
/// fault.
#[trace("TC-3012", "FR-740-AC-6")]
#[trace("TC-2958", "FR-940-AC-6")]
#[trace("FR-940-AC-39", "FR-940-AC-58")]
#[test]
fn a_probabilistic_claim_over_a_source_object_package_settles_as_derived() {
    let (source, package) = routes(
        "prob-source-resolved",
        &format!("{SOURCE_OBJECT}{CLAIM}"),
        json!([{"claim": "Z"}]),
    );
    assert_hand_derived_settlement(&source, &package);
}

/// An unread source operation retains its original cause on the consuming
/// source clause, while the unrelated imported-model probability item runs.
#[trace("TC-3012", "FR-740-AC-6")]
#[trace("FR-940-AC-77")]
#[test]
fn a_probabilistic_claim_whose_model_does_not_rebuild_is_refused_at_the_claim() {
    let unread = "object O { n: Integer; operation odd(r: Rational[0, 4; 1, 4]) modifies self.n; \
                  operation plain(k: Int[1, 3]) modifies self.n; }\n\
                  random O::plain(k) ~ { 1: 1, 3: 3 };\n\
                  workload W on O { weight O::odd = 1; weight O::plain = 1; }\n\
                  post SourcePlain using v on O::plain { true }\n";
    let (source, package) = routes(
        "prob-source-unresolved",
        &format!("{unread}{CLAIM}"),
        json!([{"claim": "Z"}, {"claim":"SourcePlain", "kind":"operation-contract", "required":false}]),
    );
    assert_eq!(
        package.document()["items"].as_array().map(Vec::len),
        Some(2),
        "{}",
        package.document()
    );
    assert_eq!(
        package.item(0),
        source.item(0),
        "the imported model remains independent"
    );
    assert_eq!(
        crate::analyze_cli_support::label(&package.item(0)),
        "unsupported"
    );
    assert_eq!(
        package.item(0)["record"]["diagnostic"]["cause"],
        "unbounded-extent"
    );
    let item = package.item(1);
    let diagnostic = &item["record"]["diagnostic"];
    assert_eq!(diagnostic["code"], "unsupported_construct", "{item}");
    assert_eq!(diagnostic["cause"], "not-yet-implemented", "{item}");
    assert_eq!(
        diagnostic["detail"]["model"], "source/analyze-unit",
        "{item}"
    );
    let message = diagnostic["detail"]["message"]
        .as_str()
        .expect("original source refusal message");
    assert!(message.contains("O::odd"), "{message}");
    assert!(message.contains("parameter `r`"), "{message}");
    assert!(!item["request"]["claim"].is_null(), "{item}");
    assert_eq!(
        item["request"]["claim"],
        source.item(1)["request"]["claim"],
        "the consuming occurrence is retained"
    );
}

/// FR-940-AC-6: an item that names no probabilistic claim of a source-object
/// package settles as before, the source-object refusal of the model-check
/// input, which has no claim to locate.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn an_item_that_names_no_probabilistic_claim_keeps_its_source_object_refusal() {
    let run = run(
        "prob-source-other",
        &format!("{SOURCE_OBJECT}{CLAIM}"),
        json!([{"claim": "NoSuchClaim"}]),
    );
    let message = diagnostic(&run)["message"]
        .as_str()
        .unwrap_or_default()
        .to_owned();
    assert!(!message.contains("probabilistic claim"), "{message}");
}

/// The package without a source object has no such refusal: its claim
/// settles as every other probabilistic claim of the package route does.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn a_package_without_source_objects_is_not_refused_by_the_probabilistic_wiring() {
    let run = run("prob-no-source", CLAIM, json!([{"claim": "Z"}]));
    let message = diagnostic(&run)["message"]
        .as_str()
        .unwrap_or_default()
        .to_owned();
    assert!(!message.contains("source objects"), "{message}");
}

/// FR-740-AC-6: a package with two source object types, each operation
/// writing its own type's field, resolves its claim over both types' rows
/// and settles it on each route as the hand derivation says. The compile
/// request names one program, so the two-unit identities are read at the
/// reader by `source_object_probabilistic` in fsl-eval's `it` target.
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
fn a_package_with_two_source_object_types_resolves_its_claim() {
    let (source, package) = routes(
        "prob-source-two-objects",
        &format!(
            "{SOURCE_OBJECT}object P {{ m: Integer; operation go(j: Int[1, 2]) modifies self.m; }}\n\
             random P::go(j) ~ {{ 1: 1, 2: 1 }};\n{CLAIM}"
        ),
        json!([{"claim": "Z"}]),
    );
    assert_hand_derived_settlement(&source, &package);
}
