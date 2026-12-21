// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4088: source and package protocol routes apply FR-156 to checked
//! protocol footprints.

use crate::shared_world::ModelDocuments;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, package_selection, request_over, Run, Workspace};
use crate::fill::{document, unit_text, PACKAGE};

fn binding() -> Value {
    json!({"type": "model-binding", "selection": PACKAGE})
}

/// The `Independent` protocol's default run: three parallel branches.
const BOTH_RUN: &str = "sequence Main { parallel Both memory sc {branch l sequence L { attempt A by left on M::ACell::inc contracts [LeftPre, IncPostA] as (outA: Boolean) { true }; event DoneA by left as (doneA: Boolean) { true }; }branch r sequence R { attempt B by right on M::BCell::inc contracts [RightPre, IncPostB] as (outB: Boolean) { true }; event DoneB by right as (doneB: Boolean) { true }; }branch wait sequence W { attempt C by waiting on M::ACell::touch contracts [WaitPre] as (outC: Boolean) { true }; effect Paid of Main::Both::wait::W::C as (paid: Boolean) { true }; event DoneC by waiting as (doneC: Boolean) { true }; }} join all [l, r, wait]; }";

fn body_over(run: &str, claim: &str) -> String {
    format!(
        "pre LeftPre using v on M::ACell::inc {{ self.w = 0 }}\n\
         post IncPostA using v on M::ACell::inc {{ self.v - pre(self.v) = 1 }}\n\
         pre RightPre using v on M::BCell::inc {{ self.w = 1 }}\n\
         pre WaitPre using v on M::ACell::touch {{ self.v = 1 }}\n\
         post IncPostB using v on M::BCell::inc {{ self.v - pre(self.v) = 1 }}\n\
         protocol Independent using pp over (k: M::ACell) on origin {{\
           role left on M::ACell; role right on M::BCell; role waiting on M::ACell;\
           scheduling adversarial;\
           run {run}\
           finish Done as (done: Boolean) {{ true }};\
         }}\
         temporal StableA using t0 over (a: M::ACell) clock \"model-steps\" on origin {{ {claim} }}\n"
    )
}

fn replace_text(value: &mut Value, from: &str, to: &str) {
    match value {
        Value::String(text) => *text = text.replace(from, to),
        Value::Array(values) => values
            .iter_mut()
            .for_each(|value| replace_text(value, from, to)),
        Value::Object(values) => values
            .values_mut()
            .for_each(|value| replace_text(value, from, to)),
        _ => {}
    }
}

fn protocol_documents() -> (ModelDocuments, Vec<u8>) {
    let mut package: Value = serde_json::from_slice(&document()).expect("fixture package");
    let cell = package["types"]
        .as_array()
        .expect("types")
        .iter()
        .find(|ty| ty["identity"] == format!("ix://{PACKAGE}/Cell"))
        .expect("Cell type")
        .clone();
    let cells = package["populations"]
        .as_array()
        .expect("populations")
        .iter()
        .find(|population| population["identity"] == format!("ix://{PACKAGE}/cells"))
        .expect("cells population")
        .clone();
    for (ty, population) in [("ACell", "a_cells"), ("BCell", "b_cells")] {
        let mut ty_node = cell.clone();
        replace_text(
            &mut ty_node,
            &format!("ix://{PACKAGE}/Cell"),
            &format!("ix://{PACKAGE}/{ty}"),
        );
        package["types"]
            .as_array_mut()
            .expect("types")
            .push(ty_node);
        let mut population_node = cells.clone();
        replace_text(
            &mut population_node,
            &format!("ix://{PACKAGE}/cells"),
            &format!("ix://{PACKAGE}/{population}"),
        );
        replace_text(
            &mut population_node,
            &format!("ix://{PACKAGE}/Cell"),
            &format!("ix://{PACKAGE}/{ty}"),
        );
        package["populations"]
            .as_array_mut()
            .expect("populations")
            .push(population_node);
    }
    let package_bytes = package.to_string().into_bytes();
    let packages = fsl_model_intake::package_input(
        [package_bytes.as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("checked domain package input");
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "protocol-por"},
        "observation": "current", "model": {"identity": PACKAGE},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [
            {"population": format!("ix://{PACKAGE}/a_cells"), "complete": true,
             "objects": [{"key": "a", "type": format!("ix://{PACKAGE}/ACell"),
               "fields": {"v": {"integer": "0"}, "w": {"integer": "0"}}}]},
            {"population": format!("ix://{PACKAGE}/b_cells"), "complete": true,
             "objects": [{"key": "b", "type": format!("ix://{PACKAGE}/BCell"),
               "fields": {"v": {"integer": "0"}, "w": {"integer": "1"}}}]},
            {"population": format!("ix://{PACKAGE}/idles"), "complete": true, "objects": []}
        ]
    })
    .to_string()
    .into_bytes();
    let reference = fsl_semantics::model::observation::document_reference(&snapshot)
        .expect("snapshot identifies itself");
    (
        ModelDocuments {
            document: package_bytes.clone(),
            packages,
            snapshots: std::collections::BTreeMap::from([(reference, snapshot)]),
        },
        package_bytes,
    )
}

fn both_routes(claim: &str, reductions: Value) -> (Run, Run) {
    both_routes_over(BOTH_RUN, claim, reductions)
}

fn both_routes_over(run: &str, claim: &str, reductions: Value) -> (Run, Run) {
    both_routes_with_declarations(&body_over(run, claim), reductions)
}

fn both_routes_with_declarations(body: &str, reductions: Value) -> (Run, Run) {
    both_routes_on(body, "Independent", reductions)
}

fn both_routes_on(body: &str, protocol: &str, reductions: Value) -> (Run, Run) {
    let ws = Workspace::new("protocol-por");
    let (documents, package_document) = protocol_documents();
    let snapshots = documents.snapshots.into_values().collect::<Vec<_>>();
    let source_path = request_over(
        &ws,
        &unit_text(body),
        &package_document,
        &snapshots,
        json!({
            "subject": {"protocol": {
                "protocol": protocol,
                "over": {"reference": {"population": format!("ix://{PACKAGE}/a_cells"), "key": "a"}},
                "roles": {"left": binding(), "right": binding(), "waiting": binding()},
            }},
            "items": [{"claim": "StableA", "reductions": reductions}],
        }),
    );
    let source = analyze(&source_path);

    let request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("request file")).expect("JSON");
    let (members, _) = package_selection(&ws, &request["request"]);
    let package_path = ws.write(
        "analyze-package.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    std::fs::remove_file(ws.path("program.fsl")).expect("package route has no source unit");
    let package = analyze(&package_path);
    (source, package)
}

fn states(run: &Run) -> u64 {
    run.item(0)["exploration"]["states"]
        .as_str()
        .expect("state count is serialized as decimal text")
        .parse()
        .expect("state count is an integer")
}

#[trace("TC-3303", "FR-162-AC-6", "FR-162-AC-7")]
#[test]
fn independent_protocol_attempts_with_disabled_c_are_reduced_on_both_routes() {
    let (reduced_source, reduced_package) =
        both_routes("always holds(a.v <= 1)", json!({"partial_order": true}));
    let (full_source, full_package) = both_routes("always holds(a.v <= 1)", json!({}));

    for run in [&reduced_source, &reduced_package] {
        assert_eq!(
            run.item(0)["record"]["result"],
            "proved",
            "{}",
            run.document()
        );
        assert_eq!(
            run.item(0)["record"]["basis"]["type"],
            "reduced",
            "{}",
            run.document()
        );
    }
    for run in [&full_source, &full_package] {
        assert_eq!(
            run.item(0)["record"]["result"],
            "proved",
            "{}",
            run.document()
        );
    }
    assert_eq!(states(&reduced_source), states(&reduced_package));
    assert!(
        states(&reduced_source) < states(&full_source),
        "reduced={} full={}",
        reduced_source.document(),
        full_source.document()
    );
    assert!(
        states(&reduced_package) < states(&full_package),
        "reduced={} full={}",
        reduced_package.document(),
        full_package.document()
    );
}

#[trace("TC-3303", "FR-162-AC-9", "FR-160")]
#[test]
fn independent_protocol_refutations_replay_on_source_and_package_routes() {
    let (source, package) = both_routes("always holds(a.v = 0)", json!({"partial_order": true}));
    let (full_source, full_package) = both_routes("always holds(a.v = 0)", json!({}));
    for run in [&full_source, &full_package] {
        let item = run.item(0);
        assert_eq!(item["record"]["result"], "refuted", "{}", run.document());
        assert_eq!(item["replay"]["reproduced"], true, "{item}");
    }
    for run in [&source, &package] {
        let item = run.item(0);
        assert_eq!(item["record"]["result"], "refuted", "{}", run.document());
        assert_eq!(
            item["axes"]["settlement"], "decisive-counterexample",
            "{item}"
        );
        let prefix = item["counterexample"]["prefix"]
            .as_array()
            .expect("a concrete counterexample prefix");
        assert_eq!(prefix.len(), 3, "{item}");
        assert_eq!(prefix[0]["transition"]["step"], "fork", "{item}");
        assert_eq!(prefix[0]["transition"]["node"], "Main/Both", "{item}");
        assert_eq!(prefix[1]["transition"]["step"], "attempt", "{item}");
        assert_eq!(prefix[1]["transition"]["node"], "Main/Both/r/R/B", "{item}");
        assert_eq!(prefix[2]["transition"]["step"], "attempt", "{item}");
        assert_eq!(
            prefix[2]["transition"]["node"], "Main/Both/l/L/A",
            "attempt(A) is the exact final transition in the full prefix: {item}"
        );
        assert_eq!(
            prefix[2]["transition"]["receiver"]["identity"], "61",
            "{item}"
        );
        let state = crate::analyze_cli_support::decoded_state(&prefix[2]["post_state"]);
        assert_eq!(
            state["semantic"]["entries"][0]["value"]["entries"][0]["value"]["fields"][0]["value"]
                ["value"],
            "1",
            "attempt(A) reaches a.v = 1: {state}"
        );
        assert_eq!(item["replay"]["reproduced"], true, "{item}");
    }
}

#[trace("TC-3303", "FR-162-AC-10")]
#[test]
fn protocol_symmetry_is_refused_before_source_or_package_expansion() {
    let (source, package) = both_routes(
        "always holds(a.v <= 1)",
        json!({
            "symmetry": [{
                "population": "a_cells",
                "classes": [["a"]]
            }]
        }),
    );
    for run in [&source, &package] {
        let item = run.item(0);
        assert_eq!(
            item["record"]["cause"]["kind"], "unsupported-requested-capability",
            "{item}"
        );
        assert_eq!(item["record"]["cause"]["reduction"], "symmetry", "{item}");
        assert!(
            item["exploration"].is_null(),
            "no product state is expanded: {item}"
        );
    }
}

#[trace("TC-3303", "FR-162-AC-11", "FR-159-AC-4")]
#[test]
fn nonpreserving_protocol_partial_order_is_refused_before_expansion() {
    let formula = "always (holds(a.v = 0) implies eventually[0,1] holds(a.v = 1))";
    let (source, package) = both_routes(formula, json!({"partial_order": true}));
    for run in [&source, &package] {
        let item = run.item(0);
        assert_eq!(
            item["record"]["cause"],
            json!({
                "kind": "reduction-not-preserving",
                "reduction": "partial-order",
                "form": "safety"
            }),
            "{item}"
        );
        assert!(
            item["exploration"].is_null(),
            "precheck expands no state: {item}"
        );
    }
}

/// QSL-4285: every replay of a step-reading claim's counterexample reads the
/// step identity at the step into each position, whichever reduction found the
/// violation and whichever claim form reads it.
#[trace("TC-3303", "FSpec-FR-828-AC-3")]
#[test]
fn step_identity_reads_replay_across_claim_forms_and_reductions() {
    let read = "present(filament::protocol::effect(Independent::Paid))";
    let forms = [
        format!("always holds(not {read})"),
        format!("always (holds(a.v = 0) or holds(not {read}))"),
    ];
    for form in &forms {
        for reductions in [json!({}), json!({"partial_order": true})] {
            let (source, _) = both_routes(form, reductions.clone());
            let item = source.item(0);
            assert_eq!(
                item["record"]["result"],
                "refuted",
                "{form} under {reductions}: {}",
                source.document()
            );
            assert_eq!(item["replay"]["reproduced"], true, "{form}: {item}");
        }
    }
}

/// QSL-4285: a run that ends on the step that carries an identity. Its
/// terminal stutter is a position of its own that carries none.
const ENDS_ON_EFFECT: &str = "sequence Main { sequence Body { \
    attempt A by left on M::ACell::inc contracts [LeftPre, IncPostA] as (outA: Boolean) { true }; \
    effect Paid of Main::Body::A as (paid: Boolean) { true }; } }";

/// FSpec FR-828 "Values at a position": the terminal stutter step reads no
/// step identity, so "an effect is followed by an effect" fails after the
/// last listed step only because the stutter position carries none. A replay
/// that read the stutter at the last step's identity would find the claim
/// true and disagree with the engine.
#[trace("TC-3303", "FSpec-FR-828-AC-3")]
#[test]
fn a_terminal_stutter_reads_no_step_identity_in_replay() {
    let read = "holds(present(filament::protocol::effect(Independent::Paid)))";
    let (source, _) = both_routes_over(
        ENDS_ON_EFFECT,
        &format!("always ({read} implies eventually[1,1] {read})"),
        json!({}),
    );
    let item = source.item(0);
    assert_eq!(item["record"]["result"], "refuted", "{}", source.document());
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

fn assert_identity_route_results(claims: &[(String, &str)]) {
    for (claim, expected) in claims {
        let (source, package) = both_routes(claim, json!({}));
        let (source, package) = (source.item(0), package.item(0));
        assert_eq!(source["record"]["result"], *expected, "{claim}: {source}");
        for member in ["result", "cause"] {
            assert_eq!(
                package["record"][member], source["record"][member],
                "{claim}: the package route settles as the source route ({member}): {package}"
            );
        }
    }
}

/// Identity options compare with `none` and themselves at the step that
/// carries them. Inequality is the complement of equality at each position.
#[trace("FSpec-TC-2068", "FSpec-FR-828-AC-3")]
#[test]
fn identity_equality_settles_alike_on_the_package_route() {
    let read = "filament::protocol::effect(Independent::Paid)";
    assert_identity_route_results(&[
        (format!("always holds({read} = none)"), "refuted"),
        (format!("always holds({read} != none)"), "refuted"),
        (format!("always holds({read} = {read})"), "proved"),
        (
            format!("always holds(({read} != none) = present({read}))"),
            "proved",
        ),
    ]);
}

/// The admitted bare-identity operations retain their truth values after
/// extracting the same present read on both routes.
#[trace("FSpec-TC-2068", "FSpec-FR-322-AC-481", "FSpec-FR-828-AC-3")]
#[test]
fn bare_identity_equality_settles_alike_on_the_package_route() {
    let read = "filament::protocol::effect(Independent::Paid)";
    assert_identity_route_results(&[
        (
            format!(
                "always holds(let r = {read} in if present(r) then value(r) = value(r) else true)"
            ),
            "proved",
        ),
        (
            format!(
                "always holds(let r = {read} in if present(r) then value(r) != value(r) else true)"
            ),
            "refuted",
        ),
    ]);
}

/// A second protocol's controls use that protocol's own index, even when
/// the package carries an earlier protocol with the same local node names.
#[trace("FSpec-TC-2068", "FSpec-FR-828-AC-3")]
#[test]
fn identity_equality_uses_the_selected_protocol_on_both_routes() {
    let read = "filament::protocol::effect(Independent::Paid)";
    let body = body_over(BOTH_RUN, &format!("always holds({read} = none)"));
    let start = body.find("protocol Independent").expect("subject protocol");
    let end = body.find("temporal StableA").expect("claim declaration");
    let earlier = body[start..end].replace("Independent", "Earlier");
    let body = format!("{}{earlier}{}", &body[..start], &body[start..]);
    for protocol in ["Earlier", "Independent"] {
        for (right, expected) in [("none", "refuted"), (read, "proved")] {
            let body = body.replace(&format!("{read} = none"), &format!("{read} = {right}"));
            let body = body.replace(
                "effect(Independent::Paid)",
                &format!("effect({protocol}::Paid)"),
            );
            let (source, package) = both_routes_on(&body, protocol, json!({}));
            for route in [source, package] {
                assert_eq!(
                    route.item(0)["record"]["result"],
                    expected,
                    "{protocol}, {right}: {}",
                    route.document()
                );
            }
        }
    }
    // A shared constant protocol index must not make a different protocol's
    // read observe this subject's steps. These assertions check the
    // evaluation-time refusal.
    let (source, package) = both_routes_on(&body, "Earlier", json!({}));
    for route in [source, package] {
        let document = route.document();
        let record = &document["items"][0]["record"];
        assert!(
            !matches!(
                record["result"].as_str(),
                Some("proved" | "refuted" | "inconclusive")
            ),
            "a foreign protocol read cannot produce a truth verdict: {document}"
        );
        let code = record["cause"]["code"]
            .as_str()
            .or_else(|| record["diagnostic"]["code"].as_str())
            .or_else(|| document["diagnostics"][0]["code"].as_str());
        assert!(
            matches!(
                code,
                Some("unknown_required_feature" | "invalid_runtime_input")
            ),
            "the read must have a typed refusal: {document}"
        );
    }
}
