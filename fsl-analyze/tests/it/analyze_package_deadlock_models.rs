// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-850 "Equality with the source route", FR-940, FR-124-AC-12 (QSL-2785):
//! a derived deadlock-freedom item of a `native-analyze/1` request that
//! selects a v2 checked package whose unit selects two models settles from
//! the package bytes exactly as the request over the source settles it: over
//! the one model the subject reads it is proved or refuted with a replayed
//! counterexample, and over a subject that reads both there is no anchor, so
//! the item is `unsupported` (FSpec FR-368-AC-22), never a whole-request
//! `not-yet-implemented` refusal.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, package_selection, request_members, request_over, Run, Workspace, HANDOFF,
};
use crate::hyper_world::{self, Vault, KEY, PACKAGE};

const OTHER: &str = "test/vault-other";

/// The item `{claim, temporal: {item_kind: deadlock-freedom}}` over the
/// model selection `identity`.
fn deadlock_item(identity: &str) -> Value {
    derived_item(identity, "deadlock-freedom")
}

/// The item `{claim, temporal: {item_kind}}` over the model selection
/// `identity`.
fn derived_item(identity: &str, item_kind: &str) -> Value {
    json!({"claim": identity, "temporal": {"item_kind": item_kind}})
}

/// Which populations the initial snapshot (hence the subject) covers.
#[derive(Clone, Copy)]
enum Reads {
    First,
    Second,
    Both,
    /// A unit that selects one model, which the subject reads.
    One,
}

/// The source run of a unit that selects `test/vault` as `V` and
/// `test/vault-other` as `N`, whose subject reads `reads`, for `items`, and
/// its package request.
fn world(name: &str, vault: Vault, reads: Reads, terminals: &str, items: &Value) -> World {
    world_with_items(name, vault, reads, terminals, Some(items))
}

/// The same source and package world with FR-620's default item selection.
fn world_without_items(name: &str, vault: Vault, reads: Reads, claims: &str) -> World {
    world_with_items(name, vault, reads, claims, None)
}

fn world_with_items(
    name: &str,
    vault: Vault,
    reads: Reads,
    claims: &str,
    items: Option<&Value>,
) -> World {
    let first = hyper_world::document(false, false);
    let other = hyper_world::other_document(&first);
    let unit = hyper_world::unit_text(
        (!matches!(reads, Reads::One)).then_some(&other[..]),
        vault,
        false,
        claims,
    );
    let mut snapshots = fsl_semantics::model::observation::DocumentProvision::new();
    let at = [(KEY, (0, 0))];
    let (one, two) = match reads {
        Reads::First | Reads::One => (&at[..], None),
        Reads::Second => (&[][..], Some(&at[..])),
        Reads::Both => (&at[..], Some(&at[..])),
    };
    hyper_world::snapshot(&mut snapshots, "s0", one, None, two);
    let mut snapshot = snapshots.into_values().next().expect("one snapshot");
    if matches!(reads, Reads::Second) {
        // The subject reads `test/vault-other` alone: its snapshot holds no
        // population of `test/vault`.
        let mut body: Value = serde_json::from_slice(&snapshot).expect("snapshot JSON");
        body["model"]["identity"] = json!(OTHER);
        body["populations"]
            .as_array_mut()
            .expect("populations")
            .remove(0);
        snapshot = body.to_string().into_bytes();
    }

    let ws = Workspace::new(name);
    ws.write("other.json", &other);
    let mut models = request_members(None)["models"].clone();
    if !matches!(reads, Reads::One) {
        models.as_array_mut().expect("models").push(
            json!({"format": "semantic-ir/2.0.0", "source": {"file": "other.json",
            "authority": "test", "identity": "vault-other-model", "document": "VaultOther",
            "formal_revision": 1}}),
        );
    }
    let mut extra = json!({"models": models});
    if let Some(items) = items {
        extra["items"] = items.clone();
    }
    let path = request_over(&ws, &unit, &first, &[snapshot], extra);
    let source = analyze(&path);
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
    let (members, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("the authored unit is removed");
    World {
        ws,
        source,
        members,
    }
}

/// A unit's source run, its compiled package request and its workspace.
struct World {
    ws: Workspace,
    source: Run,
    members: Value,
}

impl World {
    fn package_run(&self) -> Run {
        let document = json!({"format": "native-analyze/1", "request": self.members});
        analyze(
            &self
                .ws
                .write("analyze-package.json", document.to_string().as_bytes()),
        )
    }
}

/// Both routes' runs over `world`, the authored unit text deleted before the
/// package run.
fn both_routes(
    name: &str,
    vault: Vault,
    reads: Reads,
    terminals: &str,
    items: &Value,
) -> (Run, Run) {
    let world = world(name, vault, reads, terminals, items);
    let package = world.package_run();
    (world.source, package)
}

/// The package run's whole result equals the source run's.
fn assert_equal(source: &Run, package: &Run) {
    for member in ["items", "aggregate", "last_stage", "category", "registry"] {
        assert_eq!(
            package.document()[member],
            source.document()[member],
            "{member}: {}",
            package.document()
        );
    }
    assert_eq!(package.exit, source.exit, "{}", package.document());
}

/// FR-124-AC-12: a model's reachable deadlock is refuted with the same
/// counterexample and a reproduced replay on both routes when the subject
/// reads the first of the unit's two models.
#[trace("TC-519", "FR-124-AC-12")]
#[trace("TC-2410", "FR-850-AC-2")]
#[test]
fn a_reachable_deadlock_over_one_of_two_models_refutes_as_the_source_route() {
    let (source, package) = both_routes(
        "package-deadlock-two-models-refuted",
        Vault::Terminal,
        Reads::First,
        "",
        &json!([deadlock_item(PACKAGE)]),
    );
    assert_eq!(label(&source.item(0)), "refuted", "{}", source.document());
    assert_eq!(label(&package.item(0)), "refuted", "{}", package.document());
    assert_eq!(package.item(0)["replay"]["reproduced"], true);
    assert_equal(&source, &package);
}

/// FR-124-AC-12: with no reachable deadlock the item is proved on both routes.
#[trace("TC-519", "FR-124-AC-12")]
#[trace("TC-2410", "FR-850-AC-2")]
#[trace("FR-620-AC-17")]
#[test]
fn a_deadlock_free_model_of_two_proves_as_the_source_route() {
    let (source, package) = both_routes(
        "package-deadlock-two-models-proved",
        Vault::Secure,
        Reads::First,
        "",
        &json!([deadlock_item(PACKAGE)]),
    );
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    assert_equal(&source, &package);
}

/// Reading both models leaves no anchor for the temporal claim. Resolution
/// settles it before negotiation, so there is no echoed request to supply scope.
#[trace("FR-124-AC-12", "FR-622-AC-3", "FSpec-FR-521-AC-2")]
#[test]
fn a_settled_unsupported_temporal_item_carries_unavailable_axes() {
    let (source, package) = both_routes(
        "package-derived-unsupported-axes",
        Vault::Terminal,
        Reads::Both,
        "",
        &json!([deadlock_item(PACKAGE)]),
    );
    for run in [&source, &package] {
        let item = run.item(0);
        assert_eq!(label(&item), "unsupported", "{item}");
        assert_eq!(
            item["record"]["diagnostic"]["cause"], "unsupported-requested-capability",
            "{item}"
        );
        assert!(item["request"].is_null(), "{item}");
        assert_eq!(
            item["axes"],
            json!({"activation": "unavailable", "execution": null,
                "truth": null, "settlement": "unavailable"}),
            "{item}"
        );
    }
    assert_equal(&source, &package);
}

/// FR-124-AC-12, FSpec FR-368-AC-22: a subject that reads both models has no
/// anchor, so its item settles `unsupported` on both routes with equal results,
/// and the items beside it settle as they do.
#[trace("TC-519", "FR-124-AC-12")]
#[trace("TC-2410", "FR-850-AC-2")]
#[test]
fn a_subject_reading_both_models_settles_unsupported_as_the_source_route() {
    let (source, package) = both_routes(
        "package-deadlock-two-models-both",
        Vault::Terminal,
        Reads::Both,
        "",
        &json!([deadlock_item(PACKAGE), deadlock_item(OTHER)]),
    );
    assert_eq!(
        source.item(0)["record"]["diagnostic"]["code"],
        "unsupported_projection",
        "{}",
        source.document()
    );
    assert_equal(&source, &package);
}

/// A package default run with no requested items must keep the source route's
/// item list when the hyper subject selects multiple models.
#[trace("TC-519", "FR-124-AC-12")]
#[trace("FSpec-FR-368-AC-22")]
#[test]
fn a_default_run_over_multiple_models_does_not_invent_deadlock_items() {
    let world = world_without_items(
        "package-deadlock-two-models-default",
        Vault::Terminal,
        Reads::Both,
        "temporal Saves using inf over (v: V::Vault) clock \"model-steps\" on origin { always holds(v.h >= 0) }",
    );
    let package = world.package_run();

    let source_document = world.source.document();
    let source_items = source_document["items"].as_array().unwrap();
    let source_claims: Vec<_> = source_items
        .iter()
        .map(|item| item["claim_name"].as_str().unwrap())
        .collect();
    assert_eq!(
        source_claims,
        ["Fresh", "Step", "Saves"],
        "{}",
        source_document
    );
    let package_document = package.document();
    let package_claims: Vec<_> = package_document["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["claim_name"].as_str().unwrap())
        .collect();
    assert!(
        package_claims == source_claims,
        "default package run must preserve the source route's items: {}",
        package_document
    );
}

/// Default derivation uses the one model the subject reads, including its
/// own opt-out; an imported model's opt-out does not affect it.
#[trace("FR-124-AC-12", "FSpec-FR-368-AC-22", "FR-620-AC-5")]
#[test]
fn default_deadlock_items_follow_the_read_model_and_its_opt_out() {
    for (name, reads, vault, terminals, expected) in [
        (
            "first-refuted",
            Reads::First,
            Vault::Terminal,
            "",
            Some("refuted"),
        ),
        (
            "first-proved",
            Reads::First,
            Vault::Secure,
            "",
            Some("proved"),
        ),
        (
            "other-opts-out",
            Reads::First,
            Vault::Terminal,
            "terminal Halt using v on N any;",
            Some("refuted"),
        ),
        (
            "first-opts-out",
            Reads::First,
            Vault::Terminal,
            "terminal Halt using v on V any;",
            None,
        ),
        (
            "one-refuted",
            Reads::One,
            Vault::Terminal,
            "",
            Some("refuted"),
        ),
        (
            "one-opts-out",
            Reads::One,
            Vault::Terminal,
            "terminal Halt using v on V any;",
            None,
        ),
    ] {
        let claims = format!(
            "{terminals}\ntemporal Saves using inf over (v: V::Vault) \
             clock \"model-steps\" on origin {{ always holds(v.h >= 0) }}"
        );
        let world = world_without_items(&format!("default-deadlock-{name}"), vault, reads, &claims);
        let package = world.package_run();
        let source_document = world.source.document();
        let source_claims: Vec<_> = source_document["items"]
            .as_array()
            .expect("source items")
            .iter()
            .map(|item| item["claim_name"].as_str().expect("claim name"))
            .collect();
        let mut expected_claims = if matches!(vault, Vault::Secure) {
            vec!["Step", "Saves"]
        } else {
            vec!["Fresh", "Step", "Saves"]
        };
        if let Some(expected) = expected {
            let derived_index = expected_claims.len();
            expected_claims.push("");
            assert_eq!(source_claims, expected_claims, "{name}: {source_document}");
            assert_eq!(
                label(&world.source.item(derived_index)),
                expected,
                "{name}: {source_document}"
            );
            assert_eq!(
                world.source.item(derived_index)["request"]["temporal"]["item_kind"],
                "deadlock-freedom",
                "{name}: {source_document}"
            );
        }
        assert_eq!(source_claims, expected_claims, "{name}: {source_document}");
        assert_equal(&world.source, &package);
    }
}

/// An explicit or default model-subject deadlock item needs no function
/// invocation on either the source or checked-package route.
#[trace("FR-124-AC-12", "FR-620-AC-17")]
#[test]
fn a_default_model_deadlock_item_needs_no_function_invocation() {
    let world = world_without_items(
        "default-model-deadlock-without-function-invocation",
        Vault::Secure,
        Reads::One,
        "temporal Saves using inf over (v: V::Vault) clock \"model-steps\" on origin { always holds(v.h >= 0) }",
    );
    let package = world.package_run();

    assert_eq!(
        label(&world.source.item(2)),
        "proved",
        "{}",
        world.source.document()
    );
    assert_eq!(label(&package.item(2)), "proved", "{}", package.document());
    assert_equal(&world.source, &package);
}

/// Several imported models do not prevent selected hyper claims from
/// contributing the one derived item of their shared alias subject.
#[trace("FR-173-AC-4", "FR-620-AC-5")]
#[test]
fn hyper_claims_keep_their_per_alias_deadlock_item() {
    let claims = "hyper Same using inf over behaviours (v: V::Vault) \
        forall trace a of V forall trace b of V { always holds(v.h @ a = v.h @ b) }\n\
        hyper Different using inf over behaviours (v: V::Vault) \
        forall trace a of V forall trace b of V { always holds(v.h @ a != v.h @ b) }";
    let items = json!([{"claim": "Same"}, {"claim": "Different"}]);
    for explicit in [false, true] {
        let world = world_with_items(
            &format!("deadlock-hyper-alias-{explicit}"),
            Vault::Secure,
            Reads::Both,
            claims,
            explicit.then_some(&items),
        );
        let package = world.package_run();
        let document = package.document();
        let package_claims: Vec<_> = document["items"]
            .as_array()
            .expect("package items")
            .iter()
            .map(|item| item["claim_name"].as_str().expect("claim name"))
            .collect();
        let expected = if explicit {
            vec!["Same", "Different", ""]
        } else {
            vec!["Step", "Same", "Different", ""]
        };
        assert_eq!(package_claims, expected, "{document}");
        let first = usize::from(!explicit);
        assert_eq!(label(&package.item(first)), "proved", "{document}");
        assert_eq!(label(&package.item(first + 1)), "refuted", "{document}");
        assert_eq!(label(&package.item(first + 2)), "proved", "{document}");
        assert_eq!(
            package.item(first + 2)["request"]["temporal"]["item_kind"],
            "deadlock-freedom",
            "{document}"
        );
        assert_eq!(
            package.item(first + 2)["request"]["claim"]["node"]["package"],
            PACKAGE,
            "{document}"
        );
        if explicit {
            let source_document = world.source.document();
            let source_claims: Vec<_> = source_document["items"]
                .as_array()
                .expect("source items")
                .iter()
                .map(|item| item["claim_name"].as_str().expect("claim name"))
                .collect();
            assert_eq!(source_claims, package_claims, "{source_document}");
            for index in 0..expected.len() {
                for member in ["record", "counterexample", "replay"] {
                    assert_eq!(
                        package.item(index)[member],
                        world.source.item(index)[member],
                        "item {index} {member}: {document}"
                    );
                }
            }
        }
    }
}

/// The subject reads the second model alone. Its own transition and terminal
/// declaration are sufficient to prove its deadlock-freedom item.
#[trace("FR-124-AC-12", "FSpec-FR-368-AC-22")]
#[trace("TC-2410", "FR-850-AC-2")]
#[test]
fn a_subject_reading_the_second_model_alone_settles_as_the_source_route() {
    let (source, package) = both_routes(
        "package-deadlock-two-models-second",
        Vault::Terminal,
        Reads::Second,
        "pre FreshOther using v on N::Vault::step { self.l = 0 }\n\
         post StepOther using v on N::Vault::step { self.l = i }\n\
         terminal DoneOther using v on N when { self.l = 1 };\n\
         terminal Unread using v on V any;",
        &json!([deadlock_item(OTHER)]),
    );
    let item = source.item(0);
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["record"]["certification"], "certified", "{item}");
    assert_eq!(item["request"]["claim"]["node"]["package"], OTHER, "{item}");
    assert_equal(&source, &package);
}

/// FR-850-AC-3 (negative): a package that lacks the rows of one of its two
/// models is refused `invalid_package` before any item resolves, with no
/// internal failure.
#[trace("TC-2410", "FR-850-AC-3")]
#[test]
fn a_package_missing_one_models_rows_refuses_invalid_package() {
    let world = world(
        "package-deadlock-two-models-missing",
        Vault::Terminal,
        Reads::First,
        "",
        &json!([deadlock_item(PACKAGE)]),
    );
    let path = world.ws.path(&format!("{HANDOFF}/checked-package.json"));
    let mut package: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the package")).expect("JSON");
    let mut removed = 0;
    for rows in package
        .as_object_mut()
        .expect("a package object")
        .values_mut()
    {
        if let Some(rows) = rows.as_array_mut() {
            let before = rows.len();
            rows.retain(|row| !row.to_string().contains("vault-other"));
            removed += before - rows.len();
        }
    }
    assert!(removed > 0, "the package carries rows of the second model");
    std::fs::write(&path, package.to_string()).expect("the package is written");
    let run = world.package_run();
    let diagnostic = run.document()["diagnostics"][0].clone();
    assert_eq!(diagnostic["code"], "invalid_package", "{}", run.document());
    assert_eq!(run.document()["items"], json!([]));
    assert_eq!(run.exit, 20);
}

/// FR-124: a subject that reads a model declaring `terminal any` has no
/// deadlock-freedom item (`inapplicable-kind`) on both routes, whether the
/// unit selects one model or two; a `terminal any` of a model the subject
/// does not read changes nothing.
#[trace("TC-519", "FR-124-AC-12")]
#[trace("TC-2410", "FR-850-AC-2")]
#[test]
fn a_terminal_any_of_the_read_model_opts_out_as_the_source_route() {
    let item = json!([deadlock_item(PACKAGE)]);
    for (name, reads, terminals, expected) in [
        (
            "package-deadlock-any-read",
            Reads::First,
            "terminal Halt using v on V any;\n",
            "inapplicable-kind",
        ),
        (
            "package-deadlock-any-other",
            Reads::First,
            "terminal Halt using v on N any;\n",
            "refuted",
        ),
        (
            "package-deadlock-any-one",
            Reads::One,
            "terminal Halt using v on V any;\n",
            "inapplicable-kind",
        ),
    ] {
        let (source, package) = both_routes(name, Vault::Terminal, reads, terminals, &item);
        let settled = |run: &Run| {
            run.item(0)["record"]["diagnostic"]["cause"]
                .as_str()
                .map_or_else(|| label(&run.item(0)).to_owned(), str::to_owned)
        };
        assert_eq!(settled(&source), expected, "{name}: {}", source.document());
        assert_eq!(
            settled(&package),
            expected,
            "{name}: {}",
            package.document()
        );
        assert!(
            package.item(0)["request"].is_null() == (expected != "refuted"),
            "{name}: {}",
            package.document()
        );
        assert_equal(&source, &package);
    }
}

/// FR-124-AC-12, FSpec FR-368-AC-22 (QSL-2785): a derived item of the kind
/// the model does not derive (a time-lock item over an untimed subject)
/// settles `inapplicable-kind` on both routes, as a per-item refusal that
/// writes no request item, not a whole-request `not-yet-implemented` one.
#[trace("TC-519", "FR-124-AC-12")]
#[trace("TC-2410", "FR-850-AC-2")]
#[test]
fn an_untimed_time_lock_item_settles_inapplicable_as_the_source_route() {
    let (source, package) = both_routes(
        "package-derived-time-lock-one",
        Vault::Terminal,
        Reads::One,
        "",
        &json!([derived_item(PACKAGE, "time-lock-freedom")]),
    );
    assert_eq!(
        source.item(0)["record"]["diagnostic"]["cause"],
        "inapplicable-kind",
        "{}",
        source.document()
    );
    assert!(source.item(0)["request"].is_null(), "{}", source.document());
    assert_equal(&source, &package);
}

/// FR-124-AC-12, FSpec FR-368-AC-22: a subject that reads both models has no
/// anchor for any derived item, so a time-lock item and a race item each
/// settle `unsupported` on both routes, with no request item.
#[trace("TC-519", "FR-124-AC-12")]
#[trace("TC-2410", "FR-850-AC-2")]
#[test]
fn derived_items_over_a_subject_reading_both_models_settle_unsupported_as_the_source_route() {
    let (source, package) = both_routes(
        "package-derived-both",
        Vault::Terminal,
        Reads::Both,
        "",
        &json!([
            derived_item(PACKAGE, "time-lock-freedom"),
            derived_item(OTHER, "race-freedom")
        ]),
    );
    let items = source.document()["items"]
        .as_array()
        .expect("items")
        .clone();
    assert_eq!(items.len(), 2, "{}", source.document());
    for (index, item) in items.iter().enumerate() {
        assert_eq!(
            item["record"]["diagnostic"]["code"],
            "unsupported_projection",
            "item {index}: {}",
            source.document()
        );
        assert!(
            item["request"].is_null(),
            "item {index}: {}",
            source.document()
        );
    }
    assert_equal(&source, &package);
}

/// An untimed subject derives neither a time-lock nor a race item. An
/// explicit deadlock item is inapplicable on an unread model even when
/// the read model has opted out of its own deadlock item.
#[trace("TC-519", "FR-124-AC-12")]
#[trace("TC-2410", "FR-850-AC-9")]
#[test]
fn untimed_derived_kinds_settle_inapplicable_as_the_source_route() {
    for (name, reads, target) in [
        ("package-derived-one-race", Reads::One, PACKAGE),
        ("package-derived-first-own", Reads::First, PACKAGE),
        ("package-derived-first-other", Reads::First, OTHER),
    ] {
        let (source, package) = both_routes(
            name,
            Vault::Terminal,
            reads,
            "terminal Halt using v on V any;\n",
            &json!([
                derived_item(target, "time-lock-freedom"),
                derived_item(target, "race-freedom"),
                deadlock_item(target)
            ]),
        );
        for index in 0..3 {
            assert_eq!(
                source.item(index)["record"]["diagnostic"]["cause"],
                "inapplicable-kind",
                "{name} item {index}: {}",
                source.document()
            );
            assert!(
                source.item(index)["request"].is_null(),
                "{name} item {index}: {}",
                source.document()
            );
        }
        assert_equal(&source, &package);
    }
}

#[test]
#[trace("FR-124-AC-12", "FSpec-FR-368-AC-22")]
fn named_model_derived_items_preserve_the_subject_and_refusal_order() {
    for (suffix, reads, expected) in [
        ("first", Reads::First, "inapplicable-kind"),
        ("both", Reads::Both, "unsupported-requested-capability"),
    ] {
        for kind in ["deadlock-freedom", "time-lock-freedom"] {
            let mut depth = derived_item(OTHER, kind);
            depth["temporal"]["max_depth"] = json!(1);
            let (source, package) = both_routes(
                &format!("package-named-model-{suffix}-{kind}"),
                Vault::Terminal,
                reads,
                "terminal Unread using v on N any;",
                &json!([
                    derived_item(OTHER, kind),
                    depth,
                    deadlock_item(PACKAGE),
                    derived_item(PACKAGE, "time-lock-freedom"),
                ]),
            );
            let mismatch_code = if matches!(reads, Reads::Both) {
                "unsupported_projection"
            } else {
                "invalid_capability"
            };
            for (index, code, cause) in [
                (0, mismatch_code, expected),
                (1, "invalid_runtime_input", "invalid-value"),
            ] {
                let item = source.item(index);
                assert_eq!(item["claim_name"], OTHER, "{item}");
                assert_eq!(item["request_index"], index, "{item}");
                assert_eq!(item["record"]["diagnostic"]["code"], code, "{item}");
                assert_eq!(item["record"]["diagnostic"]["cause"], cause, "{item}");
                assert!(item["request"].is_null(), "{item}");
                assert!(item["certificate"].is_null(), "{item}");
            }
            let subject_item = source.item(2);
            if matches!(reads, Reads::First) {
                assert_eq!(label(&subject_item), "refuted", "{subject_item}");
                assert_eq!(subject_item["replay"]["reproduced"], true, "{subject_item}");
                assert_eq!(
                    source.item(3)["record"]["diagnostic"]["cause"],
                    "inapplicable-kind"
                );
            } else {
                assert_eq!(label(&subject_item), "unsupported", "{subject_item}");
            }
            assert_equal(&source, &package);
        }
    }
}

/// FSpec FR-368-AC-20: a derived item of any kind that carries `max_depth` is
/// `invalid-request` before the anchor or the kind is considered, on both routes.
#[trace("TC-519", "FR-124-AC-12")]
#[trace("TC-2410", "FR-850-AC-2")]
#[trace("FSpec-FR-521-AC-2")]
#[test]
fn a_derived_item_with_max_depth_is_invalid_before_kind_as_the_source_route() {
    let mut item = derived_item(PACKAGE, "time-lock-freedom");
    item["temporal"]["max_depth"] = json!(3);
    let (source, package) = both_routes(
        "package-derived-max-depth",
        Vault::Terminal,
        Reads::Both,
        "",
        &json!([item]),
    );
    assert_eq!(
        source.item(0)["record"]["diagnostic"]["cause"],
        "invalid-value",
        "{}",
        source.document()
    );
    assert_eq!(
        source.item(0)["axes"],
        json!({"activation": "unavailable", "execution": null,
            "truth": null, "settlement": "unavailable"})
    );
    assert_equal(&source, &package);
}

#[test]
#[trace("FR-850-AC-5")]
fn a_loop_item_without_a_protocol_resolves_known_names_as_the_source_route() {
    for (name, target, code, cause, exit) in [
        (
            "model",
            PACKAGE,
            "invalid_capability",
            "inapplicable-kind",
            20,
        ),
        (
            "clause",
            "Plain",
            "unsupported_construct",
            "not-yet-implemented",
            21,
        ),
        (
            "missing",
            "Missing",
            "invalid_capability",
            "unknown-claim",
            20,
        ),
    ] {
        let (source, package) = both_routes(
            &format!("package-loop-without-protocol-{name}"),
            Vault::Terminal,
            Reads::One,
            "temporal Plain using inf over (v: V::Vault) clock \"model-steps\" on origin { always holds(true) }\n",
            &json!([derived_item(target, "loop-invariant")]),
        );
        let item = source.item(0);
        assert_eq!(source.exit, exit, "{item}");
        assert_eq!(item["record"]["diagnostic"]["code"], code, "{item}");
        assert_eq!(item["record"]["diagnostic"]["cause"], cause, "{item}");
        assert_eq!(item["request"].is_object(), target == "Plain", "{item}");
        assert_equal(&source, &package);
    }
}
