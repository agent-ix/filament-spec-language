// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-3219: a hyper clause's instances are the admitted keys of every
//! population that overlaps its parameter's type (FR-125 "Instancing"), and an
//! item over several instances reports the first refuted one (FR-621 "Items
//! over several claim instances"). Every expected value is read from those
//! requirements and worked by hand over the fixtures here.

use crate::counter::CounterStarts as _;
use crate::shared_world::ModelDocuments;
use crate::route::TestRoot;
use filament_checked::model::hyper::CheckedHyperClause;
use std::collections::BTreeSet;

use filament_exact::{Cancel, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_analyze::model_check::{
    check_hyper, check_single_existential, HyperCheckRequest, ModelCheckRefusal,
    SingleExistentialRequest, SingleExistentialRun,
};
use fsl_eval::hyper::{CheckedHyperLetters, CheckedStepMatch, ParameterBinding};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::diagnostic::Code;
use fsl_package::CheckedPackage;
use fsl_replay::{
    replay_hyper_trace_tuple, settle_existential, DisagreementCause, ExistentialOutcome,
    HyperCounterexampleKind, HyperOutcome, HyperStep, InconclusiveCause, ModelCheckLimits,
    ModelStep, ProductClosure, ProductClosureCertificate, ProductClosureCheck,
    ProductClosureRefusal, ProductClosureRequest, ResultLabel, StateGraphMethod, TerminalValue,
    UndecidedCause,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_route::reductions::Reductions;

use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

use crate::analyze_cli_support::{
    analyze, counter_snapshot, label, package_selection, request_over, Run, Workspace,
};
use crate::counter::{declarations_in, unit_text_in, UNLIMITED};
use crate::hyper_world::{Vault, World as VaultWorld};
use crate::model_instances::{
    hex_key, ident, the_admitted_lamp, typed_key, universes, world, Held, World, PACKAGE,
};

fn fixture_declared_type(object: &filament_exact::EffectiveId) -> filament_exact::EffectiveId {
    let owner = object
        .checked_owner_effective_type(fixture_bounds(), fixture_storage())
        .expect("the owning fixture type fits");
    filament_exact::EffectiveId::construct(
        owner.as_ref(),
        object.original().clone(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the declared fixture type fits")
}

/// Claim bodies true of every admitted instance of `v: M::Thing`.
const GUARD: &str = "present(lookup<M::Thing>(M::pets, v) absent empty)";
const READ: &str = "(v = v)";

const EVENT_POSITION: &str = "filament.temporal.event-position.false-extension/v1";

/// Every state is intended to be terminal: the fixtures have no operation, so
/// without this the subject's derived deadlock-freedom item would refute and
/// set the request's exit.
const TERMINAL: &str = "terminal Done using v on M when { true };\n";

/// The caller selects revision 1 of this fixture's zero-argument `Noop` invocation.
fn noop_invocation(caller: &str) -> Json {
    json!({
        "authority": "test",
        "identity": format!("ix://test/hyper-instances/{caller}/Noop"),
        "revision_namespace": "fixture",
        "revision": "1"
    })
}

/// The binding `reference` (`UniverseId`, `object_type`, `key`) of a
/// parameter of type `Thing` (FR-125 "Instancing").
fn thing_reference(key: &str, object_type: &str) -> Json {
    let mut written = the_admitted_lamp();
    written["identity"] = json!(key);
    written["object_type"]["original"]["node"] = json!(ident(object_type));
    typed_key(written)
}

/// The evidence instance of `v` bound to `reference`.
fn bound_v(reference: Json) -> Json {
    json!({"type": "instance", "parameter": "v", "key": reference})
}

/// The keys a hyper counterexample's `instance` binds.
fn counterexample_keys(item: &Json) -> Vec<(String, String)> {
    item["counterexample"]["instance"]
        .as_array()
        .unwrap_or_else(|| panic!("a hyper counterexample instance: {item}"))
        .iter()
        .map(|bound| {
            (
                bound["parameter"].as_str().expect("a parameter").to_owned(),
                bound["key"]["value"].as_str().expect("a key").to_owned(),
            )
        })
        .collect()
}

/// The pairs `bindings` as [`counterexample_keys`] returns them.
fn keys(bindings: &[(&str, &str)]) -> Vec<(String, String)> {
    bindings
        .iter()
        .map(|(parameter, key)| ((*parameter).to_owned(), (*key).to_owned()))
        .collect()
}

/// A `native-analyze/1` request over a `test/things` world: the initial state
/// holds `held`, the universes list `listed`.
struct Pets<'a> {
    populations: &'a [(&'a str, &'a [&'a str])],
    held: &'a [Held<'a>],
    listed: &'a [Held<'a>],
}

impl Pets<'_> {
    /// `pets` declares `Thing`, universe `[l, m]`; the one initial state
    /// holds a `Lamp` under `l`.
    const LAMP: Pets<'static> = Pets {
        populations: &[("pets", &["Thing"])],
        held: &[("pets", &[("l", "Lamp")])],
        listed: &[("pets", &[("l", "Lamp"), ("m", "Lamp")])],
    };

    /// `P1`, universe `[d, u]`, and `P2`, universe `[u, a, d]`; the initial
    /// state holds a `Lamp` under `d` in `P1` and a `Switch` under `a` in
    /// `P2`. Both populations declare `Thing`, so that `lookup<Thing>` over
    /// each is covered (FR-084).
    const TWO: Pets<'static> = Pets {
        populations: &[("P1", &["Thing"]), ("P2", &["Thing"])],
        held: &[("P1", &[("d", "Lamp")]), ("P2", &[("a", "Switch")])],
        listed: &[
            ("P1", &[("d", "Lamp"), ("u", "Lamp")]),
            ("P2", &[("u", "Switch"), ("a", "Switch"), ("d", "Switch")]),
        ],
    };

    fn initial(&self) -> World {
        world(self.populations, self.held)
    }

    /// The run of the item of the claim `H` that `declaration` declares,
    /// through the source route or, with `packaged`, the package selection.
    fn analyze(&self, name: &str, declaration: &str, item: Json, packaged: bool) -> Run {
        let initial = self.initial();
        let listed = world(self.populations, self.listed);
        let universe = String::from_utf8(
            listed
                .documents
                .snapshots
                .values()
                .next()
                .expect("one snapshot")
                .clone(),
        )
        .expect("snapshot text")
        .replace("\"identity\":\"s0\"", "\"identity\":\"u0\"")
        .into_bytes();
        let held = initial
            .documents
            .snapshots
            .values()
            .next()
            .expect("one snapshot");
        let unit = unit_text_in(PACKAGE, &format!("{TERMINAL}{declaration}")).replace(
            "profile t0 = \"filament.temporal.infinite-trace/v1\";",
            &format!(
                "profile t0 = \"filament.temporal.infinite-trace/v1\";\n\
                 profile ep = \"{EVENT_POSITION}\";"
            ),
        );
        let workspace = Workspace::new(name);
        let path = request_over(
            &workspace,
            &unit,
            &initial.documents.document,
            &[held.clone(), universe],
            json!({
                "invocation": noop_invocation(name),
                "items": [item],
                "subject": {
                    "initial_states": [{"authority": "test", "identity": "s0"}],
                    "universes": [{"authority": "test", "identity": "u0"}],
                    "proof_bounds": []
                }
            }),
        );
        if !packaged {
            return analyze(&path);
        }
        let document: Json = serde_json::from_slice(&std::fs::read(&path).expect("the request"))
            .expect("request JSON");
        let (selected, _) = package_selection(&workspace, &document["request"]);
        let selected = json!({"format": "native-analyze/1", "request": selected});
        analyze(&workspace.write("analyze-package.json", selected.to_string().as_bytes()))
    }
}

/// The single-existential claim `H` of `v: M::<object>` over `body`.
fn exists(object: &str, body: &str) -> String {
    format!(
        "hyper H using t0 over behaviours (v: M::{object}) \
         exists trace a of M {{ {body} }}\n"
    )
}

/// The two-universal claim `H` of `v: M::<object>` over `body`.
fn universal(object: &str, body: &str) -> String {
    format!(
        "hyper H using t0 over behaviours (v: M::{object}) \
         forall trace a of M forall trace b of M {{ {body} }}\n"
    )
}

fn always(body: &str) -> String {
    format!("always holds({body} @ a)")
}

fn claim() -> Json {
    json!({"claim": "H"})
}

/// FR-181-AC-8: the engine lists the one admitted key `l`, settlement proves
/// it and refuses an outcome at `m`, and `m` is the excluded key.
#[trace("TC-3219", "FR-181-AC-8", "FR-125-AC-19")]
#[test]
fn the_single_existential_instances_are_the_admitted_keys() {
    let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);

    let held = Pets::LAMP.initial();
    for body in [GUARD, READ] {
        let declaration = exists("Thing", &always(body));
        let graph = declarations_in(PACKAGE, &held.documents.document, &declaration)
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("{declaration}: {refusals:?}"));
        let package = CheckedPackage::link(graph);
        let [clause] = package.checked().hyper_clauses() else {
            panic!("one hyper clause");
        };
        let both = || universes(&[("pets", &["l", "m"])]);
        let system = ModelSystem::new(
            held.subject(&package, both()).simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("admitted");
        let evaluator_clause = clause;
        let letters = CheckedHyperLetters::new(
            &package,
            &evaluator_clause,
            vec![&system],
            &crate::route::TestRoot::new().exec(),
        )
        .expect("letters");
        let run = check_single_existential(
            SingleExistentialRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                clause,
                evaluator_clause: &evaluator_clause,
                subject: held.subject(&package, both()),
                letters: &letters,
                limits: ModelCheckLimits::default(),
                max_depth: None,
                seed: None,
            },
            &mut output_owner,
            &mut TestRoot::new().exec(),
        )
        .expect("the run is not refused");
        let [decided]: [fsl_replay::ExistentialInstanceOutcome; 1] = run
            .instances
            .try_into()
            .expect("one original native instance");
        assert_eq!(decided.instance, [("v".to_owned(), "l".to_owned())]);
        assert!(
            matches!(decided.outcome, ExistentialOutcome::Witnessed { .. }),
            "{body}: {:?}",
            decided.outcome
        );
        let subjects = [held.subject(&package, both())];
        let request = ProductClosureRequest {
            subject: fsl_replay::CheckedProductSubject {
                subjects: subjects
                    .iter()
                    .map(|subject| {
                        fsl_replay::checked_subject(
                            &subject.simulation,
                            subject
                                .proof_bounds
                                .iter()
                                .map(FixtureCheckedCopy::fixture_copy)
                                .collect(),
                        )
                        .expect("native checked owner")
                    })
                    .collect(),
                claim: (clause)
                    .occurrence()
                    .expect("authored claim occurrence")
                    .clone(),
                position_limit: u64::MAX,
            },
        };
        let method = StateGraphMethod {
            limits: ModelCheckLimits::default(),
            max_depth: None,
            seed: run.seed,
            state_constraint: false,
        };
        // This independent malformed Witnessed fixture must fail binding validation
        // before its deliberately absent witness/certificate evidence is examined.
        let unadmitted = fsl_replay::ExistentialInstanceOutcome {
            certificate: None,
            instance: vec![("v".to_owned(), "m".to_owned())],
            outcome: ExistentialOutcome::Witnessed { lassos: Vec::new() },
            sampled: Vec::new(),
            walks_stopped: decided.walks_stopped,
            stats: decided.stats,
        };
        let settled = settle_existential(
            &request,
            decided,
            &method,
            &mut output_owner,
            &mut TestRoot::new().exec(),
        )
        .expect("the admitted instance settles");
        assert_eq!(settled.record.label(), ResultLabel::Proved, "{body}");
        assert!(matches!(
            settle_existential(
                &request,
                unadmitted,
                &method,
                &mut output_owner,
                &mut TestRoot::new().exec()
            ),
            Err(fsl_replay::ExistentialSettlementRefusal::InvalidInstance { instance })
                if instance.instance == [("v".to_owned(), "m".to_owned())]
                    && instance.certificate.is_none()
                    && matches!(instance.outcome, ExistentialOutcome::Witnessed { .. })
        ));
        assert_eq!(
            system
                .excluded_keys(
                    &ValueType::Reference(fixture_declared_type(clause.parameters()[0].object())),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("excluded keys"),
            ["m"]
        );
    }
}

/// FR-181-AC-8: the source item is proved at `l`, binding the admitted
/// `Lamp`, and a body false everywhere is refuted at `l`, never at the
/// unadmitted `k` that is listed first.
#[trace("TC-3219", "FR-181-AC-8")]
#[trace("TC-3219", "FR-628-AC-4")]
#[test]
fn the_source_item_binds_only_an_admitted_key() {
    for (name, body) in [("guard", GUARD), ("read", READ)] {
        let run = Pets::LAMP.analyze(
            &format!("hyper-admitted-source-{name}"),
            &exists("Thing", &always(body)),
            claim(),
            false,
        );
        let item = run.item(0);
        assert_eq!(label(&item), "proved", "{}", run.document());
        assert_eq!(run.exit, 0, "{}", run.document());
        assert_eq!(
            item["record"]["evidence"][0]["instance"],
            bound_v(thing_reference("l", "Lamp")),
            "{}",
            run.document()
        );
        assert!(
            !item.to_string().contains("\"identity\":\"m\""),
            "{}",
            run.document()
        );
    }
    let control = Pets {
        listed: &[("pets", &[("k", "Lamp"), ("l", "Lamp")])],
        ..Pets::LAMP
    };
    let run = control.analyze(
        "hyper-admitted-source-control",
        &exists("Thing", &always("(v != v)")),
        claim(),
        false,
    );
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{}", run.document());
    assert_eq!(run.exit, 10, "{}", run.document());
    assert_eq!(
        item["counterexample"]["instance"],
        bound_v(thing_reference("l", "Lamp")),
        "{}",
        run.document()
    );
    // The item-level binding is the evidence's, typed key and all.
    assert_eq!(
        item["record"]["instance"],
        bound_v(thing_reference("l", "Lamp")),
        "{}",
        run.document()
    );
}

/// FR-181-AC-9: the event-position form has the same one instance.
#[trace("TC-3219", "FR-181-AC-9")]
#[test]
fn the_event_position_item_has_the_same_instance() {
    for (name, body) in [("guard", GUARD), ("read", READ)] {
        let declaration = format!(
            "hyper H using ep over behaviours (v: M::Thing) \
             exists trace a of M {{ always [0, 0] holds({body} @ a) }}\n"
        );
        let run = Pets::LAMP.analyze(
            &format!("hyper-admitted-event-{name}"),
            &declaration,
            claim(),
            false,
        );
        assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
        assert!(
            !run.item(0).to_string().contains("\"identity\":\"m\""),
            "{}",
            run.document()
        );
    }
}

/// FR-181-AC-10: a package selection of an HP-5 clause with an object
/// parameter is not yet implemented, with no verdict and no instance.
#[trace("TC-3219", "FR-181-AC-10")]
#[test]
fn hp5_object_parameter_package_selection_returns_typed_unsupported() {
    for (name, body) in [("guard", GUARD), ("read", READ)] {
        let run = Pets::LAMP.analyze(
            &format!("hyper-admitted-package-hp5-{name}"),
            &exists("Thing", &always(body)),
            claim(),
            true,
        );
        let document = run.document();
        let item = run.item(0);
        assert_eq!(run.exit, 21, "{document}");
        assert_eq!(item["record"]["result"], "unsupported", "{document}");
        assert_eq!(
            item["record"]["diagnostic"]["code"], "unsupported_construct",
            "{document}"
        );
        assert_eq!(
            item["record"]["diagnostic"]["cause"], "not-yet-implemented",
            "{document}"
        );
        assert!(item["axes"]["truth"].is_null(), "{document}");
        assert!(!document.to_string().contains("\"instance\""), "{document}");
    }
}

/// FR-176-AC-6 and AC-7: a two-universal clause has the same instances, on
/// both routes.
#[trace("TC-3219", "FR-176-AC-6", "FR-176-AC-7")]
#[test]
fn a_two_universal_item_ranges_over_the_admitted_keys_alone() {
    for packaged in [false, true] {
        let run = Pets::LAMP.analyze(
            &format!("hyper-admitted-universal-{packaged}"),
            &universal("Thing", &always(GUARD)),
            claim(),
            packaged,
        );
        assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
        assert_eq!(run.exit, 0, "{}", run.document());
    }
}

/// FR-176-AC-7 and FR-125-AC-19: over two overlapping populations the
/// instances are `d` then `a`; the body that holds only of `P1`'s keys is
/// refuted at `a`, a `Switch`.
#[trace("TC-3219", "FR-125-AC-19", "FR-176-AC-7")]
#[test]
fn every_overlapping_population_gives_instances() {
    let in_p1 = "present(lookup<M::Thing>(M::P1, v) absent empty)";
    let either = "(present(lookup<M::Thing>(M::P1, v) absent empty) \
                  or present(lookup<M::Thing>(M::P2, v) absent empty))";
    for packaged in [false, true] {
        let run = Pets::TWO.analyze(
            &format!("hyper-two-populations-universal-{packaged}"),
            &universal("Thing", &always(in_p1)),
            claim(),
            packaged,
        );
        assert_eq!(label(&run.item(0)), "refuted", "{}", run.document());
        assert_eq!(run.exit, 10, "{}", run.document());
        assert_eq!(
            counterexample_keys(&run.item(0)),
            keys(&[("v", "a")]),
            "{}",
            run.document()
        );
    }
    let run = Pets::TWO.analyze(
        "hyper-two-populations-exists",
        &exists("Thing", &always(in_p1)),
        claim(),
        false,
    );
    assert_eq!(label(&run.item(0)), "refuted", "{}", run.document());
    assert_eq!(
        run.item(0)["counterexample"]["instance"],
        bound_v(thing_reference("a", "Switch")),
        "{}",
        run.document()
    );
    let run = Pets::TWO.analyze(
        "hyper-two-populations-either",
        &exists("Thing", &always(either)),
        claim(),
        false,
    );
    assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
}

/// The key identity each `witness` arm of a proved item's `evidence` array
/// binds `v` to, in array order.
fn witnessed_keys(item: &Json) -> Vec<String> {
    item["record"]["evidence"]
        .as_array()
        .unwrap_or_else(|| panic!("an evidence array: {item}"))
        .iter()
        .map(|arm| {
            assert_eq!(arm["arm"], "witness", "{item}");
            assert_eq!(arm["instance"]["type"], "instance", "{item}");
            assert_eq!(arm["instance"]["parameter"], "v", "{item}");
            assert!(
                arm["paths"]
                    .as_array()
                    .is_some_and(|paths| !paths.is_empty()),
                "{item}"
            );
            arm["instance"]["key"]["identity"]
                .as_str()
                .expect("a key identity")
                .to_owned()
        })
        .collect()
}

/// The run of `exists trace a of M { always holds(v.value @ a <= 3) }` over
/// the counters `held`, universe `listed`.
fn exists_up_to_three(name: &str, held: &[(&str, i64)], listed: &[&str]) -> Run {
    counter_analyze(
        name,
        &counter_exists(3),
        held,
        listed,
        json!({"claim": "H", "temporal": {"witness_samples": 0}}),
    )
}

/// FSpec TC-342 HF-24: `p` at 0 and `q` at 1 both stay at or below 3, so the
/// one item is `proved` and its `evidence` is one `witness` arm per instance,
/// `p`'s then `q`'s.
#[trace("TC-3219", "FSpec-TC-342", "FSpec-FR-396-AC-12")]
#[test]
fn a_proved_single_existential_item_writes_one_witness_arm_per_instance() {
    let run = exists_up_to_three("hyper-item-evidence", &[("p", 0), ("q", 1)], &["p", "q"]);
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{}", run.document());
    assert_eq!(run.exit, 0, "{}", run.document());
    assert_eq!(
        witnessed_keys(&item),
        [hex_key("p"), hex_key("q")],
        "{}",
        run.document()
    );
    assert!(item["counterexample"].is_null(), "{}", run.document());
}

/// FSpec TC-342 HF-25: a value of 4 is a trap. The item is `refuted` with
/// exactly one `counterexample`, that of the first refuted instance, and no
/// `evidence` array.
#[trace("TC-3219", "FSpec-TC-342", "FSpec-FR-396-AC-13")]
#[test]
fn a_refuted_single_existential_item_writes_one_counterexample_and_no_evidence() {
    for (name, held, refuted) in [
        ("later", [("p", 0), ("q", 4)], "q"),
        ("both", [("p", 4), ("q", 4)], "p"),
    ] {
        let run = exists_up_to_three(
            &format!("hyper-item-evidence-refuted-{name}"),
            &held,
            &["p", "q"],
        );
        let item = run.item(0);
        assert_eq!(label(&item), "refuted", "{}", run.document());
        assert_eq!(run.exit, 10, "{}", run.document());
        assert_eq!(item["counterexample"]["arm"], "trap", "{item}");
        assert_eq!(
            item["counterexample"]["instance"]["parameter"], "v",
            "{item}"
        );
        assert_eq!(
            item["counterexample"]["instance"]["key"]["identity"],
            hex_key(refuted),
            "{item}"
        );
        assert!(item["record"]["evidence"].is_null(), "{item}");
    }
}

/// FSpec TC-342 HF-26: a clause with no instance is `inconclusive`,
/// `no-instance`, with no `evidence` array.
#[trace("TC-3219", "FSpec-TC-342", "FSpec-FR-396-AC-14")]
#[test]
fn a_single_existential_item_with_no_instance_writes_no_evidence() {
    let run = exists_up_to_three("hyper-item-evidence-no-instance", &[], &["r"]);
    let item = run.item(0);
    assert_eq!(label(&item), "inconclusive", "{}", run.document());
    assert_eq!(
        item["record"]["cause"]["kind"],
        "no-instance",
        "{}",
        run.document()
    );
    assert!(item["record"]["evidence"].is_null(), "{}", run.document());
}

/// FR-172-AC-11 and FR-176-AC-7: an object type no population overlaps checks
/// and gives no instance, on both routes.
#[trace("TC-3219", "FR-172-AC-11", "FR-176-AC-7")]
#[test]
fn a_parameter_with_no_overlapping_population_settles_no_instance() {
    for (name, declaration, packaged) in [
        ("exists", exists("Other", &always(READ)), false),
        ("universal", universal("Other", &always(READ)), false),
        ("package", universal("Other", &always(READ)), true),
    ] {
        let run = Pets::LAMP.analyze(
            &format!("hyper-no-population-{name}"),
            &declaration,
            claim(),
            packaged,
        );
        let item = run.item(0);
        assert_eq!(label(&item), "inconclusive", "{}", run.document());
        assert_eq!(
            item["record"]["cause"]["kind"],
            "no-instance",
            "{}",
            run.document()
        );
    }
}

/// FR-125-AC-21: the instancing outcomes of both forms, none a fault.
#[trace("TC-3219", "FR-125-AC-21", "FR-181-AC-11")]
#[test]
fn the_instancing_outcomes_are_never_a_fault() {
    let unadmitted = Pets {
        populations: &[("pets", &["Thing"])],
        held: &[("pets", &[])],
        listed: &[("pets", &[("m", "Lamp")])],
    };
    for (name, declaration) in [
        ("exists", exists("Thing", &always(READ))),
        ("universal", universal("Thing", &always(READ))),
    ] {
        let run = unadmitted.analyze(
            &format!("hyper-only-unadmitted-{name}"),
            &declaration,
            claim(),
            false,
        );
        let item = run.item(0);
        assert_eq!(label(&item), "inconclusive", "{}", run.document());
        assert_eq!(
            item["record"]["cause"]["kind"],
            "no-instance",
            "{}",
            run.document()
        );
    }
}

/// FR-125-AC-22: with two parameters the first varies slowest, so the first
/// violating pair is `(l, k)`.
#[trace("TC-3219", "FR-125-AC-22")]
#[test]
fn the_first_parameter_varies_slowest() {
    let pair = Pets {
        populations: &[("pets", &["Thing"])],
        held: &[("pets", &[("l", "Lamp"), ("k", "Lamp")])],
        listed: &[("pets", &[("l", "Lamp"), ("k", "Lamp")])],
    };
    let declaration = "hyper H using t0 over behaviours (v: M::Thing, w: M::Thing) \
        forall trace a of M forall trace b of M { always holds((v = w) @ a) }\n";
    let run = pair.analyze("hyper-two-parameters", declaration, claim(), false);
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{}", run.document());
    assert_eq!(item["counterexample"]["trace_position"], "0", "{item}");
    assert_eq!(
        counterexample_keys(&item),
        keys(&[("v", "l"), ("w", "k")]),
        "{}",
        run.document()
    );
}

/// The `Counter` of FR-176-AC-8: `value: Int[0, 5]`, `inc` adding one while
/// below 3 and `idle` always enabled, from one initial state `held`, over the
/// universe `listed`.
fn counter_analyze(
    name: &str,
    declaration: &str,
    held: &[(&str, i64)],
    listed: &[&str],
    item: Json,
) -> Run {
    ranged_counter_analyze(name, declaration, held, listed, item, true)
}

/// A `native-analyze/1` request over the receiver-framed Counter with `value`
/// in `Int[0, 5]` and `inc` enabled below 3; `idle` adds an always enabled
/// operation that changes nothing.
fn ranged_counter_analyze(
    name: &str,
    declaration: &str,
    held: &[(&str, i64)],
    listed: &[&str],
    item: Json,
    idle: bool,
) -> Run {
    let mut model: Json =
        serde_json::from_slice(&crate::analyze_reach_rulings::receiver_framed_document())
            .expect("counter JSON");
    let types = model["types"].as_array_mut().expect("types");
    types[0]["constraints"][1]["operands"]["value"] = json!("5");
    if idle {
        let operations = types[1]["operations"].as_array_mut().expect("operations");
        let mut stay = operations[0].clone();
        stay["identity"] = json!("ix://test/counter/Counter/idle");
        stay["name"] = json!("idle");
        stay["frame"] = json!({"modifies": [], "creates": [], "deletes": []});
        operations.push(stay);
    }
    let universe: Vec<(&str, i64)> = listed.iter().map(|key| (*key, 0)).collect();
    let universe = String::from_utf8(counter_snapshot(&universe))
        .expect("snapshot text")
        .replace("\"identity\":\"start\"", "\"identity\":\"u0\"")
        .into_bytes();
    let unit = unit_text_in(
        crate::counter::PACKAGE,
        &format!("{}{declaration}", crate::counter::CONTRACT),
    );
    let workspace = Workspace::new(name);
    analyze(&request_over(
        &workspace,
        &unit,
        model.to_string().as_bytes(),
        &[counter_snapshot(held), universe],
        json!({
            "invocation": noop_invocation(name),
            "items": [item],
            "subject": {
                "initial_states": [{"authority": "test", "identity": "start"}],
                "universes": [{"authority": "test", "identity": "u0"}],
                "proof_bounds": []
            }
        }),
    ))
}

fn counter_universal(bound: u8) -> String {
    format!(
        "hyper H using t0 over behaviours (v: M::Counter) \
         forall trace a of M forall trace b of M {{ always holds((v.value <= {bound}) @ a) }}\n"
    )
}

fn counter_exists(bound: u8) -> String {
    format!(
        "hyper H using t0 over behaviours (v: M::Counter) \
         exists trace a of M {{ always holds((v.value <= {bound}) @ a) }}\n"
    )
}

/// FR-176-AC-8: the first refuted instance in order decides the item, whether
/// or not a later one is refuted at a shorter position, and an earlier
/// instance stopped at its bound does not drop it.
#[trace("TC-3219", "FR-176-AC-8")]
#[test]
fn a_universal_item_takes_the_first_refuted_instance() {
    let run = counter_analyze(
        "hyper-first-refuted",
        &counter_universal(1),
        &[("p", 0), ("q", 2)],
        &["p", "q"],
        claim(),
    );
    assert_eq!(label(&run.item(0)), "refuted", "{}", run.document());
    assert_eq!(
        counterexample_keys(&run.item(0)),
        keys(&[("v", "p")]),
        "{}",
        run.document()
    );
    let run = counter_analyze(
        "hyper-refuted-after-bound",
        &counter_universal(3),
        &[("p", 0), ("q", 4)],
        &["p", "q"],
        json!({"claim": "H", "temporal": {"max_depth": 1}}),
    );
    assert_eq!(label(&run.item(0)), "refuted", "{}", run.document());
    assert_eq!(
        counterexample_keys(&run.item(0)),
        keys(&[("v", "q")]),
        "{}",
        run.document()
    );
}

/// FR-181-AC-11: `p` is not decided within the bound and `q` is trapped, so
/// the item is refuted at `q`; with `p` alone it is inconclusive, and with no
/// instance it is inconclusive `no-instance`.
#[trace("TC-3219", "FR-181-AC-11")]
#[test]
fn a_single_existential_item_takes_the_refuted_instance_past_an_undecided_one() {
    let item = || json!({"claim": "H", "temporal": {"max_depth": 1, "witness_samples": 0}});
    let run = ranged_counter_analyze(
        "hyper-exists-refuted-later",
        &counter_exists(3),
        &[("p", 0), ("q", 4)],
        &["p", "q"],
        item(),
        false,
    );
    assert_eq!(label(&run.item(0)), "refuted", "{}", run.document());
    assert_eq!(run.exit, 10, "{}", run.document());
    assert_eq!(
        run.item(0)["counterexample"]["instance"]["key"]["identity"],
        hex_key("q"),
        "{}",
        run.document()
    );
    let run = ranged_counter_analyze(
        "hyper-exists-undecided",
        &counter_exists(3),
        &[("p", 0)],
        &["p"],
        item(),
        false,
    );
    assert_eq!(label(&run.item(0)), "inconclusive", "{}", run.document());
    assert_eq!(
        run.item(0)["record"]["cause"]["kind"],
        "bound-reached",
        "{}",
        run.document()
    );
    let run = ranged_counter_analyze(
        "hyper-exists-no-instance",
        &counter_exists(3),
        &[],
        &["r"],
        item(),
        false,
    );
    assert_eq!(label(&run.item(0)), "inconclusive", "{}", run.document());
    assert_eq!(
        run.item(0)["record"]["cause"]["kind"],
        "no-instance",
        "{}",
        run.document()
    );
}

/// `declaration` over the `test/things` document of `held`, checked and
/// linked.
fn checked(held: &World, declaration: &str) -> CheckedPackage {
    let graph = declarations_in(PACKAGE, &held.documents.document, declaration)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{declaration}: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// The engine's run of the two-universal clause of `package` over `held`.
fn run_universal(
    held: &World,
    package: &CheckedPackage,
    listed: &[(&str, &[&str])],
) -> Result<HyperOutcome, ModelCheckRefusal> {
    run_universal_under(held, package, listed, ModelCheckLimits::default())
}

fn run_universal_under(
    held: &World,
    package: &CheckedPackage,
    listed: &[(&str, &[&str])],
    limits: ModelCheckLimits,
) -> Result<HyperOutcome, ModelCheckRefusal> {
    let [clause] = package.checked().hyper_clauses() else {
        panic!("one hyper clause");
    };
    let subject = || held.subject(package, universes(listed));
    let system = ModelSystem::new(
        subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .map_err(|failure| ModelCheckRefusal::Admission(Box::new(failure)))?;
    let evaluator_clause = clause;
    let letters = CheckedHyperLetters::new(
        package,
        &evaluator_clause,
        vec![&system, &system],
        &crate::route::TestRoot::new().exec(),
    )
    .expect("letters");
    let matcher = CheckedStepMatch::new(package, &evaluator_clause);
    check_hyper(
        HyperCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            clause,
            evaluator_clause: &evaluator_clause,
            subjects: vec![subject()],
            letters: &letters,
            matcher: &matcher,
            limits,
            reductions: Default::default(),
            retained: None,
            max_depth: None,
        },
        &mut TestRoot::new().exec(),
    )
}

/// The engine's run of the single-existential clause of `package` over
/// `held`.
fn run_single(
    held: &World,
    package: &CheckedPackage,
    listed: &[(&str, &[&str])],
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<SingleExistentialRun, ModelCheckRefusal> {
    let [clause] = package.checked().hyper_clauses() else {
        panic!("one hyper clause");
    };
    let subject = || held.subject(package, universes(listed));
    let system = ModelSystem::new(
        subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .map_err(|failure| ModelCheckRefusal::Admission(Box::new(failure)))?;
    let evaluator_clause = clause;
    let letters = CheckedHyperLetters::new(
        package,
        &evaluator_clause,
        vec![&system],
        &crate::route::TestRoot::new().exec(),
    )
    .expect("letters");
    check_single_existential(
        SingleExistentialRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            clause,
            evaluator_clause: &evaluator_clause,
            subject: subject(),
            letters: &letters,
            limits: ModelCheckLimits::default(),
            max_depth: None,
            seed: None,
        },
        output_owner,
        &mut TestRoot::new().exec(),
    )
}

/// FR-176-AC-6: the engine holds with a certificate for the instance `l` and
/// none for `m`.
#[trace("TC-3219", "FR-176-AC-6")]
#[test]
fn a_two_universal_run_certifies_the_admitted_instance_alone() {
    let held = Pets::LAMP.initial();
    let package = checked(&held, &universal("Thing", &always(GUARD)));
    let outcome =
        run_universal(&held, &package, &[("pets", &["l", "m"])]).expect("the run is not refused");
    let HyperOutcome::Holds { certificates, .. } = outcome else {
        panic!("the guard holds of the admitted key: {outcome:?}");
    };
    let certified: Vec<_> = certificates
        .iter()
        .map(|certificate| certificate.instance.clone())
        .collect();
    assert_eq!(certified, [[("v".to_owned(), "l".to_owned())].to_vec()]);
}

/// A certificate member's property key: the automaton state key, or for a
/// forall-exists member that of its one witness.
fn property_key_of(member: &Json) -> String {
    let written = match member.get("witness_set") {
        Some(set) => {
            let [witness] = set.as_array().expect("a witness set").as_slice() else {
                panic!("one witness member: {member}");
            };
            &witness["automaton_state"]
        }
        None => &member["automaton_state"],
    };
    written.as_str().expect("an automaton state key").to_owned()
}

/// The members of `certificate`'s product closure, as written, once the
/// checker has derived its own keys and accepted them.
fn accepted_members(
    clause: &CheckedHyperClause,
    subject: ModelSubject<'_>,
    certificate: &ProductClosureCertificate,
) -> Vec<Json> {
    let subjects = [subject];
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let checked = fsl_replay::check_product_closure(
        &ProductClosureRequest {
            subject: fsl_replay::CheckedProductSubject {
                subjects: subjects
                    .iter()
                    .map(|subject| {
                        fsl_replay::checked_subject(
                            &subject.simulation,
                            subject
                                .proof_bounds
                                .iter()
                                .map(FixtureCheckedCopy::fixture_copy)
                                .collect(),
                        )
                        .expect("native checked owner")
                    })
                    .collect(),
                claim: (clause)
                    .occurrence()
                    .expect("authored claim occurrence")
                    .clone(),
                position_limit: u64::MAX,
            },
        },
        certificate,
        &ModelCheckLimits::default(),
        &mut exec,
    );
    assert!(matches!(checked, Ok(ProductClosureCheck::Accepted)));
    let ProductClosure::Product(members) = &certificate.closure else {
        panic!("a product closure: {:?}", certificate.closure);
    };
    members
        .iter()
        .map(|member| serde_json::to_value(member).expect("a member key"))
        .collect()
}

/// Assert `members` are `count` distinct members over exactly `automaton`
/// distinct automaton states.
fn assert_distinct(members: &[Json], count: usize, automaton: usize) {
    assert_eq!(members.len(), count, "{members:?}");
    let distinct: BTreeSet<String> = members.iter().map(Json::to_string).collect();
    assert_eq!(distinct.len(), count, "{members:?}");
    let states: BTreeSet<String> = members.iter().map(property_key_of).collect();
    assert_eq!(states.len(), automaton, "{members:?}");
}

/// The certificate of the one instance of a holding HP-2, HP-3 or HP-6 run.
fn held_certificate(outcome: HyperOutcome) -> ProductClosureCertificate {
    let HyperOutcome::Holds { certificates, .. } = outcome else {
        panic!("the body holds: {outcome:?}");
    };
    let [certificate] = certificates.as_slice() else {
        panic!("one instance: {certificates:?}");
    };
    certificate.clone()
}

/// `p` over positions 0, 1 and 2, true of every lamp: the automaton is in a
/// different state after each, so a rebuilt state keyed with the wrong one
/// is not the member the checker derives (FR-163).
const WINDOW: &str = "always [0, 2] holds((v = v) @ a)";

/// The members of `certificate` over the one lamp `l`, which only stutters,
/// once the checker has accepted them: three, one per automaton state of
/// [`WINDOW`], over one and the same component state.
fn lamp_members(
    held: &World,
    package: &CheckedPackage,
    certificate: &ProductClosureCertificate,
) -> Vec<Json> {
    let [clause] = package.checked().hyper_clauses() else {
        panic!("one hyper clause");
    };
    let subject = held.subject(package, universes(&[("pets", &["l", "m"])]));
    let members = accepted_members(clause, subject, certificate);
    assert_distinct(&members, 3, 3);
    let components: BTreeSet<String> = members
        .iter()
        .map(|member| member["states"].to_string())
        .collect();
    assert_eq!(components.len(), 1, "{members:?}");
    members
}

/// FR-163: a certificate member's key is the component state keys with the
/// automaton state key, and the engine writes it from a state it rebuilt
/// after releasing it. The two-universal product pairs the lamp state with
/// itself.
#[trace("TC-645", "FR-163-AC-1")]
#[test]
fn a_two_universal_certificate_member_of_a_released_state_keeps_its_key() {
    let held = Pets::LAMP.initial();
    let package = checked(&held, &universal("Thing", WINDOW));
    let outcome =
        run_universal(&held, &package, &[("pets", &["l", "m"])]).expect("the run is not refused");
    for member in lamp_members(&held, &package, &held_certificate(outcome)) {
        assert_eq!(member["states"][0], member["states"][1], "{member}");
        assert_eq!(member["states"].as_array().map(Vec::len), Some(2));
        assert!(member.get("witness_set").is_none(), "{member}");
    }
}

/// As the two-universal case, for forall-exists: one universal component and
/// a witness set of one member over the same lamp state.
#[trace("TC-645", "FR-163-AC-1")]
#[test]
fn a_forall_exists_certificate_member_of_a_released_state_keeps_its_key() {
    let held = Pets::LAMP.initial();
    let declaration = format!(
        "hyper H using t0 over behaviours (v: M::Thing) \
         forall trace a of M exists trace b of M {{ {WINDOW} }}\n"
    );
    let package = checked(&held, &declaration);
    let outcome =
        run_universal(&held, &package, &[("pets", &["l", "m"])]).expect("the run is not refused");
    for member in lamp_members(&held, &package, &held_certificate(outcome)) {
        assert_eq!(member["states"].as_array().map(Vec::len), Some(1));
        assert_eq!(
            member["witness_set"][0]["states"], member["states"],
            "{member}"
        );
    }
}

/// As the two-universal case, for the single-existential form: the one lamp
/// component.
#[trace("TC-645", "FR-163-AC-1")]
#[test]
fn a_single_existential_certificate_member_of_a_released_state_keeps_its_key() {
    let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);

    let held = Pets::LAMP.initial();
    let package = checked(&held, &exists("Thing", WINDOW));
    let run = run_single(&held, &package, &[("pets", &["l", "m"])], &mut output_owner)
        .expect("the run is not refused");
    let [decided] = run.instances.as_slice() else {
        panic!("one instance: {}", run.instances.len());
    };
    let certificate = decided.certificate.as_ref().expect("a certificate");
    for member in lamp_members(&held, &package, certificate) {
        assert_eq!(member["states"].as_array().map(Vec::len), Some(1));
        assert!(member.get("witness_set").is_none(), "{member}");
    }
}

/// The projected (HP-6) product, over ADR-023 section 13's vault started at
/// `(h, l, busy) = (0, 0, 0)`: `mix` is never enabled and each joint `step`
/// of equal input `i` sets both `l` to `i`. The window's automaton is in a
/// different state after positions 0, 1 and 2: the members are the initial
/// `l = 0` after position 0, and `l = 0` and `l = 1` after each of positions
/// 1 and 2.
#[trace("TC-645", "FR-163-AC-1")]
#[test]
fn a_projected_certificate_member_of_a_released_state_keeps_its_key() {
    let world = VaultWorld::busy(
        Vault::Busy,
        &[(0, 0, 0)],
        "hyper NonInterference using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V align skip { V::Vault::mix } \
         match { (if present(a.step.Vault::step.i) and present(b.step.Vault::step.i) \
         then value(a.step.Vault::step.i) = value(b.step.Vault::step.i) else true) } \
         { always [0, 2] holds(v.l @ a = v.l @ b) }",
    );
    let outcome = world
        .run(ModelCheckLimits::default(), &Cancel::new())
        .expect("the run is not refused");
    let members = accepted_members(
        &world.extra.clause,
        world.subject(),
        &held_certificate(outcome),
    );
    assert_distinct(&members, 5, 3);
    for member in &members {
        assert_eq!(member["states"][0], member["states"][1], "{member}");
        assert!(member.get("witness_set").is_none(), "{member}");
    }
    let vaults: BTreeSet<String> = members
        .iter()
        .map(|member| member["states"].to_string())
        .collect();
    assert_eq!(vaults.len(), 2, "{members:?}");
}

/// FR-125-AC-21: the instancing outcomes the engine reports for both forms
/// before it explores, none a fault; the two-key types refuse at admission,
/// which both forms pass through.
#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn the_engine_reports_each_instancing_outcome_for_both_forms() {
    let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);

    let one = Pets::LAMP.initial();
    let single = checked(&one, &exists("Thing", &always(READ)));
    let pair = checked(&one, &universal("Thing", &always(READ)));
    let listed: &[(&str, &[&str])] = &[("pets", &["l"])];

    for refusal in [
        run_single(&one, &single, &[], &mut output_owner).map(|_| ()),
        run_universal(&one, &pair, &[]).map(|_| ()),
    ] {
        let Err(ModelCheckRefusal::RequiresBound(bound)) = refusal else {
            panic!("`pets` has no universe: {refusal:?}");
        };
        assert!(format!("{bound:?}").contains("pets"), "{bound:?}");
    }

    let mut empty = Pets::LAMP.initial();
    empty.initial.clear();
    let run = run_single(&empty, &single, listed, &mut output_owner).expect("not a fault");
    assert!(run.instances.is_empty(), "{:?}", run.instances.len());
    assert!(matches!(
        run_universal(&empty, &pair, listed).expect("not a fault"),
        HyperOutcome::Undecided {
            cause: UndecidedCause::NoInitialState,
            ..
        }
    ));

    let unadmitted = world(&[("pets", &["Thing"])], &[("pets", &[])]);
    let run = run_single(&unadmitted, &single, &[("pets", &["m"])], &mut output_owner)
        .expect("not a fault");
    assert!(run.instances.is_empty(), "{:?}", run.instances.len());
    assert!(matches!(
        run_universal(&unadmitted, &pair, &[("pets", &["m"])]).expect("not a fault"),
        HyperOutcome::Undecided {
            cause: UndecidedCause::NoInstance,
            ..
        }
    ));

    let two = world(
        Pets::TWO.populations,
        &[("P1", &[("l", "Lamp")]), ("P2", &[("l", "Switch")])],
    );
    let package = checked(&two, &exists("Thing", &always(READ)));
    let refusal = run_single(
        &two,
        &package,
        &[("P1", &["l"]), ("P2", &["l"])],
        &mut output_owner,
    )
    .expect_err("one key has two types");
    let ModelCheckRefusal::Admission(failure) = refusal else {
        panic!("an admission refusal: {refusal:?}");
    };
    let AdmissionFailure::Refused(record) = *failure else {
        panic!("a typed refusal: {failure:?}");
    };
    assert_eq!(record.catalog.code(), Code::InvalidRuntimeInput.as_str());
    assert_eq!(record.catalog.cause(), "conflicting-identity");
}

/// FR-125-AC-21's last case: over two aliases, one parameter has an admitted
/// key and the other none.
#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn a_parameter_of_a_second_alias_with_no_admitted_key_gives_no_instance() {
    let world = crate::hyper_world::World::with_second_vaults(
        crate::hyper_world::Vault::Secure,
        &[("saving", (0, 1))],
        &[],
        "hyper Saves using inf over behaviours (v: V::Vault, w: N::Vault) \
         forall trace s of V forall trace n of N { always holds(v.l @ s <= w.l @ n) }",
    );
    assert!(matches!(
        world
            .run_selecting(Reductions::default())
            .expect("not a fault"),
        HyperOutcome::Undecided {
            cause: UndecidedCause::NoInstance,
            ..
        }
    ));
}

/// FR-172-AC-10: two populations overlap `Thing`, and the checked parameter
/// holds both; a population of an unrelated type is not among them.
#[trace("TC-3219", "FR-172-AC-10")]
#[test]
fn a_parameter_holds_every_overlapping_population() {
    let held = world(
        &[("P1", &["Lamp"]), ("P2", &["Switch"]), ("Q", &["Other"])],
        &[],
    );
    let package = checked(
        &held,
        "hyper H using t0 over behaviours (v: M::Thing, l: M::Lamp, s: M::Switch) \
         exists trace a of M { always holds((v = v) @ a) }\n",
    );
    let [clause] = package.checked().hyper_clauses() else {
        panic!("one hyper clause");
    };
    let [thing, lamp, switch] = clause.parameters() else {
        panic!("three parameters");
    };
    let populations = package.checker_record().hyper_clause_facts()[0].parameter_populations(0);
    let members: BTreeSet<_> = populations
        .iter()
        .map(|population| population.object())
        .collect();
    assert_eq!(populations.len(), 2);
    assert_eq!(
        members,
        BTreeSet::from([
            fixture_declared_type(lamp.object()),
            fixture_declared_type(switch.object())
        ])
    );
}

/// FR-125-AC-14's subject as AC-20 reads it: `inc` disabled and `make`,
/// which creates a `Counter`.
fn counter_with_make() -> Vec<u8> {
    let mut model: Json =
        serde_json::from_slice(&crate::counter::document(false)).expect("counter JSON");
    let operations = model["types"][1]["operations"]
        .as_array_mut()
        .expect("operations");
    let mut make = operations[0].clone();
    make["identity"] = json!("ix://test/counter/Counter/make");
    make["name"] = json!("make");
    make["frame"] = json!({
        "modifies": [], "creates": ["ix://test/counter/Counter"], "deletes": []
    });
    operations.push(make);
    model.to_string().into_bytes()
}

const MAKE_UNIT: &str = "pre Disabled using v on M::Counter::inc { false }\n";

/// FR-125-AC-20: a key only an operation creates is never an instance; the
/// instances are `c` and `d`, each witnessed, and both forms are proved.
#[trace("TC-3219", "FR-125-AC-20")]
#[test]
fn a_key_only_an_operation_creates_is_no_hyper_instance() {
    let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);

    let document = counter_with_make();
    let existential = "hyper H using t0 over behaviours (v: M::Counter) \
        exists trace a of M { always holds((v.value = 0) @ a) }\n";
    let universal = "hyper H using t0 over behaviours (v: M::Counter) \
        forall trace a of M { always holds(v.value @ a = 0) }\n";
    for (name, declaration) in [("exists", existential), ("universal", universal)] {
        let universe = String::from_utf8(counter_snapshot(&[("c", 0), ("d", 0), ("z", 0)]))
            .expect("snapshot text")
            .replace("\"identity\":\"start\"", "\"identity\":\"u0\"")
            .into_bytes();
        let unit = unit_text_in(
            crate::counter::PACKAGE,
            &format!("{MAKE_UNIT}{TERMINAL}{declaration}"),
        );
        let workspace = Workspace::new(&format!("hyper-created-key-{name}"));
        let run = analyze(&request_over(
            &workspace,
            &unit,
            &document,
            &[counter_snapshot(&[("c", 0), ("d", 0)]), universe],
            json!({
                "invocation": noop_invocation(&format!("hyper-created-key-{name}")),
                "items": [claim()],
                "subject": {
                    "initial_states": [{"authority": "test", "identity": "start"}],
                    "universes": [{"authority": "test", "identity": "u0"}],
                    "proof_bounds": []
                }
            }),
        ));
        assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
        assert_eq!(run.exit, 0, "{}", run.document());
    }

    let package = crate::counter::package(&document, &format!("{MAKE_UNIT}{existential}"));
    let mut documents = ModelDocuments::new(document);
    let start = documents.start("start", &[("c", 0), ("d", 0)]);
    let [clause] = package.checked().hyper_clauses() else {
        panic!("one hyper clause");
    };
    let subject =
        || crate::counter::subject(&package, &documents, vec![start.clone()], &["c", "d", "z"]);
    let system = ModelSystem::new(
        subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let evaluator_clause = clause;
    let letters = CheckedHyperLetters::new(
        &package,
        &evaluator_clause,
        vec![&system],
        &crate::route::TestRoot::new().exec(),
    )
    .expect("letters");
    let evaluator_clause = clause;
    let run = check_single_existential(
        SingleExistentialRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            clause,
            evaluator_clause: &evaluator_clause,
            subject: subject(),
            letters: &letters,
            limits: ModelCheckLimits::default(),
            max_depth: None,
            seed: None,
        },
        &mut output_owner,
        &mut TestRoot::new().exec(),
    )
    .expect("the run is not refused");
    let witnessed: Vec<_> = run
        .instances
        .iter()
        .map(|decided| {
            assert!(
                matches!(decided.outcome, ExistentialOutcome::Witnessed { .. }),
                "{:?}",
                decided.outcome
            );
            decided.instance[0].1.as_str()
        })
        .collect();
    assert_eq!(witnessed, ["c", "d"]);
}

/// FR-125-AC-21 through `native-analyze/1`: a subject with an empty `initial`
/// list reports `no-initial-state`, never `no-instance`, on both forms.
#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn an_empty_initial_list_reports_no_initial_state() {
    let held = Pets::LAMP.initial();
    let universe = String::from_utf8(
        held.documents
            .snapshots
            .values()
            .next()
            .expect("one snapshot")
            .clone(),
    )
    .expect("snapshot text")
    .replace("\"identity\":\"s0\"", "\"identity\":\"u0\"")
    .into_bytes();
    for (name, declaration) in [
        ("exists", exists("Thing", &always(READ))),
        ("universal", universal("Thing", &always(READ))),
    ] {
        let workspace = Workspace::new(&format!("hyper-empty-initial-{name}"));
        let run = analyze(&request_over(
            &workspace,
            &unit_text_in(PACKAGE, &format!("{TERMINAL}{declaration}")),
            &held.documents.document,
            std::slice::from_ref(&universe),
            json!({
                "invocation": noop_invocation(&format!("hyper-empty-initial-{name}")),
                "items": [claim()],
                "subject": {
                    "initial_states": [],
                    "universes": [{"authority": "test", "identity": "u0"}],
                    "proof_bounds": []
                }
            }),
        ));
        let item = run.item(0);
        assert_eq!(label(&item), "inconclusive", "{}", run.document());
        assert_eq!(
            item["record"]["cause"]["kind"],
            "no-initial-state",
            "{}",
            run.document()
        );
    }
}

/// A temporal item over several instances reports the first refuted one in
/// the instance order, which follows the universe list and not key order.
#[trace("TC-3219", "FR-621-AC-9", "FR-621-AC-23")]
#[test]
fn a_temporal_item_reports_the_first_refuted_instance_in_universe_order() {
    let clause = "temporal Q using t0 over (c: M::Counter) clock \"model-steps\" on origin \
        { always holds(c.value >= 1) }\n";
    for (name, held, listed) in [
        (
            "first-refuted",
            &[("a", 1), ("b", 0), ("d", 0)][..],
            &["a", "b", "d"][..],
        ),
        ("universe-order", &[("a", 0), ("b", 0)][..], &["b", "a"][..]),
    ] {
        let run = counter_analyze(
            &format!("temporal-{name}"),
            clause,
            held,
            listed,
            json!({"claim": "Q"}),
        );
        let item = run.item(0);
        assert_eq!(label(&item), "refuted", "{}", run.document());
        assert_eq!(
            item["counterexample"]["over_binding"]["identity"],
            // FSpec FR-181: the UTF-8 byte of the object identity "b".
            "62",
            "{}",
            run.document()
        );
    }
}

/// FR-181-AC-12: a source counterexample for two object parameters carries
/// both bindings in FR-393's declaration-ordered instance list.
#[trace("TC-3219", "FR-181-AC-12")]
#[test]
fn a_two_parameter_hp5_item_reports_its_refuting_tuple() {
    let pair = Pets {
        populations: &[("pets", &["Thing"])],
        held: &[("pets", &[("l", "Lamp"), ("k", "Lamp")])],
        listed: &[("pets", &[("l", "Lamp"), ("k", "Lamp")])],
    };
    let declaration = "hyper H using t0 over behaviours (v: M::Thing, w: M::Thing) \
        exists trace a of M { always holds((v = w) @ a) }\n";
    let run = pair.analyze("hyper-two-parameters-exists", declaration, claim(), false);
    let text = run.document().to_string();
    assert_eq!(run.exit, 10, "{text}");
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{text}");
    assert_eq!(item["record"]["result"], "refuted", "{text}");
    assert_eq!(
        item["counterexample"]["instance"],
        json!([
            {"parameter": "v", "key": thing_reference("l", "Lamp")},
            {"parameter": "w", "key": thing_reference("k", "Lamp")},
        ]),
        "{text}"
    );

    let proved_declaration = "hyper H using t0 over behaviours (v: M::Thing, w: M::Thing) \
        exists trace a of M { always holds((v = v) @ a) }\n";
    let proved = pair.analyze(
        "hyper-two-parameters-proved",
        proved_declaration,
        claim(),
        false,
    );
    let proved_text = proved.document().to_string();
    assert_eq!(proved.exit, 0, "{proved_text}");
    let proved_item = proved.item(0);
    assert_eq!(label(&proved_item), "proved", "{proved_text}");
    let evidence = proved_item["record"]["evidence"]
        .as_array()
        .unwrap_or_else(|| panic!("an evidence array: {proved_text}"));
    assert_eq!(evidence.len(), 4, "{proved_text}");
    for (witness, (v, w)) in evidence
        .iter()
        .zip([("l", "l"), ("l", "k"), ("k", "l"), ("k", "k")])
    {
        assert_eq!(witness["arm"], "witness", "{proved_text}");
        assert_eq!(
            witness["instance"],
            json!([
                {"parameter": "v", "key": thing_reference(v, "Lamp")},
                {"parameter": "w", "key": thing_reference(w, "Lamp")},
            ]),
            "{proved_text}"
        );
    }
}

/// The `Counter` of FR-176-AC-8 from `p` at 0 and `q` at 2, with `idle`
/// always enabled.
fn counter_with_idle(claim: &str) -> crate::graph_world::World {
    use crate::graph_world::{Field, Model, Operation};
    let model = Model {
        package: "test/counter",
        alias: "M",
        object: "Counter",
        population: "counters",
        symmetric: false,
        fields: vec![Field {
            name: "value",
            range: Some((0, 5)),
        }],
        operations: vec![
            Operation {
                name: "inc",
                modifies: &["value"],
            },
            Operation {
                name: "idle",
                modifies: &[],
            },
        ],
    };
    crate::graph_world::World::with_profiles(
        model,
        "profile t0 = \"filament.temporal.infinite-trace/v1\";\n",
        &format!("{}{claim}", crate::counter::CONTRACT),
        &[&[("p", &[("value", 0)]), ("q", &[("value", 2)])]],
    )
}

/// FR-621-AC-26, the universal half: `p` is violated at position 2 and `q` at
/// position 0. With `p`'s counterexample replaced by the lasso that takes
/// `idle` at every step, on which `p` stays at 0, the item is
/// `replay-parity`, not refuted by `q`.
#[trace("TC-3219", "FR-621-AC-26")]
#[test]
fn a_universal_counterexample_that_does_not_replay_is_not_displaced_by_a_later_instance() {
    let world = counter_with_idle(&counter_universal(1));
    let [clause] = world.package.checked().hyper_clauses() else {
        panic!("one hyper clause");
    };
    let subject = || world.subject(&["p", "q"]);
    let system = ModelSystem::new(
        subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admitted");
    let evaluator_clause = clause;
    let letters = CheckedHyperLetters::new(
        &world.package,
        &evaluator_clause,
        vec![&system, &system],
        &crate::route::TestRoot::new().exec(),
    )
    .expect("letters");
    let matcher = CheckedStepMatch::new(&world.package, &evaluator_clause);
    let limits = ModelCheckLimits::default();
    let cancel = Cancel::new();
    let mut outcome = check_hyper(
        HyperCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            clause,
            evaluator_clause: &evaluator_clause,
            subjects: vec![subject()],
            letters: &letters,
            matcher: &matcher,
            limits,
            reductions: Default::default(),
            retained: None,
            max_depth: None,
        },
        &mut TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("the run is not refused");
    let HyperOutcome::Violated { counterexample, .. } = &mut outcome else {
        panic!("a violation: {outcome:?}");
    };
    assert_eq!(counterexample.instance, [("v".to_owned(), "p".to_owned())]);
    let selected_instance = counterexample.instance.clone();

    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let (transition, next) = system
        .successors(&initial, &mut crate::route::TestRoot::new().exec())
        .expect("the counter expands")
        .successors
        .into_iter()
        .find(|(transition, _)| {
            transition.operation().contains("/idle\"")
                && transition
                    .receiver()
                    .is_some_and(|key| key.contains("\"p\""))
        })
        .expect("idle on p is enabled");
    let idle = ModelStep {
        transition,
        post_state: system
            .state_key(
                &next,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &crate::route::TestRoot::new().exec(),
            )
            .expect("a key")
            .0
            .into(),
        delay: None,
    };
    for trace in &mut counterexample.traces {
        trace.initial = 0;
        trace.steps = vec![HyperStep::Model(
            idle.copy_within(fixture_bounds(), fixture_storage())
                .expect("the fixture step fits"),
        )];
        trace.results = Vec::new();
    }
    counterexample.kind = HyperCounterexampleKind::Lockstep { loop_entry: 0 };
    counterexample.trace_position = 0;
    let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);
    let replay_subject = subject();
    let record = fsl_replay::settle_hyper_check(
        outcome,
        &fsl_replay::HyperSettlementRequest {
            replay: fsl_replay::HyperReplayRequest {
                subject: fsl_replay::CheckedProductSubject {
                    subjects: vec![fsl_replay::checked_subject(
                        &replay_subject.simulation,
                        replay_subject.proof_bounds,
                    )
                    .expect("native checked owner")],
                    claim: clause
                        .occurrence()
                        .expect("authored claim occurrence")
                        .clone(),
                    position_limit: u64::MAX,
                },
                instance: selected_instance,
                meter: UNLIMITED,
                max_witness_set: limits.max_witness_set,
                identity: limits.identity,
                max_states: u64::try_from(limits.limits.max_states).expect("small"),
                cancel: &cancel,
            },
            limits,
            requested: &[],
        },
        &mut output_owner,
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("the outcome settles");
    assert!(
        matches!(
            record.value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                DisagreementCause::Verdicts { .. }
            ))
        ),
        "{:?}",
        record.value()
    );
}

/// Settlement checks the native selected parameter even when another admitted
/// parameter binding would be a valid request in its own right.
#[trace("FR-1051-AC-42", "FR-1051-AC-43", "FR-621-AC-26")]
#[test]
fn hyper_settlement_keeps_the_original_selected_instance() {
    for (selected_key, reproduced) in [("p", true), ("q", false)] {
        let world = counter_with_idle(&counter_universal(1));
        let [clause] = world.package.checked().hyper_clauses() else {
            panic!("one authored clause");
        };
        let subject = || world.subject(&["p", "q"]);
        let system = ModelSystem::new(
            subject().simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("admitted native subject");
        assert!(system
            .instances(
                &ValueType::Reference(fixture_declared_type(clause.parameters()[0].object())),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the admitted domain is enumerable")
            .iter()
            .any(|instance| instance.key == selected_key));
        let letters = CheckedHyperLetters::new(
            &world.package,
            clause,
            vec![&system, &system],
            &crate::route::TestRoot::new().exec(),
        )
        .expect("authored letters");
        let matcher = CheckedStepMatch::new(&world.package, clause);
        let limits = ModelCheckLimits::default();
        let cancel = Cancel::new();
        let outcome = check_hyper(
            HyperCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                clause,
                evaluator_clause: clause,
                subjects: vec![subject()],
                letters: &letters,
                matcher: &matcher,
                limits,
                reductions: Default::default(),
                retained: None,
                max_depth: None,
            },
            &mut TestRoot::with_cancel(&cancel).exec(),
        )
        .expect("the native run completes");
        assert!(
            matches!(&outcome, HyperOutcome::Violated { counterexample, .. }
            if counterexample.instance == [("v".to_owned(), "p".to_owned())])
        );
        let native = subject();
        let request = fsl_replay::HyperSettlementRequest {
            replay: fsl_replay::HyperReplayRequest {
                subject: fsl_replay::CheckedProductSubject {
                    subjects: vec![fsl_replay::checked_subject(
                        &native.simulation,
                        native.proof_bounds,
                    )
                    .expect("the original checked owner")],
                    claim: clause.occurrence().expect("authored claim").clone(),
                    position_limit: u64::MAX,
                },
                instance: vec![("v".to_owned(), selected_key.to_owned())],
                meter: UNLIMITED,
                max_witness_set: limits.max_witness_set,
                identity: limits.identity,
                max_states: u64::try_from(limits.limits.max_states).expect("fixture bound"),
                cancel: &cancel,
            },
            limits,
            requested: &[],
        };
        let parent = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut owner = crate::analyze_cli_support::output_admission_for_limits(&parent);
        let record = fsl_replay::settle_hyper_check(
            outcome,
            &request,
            &mut owner,
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
        )
        .expect("the checked contract settles");
        if reproduced {
            assert!(
                matches!(record.value(), TerminalValue::Refuted),
                "{:?}",
                record.value()
            );
            assert!(record.counterexample().is_some());
        } else {
            assert_ne!(record.label(), ResultLabel::Refuted);
            assert!(record.counterexample().is_none());
        }
    }
}

/// FR-125-AC-14's subject with `inc` disabled and `drop`, which may delete a
/// `Counter`.
fn counter_with_drop() -> Vec<u8> {
    let mut model: Json =
        serde_json::from_slice(&crate::counter::document(false)).expect("counter JSON");
    let operations = model["types"][1]["operations"]
        .as_array_mut()
        .expect("operations");
    let mut delete = operations[0].clone();
    delete["identity"] = json!("ix://test/counter/Counter/drop");
    delete["name"] = json!("drop");
    delete["frame"] = json!({
        "modifies": [], "creates": [], "deletes": ["ix://test/counter/Counter"]
    });
    operations.push(delete);
    model.to_string().into_bytes()
}

/// FR-181-AC-14: once `drop` has deleted the instance's object, its read has
/// no value, so the source item is refuted with the `absent-key` evaluation
/// at the position after that step.
#[trace("TC-3219", "FR-181-AC-14")]
#[test]
fn an_hp5_item_with_an_undefined_read_is_refuted_with_its_evaluation() {
    let declaration = "hyper H using t0 over behaviours (v: M::Counter) \
        exists trace a of M { always holds((v.value = 0) @ a) }\n";
    let unit = unit_text_in(
        crate::counter::PACKAGE,
        &format!("{MAKE_UNIT}{TERMINAL}{declaration}"),
    );
    let workspace = Workspace::new("hyper-dropped-key");
    let universe = String::from_utf8(counter_snapshot(&[("c", 0)]))
        .expect("snapshot text")
        .replace("\"identity\":\"start\"", "\"identity\":\"u0\"")
        .into_bytes();
    let run = analyze(&request_over(
        &workspace,
        &unit,
        &counter_with_drop(),
        &[counter_snapshot(&[("c", 0)]), universe],
        json!({
            "invocation": noop_invocation("hyper-dropped-key"),
            "items": [claim()],
            "subject": {
                "initial_states": [{"authority": "test", "identity": "start"}],
                "universes": [{"authority": "test", "identity": "u0"}],
                "proof_bounds": []
            }
        }),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{}", run.document());
    assert_eq!(run.exit, 10, "{}", run.document());
    assert_eq!(
        item["axes"]["settlement"], "decisive-counterexample",
        "{item}"
    );
    let counterexample = &item["counterexample"];
    assert_eq!(counterexample["arm"], "undefined", "{item}");
    assert_eq!(counterexample["undefined"]["cause"], "absent-key", "{item}");
    assert_eq!(
        counterexample["undefined"]["where"]["position"], 1,
        "{item}"
    );
}

/// FR-125-AC-22 over both derivations (FR-1051, QSL-3659): the producer and
/// the product-closure checker each derive the instance tuples with their own
/// code. Over `v, w: M::Thing` with `l` then `k` admitted, the first parameter
/// varies slowest, so the tuples are `(l, l)`, `(l, k)`, `(k, l)`, `(k, k)`.
/// The engine certifies them in that order and the checker accepts that
/// scope; it refuses the scope with two certificates swapped, and a
/// certificate for the key `z`, which no initial state holds.
#[trace("TC-3219", "FR-125-AC-22", "FSpec-FR-331-AC-87")]
#[test]
fn the_engine_and_the_checker_each_derive_the_instance_tuples() {
    let held = world(
        &[("pets", &["Thing"])],
        &[("pets", &[("l", "Lamp"), ("k", "Lamp")])],
    );
    let listed: &[(&str, &[&str])] = &[("pets", &["l", "k", "z"])];
    let package = checked(
        &held,
        "hyper H using t0 over behaviours (v: M::Thing, w: M::Thing) \
         forall trace a of M forall trace b of M { always holds((v = v) @ a) }\n",
    );
    let outcome = run_universal(&held, &package, listed).expect("the run is not refused");
    let HyperOutcome::Holds { certificates, .. } = &outcome else {
        panic!("the body holds of every instance: {outcome:?}");
    };
    let certified: Vec<_> = certificates
        .iter()
        .map(|certificate| certificate.instance.clone())
        .collect();
    let pair = |v: &str, w: &str| {
        vec![
            ("v".to_owned(), v.to_owned()),
            ("w".to_owned(), w.to_owned()),
        ]
    };
    assert_eq!(
        certified,
        [
            pair("l", "l"),
            pair("l", "k"),
            pair("k", "l"),
            pair("k", "k")
        ],
        "the engine's tuples"
    );
    let [clause] = package.checked().hyper_clauses() else {
        panic!("one hyper clause");
    };
    let subjects = [held.subject(&package, universes(listed))];
    let request = || ProductClosureRequest {
        subject: fsl_replay::CheckedProductSubject {
            subjects: subjects
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(
                        &subject.simulation,
                        subject
                            .proof_bounds
                            .iter()
                            .map(FixtureCheckedCopy::fixture_copy)
                            .collect(),
                    )
                    .expect("native checked owner")
                })
                .collect(),
            claim: (clause)
                .occurrence()
                .expect("authored claim occurrence")
                .clone(),
            position_limit: u64::MAX,
        },
    };
    let original_certificates = certificates.as_ptr();
    let original_stats = outcome.stats();
    let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);
    let settle = |outcome: HyperOutcome,
                  output_owner: &mut fsl_foundation::budget::OutputAdmission| {
        let limits = ModelCheckLimits::default();
        let cancel = Cancel::new();
        let selected = fsl_replay::HyperSettlementRequest {
            replay: fsl_replay::HyperReplayRequest {
                subject: request().subject,
                instance: Vec::new(),
                meter: UNLIMITED,
                max_witness_set: limits.max_witness_set,
                identity: limits.identity,
                max_states: u64::try_from(limits.limits.max_states).unwrap_or(u64::MAX),
                cancel: &cancel,
            },
            limits,
            requested: &[],
        };
        fsl_replay::settle_hyper_check_with_source(
            outcome,
            &selected,
            output_owner,
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
        )
    };
    let settled = settle(outcome, &mut output_owner).expect("the checker's scope is the engine's");
    assert_eq!(settled.record().label(), ResultLabel::Proved);
    let prefix = (output_owner.work_units(), output_owner.output_bytes());
    let mut swapped = settled
        .into_source()
        .expect("restore the original holding source");
    assert_eq!(swapped.stats(), original_stats);
    let HyperOutcome::Holds { certificates, .. } = &mut swapped else {
        panic!("the original holding variant is preserved");
    };
    assert_eq!(certificates.as_ptr(), original_certificates);
    assert_eq!(
        (output_owner.work_units(), output_owner.output_bytes()),
        prefix
    );
    certificates.swap(1, 2);
    let original = match settle(swapped, &mut output_owner) {
        Ok(settled) => {
            assert_ne!(
                settled.record().label(),
                ResultLabel::Proved,
                "a scope out of FR-125 order"
            );
            settled
                .into_source()
                .expect("rejected holding source is restored")
        }
        Err(failure) => failure.0,
    };
    assert_eq!(original.stats(), original_stats);
    let HyperOutcome::Holds {
        mut certificates, ..
    } = original
    else {
        panic!("scope refusal preserves the original holding variant");
    };
    assert_eq!(certificates.as_ptr(), original_certificates);
    let mut unheld = certificates.remove(0);
    unheld.instance = pair("z", "l");

    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    assert!(matches!(
        fsl_replay::check_product_closure(
            &request(),
            &unheld,
            &ModelCheckLimits::default(),
            &mut exec
        ),
        Err(ProductClosureRefusal::Input("instance-key"))
    ));
}

/// A rejected certificate uses the same zero-byte request owner and returns its source.
#[trace("FSpec-FR-331-AC-87")]
#[test]
fn certificate_retention_denial_returns_the_original_holding_source() {
    let held = world(
        &[("pets", &["Thing"])],
        &[("pets", &[("l", "Lamp"), ("k", "Lamp")])],
    );
    let listed: &[(&str, &[&str])] = &[("pets", &["l", "k", "z"])];
    let package = checked(
        &held,
        "hyper H using t0 over behaviours (v: M::Thing, w: M::Thing) \
         forall trace a of M forall trace b of M { always holds((v = v) @ a) }\n",
    );
    let mut outcome = run_universal(&held, &package, listed).expect("the run is not refused");
    let [clause] = package.checked().hyper_clauses() else {
        panic!("one hyper clause");
    };
    let subjects = [held.subject(&package, universes(listed))];
    let request = ProductClosureRequest {
        subject: fsl_replay::CheckedProductSubject {
            subjects: subjects
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(
                        &subject.simulation,
                        subject
                            .proof_bounds
                            .iter()
                            .map(FixtureCheckedCopy::fixture_copy)
                            .collect(),
                    )
                    .expect("native checked owner")
                })
                .collect(),
            claim: (clause)
                .occurrence()
                .expect("authored claim occurrence")
                .clone(),
            position_limit: u64::MAX,
        },
    };
    let original_stats = outcome.stats();
    let HyperOutcome::Holds { certificates, .. } = &mut outcome else {
        panic!("the authentic fixture produces a holding source");
    };
    let original_certificates = certificates.as_ptr();
    let original_instance = certificates[0].instance.as_ptr();
    certificates[0].components = None;
    let mut parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    parent_limits.subject.emit.output_bytes = 0;
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);
    let limits = ModelCheckLimits::default();
    let cancel = Cancel::new();
    let selected = fsl_replay::HyperSettlementRequest {
        replay: fsl_replay::HyperReplayRequest {
            subject: request.subject,
            instance: Vec::new(),
            meter: UNLIMITED,
            max_witness_set: limits.max_witness_set,
            identity: limits.identity,
            max_states: u64::try_from(limits.limits.max_states).unwrap_or(u64::MAX),
            cancel: &cancel,
        },
        limits,
        requested: &[],
    };
    let result = fsl_replay::settle_hyper_check_with_source(
        outcome,
        &selected,
        &mut output_owner,
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    );
    let Err(failure) = result else {
        panic!("the original request cannot fund retention of the certificate rejection");
    };
    let (source, fsl_replay::HyperSettleRefusal::CertificateRetention { rejection, failure }) =
        *failure
    else {
        panic!("the original request cannot fund retention of the certificate rejection");
    };
    assert_eq!(rejection.rule, fsl_replay::CertificateRule::Malformed);
    assert!(matches!(
        rejection.at,
        fsl_replay::CertificateLocus::CertificateMember(fsl_replay::CertificateMember::Components)
    ));
    let fsl_foundation::budget::OutputAdmissionFailure::OutputBytes {
        limit,
        consumed,
        requested,
    } = failure
    else {
        panic!("retention must report the actual output-byte denial");
    };
    assert_eq!((limit, consumed), (0, 0));
    assert!(requested > 0);
    assert_eq!(output_owner.output_bytes(), 0);
    assert_eq!(source.stats(), original_stats);
    let HyperOutcome::Holds { certificates, .. } = source else {
        panic!("retention denial returns the original holding variant");
    };
    assert_eq!(certificates.as_ptr(), original_certificates);
    assert_eq!(certificates[0].instance.as_ptr(), original_instance);
    assert!(certificates[0].components.is_none());
}

/// FR-255-AC-1: the independent product checker run under an
/// `identity.input_bytes` bound below its canonical-key need refuses with the
/// typed identity limit (not a `Recompute` fault) at every such bound, and
/// accepts once the bound fits.
#[trace("FR-255-AC-1")]
#[test]
fn product_closure_check_below_the_identity_bound_refuses_with_the_typed_limit() {
    let held = Pets::LAMP.initial();
    let package = checked(&held, &universal("Thing", &always(GUARD)));
    let listed: &[(&str, &[&str])] = &[("pets", &["l", "m"])];
    let outcome = run_universal(&held, &package, listed).expect("the run is not refused");
    let HyperOutcome::Holds { certificates, .. } = outcome else {
        panic!("the guard holds of the admitted key: {outcome:?}");
    };
    let [clause] = package.checked().hyper_clauses() else {
        panic!("one hyper clause");
    };
    let subjects = [held.subject(&package, universes(listed))];
    let request = ProductClosureRequest {
        subject: fsl_replay::CheckedProductSubject {
            subjects: subjects
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(
                        &subject.simulation,
                        subject
                            .proof_bounds
                            .iter()
                            .map(FixtureCheckedCopy::fixture_copy)
                            .collect(),
                    )
                    .expect("native checked owner")
                })
                .collect(),
            claim: clause
                .occurrence()
                .expect("authored claim occurrence")
                .clone(),
            position_limit: u64::MAX,
        },
    };
    let mut refused = 0;
    let mut bound = 0_u64;
    loop {
        let mut limits = ModelCheckLimits::default();
        limits.identity.input_bytes = bound;
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        match fsl_replay::check_product_closure(&request, &certificates[0], &limits, &mut exec) {
            Err(ProductClosureRefusal::Identity(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(exceeded),
            )) => {
                assert_eq!(
                    exceeded.setting(),
                    fsl_foundation::Setting::IdentityInputBytes
                );
                assert_eq!(exceeded.configured_bound(), bound);
                assert!(exceeded.actual() > u128::from(bound));
                refused += 1;
            }
            Ok(ProductClosureCheck::Accepted) => break,
            other => panic!("bound {bound}: expected the typed identity limit, got {other:?}"),
        }
        bound = bound.max(1) * 2;
        assert!(bound < 1 << 20, "the check never fit");
    }
    assert!(refused > 0, "a zero-byte bound must refuse");
}

/// FR-255-AC-1, FR-259-AC-7: the certificate producer under an
/// `identity.input_bytes` bound below its product-key need refuses with the
/// typed identity limit (`ModelCheckRefusal::Encoding`, which settlement maps to
/// the incomplete `stage_limit_exceeded` record), not a producer fault, and
/// holds at the first bound that fits.
#[trace("FR-255-AC-1", "FR-259-AC-7")]
#[test]
fn certificate_production_below_the_identity_bound_refuses_with_the_typed_limit() {
    let held = Pets::LAMP.initial();
    let package = checked(&held, &universal("Thing", &always(GUARD)));
    let listed: &[(&str, &[&str])] = &[("pets", &["l", "m"])];
    let mut refused = 0;
    let mut bound = 0_u64;
    loop {
        let mut limits = ModelCheckLimits::default();
        limits.identity.input_bytes = bound;
        match run_universal_under(&held, &package, listed, limits) {
            Err(ModelCheckRefusal::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(exceeded),
            )) => {
                assert_eq!(
                    exceeded.setting(),
                    fsl_foundation::Setting::IdentityInputBytes
                );
                assert_eq!(exceeded.configured_bound(), bound);
                assert!(exceeded.actual() > u128::from(bound));
                refused += 1;
            }
            Ok(HyperOutcome::Holds { .. }) => break,
            other => panic!("bound {bound}: expected the typed identity limit, got {other:?}"),
        }
        bound = bound.max(1) * 2;
        assert!(bound < 1 << 20, "the producer never fit");
    }
    assert!(refused > 0, "a zero-byte bound must refuse");
}
