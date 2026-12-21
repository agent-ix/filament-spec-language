// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original occurrences and positions survive the shared plan coordinator.

use super::*;

#[trace("FR-1038-AC-2", "FSpec-FR-824-AC-7")]
#[test]
fn a_supplied_passive_integer_refuses_an_extraneous_plan_value_bound() {
    let model = r#"language "ix:native" edition "1-draft";
domain "test/workflows";
object Counter { n: Integer; }
population counters: Counter;
"#;
    let program = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "test/workflows";
invariant Ready using v on M::Counter at current { self.n = 0 }
verify Release using v {
  check tested claim Ready method model_based_test domain M::Counter bound 2;
}
"#;
    let directory = fixture_with_model_and_program(model, program);
    let root = directory.path();
    emitted_plan(root);
    let limits = BTreeMap::new();
    let mut request = json!({"verification_plan": {
        "plan": "Release", "initial": "initial.json", "max_trace_length": 1,
    }});

    for package in [false, true] {
        if package {
            std::fs::remove_file(root.join("program.native")).unwrap();
            request = package_plan(request);
        }
        let (exit, admitted) = run(root, package, request.clone(), &limits);
        assert_eq!(exit, 0, "{admitted}");
        let step = &admitted["verification_plan"]["dispositions"]["tested"];
        assert_eq!(step["status"], "tested", "{step}");
        assert_eq!(
            step["result"]["provenance"].get("max_value_bits"),
            Some(&Value::Null)
        );

        let mut extraneous = request.clone();
        extraneous["verification_plan"]["max_value_bits"] = json!(2);
        let (exit, refused) = run(root, package, extraneous, &limits);
        assert_eq!(exit, 20, "{refused}");
        assert_eq!(refused["code"], "invalid_runtime_input");
        assert_eq!(refused["cause"], "unknown-member");
        assert_eq!(
            refused["details"]["path"],
            "/request/verification_plan/max_value_bits"
        );
        assert!(refused.get("verification_plan").is_none());
    }
}

#[trace("FR-752-AC-25", "FR-753-AC-11")]
#[test]
fn an_unsupported_string_bound_keeps_its_generation_root() {
    let model = MODEL.replace(
        "operation inc(): Boolean modifies self.n;",
        "operation inspect(candidate: String): Boolean;",
    );
    let program = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "test/workflows";
invariant Ready using v on M::Counter at current { self.n <= 5 }
verify Release using v {
  check tested claim Ready method model_based_test domain M::Counter bound 2;
}
"#;
    let directory = fixture_with_model_and_program(&model, program);
    let root = directory.path();
    let document = emitted_plan(root);
    let mut direct = model_test("Ready");
    direct["model_based_test"]["clause"] = document["nodes"][0]["claim"]["node"].clone();
    let mut plan = json!({"verification_plan": {
        "plan": "Release", "initial": "initial.json", "max_trace_length": 1,
    }});
    let limits = BTreeMap::new();
    let expected = json!({
        "node": {
            "package": "test/workflows",
            "path": ["model", "object_type", "ix://test/workflows/Counter"],
            "ordinal": 0,
        },
        "path": [1, 0, 0],
    });
    for package in [false, true] {
        if package {
            std::fs::remove_file(root.join("program.native")).unwrap();
            plan = package_plan(plan);
        }
        for bits in [None, Some(2)] {
            let mut direct = direct.clone();
            let mut plan = plan.clone();
            if let Some(bits) = bits {
                direct["model_based_test"]["max_value_bits"] = json!(bits);
                plan["verification_plan"]["max_value_bits"] = json!(bits);
            }
            let (exit, refused) = run(root, package, direct, &limits);
            assert_eq!(exit, 21, "{refused}");
            assert_eq!(refused["code"], "unsupported_construct");
            assert_eq!(refused["cause"], "expression-form");
            assert_eq!(refused["details"]["root"], expected);
            assert!(refused.get("model_based_test").is_none());

            let (exit, outcome) = run(root, package, plan, &limits);
            assert_eq!(exit, 21, "{outcome}");
            let step = &outcome["verification_plan"]["dispositions"]["tested"];
            assert_eq!(step["status"], "unsupported", "{step}");
            let refusal = &step["result"];
            assert_eq!(refusal["code"], "unsupported_construct");
            assert_eq!(refusal["cause"], "expression-form");
            assert_eq!(refusal["details"]["root"], expected);
            assert!(refusal.get("provenance").is_none());
        }

        for (bits, cause) in [
            (json!(0), "invalid-value"),
            (json!("2"), "wrong-value-kind"),
        ] {
            for (mut request, member, pointer) in [
                (
                    direct.clone(),
                    "model_based_test",
                    "/model_based_test/max_value_bits",
                ),
                (
                    plan.clone(),
                    "verification_plan",
                    "/request/verification_plan/max_value_bits",
                ),
            ] {
                request[member]["max_value_bits"] = bits.clone();
                let (exit, refused) = run(root, package, request, &limits);
                assert_eq!(exit, 20, "{refused}");
                assert_eq!(refused["code"], "invalid_runtime_input");
                assert_eq!(refused["cause"], cause);
                assert_eq!(refused["details"]["path"], pointer);
            }
        }
    }
}

#[trace("FR-1039-AC-20", "FR-255-AC-59")]
#[test]
fn plan_routes_preserve_the_existing_spill_override_refusal_before_dispatch() {
    let declarations = PROGRAM.split("verify Release").next().unwrap();
    for state_search in [false, true] {
        let selected = if state_search {
            "check selected claim Safe method model_check domain M::Counter bound 6;"
        } else {
            "check selected claim Scalar method value_check domain M::Counter bound 5;"
        };
        let program = format!("{declarations}\npredicate Scalar using v(q: Int[0,1]): Boolean {{ q >= 0 }}\nverify Release using v {{ {selected} }}\n");
        let directory = fixture_with_program(&program);
        let root = directory.path();
        emitted_plan(root);
        let request = if state_search {
            json!({"verification_plan":{"plan":"Release","initial":"initial.json"},
                "requirements":{"backend":fsl_route::tie::EN1}})
        } else {
            json!({"verification_plan":{"plan":"Release"}})
        };
        let limits = BTreeMap::from([(Setting::ModelCheckSpillMemoryCeilingBytes, 1)]);
        let expected = run(root, false, request.clone(), &limits);
        assert_eq!(expected.0, 20, "{expected:?}");
        assert_eq!(expected.1["code"], "invalid-request");
        assert_eq!(expected.1["message"], "invalid request: the model_check.spill_memory_ceiling_bytes override cannot be applied to a verification_plan run; remove it");
        assert!(
            expected.1.get("verification_plan").is_none(),
            "no plan dispatch or outcomes"
        );
        std::fs::remove_file(root.join("program.native")).unwrap();
        let actual = run(root, true, package_plan(request), &limits);
        assert_run_equal(&actual, &expected);
    }
}

pub(super) fn library_fixture() -> tempfile::TempDir {
    library_fixture_for_domain("Counts")
}

fn library_fixture_for_domain(domain: &str) -> tempfile::TempDir {
    let directory = fixture();
    let root = directory.path();
    std::fs::remove_dir_all(root.join("handoff")).unwrap();
    std::fs::remove_file(root.join("package.json")).unwrap();
    std::fs::write(
        root.join("library.native"),
        r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
predicate Nonneg using v (q: Int[0,3]): Boolean { q >= 0 }
predicate Other using v (q: Int[0,3]): Boolean { true }
"#,
    )
    .unwrap();
    std::fs::write(
        root.join("program.native"),
        r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
import "lib" as l;
model M = "test/workflows";
type Counts = Int[0,3];
verify Release using v {
 check libraryCheck claim l::Nonneg method model_based_test domain Counts bound 20;
}
"#
        .replace("domain Counts", &format!("domain {domain}")),
    )
    .unwrap();
    let mut compile: Value =
        serde_json::from_slice(&std::fs::read(root.join("compile.json")).unwrap()).unwrap();
    let mut library = source("library.native");
    library["identity"] = json!("lib");
    compile["request"]["libraries"] = json!([{"identity":"lib","source":library}]);
    std::fs::write(
        root.join("compile.json"),
        serde_json::to_vec(&compile).unwrap(),
    )
    .unwrap();
    command::compile(&CompileRequest::new(&root.join("compile.json")))
        .expect("imported predicate plan compiles");
    directory
}

fn library_request(mut request: Value) -> Value {
    let mut library = source("library.native");
    library["identity"] = json!("lib");
    request["libraries"] = json!([{"identity":"lib","source":library}]);
    request
}

#[trace(
    "FR-752-AC-23",
    "FR-1039-AC-20",
    "FSpec-FR-190-AC-48",
    "FSpec-FR-192-AC-13"
)]
#[test]
fn imported_callable_with_an_admitted_model_domain_keeps_the_same_claim_and_evidence() {
    let directory = library_fixture_for_domain("M::Counter");
    let root = directory.path();
    let bytes = std::fs::read(root.join("handoff/verification-plans/0.json")).unwrap();
    std::fs::write(root.join("plan.json"), &bytes).unwrap();
    let document: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        document["nodes"][0]["domain"],
        json!({"package":"test/workflows", "node":"ix://test/workflows/Counter"})
    );
    let direct = json!({"model_based_test":{"clause":document["nodes"][0]["claim"]["node"], "seed":7,"max_cases":20}});
    let plan = json!({"verification_plan":{"plan":"Release","seed":7}});
    let source_direct = run(
        root,
        false,
        library_request(direct.clone()),
        &BTreeMap::new(),
    );
    let source_plan = run(root, false, library_request(plan.clone()), &BTreeMap::new());
    assert_eq!(source_direct.0, 0);
    assert_eq!(source_plan.0, 0);
    assert_eq!(
        source_direct.1["model_based_test"]["clause"]["package"],
        "lib"
    );
    assert_eq!(
        source_direct.1["model_based_test"]["package"],
        "test:workflows:program.native"
    );
    assert_eq!(
        source_plan.1["verification_plan"]["dispositions"]["libraryCheck"]["result"],
        source_direct.1["model_based_test"]
    );
    std::fs::remove_file(root.join("program.native")).unwrap();
    std::fs::remove_file(root.join("library.native")).unwrap();
    assert_run_equal(&run(root, true, direct, &BTreeMap::new()), &source_direct);
    assert_run_equal(
        &run(root, true, package_plan(plan), &BTreeMap::new()),
        &source_plan,
    );
}

#[trace(
    "FR-752-AC-23",
    "FR-1039-AC-22",
    "FSpec-FR-190-AC-48",
    "FSpec-FR-192-AC-13"
)]
#[test]
fn a_source_alias_domain_runs_but_its_erased_package_declaration_refuses() {
    let directory = library_fixture();
    let root = directory.path();
    let bytes = std::fs::read(root.join("handoff/verification-plans/0.json")).unwrap();
    std::fs::write(root.join("plan.json"), &bytes).unwrap();
    let emitted: Value = serde_json::from_slice(&bytes).unwrap();
    let identity = emitted["nodes"][0]["claim"]["node"].clone();
    assert_eq!(identity["package"], "lib");
    assert_eq!(emitted["package"], "test:workflows:program.native");
    let direct = json!({"model_based_test":{"clause":identity,"seed":7,"max_cases":20}});
    let expected_direct = run(
        root,
        false,
        library_request(direct.clone()),
        &BTreeMap::new(),
    );
    assert_eq!(expected_direct.0, 0, "{expected_direct:?}");
    assert_eq!(
        expected_direct.1["model_based_test"]["clause"]["package"],
        "lib"
    );
    assert_eq!(
        expected_direct.1["model_based_test"]["package"],
        "test:workflows:program.native"
    );
    let plan_request = json!({"verification_plan":{"plan":"Release","seed":7}});
    let expected_plan = run(
        root,
        false,
        library_request(plan_request.clone()),
        &BTreeMap::new(),
    );
    assert_eq!(expected_plan.0, 0, "{expected_plan:?}");
    let bare_name = json!({"model_based_test":{"clause":"Nonneg","seed":7,"max_cases":20}});
    let refused = run(
        root,
        false,
        library_request(bare_name.clone()),
        &BTreeMap::new(),
    );
    assert_eq!(refused.0, 20, "{refused:?}");
    std::fs::remove_file(root.join("program.native")).unwrap();
    std::fs::remove_file(root.join("library.native")).unwrap();
    assert_eq!(run(root, true, direct, &BTreeMap::new()), expected_direct);
    let excluded = run(
        root,
        true,
        package_plan(plan_request.clone()),
        &BTreeMap::new(),
    );
    assert_domain_absence(&excluded, 0, "Counts");
    assert_eq!(run(root, true, bare_name, &BTreeMap::new()), refused);
    let mut extra = model_test("Nonneg");
    extra["model_based_test"]["domain"] = json!("Counts");
    let closed = run(root, true, extra, &BTreeMap::new());
    assert_eq!(closed.0, 20);
    assert_eq!(closed.1["cause"], "unknown-member");
    let path = root.join("handoff/checked-package.json");
    let mut malformed: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    malformed["contract_version"] = json!("filament.checked-package/v1");
    std::fs::write(path, serde_json::to_vec(&malformed).unwrap()).unwrap();
    let strict = run(root, true, package_plan(plan_request), &BTreeMap::new());
    assert_eq!(strict.0, 20);
    assert_eq!(strict.1["code"], "unknown_wire");
    assert!(strict
        .1
        .to_string()
        .contains("/request/package/contract_version"));
}

fn assert_domain_absence(result: &(u8, Value), index: usize, name: &str) {
    assert_eq!(result.0, 21, "{result:?}");
    assert_eq!(result.1["stage"], "request");
    assert_eq!(result.1["code"], "unknown_required_feature");
    assert_eq!(result.1["cause"], "unsupported-feature");
    assert!(result.1["message"]
        .as_str()
        .unwrap()
        .ends_with("domain-declaration-not-retained"));
    assert!(result.1.to_string().contains(&format!(
        "/request/verification_plan/document/nodes/{index}/domain/node"
    )));
    assert!(result.1["message"]
        .as_str()
        .unwrap()
        .contains("test:workflows:program.native"));
    assert!(result.1["message"].as_str().unwrap().contains(name));
    assert!(result.1.get("verification_plan").is_none());
    assert!(result.1.get("model_based_test").is_none());
}

#[trace("FR-1039-AC-22", "FR-753-AC-8")]
#[test]
fn a_later_blocked_absent_local_domain_refuses_before_any_step_effect() {
    use fsl_analyze::analyze::document::Negotiate;
    use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic};
    use fsl_route::{routing::RouteDisposition, CandidateOutcome};
    struct Count(std::cell::Cell<u64>);
    impl Negotiate for Count {
        fn negotiate(
            &self,
            _: &ClaimItem,
            _: &CandidateOutcome,
        ) -> (RouteDisposition, Option<DispositionDiagnostic>) {
            self.0.set(self.0.get() + 1);
            (RouteDisposition::Unsupported, None)
        }
    }
    let directory = fixture();
    let root = directory.path();
    let original = emitted_plan(root);
    std::fs::remove_file(root.join("program.native")).unwrap();
    for name in ["Counts", "NeverDeclared"] {
        let mut document = original.clone();
        document["nodes"][2]["domain"] =
            json!({"package":"test:workflows:program.native", "node":name});
        std::fs::write(
            root.join("plan.json"),
            serde_json::to_vec(&document).unwrap(),
        )
        .unwrap();
        let count = Count(std::cell::Cell::new(0));
        let excluded = run_with_negotiation(
            root,
            true,
            package_plan(plan_request()),
            &BTreeMap::new(),
            &count,
        );
        assert_domain_absence(&excluded, 2, name);
        assert_eq!(count.0.get(), 0);
        for (suffix, replacement, pointed) in [
            (
                "/domain/package",
                json!("absent-package"),
                "/domain/package",
            ),
            (
                "/claim/node/package",
                json!("absent-package"),
                "/claim/node/package",
            ),
            ("/claim/node/path", json!(["absent-node"]), "/claim/node"),
            (
                "/claim/occurrence/role",
                json!("anchor"),
                "/claim/occurrence/role",
            ),
            (
                "/claim/occurrence/ordinal",
                json!(9_007_199_254_740_991_u64),
                "/claim/occurrence/ordinal",
            ),
        ] {
            let mut invalid = document.clone();
            *invalid.pointer_mut(&format!("/nodes/2{suffix}")).unwrap() = replacement;
            std::fs::write(
                root.join("plan.json"),
                serde_json::to_vec(&invalid).unwrap(),
            )
            .unwrap();
            let refused = run_with_negotiation(
                root,
                true,
                package_plan(plan_request()),
                &BTreeMap::new(),
                &count,
            );
            assert_eq!(refused.0, 20);
            assert_eq!(refused.1["code"], "invalid_runtime_input");
            assert_eq!(refused.1["cause"], "invalid-value");
            assert_eq!(
                refused.1["details"]["path"],
                format!("/request/verification_plan/document/nodes/2{pointed}")
            );
            assert_eq!(count.0.get(), 0);
        }
        let mut malformed_later = document;
        malformed_later["nodes"][1]["domain"] = malformed_later["nodes"][2]["domain"].clone();
        malformed_later["nodes"][2]["claim"]["occurrence"]["ordinal"] =
            json!(9_007_199_254_740_991_u64);
        std::fs::write(
            root.join("plan.json"),
            serde_json::to_vec(&malformed_later).unwrap(),
        )
        .unwrap();
        let refused = run_with_negotiation(
            root,
            true,
            package_plan(plan_request()),
            &BTreeMap::new(),
            &count,
        );
        assert_eq!(
            refused.0, 20,
            "later malformed claim is checked before settling an earlier local absence"
        );
        assert_eq!(refused.1["code"], "invalid_runtime_input");
        assert_eq!(count.0.get(), 0);
    }
}

#[trace(
    "FR-752-AC-23",
    "FR-1039-AC-20",
    "FSpec-FR-192-AC-14",
    "FSpec-FR-190-AC-37"
)]
#[test]
fn the_selected_frame_node_retains_its_caseless_contract_diagnostic_on_both_routes() {
    let declarations = PROGRAM.split("verify Release").next().unwrap();
    let program = format!("{declarations}\nverify Release using v {{ check tested claim M::Counter::inc method model_based_test domain M::Counter bound 20; }}\n");
    let directory = fixture_with_program(&program);
    let root = directory.path();
    let emitted = emitted_plan(root);
    let identity = emitted["nodes"][0]["claim"]["node"].clone();
    let mut request = model_test("inc");
    request["model_based_test"]["clause"] = identity;
    let direct = run(root, false, request.clone(), &BTreeMap::new());
    assert_eq!(direct.0, 21, "{direct:?}");
    let record = &direct.1["model_based_test"];
    assert_eq!(record["cases"]["generated"], 0);
    assert_eq!(record["diagnostic"]["detail"]["form"], "frame");
    assert_eq!(
        record["diagnostic"]["detail"]["reason"],
        "no-contract-level-reading"
    );
    let plan = run(root, false, plan_request(), &BTreeMap::new());
    assert_eq!(plan.0, 21, "{plan:?}");
    assert_eq!(
        plan.1["verification_plan"]["dispositions"]["tested"]["result"],
        *record
    );
    super::preparation::with_input(root, |owner, _| {
        let identity: filament_contract_model::CheckedNodeId =
            serde_json::from_value(request["model_based_test"]["clause"].clone()).unwrap();
        let context = fsl_replay_base::test_support::FixtureContext::new();
        let key =
            fsl_package::wire_id::structural_key(&identity, context.bounds(), context.storage())
                .expect("the model-based test clause has a structural key");
        let frame = owner
            .package()
            .frame_operation(&key, context.bounds(), context.storage());
        assert!(
            frame.is_ok(),
            "the admitted frame retains its operation mapping: {frame:?}"
        );
    });
    std::fs::remove_file(root.join("program.native")).unwrap();
    assert_eq!(run(root, true, request, &BTreeMap::new()), direct);
    assert_eq!(
        run(root, true, package_plan(plan_request()), &BTreeMap::new()),
        plan
    );
}

#[trace("FR-1039-AC-20", "FSpec-FR-190-AC-32")]
#[test]
fn temporal_model_tests_share_the_existing_trace_oracle_and_shrinker() {
    let directory = fixture();
    let root = directory.path();
    let request = model_test("Safe");
    let expected = run(root, false, request.clone(), &BTreeMap::new());
    assert_eq!(expected.0, 10, "{expected:?}");
    let record = &expected.1["model_based_test"];
    assert_eq!(record["result"], "refuted");
    assert_eq!(record["retained"]["replay"], "reproduced");
    assert!(record["counterexample"].is_object());
    std::fs::remove_file(root.join("program.native")).unwrap();
    let actual = run(root, true, request.clone(), &BTreeMap::new());
    assert_run_equal(&actual, &expected);
    assert_eq!(run(root, true, request, &BTreeMap::new()), actual);
}

#[trace("FR-753-AC-9", "FR-1039-AC-20")]
#[test]
fn negotiated_steps_keep_original_zero_and_nonzero_indices_once() {
    use fsl_analyze::analyze::document::Negotiate;
    use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic};
    use fsl_route::{routing::RouteDisposition, CandidateOutcome};
    #[derive(Default)]
    struct Recording(std::cell::RefCell<Vec<ClaimItem>>);
    impl Negotiate for Recording {
        fn negotiate(
            &self,
            item: &ClaimItem,
            candidates: &CandidateOutcome,
        ) -> (RouteDisposition, Option<DispositionDiagnostic>) {
            self.0.borrow_mut().push(item.clone());
            assert!(
                matches!(candidates, CandidateOutcome::Candidates(set)
                if set.candidates().iter().any(|candidate| candidate.id().as_str() == fsl_route::tie::EN1)),
                "the published digital-clocks option must admit the named backend"
            );
            crate::negotiation::Fr290.negotiate(item, candidates)
        }
    }
    let declarations = PROGRAM.split("verify Release").next().unwrap();
    for tester_first in [false, true] {
        let steps = if tester_first {
            "check tested claim Ready method model_based_test domain M::Counter bound 20;\ncheck safe claim Safe method model_check domain M::Counter bound 6;"
        } else {
            "check safe claim Safe method model_check domain M::Counter bound 6;\ncheck tested claim Ready method model_based_test domain M::Counter bound 20;"
        };
        let directory = fixture_with_program(&format!("{declarations}\nverify Release using v {{ {steps}\ncheck blocked claim Safe method model_check domain M::Counter depends [safe] bound 6; }}\n"));
        let root = directory.path();
        let document = emitted_plan(root);
        assert_eq!(
            document["nodes"][usize::from(tester_first)]["method"]["evidence_kind"],
            json!(["proof", "refutation"])
        );
        let mut requested = plan_request();
        requested["requirements"]["options"] = json!({"method":"digital-clocks"});
        let source_calls = Recording::default();
        let expected = run_with_negotiation(
            root,
            false,
            requested.clone(),
            &BTreeMap::new(),
            &source_calls,
        );
        assert_eq!(expected.0, 22, "{expected:?}");
        assert_eq!(
            expected.1["verification_plan"]["dispositions"]["blocked"]["blocked_by"],
            "safe"
        );
        assert_eq!(
            expected.1["verification_plan"]["dispositions"]["safe"]["evidence"],
            "refutation"
        );
        let source_calls = source_calls.0.into_inner();
        assert_eq!(source_calls.len(), 1);
        let source_item = &source_calls[0];
        assert_eq!(source_item.request_index.get(), usize::from(tester_first));
        assert_eq!(
            source_item.backend.as_ref().unwrap().as_str(),
            fsl_route::tie::EN1
        );
        assert!(source_item.options.required);
        assert_eq!(source_item.options.max_cases.unwrap().get(), 6);
        assert_eq!(
            source_item.options.backend_options,
            BTreeMap::from([("method".to_owned(), "digital-clocks".to_owned())])
        );
        assert_eq!(
            source_item.kind,
            filament_checked::model::capability::Capability::TemporalSatisfaction
        );
        assert_eq!(
            source_item.extent,
            fsl_route::request::ExtentClassification::Bounded
        );
        let Some(fsl_analyze::analyze::ItemForm::Temporal(form)) = &source_item.form else {
            panic!("the authored model_check method retains its temporal form");
        };
        assert_eq!(form.max_depth, Some(6));
        assert_eq!(form.item_kind, fsl_route::request::ItemKind::Formula);
        assert!(form.proof_bounds.is_empty());
        std::fs::remove_file(root.join("program.native")).unwrap();
        let package_calls = Recording::default();
        let actual = run_with_negotiation(
            root,
            true,
            package_plan(requested),
            &BTreeMap::new(),
            &package_calls,
        );
        assert_run_equal(&actual, &expected);
        let package_calls = package_calls.0.into_inner();
        assert_eq!(package_calls.len(), 1);
        let package_item = &package_calls[0];
        assert_eq!(package_item.request_index, source_item.request_index);
        assert_eq!(package_item.claim, source_item.claim);
        assert_eq!(package_item.backend, source_item.backend);
        assert_eq!(package_item.kind, source_item.kind);
        assert_eq!(package_item.extent, source_item.extent);
        let Some(fsl_analyze::analyze::ItemForm::Temporal(form)) = &package_item.form else {
            panic!("package dispatch retains the authored temporal form");
        };
        assert_eq!(form.max_depth, Some(6));
        assert_eq!(form.item_kind, fsl_route::request::ItemKind::Formula);
        assert!(form.proof_bounds.is_empty());
        assert_eq!(
            (
                package_item.options.required,
                package_item.options.max_cases,
                &package_item.options.backend_options
            ),
            (
                source_item.options.required,
                source_item.options.max_cases,
                &source_item.options.backend_options
            )
        );
    }
}
