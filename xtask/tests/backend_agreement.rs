// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-448 agreement over real corpus compilation and reference evaluation.

mod backend_agreement {
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::OsString;
    use std::fs;
    use std::process::Command;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use filament_checked::model::capability::Capability;
    use filament_exact::{Bounds, Cancel, Integer, Value as RuntimeValue};
    use fsl_eval::context::{EvalContext, StorageSettings};
    use fsl_foundation::bound::DomainKind;
    use fsl_foundation::BackendId;
    use fsl_replay::value_check::{ValueCheckVerdict, ValueTarget};
    use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, Registry};
    use ix_trace_rs::trace;
    use serde_json::{json, Value};
    use xtask::backend_agreement::{
        self as gate, CandidateRecord, DomainBound, Entry, Item, Negotiated, Provider, Recheck,
        Settlement,
    };
    use xtask::error::{Error, Result};

    const HOLDS: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction Claim using v(x: Int[0,10]): Boolean pure { x >= 0 }\n";
    const FAILS: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction Claim using v(x: Int[0,10]): Boolean pure { x < 0 }\n";

    struct Corpus {
        directory: tempfile::TempDir,
        document: Value,
    }

    impl Corpus {
        fn new() -> Self {
            let directory = tempfile::tempdir().unwrap();
            let mut corpus = Self {
                directory,
                document: json!({
                    "contract_version":"filament.conformance-corpus/v1",
                    "vectors":[],"results":[],"coverage":{
                        "primary":[{"capability_id":"V1-TOOL-004","applicability":{
                            "consumer_types":["language"],"semantic_profiles":["filament.value.complete/v1"]}}],
                        "criteria_rollups":[],"consumer_rollups":[]
                    }
                }),
            };
            corpus.add("P", HOLDS);
            corpus.add("R", FAILS);
            corpus
        }

        fn add(&mut self, id: &str, source: &str) {
            let path = format!("{id}.native");
            fs::write(self.directory.path().join(&path), source).unwrap();
            self.document["vectors"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "id":id,"capability_id":"V1-TOOL-004","class":"positive",
                    "subject":{"consumer_type":"language","operation":"compile"},
                    "applicability":{"consumer_types":["language"]},
                    "input":{"files":[{"kind":"source","path":path}]},
                    "expected":{"disposition":"value","value":{}}
                }));
        }

        fn run(&self, provider: &FixtureProvider, options: &[&str]) -> Result<xtask::Outcome> {
            fs::write(
                self.directory.path().join("complete-v1.json"),
                serde_json_canonicalizer::to_vec(&self.document).unwrap(),
            )
            .unwrap();
            let mut args = vec![OsString::from("--corpus"), self.directory.path().into()];
            args.extend(options.iter().map(OsString::from));
            let items = BTreeMap::from_iter(["P", "R"].map(|id| {
                (
                    id.to_owned(),
                    vec![fsl_analyze::analyze::document::ItemSelection {
                        claim: Some("Claim".to_owned()),
                        kind: Some("value-validity".to_owned()),
                        ..Default::default()
                    }],
                )
            }));
            gate::run_with_selected_items(&args, provider, &items)
        }
    }

    #[derive(Clone, Copy)]
    enum Plan {
        Reference,
        WrongProof,
        WrongRefutation,
        Inconclusive,
        RequiresBound,
    }

    struct FixtureProvider {
        registry: Registry,
        second: Plan,
        calls: AtomicUsize,
        missing_tool: bool,
        replay: Option<Recheck>,
    }

    fn fixture_context<'a>(
        bounds: &'a Bounds,
        limits: &fsl_replay::CallerLimits,
    ) -> EvalContext<'a> {
        EvalContext::route_root(
            bounds,
            filament_eval::StorageLimits {
                builder_bytes: limits.engines.storage[3],
                ..filament_eval::StorageLimits::default()
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.pending_bytes",
            },
        )
    }

    impl FixtureProvider {
        fn new(second: Plan, count: usize) -> Self {
            let mut registry = Registry::new();
            for index in 0..count {
                let descriptor = BackendDescriptor::new(
                    Candidate::new(BackendId::new(format!("reference-{index}"))),
                    ProviderOrigin::Linked,
                    fsl_route::ProviderParty::FirstParty,
                    [
                        (Capability::ValueValidity, Mode::Bounded),
                        (Capability::ValueValidity, Mode::Unbounded),
                    ],
                    Some(BTreeSet::from([DomainKind::Integer])),
                    None,
                )
                .unwrap();
                registry.register(descriptor).unwrap();
            }
            Self {
                registry,
                second,
                calls: AtomicUsize::new(0),
                missing_tool: false,
                replay: None,
            }
        }
    }

    impl Provider for FixtureProvider {
        fn registry(&self) -> &Registry {
            &self.registry
        }
        fn preflight(&self, backends: &[BackendId]) -> Result<()> {
            if self.missing_tool {
                Err(Error::QualificationRefusal(format!(
                    "{}: missing test-tool",
                    backends[0].as_str()
                )))
            } else {
                Ok(())
            }
        }
        fn execute(&self, item: &Item<'_>, backend: &BackendId) -> Result<CandidateRecord> {
            let plan = if backend.as_str() == "reference-1" {
                self.second
            } else {
                Plan::Reference
            };
            if matches!(plan, Plan::RequiresBound) {
                return Ok(CandidateRecord {
                    backend: backend.as_str().to_owned(),
                    disposition: Negotiated::RequiresBound,
                    record: None,
                    declared_domain: None,
                    replay: None,
                    not_compared: None,
                });
            }
            self.calls.fetch_add(1, Ordering::SeqCst);
            let bounds = Bounds::new(item.limits.value, Cancel::new());
            let mut context = fixture_context(&bounds, item.limits);
            let target = ValueTarget::select(
                item.checked.package(),
                &item.claim.claim_name,
                &item.claim.item.claim,
                context.bounds(),
                context.builder(),
            )
            .unwrap();
            let assignment = vec![RuntimeValue::Integer(Integer::from(4_i64))];
            let reference = target.evaluate(&assignment, &mut context).unwrap();
            assert!(
                matches!(
                    reference,
                    ValueCheckVerdict::Holds | ValueCheckVerdict::Violated(_)
                ),
                "the reference fixture must decide: {reference:?}"
            );
            // Both fixture functions have the exact finite input domain 0..=10.
            // A reference proof requires every assignment, not one sampled run.
            let holds_everywhere = (0_i64..=10).all(|value| {
                match target
                    .evaluate(&[RuntimeValue::Integer(Integer::from(value))], &mut context)
                    .unwrap()
                {
                    ValueCheckVerdict::Holds => true,
                    ValueCheckVerdict::Violated(_) => false,
                    other => panic!("the reference fixture must decide: {other:?}"),
                }
            });
            let result = match plan {
                Plan::Reference => {
                    if holds_everywhere {
                        "proved"
                    } else {
                        assert!(
                            matches!(reference, ValueCheckVerdict::Violated(_)),
                            "the recorded witness must violate the claim"
                        );
                        "refuted"
                    }
                }
                Plan::WrongProof => "proved",
                Plan::WrongRefutation => "refuted",
                Plan::Inconclusive => "inconclusive",
                Plan::RequiresBound => unreachable!(),
            };
            let parameter = fsl_foundation::node_wire::node_key_to_json(
                &target.parameters()[0].wire(),
                context.bounds(),
                context.builder(),
            )
            .map_err(|stop| Error::QualificationStopped(Box::new(stop)))?;
            let record = json!({
                "request_index":item.claim.item.request_index.get(),
                "category":if result == "proved" {"success"} else if result == "refuted" {"violation"} else {"inconclusive"},
                "record":{"backend":backend.as_str(), "settled_by":"result",
                    "result":result,
                    "basis":{"type":"exhaustive"},"cause":if result == "inconclusive" {json!({"kind":"replay-parity"})} else {Value::Null}},
                "counterexample":{"type":"assignments","values":[{"parameter":parameter,"value":{"type":"integer","value":"4"}}]}
            });
            Ok(CandidateRecord {
                backend: backend.as_str().to_owned(),
                disposition: Negotiated::Supported,
                record: Some(record),
                declared_domain: None,
                replay: None,
                not_compared: None,
            })
        }
        fn replay(&self, item: &Item<'_>, _record: &CandidateRecord) -> Recheck {
            if let Some(replay) = &self.replay {
                return replay.clone();
            }
            let bounds = Bounds::new(item.limits.value, Cancel::new());
            let mut context = fixture_context(&bounds, item.limits);
            let target = ValueTarget::select(
                item.checked.package(),
                &item.claim.claim_name,
                &item.claim.item.claim,
                context.bounds(),
                context.builder(),
            )
            .unwrap();
            let assignment = [RuntimeValue::Integer(Integer::from(4_i64))];
            match target.evaluate(&assignment, &mut context) {
                Ok(ValueCheckVerdict::Violated(expected)) => {
                    assert!(target
                        .replay(&assignment, &expected, &mut context)
                        .unwrap()
                        .expect("the fixture replay runs within its bounds")
                        .is_some());
                    Recheck::ReproducedWithEvaluatedWitness
                }
                Ok(ValueCheckVerdict::Holds) => Recheck::Inconclusive,
                other => panic!("reference evaluation must decide the fixture: {other:?}"),
            }
        }
    }

    fn document(outcome: &xtask::Outcome) -> Value {
        serde_json::from_str(&outcome.stdout).unwrap()
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-1")]
    fn agreeing_backends_pass() {
        let outcome = Corpus::new()
            .run(&FixtureProvider::new(Plan::Reference, 2), &[])
            .unwrap();
        assert_eq!(outcome.code, 0, "{}", outcome.stdout);
        let report = document(&outcome);
        assert_eq!(report["counts"]["agree"], 2);
        for (index, (vector, result, category)) in
            [("P", "proved", "success"), ("R", "refuted", "violation")]
                .into_iter()
                .enumerate()
        {
            let entry = &report["entries"][index];
            assert_eq!(entry["vector"], vector);
            assert_eq!(entry["request_index"], 0);
            assert_eq!(entry["capability"], "V1-TOOL-004");
            assert_eq!(entry["settlement"], "agree");
            assert_eq!(entry["candidates"].as_array().unwrap().len(), 2);
            for (candidate_index, candidate) in
                entry["candidates"].as_array().unwrap().iter().enumerate()
            {
                let backend = format!("reference-{candidate_index}");
                assert_eq!(candidate["backend"], backend);
                assert_eq!(candidate["disposition"], "supported");
                assert_eq!(candidate["record"]["category"], category);
                assert_eq!(candidate["record"]["request_index"], 0);
                assert_eq!(
                    candidate["record"]["record"],
                    json!({
                        "backend":backend, "settled_by":"result", "result":result,
                        "basis":{"type":"exhaustive"}, "cause":null
                    })
                );
                if result == "refuted" {
                    assert_eq!(
                        candidate["replay"],
                        json!({"result":"reproduced-with-evaluated-witness"})
                    );
                    assert_eq!(
                        candidate["record"]["counterexample"]["values"][0]["value"],
                        json!({"type":"integer","value":"4"})
                    );
                } else {
                    assert!(candidate["replay"].is_null());
                }
            }
        }
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-2")]
    fn conflicting_verdicts_fail_the_gate() {
        let outcome = Corpus::new()
            .run(&FixtureProvider::new(Plan::WrongProof, 2), &[])
            .unwrap();
        assert_eq!(outcome.code, 1);
        let report = document(&outcome);
        assert_eq!(report["entries"][0]["settlement"], "agree");
        assert_eq!(report["entries"][1]["settlement"], "conflict");
        assert_eq!(report["entries"][1]["vector"], "R");
        assert_eq!(report["entries"][1]["request_index"], 0);
        for (index, result) in ["refuted", "proved"].into_iter().enumerate() {
            let candidate = &report["entries"][1]["candidates"][index];
            let backend = format!("reference-{index}");
            assert_eq!(candidate["backend"], backend);
            assert_eq!(
                candidate["record"]["record"],
                json!({
                    "backend":backend, "settled_by":"result", "result":result,
                    "basis":{"type":"exhaustive"}, "cause":null
                })
            );
        }
        assert_eq!(
            report["entries"][1]["candidates"][0]["record"]["record"]["result"],
            "refuted"
        );
        assert_eq!(
            report["entries"][1]["candidates"][1]["record"]["record"]["result"],
            "proved"
        );
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-2")]
    fn a_wrong_proof_from_one_backend_fails() {
        let outcome = Corpus::new()
            .run(&FixtureProvider::new(Plan::WrongProof, 2), &[])
            .unwrap();
        assert_eq!(outcome.code, 1);
        assert_eq!(document(&outcome)["counts"]["conflict"], 1);
    }

    fn record(result: &str) -> CandidateRecord {
        CandidateRecord {
            backend: result.to_owned(),
            disposition: Negotiated::Supported,
            record: Some(
                json!({"category":if result == "proved" {"success"} else {"violation"},"record":{"result":result},
                "counterexample":{"values":[{"parameter":"x","value":{"value":"12"}}]}}),
            ),
            declared_domain: None,
            replay: if result == "refuted" {
                Some(Recheck::ReproducedWithEvaluatedWitness)
            } else {
                None
            },
            not_compared: None,
        }
    }

    fn compare(candidates: &mut [CandidateRecord]) -> Settlement {
        let limits = fsl_replay::CallerLimits::default();
        let bounds = Bounds::new(limits.value, Cancel::new());
        let context = fixture_context(&bounds, &limits);
        gate::compare(candidates, context.bounds(), context.builder())
            .unwrap_or_else(|stop| panic!("bounded fixture comparison stopped: {stop:?}"))
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-3")]
    fn bounded_proofs_compare_only_inside_the_declared_domain() {
        let settle = |mut candidates: Vec<CandidateRecord>, expected: &str, code| {
            let settlement = compare(&mut candidates);
            let outcome = gate::report(
                vec![Entry {
                    vector: "bounded".into(),
                    request_index: Some(0),
                    capability: "V1-TOOL-004".into(),
                    settlement,
                    candidates,
                    failure: None,
                }],
                false,
            )
            .unwrap();
            assert_eq!(outcome.code, code, "{}", outcome.stdout);
            let report = document(&outcome);
            assert_eq!(report["entries"][0]["settlement"], expected);
            report["entries"][0].clone()
        };
        let mut proof = record("proved");
        proof.record.as_mut().unwrap()["record"]["basis"] =
            json!({"type":"bounded-complete","depth":3});
        let mut records = [proof.clone(), record("refuted")];
        assert_eq!(compare(&mut records), Settlement::Conflict);
        let entry = settle(records.to_vec(), "conflict", 1);
        assert_eq!(
            entry["candidates"][0]["record"]["record"]["basis"],
            json!({"type":"bounded-complete","depth":3})
        );
        proof.declared_domain = Some(vec![DomainBound {
            parameter: json!("x"),
            lower: "0".into(),
            upper: "10".into(),
        }]);
        records = [proof, record("refuted")];
        assert_eq!(compare(&mut records), Settlement::NotCompared);
        assert!(records[0]
            .not_compared
            .as_ref()
            .unwrap()
            .contains("declared domain"));
        let entry = settle(records.to_vec(), "not-compared", 0);
        assert_eq!(
            entry["candidates"][0]["declared_domain"],
            json!([{"parameter":"x","lower":"0","upper":"10"}])
        );
        assert!(entry["candidates"][0]["not_compared"]
            .as_str()
            .unwrap()
            .contains("declared domain"));
        records[1].record.as_mut().unwrap()["counterexample"]["values"][0]["value"]["value"] =
            json!("4");
        assert_eq!(compare(&mut records), Settlement::Conflict);
        settle(records.to_vec(), "conflict", 1);
        for category in ["inconclusive", "incomplete", "unsupported", "tested"] {
            let mut other = record("inconclusive");
            other.record.as_mut().unwrap()["category"] = json!(category);
            let mut records = [record("proved"), other];
            assert_eq!(compare(&mut records), Settlement::NotCompared);
            assert!(records[1].not_compared.as_ref().unwrap().contains(category));
            let entry = settle(records.to_vec(), "not-compared", 0);
            assert!(entry["candidates"][1]["not_compared"]
                .as_str()
                .unwrap()
                .contains(category));
        }
        let mut reached = record("inconclusive");
        reached.record.as_mut().unwrap()["category"] = json!("inconclusive");
        reached.record.as_mut().unwrap()["record"]["cause"] =
            json!({"kind":"bound-reached","depth":3});
        let entry = settle(vec![record("proved"), reached], "not-compared", 0);
        assert_eq!(
            entry["candidates"][1]["record"]["record"]["cause"],
            json!({"kind":"bound-reached","depth":3})
        );
        assert!(entry["candidates"][1]["not_compared"]
            .as_str()
            .unwrap()
            .contains("inconclusive"));
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-4")]
    fn a_wrong_refutation_from_one_backend_fails() {
        let outcome = Corpus::new()
            .run(&FixtureProvider::new(Plan::WrongRefutation, 2), &[])
            .unwrap();
        assert_eq!(outcome.code, 1);
        assert_eq!(document(&outcome)["entries"][0]["settlement"], "conflict");
        let report = document(&outcome);
        let candidate = &report["entries"][0]["candidates"][1];
        assert_eq!(report["entries"][0]["vector"], "P");
        assert_eq!(candidate["backend"], "reference-1");
        assert_eq!(candidate["record"]["record"]["backend"], "reference-1");
        assert_eq!(candidate["record"]["record"]["result"], "refuted");
        assert_eq!(candidate["record"]["category"], "violation");
        assert_eq!(
            document(&outcome)["entries"][0]["candidates"][1]["replay"]["result"],
            "inconclusive"
        );
        let outcome = Corpus::new()
            .run(&FixtureProvider::new(Plan::Inconclusive, 2), &[])
            .unwrap();
        assert_eq!(outcome.code, 0);
        assert_eq!(document(&outcome)["counts"]["not-compared"], 2);
        let report = document(&outcome);
        assert_eq!(
            report["entries"][0]["candidates"][0]["record"]["record"]["result"],
            "proved"
        );
        assert_eq!(
            report["entries"][0]["candidates"][1]["record"]["record"]["cause"],
            json!({"kind":"replay-parity"})
        );
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-5")]
    fn preflight_refusals_run_no_backend() {
        let corpus = Corpus::new();
        let mut provider = FixtureProvider::new(Plan::Reference, 2);
        provider.missing_tool = true;
        let error = corpus
            .run(&provider, &[])
            .err()
            .expect("missing tool refuses");
        assert_eq!(error.exit_code(), 2);
        assert!(error.to_string().contains("reference-0: missing test-tool"));
        for options in [
            &["--limit", "s3.nodes=ten"][..],
            &["--capability", "CAP-Z"][..],
        ] {
            let error = corpus
                .run(&provider, options)
                .err()
                .expect("invalid operand refuses");
            assert_eq!(error.exit_code(), 2);
            assert!(error.to_string().contains(options[1]), "{error}");
            let output = Command::new(env!("CARGO_BIN_EXE_xtask"))
                .env("FSL", std::env::current_exe().unwrap())
                .args(["backend-agreement", "--corpus"])
                .arg(corpus.directory.path())
                .args(options)
                .output()
                .unwrap();
            assert_eq!(
                output.status.code(),
                Some(2),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(String::from_utf8_lossy(&output.stderr).contains(options[1]));
            assert!(output.stdout.is_empty());
        }
        assert_eq!(provider.calls.load(Ordering::SeqCst), 0);
        let provider = FixtureProvider::new(Plan::Reference, 1);
        let error = corpus
            .run(&provider, &[])
            .err()
            .expect("no comparable item refuses");
        assert_eq!(error.exit_code(), 2);
        assert!(error.to_string().contains("no-comparable-item"));
        assert_eq!(provider.calls.load(Ordering::SeqCst), 0);
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-5")]
    fn a_case_with_one_backend_only_is_reported_not_silently_counted_as_agreement() {
        let mut candidates = [record("proved")];
        let settlement = compare(&mut candidates);
        assert_eq!(settlement, Settlement::NotCompared);
        assert!(candidates[0].not_compared.is_some());
        let outcome = gate::report(
            vec![Entry {
                vector: "single".into(),
                request_index: Some(0),
                capability: "V1-TOOL-004".into(),
                settlement,
                candidates: candidates.into(),
                failure: None,
            }],
            false,
        )
        .unwrap();
        assert_eq!(document(&outcome)["counts"]["agree"], 0);
        assert_eq!(document(&outcome)["counts"]["not-compared"], 1);
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-6")]
    fn repeated_reports_are_byte_equal_and_sorted_by_vector_then_index() {
        let mut corpus = Corpus::new();
        corpus.document["vectors"].as_array_mut().unwrap().reverse();
        let provider = FixtureProvider::new(Plan::Reference, 2);
        let first = corpus.run(&provider, &[]).unwrap();
        let second = corpus.run(&provider, &[]).unwrap();
        assert_eq!(first.stdout, second.stdout);
        let report = document(&first);
        assert_eq!(report["entries"][0]["vector"], "P");
        assert_eq!(report["entries"][1]["vector"], "R");
        let candidates = vec![record("proved"), record("proved")];
        let entries = [("R", 9), ("P", 10), ("R", 1), ("P", 2)].map(|(vector, index)| Entry {
            vector: vector.into(),
            request_index: Some(index),
            capability: "V1-TOOL-004".into(),
            settlement: Settlement::Agree,
            candidates: candidates.clone(),
            failure: None,
        });
        let first = gate::report(entries.to_vec(), false).unwrap();
        let second = gate::report(entries.into_iter().rev().collect(), false).unwrap();
        assert_eq!(first.stdout, second.stdout);
        let ordered = document(&first)["entries"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| {
                (
                    entry["vector"].as_str().unwrap().to_owned(),
                    entry["request_index"].as_u64().unwrap(),
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            ordered,
            vec![
                ("P".into(), 2),
                ("P".into(), 10),
                ("R".into(), 1),
                ("R".into(), 9)
            ]
        );
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-7")]
    fn a_requires_bound_candidate_never_runs() {
        let provider = FixtureProvider::new(Plan::RequiresBound, 2);
        let outcome = Corpus::new().run(&provider, &[]).unwrap();
        assert_eq!(outcome.code, 0);
        assert_eq!(provider.calls.load(Ordering::SeqCst), 2);
        assert_eq!(document(&outcome)["counts"]["not-compared"], 2);
        assert_eq!(
            document(&outcome)["entries"][0]["candidates"][1]["disposition"],
            "requires-bound"
        );
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-8")]
    fn compile_refusals_do_not_fail_but_missing_source_does() {
        let provider = FixtureProvider::new(Plan::Reference, 2);
        let mut corpus = Corpus::new();
        corpus.add("T", "language \"ix:native\" edition \"1-draft\"; profile v = \"filament.value.complete/v1\"; function Wrong using v(): Boolean pure { 1 }");
        let outcome = corpus.run(&provider, &[]).unwrap();
        assert_eq!(outcome.code, 0, "{}", outcome.stdout);
        assert_eq!(document(&outcome)["counts"]["not-compiled"], 1);
        let report = document(&outcome);
        assert_eq!(report["entries"][2]["vector"], "T");
        assert_eq!(report["entries"][2]["settlement"], "not-compiled");
        assert_eq!(report["entries"][2]["failure"]["code"], "ill_typed");
        fs::remove_file(corpus.directory.path().join("T.native")).unwrap();
        let outcome = corpus.run(&provider, &[]).unwrap();
        assert_eq!(outcome.code, 1);
        assert_eq!(document(&outcome)["counts"]["tool-failure"], 1);
        assert_eq!(document(&outcome)["counts"]["agree"], 2);
        let missing = document(&outcome);
        assert_eq!(missing["entries"][2]["failure"]["path"], "T.native");
        let expected_io = fs::canonicalize(corpus.directory.path().join("T.native"))
            .unwrap_err()
            .to_string();
        assert_eq!(missing["entries"][2]["failure"]["io"], expected_io);
        assert_eq!(missing["entries"][0], report["entries"][0]);
        assert_eq!(missing["entries"][1], report["entries"][1]);
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-6", "FR-448-AC-8")]
    fn compiled_vectors_without_verification_items_remain_in_the_report() {
        let provider = FixtureProvider::new(Plan::Reference, 2);
        let mut corpus = Corpus::new();
        // These vectors have no explicit selection. Compilation alone does not
        // establish a pair of comparable backend records, even for x + 1.
        corpus.add("A", "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction Claim using v(x: Int[0,10]): Int[1,11] pure { x + 1 }\n");
        corpus.add("B", FAILS);
        corpus.add("D", "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nrecord Data { x: Integer; }\n");
        let outcome = corpus.run(&provider, &[]).unwrap();
        let report = document(&outcome);
        assert_eq!(outcome.code, 0, "{}", outcome.stdout);
        assert_eq!(report["entries"].as_array().unwrap().len(), 5);
        assert_eq!(report["entries"][0]["vector"], "A");
        assert_eq!(report["entries"][0]["settlement"], "not-compared");
        assert!(report["entries"][0]["candidates"]
            .as_array()
            .unwrap()
            .is_empty());
        assert!(report["entries"][0]["failure"].is_object());
        assert_eq!(
            report["entries"][1]["failure"]["reason"],
            "no-resolved-verification-item"
        );
        assert_eq!(report["entries"][1]["vector"], "B");
        assert_eq!(report["entries"][2]["vector"], "D");
        assert_eq!(
            report["entries"][2]["failure"]["reason"],
            "no-resolved-verification-item"
        );
        assert_eq!(report["counts"]["agree"], 2);
        assert_eq!(report["counts"]["not-compared"], 3);
        assert_eq!(provider.calls.load(Ordering::SeqCst), 4);
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-9")]
    fn replay_refusals_are_not_definite_and_faults_fail() {
        let mut provider = FixtureProvider::new(Plan::WrongProof, 2);
        // A zero value bound stops the corpus at stage assembly, before any
        // replay; the replay refusal is the first bound the assembly admits.
        let mut attempts = Vec::new();
        let outcome = (1..=64u32)
            .find_map(|bound| {
                let limit = format!("value.value_occurrences={bound}");
                match Corpus::new().run(&provider, &["--limit", &limit]) {
                    Ok(outcome)
                        if document(&outcome)["entries"][1]["candidates"][0]["replay"]["code"]
                            == "resource_exhausted" =>
                    {
                        Some(outcome)
                    }
                    Ok(outcome) => {
                        let entry = document(&outcome)["entries"][1].to_string();
                        attempts.push(format!(
                            "{limit}: code {} entry {}",
                            outcome.code,
                            entry.chars().take(700).collect::<String>()
                        ));
                        None
                    }
                    Err(error) => {
                        attempts.push(format!("{limit}: {error:?}"));
                        None
                    }
                }
            })
            .unwrap_or_else(|| {
                panic!(
                    "no replay bound refuses: {}",
                    attempts
                        .iter()
                        .take(2)
                        .cloned()
                        .collect::<Vec<_>>()
                        .join("; ")
                )
            });
        assert_eq!(outcome.code, 0);
        assert_eq!(
            document(&outcome)["entries"][1]["settlement"],
            "not-compared"
        );
        assert_eq!(
            document(&outcome)["entries"][1]["candidates"][0]["replay"]["code"],
            "resource_exhausted"
        );
        let candidate = &document(&outcome)["entries"][1]["candidates"][0];
        assert_eq!(
            candidate["replay"],
            json!({"result":"refused","code":"resource_exhausted","cause":"replay-accounting-limit"})
        );
        assert_eq!(candidate["record"]["record"]["result"], "refuted");
        assert!(candidate["not_compared"]
            .as_str()
            .unwrap()
            .contains("not reproduced"));
        provider.replay = Some(Recheck::Fault {
            detail: "injected-replay-invariant".into(),
        });
        let outcome = Corpus::new().run(&provider, &[]).unwrap();
        assert_eq!(outcome.code, 1);
        assert_eq!(
            document(&outcome)["entries"][1]["settlement"],
            "tool-failure"
        );
        assert_eq!(
            document(&outcome)["entries"][1]["candidates"][0]["replay"],
            json!({"result":"fault","detail":"injected-replay-invariant"})
        );
    }
}
