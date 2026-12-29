// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked replay of timed probabilistic undefined paths.

use super::*;
use serde_json::Value;

#[test]
fn timed_probability_mode_keeps_native_witness_and_only_checked_mode_replays() {
    let mut document: Value = serde_json::from_slice(&crate::timed_world::document(
        &[],
        &[("drop", &[])],
    ))
    .expect("the timed fixture emits JSON");
    let operation = &mut document["types"][1]["operations"][0];
    operation["params"] = serde_json::json!([{
        "identity": crate::timed_world::ident("Call/drop/b"),
        "name": "b",
        "typeRef": crate::timed_world::ident("Phase"),
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"generated": {
            "generatorIdentity": crate::timed_world::ident("Call/drop/b"),
            "generatorVersion": "1.0.0",
            "inputIdentities": [crate::timed_world::ident("Call/drop/b")]
        }}
    }]);
    operation["frame"]["deletes"] = serde_json::json!([crate::timed_world::ident("Call")]);
    let body = format!(
        "{}\
         post Drop using v on M::Call::drop {{ (b = 0 and count(o in M::calls where true) = 0) or (b = 1 and count(o in M::calls where true) = 1) }}\n\
         random Call::drop(b) ~ {{ 0: 1, 1: 1 }};\n\
         delay M::Call::drop ~ discrete {{ 1 ms: 1 }};\n\
         probabilistic UndefinedHalf using timed on M over (c: M::Call) under every scheduler on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.5 [ always[0 ms, 3 ms] holds(c.phase = 0) ] }}\n",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world(
        &document.to_string().into_bytes(),
        "profile timed = \"filament.temporal.timed/v1\";\n",
        &body,
    );
    let engines = Engines::fsl().expect("the linked engines are admitted");

    let settle = |mode| {
        let request = fsl_analyze::exact_probabilistic::ProductRequest {
            subject: fsl_eval::model_subject::ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim: crate::claims::claim_ref(world.package.checker_record(), "UndefinedHalf"),
            limits: fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        };
        let item = fsl_analyze::analyze::exact_probabilistic_item_with_evidence(
            RequestIndex::new(0),
            request,
            crate::route::value_limits(),
            mode,
        );
        let root = crate::route::TestRoot::new();
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let mut records = analyze_items(
            &engines,
            vec![item],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the exact item is admitted");
        let record = records.remove(0);
        assert!(matches!(
            record.terminal().expect("terminal").value().native_value(),
            TerminalValue::Refuted
        ));
        assert_eq!(
            record.native_probabilistic_witness().is_some(),
            !mode.is_checked()
        );
        assert_eq!(
            record.probabilistic_counterexample.is_some(),
            mode.is_checked()
        );
        assert_eq!(record.probabilistic_replay_completed(), mode.is_checked());
        let item = record
            .outcome_item(world.package.checked(), &root.exec(), &mut output_admission)
            .expect("an outcome item")
            .expect("the native witness is spelled");
        serde_json::to_value(item).expect("the item writes")
    };

    let unchecked = settle(fsl_foundation::evidence::EvidenceMode::Off);
    let checked = settle(fsl_foundation::evidence::EvidenceMode::Checked);
    assert_eq!(unchecked["counterexample"], checked["counterexample"]);
}

const DROP_OPERATION: &str = r#"{"node":"ix://test/timed/Call/drop","package":"test/timed"}"#;
const AA_DROP_OPERATION: &str = r#"{"node":"ix://test/timed/Call/aa_drop","package":"test/timed"}"#;
const AA_KEEP_OPERATION: &str = r#"{"node":"ix://test/timed/Call/aa_keep","package":"test/timed"}"#;
const ZZ_DROP_OPERATION: &str = r#"{"node":"ix://test/timed/Call/zz_drop","package":"test/timed"}"#;
const ZZ_KEEP_OPERATION: &str = r#"{"node":"ix://test/timed/Call/zz_keep","package":"test/timed"}"#;

/// Timed formula, Until, elapsed-quantile and every-scheduler undefined routes
/// retain their complete pre-read control, product key, cause and time.
#[trace(
    "FR-202-AC-24",
    "FR-202-AC-25",
    "FR-202-AC-26",
    "FR-196-AC-13",
    "FR-203-AC-5",
    "FR-1042-AC-11",
    "FSpec-FR-411-AC-12",
    "FSpec-FR-413-AC-7"
)]
#[test]
fn timed_always_undefined_replays_at_any_threshold_and_rejects_decided_control() {
    let mut document: Value = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[("drop", &[]), ("keep", &[])],
    ))
    .expect("the timed fixture emits JSON");
    let operation = &mut document["types"][1]["operations"][0];
    operation["params"] = serde_json::json!([{
        "identity": crate::timed_world::ident("Call/drop/b"),
        "name": "b",
        "typeRef": crate::timed_world::ident("Phase"),
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"generated": {
            "generatorIdentity": crate::timed_world::ident("Call/drop/b"),
            "generatorVersion": "1.0.0",
            "inputIdentities": [crate::timed_world::ident("Call/drop/b")]
        }}
    }]);
    operation["frame"]["deletes"] = serde_json::json!([crate::timed_world::ident("Call")]);
    let body = format!(
        "{}\
         post Drop using v on M::Call::drop {{ (b = 0 and count(o in M::calls where true) = 0) or (b = 1 and count(o in M::calls where true) = 1) }}\n\
         random Call::drop(b) ~ {{ 0: 1, 1: 1 }};\n\
         reward R on M::Call::drop = 0;\n\
         delay M::Call::drop ~ discrete {{ 1 ms: 1 }};\n\
         delay M::Call::keep ~ discrete {{ 2 ms: 1 }};\n\
         workload Even on M {{ weight Call::drop = 1; weight Call::keep = 0; }}\n\
         probabilistic UndefinedHalf using timed on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.5 [ always[0 ms, 3 ms] holds(c.phase = 0) ] }}\n\
         probabilistic UndefinedSmall using timed on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.01 [ always[0 ms, 3 ms] holds(c.phase = 0) ] }}\n\
         probabilistic UndefinedUntil using timed on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.5 [ holds(c.phase = 0) until[0 ms, 3 ms] holds(c.phase = 1) ] }}\n\
         probabilistic UndefinedElapsed using timed on M over (c: M::Call) under every scheduler on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ quantile 0.5 of (elapsed from holds(c.phase = 0) until holds(c.phase = 1) within 3 ms) <= 1 ms }}\n\
         probabilistic UndefinedElapsedRegion using timed on M over (c: M::Call) under every scheduler on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ quantile 0.5 of (elapsed from holds(c.phase = 0) until holds(c.phase = 1) within 3 ms) >= 1 ms }}\n\
         probabilistic UndefinedEvery using timed on M over (c: M::Call) under every scheduler on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.5 [ always[0 ms, 3 ms] holds(c.phase = 0) ] }}\n\
         probabilistic UndefinedWeightedLongRun using inf on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ long_run_fraction holds(c.phase = 0) weighted by delay >= 0.5 }}\n\
         probabilistic UndefinedEveryWeightedLongRun using inf on M over (c: M::Call) under every scheduler on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ long_run_fraction holds(c.phase = 0) weighted by R >= 0.5 }}\n\
         probabilistic UndefinedMeanTime using timed on M over (c: M::Call) under every scheduler on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ expected elapsed until holds(c.phase = 1) <= 1 ms }}\n\
         probabilistic AlreadyDecided using timed on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.5 [ always[0 ms, 3 ms] holds(c.phase = 1) ] }}\n",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world(
        &document.to_string().into_bytes(),
        "profile timed = \"filament.temporal.timed/v1\";\nprofile inf = \"filament.temporal.infinite-trace/v1\";\n",
        &body,
    );
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let mut records = Vec::new();
    let names = [
        "UndefinedHalf",
        "UndefinedSmall",
        "UndefinedUntil",
        "UndefinedElapsed",
        "UndefinedElapsedRegion",
        "UndefinedEvery",
        "UndefinedWeightedLongRun",
        "UndefinedEveryWeightedLongRun",
        "UndefinedMeanTime",
    ];
    for name in names {
        let claim = crate::claims::claim_ref(world.package.checker_record(), name);
        let request = fsl_analyze::exact_probabilistic::ProductRequest {
            subject: fsl_eval::model_subject::ModelSubject {
                simulation: world.request(),
                proof_bounds: Vec::new(),
            },
            claim,
            limits: fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
        };
        if matches!(name, "UndefinedElapsed" | "UndefinedElapsedRegion") {
            let product = fsl_analyze::exact_probabilistic::build_product(
                fsl_analyze::exact_probabilistic::ProductRequest {
                    subject: fsl_eval::model_subject::ModelSubject {
                        simulation: world.request(),
                        proof_bounds: Vec::new(),
                    },
                    claim,
                    limits: fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                },
                &crate::prob_world::item_exec(
                    &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                ),
                &Cancel::new(),
                crate::prob_world::native_operations::NativeProbabilityOperations,
            );
            assert!(
                matches!(
                    product,
                    Ok(fsl_analyze::exact_probabilistic::ProbBuild::Undefined(_))
                ),
                "elapsed measure build did not stop at its undefined read: {product:#?}"
            );
        }
        if matches!(
            name,
            "UndefinedWeightedLongRun" | "UndefinedEveryWeightedLongRun"
        ) {
            let product = fsl_analyze::exact_probabilistic::build_product(
                fsl_analyze::exact_probabilistic::ProductRequest {
                    subject: fsl_eval::model_subject::ModelSubject {
                        simulation: world.request(),
                        proof_bounds: Vec::new(),
                    },
                    claim,
                    limits: fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                },
                &crate::prob_world::item_exec(
                    &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                ),
                &Cancel::new(),
                crate::prob_world::native_operations::NativeProbabilityOperations,
            );
            assert!(
                matches!(
                    product,
                    Ok(fsl_analyze::exact_probabilistic::ProbBuild::Undefined(_))
                ),
                "weighted long-run build did not stop at its undefined read: {product:#?}"
            );
        }
        if name == "UndefinedMeanTime" {
            let product = fsl_analyze::exact_probabilistic::build_product(
                fsl_analyze::exact_probabilistic::ProductRequest {
                    subject: fsl_eval::model_subject::ModelSubject {
                        simulation: world.request(),
                        proof_bounds: Vec::new(),
                    },
                    claim,
                    limits: fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                },
                &crate::prob_world::item_exec(
                    &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                ),
                &Cancel::new(),
                crate::prob_world::native_operations::NativeProbabilityOperations,
            );
            assert!(
                matches!(
                    product,
                    Ok(fsl_analyze::exact_probabilistic::ProbBuild::Undefined(_))
                ),
                "mean-time build did not stop at its undefined read: {product:#?}"
            );
        }
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item =
            exact_probabilistic_item(RequestIndex::new(0), request, crate::route::value_limits());
        records.extend({
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let analysis_root = crate::route::TestRoot::new();
            analyze_items(
                &engines,
                vec![item],
                analysis_root.bounds().cancel(),
                &analysis_root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        });
    }
    assert_eq!(records.len(), 9);
    for (name, record) in names.iter().zip(&records) {
        assert!(
            matches!(
                record
                    .terminal()
                    .unwrap_or_else(|| panic!("{name} did not settle: {record:#?}"))
                    .value()
                    .native_value(),
                TerminalValue::Refuted
            ),
            "{name} record: {record:#?}"
        );
        let witness = record
            .probabilistic_counterexample
            .as_ref()
            .unwrap_or_else(|| panic!("{name} has no replayed undefined path"));
        assert_eq!(
            witness.mass().expect("replayed path-set mass"),
            &ratio(1, 2)
        );
        let undefined = witness.undefined().expect("the undefined read is replayed");
        let product_key: Value =
            serde_json::from_slice(undefined.product_state.as_bytes()).unwrap();
        assert_eq!(
            product_key[0], "filament.probability-product-key/v1",
            "{name} key schema"
        );
        let expected_route = if *name == "UndefinedElapsedRegion" {
            "region"
        } else {
            "digital"
        };
        assert_eq!(product_key[4][1][0], expected_route, "{name} timed route");
        if *name != "UndefinedElapsedRegion" {
            assert_eq!(product_key[4][1][4][0][1], "1", "{name} clock value");
        }
        let expected_monitor = match *name {
            "UndefinedHalf" | "UndefinedSmall" | "UndefinedEvery" => {
                serde_json::json!(["deadline", "always", "pending"])
            }
            "UndefinedUntil" => serde_json::json!(["deadline", "until", "pending"]),
            "UndefinedElapsed" => serde_json::json!(["measure", null, "active"]),
            "UndefinedElapsedRegion" => serde_json::json!(["measure", null, "active"]),
            "UndefinedWeightedLongRun" | "UndefinedEveryWeightedLongRun" | "UndefinedMeanTime" => {
                Value::Null
            }
            _ => panic!("unexpected timed undefined fixture: {name}"),
        };
        assert_eq!(product_key[5], expected_monitor, "{name} monitor key");
        assert!(product_key[7].is_null(), "{name} has no pending tie");
        assert_eq!(undefined.evaluation.site.position, 1, "{name}");
        assert_eq!(
            undefined.evaluation.site.time.as_ref().unwrap().stamp,
            ratio(1, 1),
            "{name} pre-read time"
        );
        assert_eq!(undefined.path.paths[0].steps.len(), 1, "{name} path length");
        assert_eq!(
            undefined.path.paths[0].steps[0].elapsed,
            ratio(1, 1),
            "{name} transition duration"
        );
        assert_eq!(
            undefined.path.paths[0].steps[0]
                .action
                .as_ref()
                .unwrap()
                .operation,
            DROP_OPERATION,
            "{name} undefined-producing action"
        );
        assert_eq!(
            witness.wire.as_ref().unwrap()["evidence"]["undefined"]["cause"],
            serde_json::json!("absent-key"),
            "{name} undefined cause"
        );
        if *name == "UndefinedMeanTime" {
            assert_eq!(
                witness.wire.as_ref().unwrap()["bound"],
                serde_json::json!({
                    "type": "expected-elapsed",
                    "comparison": "less-or-equal",
                    "threshold": {"numerator": "1", "denominator": "1"}
                }),
                "MeanTime preserves expected-elapsed bound semantics"
            );
        }
        let every_scheduler = matches!(
            *name,
            "UndefinedElapsed"
                | "UndefinedElapsedRegion"
                | "UndefinedEvery"
                | "UndefinedEveryWeightedLongRun"
                | "UndefinedMeanTime"
        );
        // A scheduler row is emitted only for a genuine scheduler choice.
        // These claims' undefined path has a uniquely earliest due identity.
        let unique_due_winner = matches!(
            *name,
            "UndefinedElapsed"
                | "UndefinedElapsedRegion"
                | "UndefinedEvery"
                | "UndefinedEveryWeightedLongRun"
                | "UndefinedMeanTime"
        );
        assert_eq!(
            undefined.path.scheduler.len(),
            usize::from(every_scheduler && !unique_due_winner),
            "{name} scheduler rows"
        );
        if every_scheduler && !unique_due_winner {
            let first_choice = undefined
                .path
                .paths
                .iter()
                .find_map(|path| path.steps.first())
                .map(|step| step.choice.clone())
                .expect("a scheduler row has an observed first step");
            assert_eq!(
                undefined.path.scheduler[0].1,
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(first_choice),
                "{name} selected scheduler action"
            );
        }
    }
    let every = records[5]
        .probabilistic_counterexample
        .as_ref()
        .expect("Every's selected drop path is replayed");
    let every_undefined = every
        .undefined()
        .expect("Every has a checked undefined path");
    let system = fsl_eval::simulation::model::ModelSystem::new(
        world.request(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let subject = world.checker();
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let keep = system
        .actions(&initial, &mut crate::route::TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .into_iter()
        .find(|action| action.identity.operation.contains("/keep"))
        .expect("keep is enabled beside drop");
    let mut forged_keep = super::copy_undefined_with_system(&world.system(), every_undefined);
    forged_keep.path.paths[0].steps[0].choice = fsl_replay::ProductAction::Identity(
        fsl_replay::Schedule::of(&system, &keep.identity).unwrap(),
    );
    assert!(matches!(
        subject.replay_undefined(
            &forged_keep.path.item,
            &forged_keep,
            &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            &Cancel::new(),
        ),
        Err(fsl_replay::ProbabilityWitnessError::Refused)
    ));
    let witness = records[0]
        .probabilistic_counterexample
        .as_ref()
        .expect("undefined path is replayed");
    let undefined = witness.undefined().expect("the cause is reproduced");
    let initial_key: Value = serde_json::from_slice(undefined.path.initial_key.as_bytes()).unwrap();
    assert_eq!(
        initial_key[5],
        serde_json::json!(["deadline", "always", "pending"])
    );
    assert_eq!(
        initial_key[4][1][5],
        serde_json::json!(["deadline", "3", "0"])
    );
    assert_eq!(undefined.path.paths.len(), 1);
    assert_eq!(undefined.path.paths[0].steps.len(), 1);
    assert_eq!(undefined.path.paths[0].steps[0].elapsed, ratio(1, 1));
    assert_eq!(undefined.evaluation.site.position, 1);
    assert_eq!(
        undefined.evaluation.site.time.as_ref().unwrap().stamp,
        ratio(1, 1)
    );
    assert_eq!(
        undefined.evaluation.site.time.as_ref().unwrap().clocks,
        Vec::<Rational>::new()
    );
    assert_eq!(
        witness.mass().expect("replayed path-set mass"),
        &ratio(1, 2)
    );
    assert_eq!(
        witness.wire.as_ref().unwrap()["evidence"]["undefined"]["cause"],
        "absent-key"
    );
    let key: Value = serde_json::from_slice(undefined.product_state.as_bytes()).unwrap();
    assert_eq!(key[5], serde_json::json!(["deadline", "always", "pending"]));
    assert_eq!(key[4][1][5], serde_json::json!(["deadline", "3", "1"]));
    assert_eq!(key[4][1][4][0][1], "1");

    let decided = crate::claims::claim_ref(world.package.checker_record(), "AlreadyDecided");
    let mut forged = super::copy_undefined_with_system(&world.system(), undefined);
    forged.path.item = claim_identity(decided).unwrap();
    assert!(matches!(
        subject.replay_undefined(
            &forged.path.item,
            &forged,
            &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            &Cancel::new(),
        ),
        Ok(fsl_replay::ProbabilityWitnessReplay::Parity)
    ));

    let limits = fsl_analyze::exact_probabilistic::ExactProbLimits {
        max_witness_paths: 0,
        ..Default::default()
    };
    assert!(matches!(
        subject.replay_undefined(&undefined.path.item, undefined, &limits, &Cancel::new(),),
        Err(fsl_replay::ProbabilityWitnessError::Limit {
            limit: fsl_replay::ModelCheckLimit::ExactProbMaxWitnessPaths,
            value: 0,
        })
    ));
    let cancelled = Cancel::new();
    cancelled.cancel(filament_exact::CancelCause::Requested);
    assert!(matches!(
        subject.replay_undefined(
            &undefined.path.item,
            undefined,
            &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            &cancelled,
        ),
        Err(fsl_replay::ProbabilityWitnessError::Graph(
            fsl_replay::ExactProbabilityGraphError::Cancelled(
                filament_exact::CancelCause::Requested
            )
        ))
    ));

    let mut forged_timed_key = super::copy_undefined_with_system(&world.system(), undefined);
    forged_timed_key.path.paths[0].steps[0].post_key = forged_timed_key.path.initial_key.clone();
    assert!(matches!(
        subject.replay_undefined(
            &forged_timed_key.path.item,
            &forged_timed_key,
            &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            &Cancel::new(),
        ),
        Ok(fsl_replay::ProbabilityWitnessReplay::Parity)
    ));

    let mut forged_position = super::copy_undefined_with_system(&world.system(), undefined);
    forged_position.evaluation.site.position = 0;
    assert!(matches!(
        subject.replay_undefined(
            &forged_position.path.item,
            &forged_position,
            &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            &Cancel::new(),
        ),
        Ok(fsl_replay::ProbabilityWitnessReplay::Parity)
    ));
}

/// A tied digital race stops at and replays its first undefined selected hop.
#[trace(
    "FR-196-AC-13",
    "FR-203-AC-5",
    "FSpec-FR-411-AC-12",
    "FSpec-FR-413-AC-7"
)]
#[test]
fn timed_undefined_replays_first_undefined_hop_of_a_tied_race() {
    let world = first_hop_undefined_world(1, "Tied", "0: 1, 1: 1");
    assert_first_tied_undefined_hop(&world);
}

#[trace("FR-196-AC-13", "FR-202-AC-24", "FR-202-AC-26", "FR-203-AC-5")]
#[test]
fn timed_undefined_unique_winner_differs_from_the_race_representative() {
    let world = first_hop_undefined_world(2, "every scheduler", "0: 1");
    let claim = crate::claims::claim_ref(world.package.checker_record(), "TiedUndefined");
    let limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
    let request = fsl_analyze::exact_probabilistic::ProductRequest {
        subject: fsl_eval::model_subject::ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim,
        limits,
    };
    let record = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                request,
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(
        record
            .terminal()
            .map(|terminal| terminal.value())
            .is_some_and(|value| matches!(value.native_value(), TerminalValue::Refuted)),
        "{record:#?}"
    );
    let witness = record.probabilistic_counterexample.as_ref().unwrap();
    let undefined = witness
        .undefined()
        .expect("the unique winner's undefined read replays");
    let step = &undefined.path.paths[0].steps[0];
    let source: Value = serde_json::from_slice(undefined.path.initial_key.as_bytes()).unwrap();
    assert!(source[7].is_null(), "the source has no pending tie");
    assert_eq!(step.action.as_ref().unwrap().operation, ZZ_DROP_OPERATION);
    assert_eq!(step.elapsed, ratio(1, 1));
    assert_eq!(undefined.evaluation.site.position, 1);
    let post: Value = serde_json::from_slice(step.post_key.as_bytes()).unwrap();
    assert!(post[7].is_null(), "the unique winner leaves no tied member");

    let system = fsl_eval::simulation::model::ModelSystem::new(
        world.request(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .unwrap()
        .remove(0);
    let actions = system
        .actions(&initial, &mut crate::route::TestRoot::new().exec())
        .unwrap()
        .unwrap();
    let keep = actions
        .iter()
        .find(|action| action.identity.operation == AA_KEEP_OPERATION)
        .unwrap();
    let mut forged = super::copy_undefined_with_system(&world.system(), undefined);
    forged.path.paths[0].steps[0].choice = fsl_replay::ProductAction::Identity(
        fsl_replay::Schedule::of(&system, &keep.identity).unwrap(),
    );
    assert!(
        matches!(
            world
                .checker()
                .replay_undefined(&forged.path.item, &forged, &limits, &Cancel::new()),
            Err(fsl_replay::ProbabilityWitnessError::Refused)
        ),
        "a forged physical choice is refused"
    );
}

fn first_hop_undefined_world(
    keep_delay: u64,
    scheduler: &str,
    draws: &str,
) -> crate::timed_world::World {
    let mut document: Value = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[("aa_keep", &[]), ("zz_drop", &[])],
    ))
    .expect("the timed fixture emits JSON");
    let operations = document["types"][1]["operations"].as_array_mut().unwrap();
    let zz_drop = operations
        .iter_mut()
        .find(|operation| operation["identity"] == crate::timed_world::ident("Call/zz_drop"))
        .expect("the undefined-producing operation is present");
    zz_drop["params"] = serde_json::json!([{
        "identity": crate::timed_world::ident("Call/zz_drop/b"),
        "name": "b",
        "typeRef": crate::timed_world::ident("Phase"),
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"generated": {
            "generatorIdentity": crate::timed_world::ident("Call/zz_drop/b"),
            "generatorVersion": "1.0.0",
            "inputIdentities": [crate::timed_world::ident("Call/zz_drop/b")]
        }}
    }]);
    zz_drop["frame"]["deletes"] = serde_json::json!([crate::timed_world::ident("Call")]);
    let body = format!(
        "{}\
         post Drop using v on M::Call::zz_drop {{ (b = 0 and count(o in M::calls where true) = 0) or (b = 1 and count(o in M::calls where true) = 1) }}\n\
         random Call::zz_drop(b) ~ {{ {draws} }};\n\
         delay M::Call::aa_keep ~ discrete {{ {keep_delay} ms: 1 }};\n\
         delay M::Call::zz_drop ~ discrete {{ 1 ms: 1 }};\n\
         workload Tied on M {{ weight Call::aa_keep = 1; weight Call::zz_drop = 1; }}\n\
         probabilistic TiedUndefined using timed on M over (c: M::Call) under {scheduler} on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.5 [ always[0 ms, 3 ms] holds(c.phase = 0) ] }}\n",
        crate::timed_world::DENSE,
    );
    crate::timed_world::world(
        &document.to_string().into_bytes(),
        "profile timed = \"filament.temporal.timed/v1\";\n",
        &body,
    )
}

fn assert_first_tied_undefined_hop(world: &crate::timed_world::World) {
    let claim = crate::claims::claim_ref(world.package.checker_record(), "TiedUndefined");
    let request = fsl_analyze::exact_probabilistic::ProductRequest {
        subject: fsl_eval::model_subject::ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim,
        limits: fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
    };
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                request,
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert_eq!(records.len(), 1);
    let record = &records[0];
    assert!(matches!(
        record.terminal().unwrap().value().native_value(),
        TerminalValue::Refuted
    ));
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the first undefined read has a positive path");
    let undefined = witness.undefined().expect("the tied path replays");
    let first_undefined = undefined
        .path
        .paths
        .iter()
        .find(|path| path.steps.len() == 1);
    assert!(
        first_undefined.is_some(),
        "tied paths: {:#?}",
        undefined.path.paths
    );
    let steps = &first_undefined.unwrap().steps;
    assert_eq!(
        steps[0].action.as_ref().unwrap().operation,
        ZZ_DROP_OPERATION
    );
    assert_eq!(steps[0].elapsed, ratio(1, 1));
    assert_eq!(undefined.evaluation.site.position, 1);
    assert_eq!(
        undefined.evaluation.site.time.as_ref().unwrap().stamp,
        ratio(1, 1)
    );
    let witness_mass = witness.mass().expect("replayed path-set mass");
    assert!(fixture_less(&ratio(0, 1), witness_mass));
    let post_key: Value = serde_json::from_slice(steps[0].post_key.as_bytes()).unwrap();
    assert_eq!(post_key[7][0], "tied");
    assert_eq!(post_key[7][1].as_array().unwrap().len(), 1);
    assert_eq!(
        post_key[7][1][0][0],
        serde_json::from_str::<Value>(AA_KEEP_OPERATION).unwrap()
    );
    assert_eq!(
        post_key[5],
        serde_json::json!(["deadline", "always", "pending"])
    );
    assert_eq!(
        witness.wire.as_ref().unwrap()["evidence"]["undefined"]["cause"],
        "absent-key"
    );
}

/// A precomputed immediate hop after the first undefined read is excluded
/// from the witness path and cannot advance its site or control.
#[trace(
    "FR-196-AC-13",
    "FR-203-AC-5",
    "FSpec-FR-411-AC-12",
    "FSpec-FR-413-AC-7"
)]
#[test]
fn timed_undefined_tied_chain_stops_at_its_first_undefined_hop() {
    let mut document: Value = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[("aa_drop", &[]), ("zz_keep", &[])],
    ))
    .expect("the timed fixture emits JSON");
    let operation = &mut document["types"][1]["operations"][0];
    operation["params"] = serde_json::json!([{
        "identity": crate::timed_world::ident("Call/aa_drop/b"),
        "name": "b",
        "typeRef": crate::timed_world::ident("Phase"),
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"generated": {
            "generatorIdentity": crate::timed_world::ident("Call/aa_drop/b"),
            "generatorVersion": "1.0.0",
            "inputIdentities": [crate::timed_world::ident("Call/aa_drop/b")]
        }}
    }]);
    operation["frame"]["deletes"] = serde_json::json!([]);
    operation["frame"]["deletes_receiver"] = serde_json::json!(true);
    let body = format!(
        "{}\
         post Drop using v on M::Call::aa_drop {{ b = 0 and count(o in M::calls where true) = 0 }}\n\
         random Call::aa_drop(b) ~ {{ 0: 1 }};\n\
         delay M::Call::aa_drop ~ discrete {{ 1 ms: 1 }};\n\
         delay M::Call::zz_keep ~ discrete {{ 1 ms: 1 }};\n\
         workload Tied on M {{ weight Call::aa_drop = 1; weight Call::zz_keep = 1; }}\n\
         probabilistic FirstUndefined using timed on M over (c: M::Call) under Tied on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.5 [ always[0 ms, 3 ms] holds(c.phase = 0) ] }}\n",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world(
        &document.to_string().into_bytes(),
        "profile timed = \"filament.temporal.timed/v1\";\n",
        &body,
    );
    let claim = crate::claims::claim_ref(world.package.checker_record(), "FirstUndefined");
    let system = fsl_eval::simulation::model::ModelSystem::new(
        world.request(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the tied timed model admits");
    assert!(
        system.source_package().is_some(),
        "the replay package is retained"
    );
    assert!(
        matches!(
            &claim.form(),
            filament_checked::model::probabilistic::ProbForm::Probability {
                event: filament_checked::model::probabilistic::Event::Formula {
                    timed_horizon: Some(_),
                    ..
                },
                ..
            }
        ),
        "the timed formula dispatch is selected: {claim:#?}"
    );
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let initially_enabled = system
        .actions(&initial, &mut crate::route::TestRoot::new().exec())
        .unwrap()
        .unwrap();
    assert!(initially_enabled
        .iter()
        .any(|action| action.identity.operation == AA_DROP_OPERATION));
    assert!(initially_enabled
        .iter()
        .any(|action| action.identity.operation == ZZ_KEEP_OPERATION));
    let drop = system
        .actions(&initial, &mut crate::route::TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .into_iter()
        .find(|action| action.identity.operation == AA_DROP_OPERATION)
        .expect("the first tied hop is enabled");
    let zero_draw = drop
        .draws
        .into_iter()
        .find(|draw| {
            matches!(
                draw.random.as_slice(),
                [filament_exact::Value::Integer(value)] if value == &fixture_integer_value(0)
            )
        })
        .expect("drop(0) removes the bound object");
    let (_, after_drop) = zero_draw
        .successors
        .into_iter()
        .next()
        .expect("drop(0) has one successor");
    assert!(
        system
            .actions(&after_drop, &mut crate::route::TestRoot::new().exec())
            .unwrap()
            .unwrap()
            .iter()
            .all(|action| action.identity.operation != ZZ_KEEP_OPERATION),
        "aa_drop deletes c, so the already-tied zz_keep hop is unavailable"
    );
    let limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
    let product =
        fsl_analyze::exact_probabilistic::build_product(
            fsl_analyze::exact_probabilistic::ProductRequest {
                subject: fsl_eval::model_subject::ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim,
                limits,
            },
            &crate::prob_world::item_exec(
                &fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
            ),
            &Cancel::new(),
            crate::prob_world::native_operations::NativeProbabilityOperations,
        )
        .expect("the first undefined timed read is a product outcome");
    let fsl_analyze::exact_probabilistic::ProbBuild::Undefined(path) = product else {
        panic!("expected the undefined read at the first tied hop: {product:#?}");
    };
    assert_eq!(path.position, 1);
    assert_eq!(path.steps.len(), 1);
    assert_eq!(
        path.steps[0].action.as_ref().unwrap().operation,
        AA_DROP_OPERATION
    );
    // The equal-weight race selects aa_drop(c) first with probability 1/2;
    // its precomputed unavailable suffix does not price this undefined read.
    assert_eq!(path.probability.as_ref(), &ratio(1, 2));

    let engines = Engines::fsl().expect("the linked engines are admitted");
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                fsl_analyze::exact_probabilistic::ProductRequest {
                    subject: fsl_eval::model_subject::ModelSubject {
                        simulation: world.request(),
                        proof_bounds: Vec::new(),
                    },
                    claim,
                    limits,
                },
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert_eq!(records.len(), 1);
    let record = &records[0];
    assert!(
        record
            .terminal()
            .map(|terminal| terminal.value())
            .is_some_and(|value| matches!(value.native_value(), TerminalValue::Refuted)),
        "{record:#?}"
    );
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the first undefined hop replays");
    assert_eq!(
        witness.mass().expect("replayed path-set mass"),
        &ratio(1, 2)
    );
    let undefined = witness
        .undefined()
        .expect("the undefined read is reproduced");
    assert_eq!(undefined.path.paths[0].steps.len(), 1);
    assert_eq!(
        undefined.path.paths[0].steps[0]
            .action
            .as_ref()
            .unwrap()
            .operation,
        AA_DROP_OPERATION
    );
    assert_eq!(undefined.evaluation.site.position, 1);
    let first_post: Value =
        serde_json::from_slice(undefined.path.paths[0].steps[0].post_key.as_bytes()).unwrap();
    assert_eq!(first_post[7][0], "tied");
    assert_eq!(first_post[7][1].as_array().unwrap().len(), 1);
    assert_eq!(
        first_post[7][1][0][0],
        serde_json::from_str::<Value>(ZZ_KEEP_OPERATION).unwrap()
    );
    assert_eq!(
        undefined.evaluation.site.time.as_ref().unwrap().stamp,
        ratio(1, 1)
    );
}

/// A rational delay selects the region certificate and preserves its exact
/// pre-read time through checked replay.
#[trace(
    "FR-196-AC-13",
    "FR-203-AC-5",
    "FSpec-FR-411-AC-12",
    "FSpec-FR-413-AC-7"
)]
#[test]
fn timed_region_undefined_replays_its_exact_clock_key() {
    let mut document: Value = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[("drop", &[]), ("keep", &[])],
    ))
    .expect("the timed fixture emits JSON");
    let operation = &mut document["types"][1]["operations"][0];
    operation["params"] = serde_json::json!([{
        "identity": crate::timed_world::ident("Call/drop/b"),
        "name": "b",
        "typeRef": crate::timed_world::ident("Phase"),
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"generated": {
            "generatorIdentity": crate::timed_world::ident("Call/drop/b"),
            "generatorVersion": "1.0.0",
            "inputIdentities": [crate::timed_world::ident("Call/drop/b")]
        }}
    }]);
    operation["frame"]["deletes"] = serde_json::json!([crate::timed_world::ident("Call")]);
    let body = format!(
        "{}\
         post Drop using v on M::Call::drop {{ (b = 0 and count(o in M::calls where true) = 0) or (b = 1 and count(o in M::calls where true) = 1) }}\n\
         random Call::drop(b) ~ {{ 0: 1, 1: 1 }};\n\
         delay M::Call::drop ~ discrete {{ rational(1, 2) ms: 1 }};\n\
         delay M::Call::keep ~ discrete {{ rational(1, 1) ms: 1 }};\n\
         pre Guard using v on M::Call::drop {{ self.x > 0 ms }}\n\
         workload Even on M {{ weight Call::drop = 1; weight Call::keep = 0; }}\n\
         probabilistic RegionUndefined using timed on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.5 [ always[0 ms, 3 ms] holds(c.phase = 0) ] }}\n",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world(
        &document.to_string().into_bytes(),
        "profile timed = \"filament.temporal.timed/v1\";\n",
        &body,
    );
    let claim = crate::claims::claim_ref(world.package.checker_record(), "RegionUndefined");
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                fsl_analyze::exact_probabilistic::ProductRequest {
                    subject: fsl_eval::model_subject::ModelSubject {
                        simulation: world.request(),
                        proof_bounds: Vec::new(),
                    },
                    claim,
                    limits: fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                },
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert_eq!(records.len(), 1);
    let record = &records[0];
    assert!(matches!(
        record.terminal().unwrap().value().native_value(),
        TerminalValue::Refuted
    ));
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the region undefined path is replayed");
    assert_eq!(
        witness.mass().expect("replayed path-set mass"),
        &ratio(1, 2)
    );
    let undefined = witness.undefined().expect("the region cause is reproduced");
    assert_eq!(undefined.path.paths[0].steps.len(), 1);
    assert_eq!(undefined.path.paths[0].steps[0].elapsed, ratio(1, 2));
    assert_eq!(undefined.evaluation.site.position, 1);
    assert_eq!(
        undefined.evaluation.site.time.as_ref().unwrap().stamp,
        ratio(1, 2)
    );
    let key: Value = serde_json::from_slice(undefined.product_state.as_bytes()).unwrap();
    assert!(key[7].is_null(), "region replay has no pending tie");
    assert_eq!(key[4][1][0], "region");
    assert_eq!(key[4][1][4][0][1], "1");
    assert_eq!(
        witness.wire.as_ref().unwrap()["evidence"]["undefined"]["cause"],
        "absent-key"
    );
}

/// A bounded timed path may revisit the same digital product key at a
/// zero-delay step under a workload. The checked replay admits that cycle,
/// while an every-scheduler witness must reject the repeated key as parity.
#[trace(
    "TC-3153",
    "FR-202-AC-24",
    "FR-202-AC-25",
    "FSpec-FR-411-AC-12",
    "FSpec-FR-413-AC-7"
)]
#[test]
fn timed_bounded_undefined_replay_checks_repeated_product_keys() {
    use fsl_eval::simulation::model::TransitionId;
    use fsl_replay::ProbabilityWitnessReplay;

    let mut document: Value = serde_json::from_slice(&crate::timed_world::document(
        &[],
        &[("drop", &[]), ("keep", &[])],
    ))
    .expect("the timed fixture emits JSON");
    let operations = document["types"][1]["operations"]
        .as_array_mut()
        .expect("the fixture declares operations");
    let drop = operations
        .iter_mut()
        .find(|operation| operation["identity"] == crate::timed_world::ident("Call/drop"))
        .expect("the drop operation is present");
    drop["params"] = serde_json::json!([{
        "identity": crate::timed_world::ident("Call/drop/b"),
        "name": "b",
        "typeRef": crate::timed_world::ident("Phase"),
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"generated": {
            "generatorIdentity": crate::timed_world::ident("Call/drop/b"),
            "generatorVersion": "1.0.0",
            "inputIdentities": [crate::timed_world::ident("Call/drop/b")]
        }}
    }]);
    drop["frame"]["deletes"] = serde_json::json!([crate::timed_world::ident("Call")]);

    let body = format!(
        "{}\
         post Drop using v on M::Call::drop {{ (b = 0 and count(o in M::calls where true) = 0) or (b = 1 and count(o in M::calls where true) = 0) }}\n\
         random Call::drop(b) ~ {{ 0: 1, 1: 1 }};\n\
         delay M::Call::drop ~ discrete {{ 0 ms: 1 }};\n\
         delay M::Call::keep ~ discrete {{ 0 ms: 1 }};\n\
         workload Even on M {{ weight Call::drop = 1; weight Call::keep = 1; }}\n\
         probabilistic Work using timed on M over (c: M::Call) under Even on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.5 [ always[0 ms, 3 ms] holds(c.phase = 0) ] }}\n\
         probabilistic Every using timed on M over (c: M::Call) under every scheduler on origin\n\
             with alpha 0.4, beta 0.4, indifference 0.005\n\
             {{ probability >= 0.5 [ always[0 ms, 3 ms] holds(c.phase = 0) ] }}\n",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world(
        &document.to_string().into_bytes(),
        "profile timed = \"filament.temporal.timed/v1\";\n",
        &body,
    );
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let name = "Work";
    let claim = crate::claims::claim_ref(world.package.checker_record(), name);
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &engines,
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                fsl_analyze::exact_probabilistic::ProductRequest {
                    subject: fsl_eval::model_subject::ModelSubject {
                        simulation: world.request(),
                        proof_bounds: Vec::new(),
                    },
                    claim,
                    limits: fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
                },
                crate::route::value_limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let record = &records[0];
    assert!(
        matches!(
            record.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ),
        "{name} record: {record:#?}"
    );
    let workload_witness = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .undefined()
        .expect("the deletion read is undefined");
    let system = world.system();
    let mut workload = super::copy_undefined_with_system(&system, workload_witness);
    let pre_read: Value = serde_json::from_slice(workload.product_state.as_bytes()).unwrap();
    assert_eq!(pre_read[7][0], "tied");
    assert_eq!(pre_read[7][1].as_array().unwrap().len(), 1);
    assert_eq!(pre_read[4][1][0], "digital");
    assert_eq!(
        pre_read[5],
        serde_json::json!(["deadline", "always", "pending"])
    );
    assert!(pre_read[6].is_null(), "infinite accumulator is null");
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let workload_decl = system.input().probabilistic.workload("Even").unwrap();
    let returning = system
        .weighted_steps(
            &initial,
            workload_decl,
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap()
        .unwrap()
        .into_iter()
        .find(|step| step.identity.as_ref().unwrap().operation.contains("/keep"))
        .expect("the zero-delay keep step returns to the complete state");
    let identity_limits = filament_semantic_value::identity_limits::IdentityLimits::default();
    assert_eq!(
        system
            .state_key(
                &returning.post,
                identity_limits,
                &crate::route::TestRoot::new().exec()
            )
            .unwrap()
            .0,
        system
            .state_key(
                &initial,
                identity_limits,
                &crate::route::TestRoot::new().exec()
            )
            .unwrap()
            .0,
        "the step repeats the model state"
    );
    let transition = match returning.transition {
        TransitionId::Operation(transition) => transition,
        other => panic!("expected an operation transition, got {other:?}"),
    };
    let action = returning.identity.unwrap();
    let repeated = fsl_replay::ProbabilityWitnessStep {
        choice: fsl_replay::ProductAction::Identity(
            fsl_replay::Schedule::of(&system, &action).unwrap(),
        ),
        action: Some(action),
        transition: Some(transition),
        draw: Some(returning.random),
        post: returning.post,
        post_key: workload.path.initial_key.clone(),
        resolved: None,
        elapsed: ratio(0, 1),
    };
    workload.path.paths[0].steps.insert(0, repeated);
    workload.evaluation.site.position = 2;
    let subject = world.checker();
    let limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
    let replay = |offered: &fsl_replay::ProbabilityUndefinedWitness| {
        subject.replay_undefined(&offered.path.item, offered, &limits, &Cancel::new())
    };
    let Ok(ProbabilityWitnessReplay::Reproduced(token)) = replay(&workload) else {
        panic!("a workload admits the repeated timed product key");
    };
    assert_eq!(token.mass().expect("replayed path-set mass"), &ratio(1, 8));

    let every = crate::claims::claim_ref(world.package.checker_record(), "Every");
    let mut repeated_under_every = super::copy_undefined_with_system(&system, &workload);
    repeated_under_every.path.item = claim_identity(every).unwrap();
    repeated_under_every.path.scheduler = vec![(
        repeated_under_every.path.initial_key.clone(),
        fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
            repeated_under_every.path.paths[0].steps[0].choice.clone(),
        ),
    )];
    assert!(matches!(
        replay(&repeated_under_every),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
}
