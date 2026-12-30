// SPDX-License-Identifier: AGPL-3.0-or-later

use super::{fixture, write_safety_request, Family, Variant};
use crate::{external_examples::Supported, world::Model};
use filament_exact::Cancel;
use fsl_command::command::{self, AnalyzeReadLimits, CommandLimits, RunLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn analyze(model: &Model, initial: &[Option<i64>], request: Value) -> Value {
    analyze_with_readback(model, initial, request, false)
}

fn analyze_with_readback(
    model: &Model,
    initial: &[Option<i64>],
    request: Value,
    readback: bool,
) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let mut documents = Vec::new();
    for (index, participant) in initial.iter().enumerate() {
        let mut snapshot: Value = serde_json::from_slice(&model.snapshot()).unwrap();
        if let Some(value) = participant {
            snapshot["populations"][0]["objects"][0]["fields"]["participant0"]["integer"] =
                json!(value.to_string());
        }
        let name = format!("initial-{index}");
        snapshot["identity"]["identity"] = json!(name);
        let file = format!("{name}.json");
        documents.push((file, serde_json::to_vec(&snapshot).unwrap()));
    }
    let path = write_safety_request(dir.path(), model, request, documents).unwrap();
    let limits = AnalyzeReadLimits {
        bytes: 16_777_216,
        items: 1,
        replay_cases: 0,
    };
    let (item, stored) = command::with_analyze_execution(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut Supported,
        Vec::new(),
        &Default::default(),
        &Cancel::new(),
        |execution| {
            let (reader, compute) = execution.into_parts();
            let (result, _) = compute.execute_with_facts().unwrap();
            let item = result.value.as_value()["items"][0].clone();
            let stored = readback.then(|| {
                reader
                    .encode(&result, limits)
                    .expect("encode native induction")
            });
            (item, stored)
        },
    )
    .unwrap();
    if let Some(stored) = stored {
        command::with_analyze_execution(
            &path,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut Supported,
            Vec::new(),
            &Default::default(),
            &Cancel::new(),
            |execution| {
                let (reader, _) = execution.into_parts();
                let loaded = reader.read(&stored, limits).expect("read native induction");
                assert_eq!(loaded.document().items()[0], item);
                let original: Value = serde_json::from_slice(&stored).unwrap();
                for (field, value) in [("method", json!("exploration")), ("max_depth", json!(0))] {
                    let mut altered = original.clone();
                    altered["outcome"]["items"][0]["accounting"][field] = value;
                    assert!(reader
                        .read(&serde_json::to_vec(&altered).unwrap(), limits)
                        .is_err());
                }
            },
        )
        .unwrap();
    }
    item
}

fn request(claim: &str) -> Value {
    json!({"engine_set": "linked", "items": [{"claim": claim}]})
}

fn assert_induction(item: &Value) {
    assert_eq!(item["record"]["result"], "proved", "{item}");
    assert_eq!(
        item["record"]["basis"]["type"], "finite-induction",
        "{item}"
    );
    assert!(
        item["record"]["basis"]["rounds"].as_u64().unwrap_or(0) > 0,
        "{item}"
    );
    assert!(
        item["record"]["basis"]["obligations"].as_u64().is_some(),
        "{item}"
    );
    assert_eq!(item["record"]["certification"], "uncertified", "{item}");
    assert_eq!(item["checking"], "not-checked", "{item}");
    assert_eq!(item["accounting"]["method"], "induction", "{item}");
    assert!(item["record"].get("cause").is_none(), "{item}");
    for field in ["certificate", "counterexample", "exploration", "replay"] {
        assert!(item.get(field).is_none(), "{field}: {item}");
    }
}

#[test]
#[trace("FR-951-AC-6", "FSpec-FR-520-AC-28")]
fn public_commit_finite_induction_measurement_cases() {
    use crate::{route, world::World};
    use fsl_eval::simulation::model::{FiniteInductionSubject, ModelSystem};

    for size in [12, 14] {
        let fixture = fixture(Family::TwoPhaseCommit, size, Variant::Split);
        let item = analyze(&fixture, &[None], request("TypeSafety"));
        assert_induction(&item);

        // Inspect the verifier on the same authored fixture independently of
        // the timed product request. These are proof checks, not search counts.
        let world = World::build_with_context(&fixture, &Default::default()).unwrap();
        let bounds = route::bounds(fsl_foundation::setting::default_value_limits());
        let mut ctx = route::root(&bounds);
        let system = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
        let ir = system
            .native_model_ir(&ctx, &mut || bounds.poll())
            .unwrap()
            .unwrap();
        let invariant = ir
            .invariants
            .iter()
            .find(|invariant| invariant.name == "TypeSafety")
            .unwrap();
        let clause = world
            .package
            .checked()
            .state_clause(&invariant.name)
            .unwrap();
        let subject = world.subject();
        let admitted = FiniteInductionSubject::new(&subject, &mut ctx).unwrap();
        let proof = admitted
            .proves_finite_induction(clause.name(), clause.identity(), clause.claim(), &ctx)
            .unwrap()
            .unwrap();
        assert_eq!(proof.invariant(), &invariant.identity);
        let cells: Vec<_> = proof.cells().collect();
        assert_eq!(cells.len(), 4);
        for ((cell, masks), expected) in cells.iter().copied().zip([1, 3, 6, 11]) {
            assert_eq!(masks[proof.discriminator()], 1 << cell);
            for (field, mask) in masks.iter().enumerate() {
                if field != proof.discriminator() {
                    assert_eq!(*mask, expected);
                }
            }
        }
        assert_eq!(proof.initial_checks(), 1);
        assert_eq!(proof.identity_checks(), 4);
        assert_eq!(proof.invariant_checks(), 4);
        assert_eq!(proof.preservation_checks(), 4 * ir.operations.len());
        let final_obligations =
            proof.initial_checks() + proof.preservation_checks() + proof.invariant_checks();
        assert_eq!(item["record"]["basis"]["rounds"], proof.rounds(), "{item}");
        assert_eq!(
            item["record"]["basis"]["obligations"], final_obligations,
            "{item}"
        );
        if size == 14 {
            assert_eq!(proof.preservation_checks(), 184);
            assert_eq!(proof.covered_valuations(), Some(4_815_738));
        }
        println!(
            "{}",
            json!({
                "size": size,
                "invariant": format!("{:?}", invariant.identity),
                "discriminator": proof.discriminator(),
                "basis": "finite-induction",
                "masks": cells,
                "rounds": proof.rounds(),
                "final_obligations": final_obligations,
                "admitted_actions": ir.operations.len(),
                "initial_checks": proof.initial_checks(),
                "preservation_checks": proof.preservation_checks(),
                "identity_checks": proof.identity_checks(),
                "invariant_checks": proof.invariant_checks(),
                "covered_valuations": proof.covered_valuations().and_then(|count| u64::try_from(count).ok()),
            })
        );
    }
}

#[test]
#[trace("FR-951-AC-6")]
fn public_commit_finite_induction_refuses_substituted_subject_and_claim() {
    use crate::{route, world::World};
    use fsl_eval::simulation::model::FiniteInductionSubject;
    use fsl_replay::{FiniteInductionSettlement, InvariantClause, ModelCheckItem};

    let fixture = fixture(Family::TwoPhaseCommit, 3, Variant::Split);
    let world = World::build_with_context(&fixture, &Default::default()).unwrap();
    let checked = world.package.checked();
    let clause = InvariantClause::of(checked.state_clause("TypeSafety").unwrap());
    let other_occurrence = checked
        .state_clauses()
        .iter()
        .map(|clause| clause.claim())
        .find(|claim| *claim != clause.claim)
        .expect("the model has other state clause occurrences");
    let subject = world.subject();
    let mut other_subject = world.subject();
    other_subject.simulation.initial.clear();
    let bounds = route::bounds(fsl_foundation::setting::default_value_limits());
    let mut ctx = route::root(&bounds);
    let admitted = FiniteInductionSubject::new(&subject, &mut ctx).unwrap();
    let limits = Default::default();
    let settlement = FiniteInductionSettlement::from(&limits);
    let prove = |clause: InvariantClause<'_>| {
        admitted.proves_finite_induction(clause.name, clause.node, clause.claim, &ctx)
    };
    let proof = || prove(clause).unwrap().expect("original claim is proved");
    let item = ModelCheckItem::Invariant { clause };

    assert!(settlement.bind(&subject, item, proof()).is_ok());
    assert!(settlement.bind(&other_subject, item, proof()).is_err());
    for substitute in [
        InvariantClause {
            name: "Renamed",
            ..clause
        },
        InvariantClause {
            claim: other_occurrence,
            ..clause
        },
    ] {
        assert!(prove(substitute).unwrap().is_none());
        assert!(settlement
            .bind(
                &subject,
                ModelCheckItem::Invariant { clause: substitute },
                proof()
            )
            .is_err());
    }
}

fn assert_explored(item: &Value) {
    assert_ne!(
        item["record"]["basis"]["type"], "finite-induction",
        "{item}"
    );
    assert!(item.get("exploration").is_some(), "{item}");
}

#[test]
#[trace("FR-951-AC-6", "FSpec-FR-520-AC-28")]
fn public_commit_finite_induction_and_fallback_controls() {
    let split_commit = || fixture(Family::TwoPhaseCommit, 3, Variant::Split);
    let model = split_commit();
    assert_induction(&analyze_with_readback(
        &model,
        &[None],
        request("TypeSafety"),
        true,
    ));
    let mut certified = request("TypeSafety");
    certified["require_certified"] = json!(true);
    let withheld = analyze_with_readback(&model, &[None], certified, true);
    assert_eq!(withheld["record"]["result"], "inconclusive", "{withheld}");
    assert_eq!(
        withheld["record"]["cause"]["kind"], "proof-not-certified",
        "{withheld}"
    );
    assert_eq!(
        withheld["record"]["cause"]["basis"]["type"], "finite-induction",
        "{withheld}"
    );
    assert_eq!(withheld["checking"], "not-checked", "{withheld}");

    // TypeSafety permits a zero participant in coordinator phase 2. The
    // strengthened claim exposes the dependency on the complete guard.
    let mut readiness = split_commit();
    readiness.body.push_str(
        "invariant CommitReady using v on M::System at current { self.coordinator != 2 or (self.participant0 != 0 and self.participant1 != 0 and self.participant2 != 0) }\n",
    );
    assert_induction(&analyze(&readiness, &[None], request("CommitReady")));
    let original = readiness.body.clone();
    readiness.body = readiness
        .body
        .replace(" and pre(self.participant2) = 1", "");
    assert_ne!(readiness.body, original);
    let weak_guard = analyze(&readiness, &[None], request("CommitReady"));
    assert_explored(&weak_guard);
    assert_eq!(weak_guard["record"]["result"], "refuted", "{weak_guard}");
    assert!(
        weak_guard["counterexample"]["prefix"].as_array().is_some(),
        "{weak_guard}"
    );

    let mut update = split_commit();
    update.body = update.body.replacen(
        "pre(self.participant0) = 0 and self.participant0 = 1",
        "pre(self.participant0) = 0 and self.participant0 = 2",
        1,
    );
    assert_ne!(update.body, model.body);
    let invalid_update = analyze(&update, &[None], request("TypeSafety"));
    assert_explored(&invalid_update);
    assert_eq!(
        invalid_update["record"]["result"], "refuted",
        "{invalid_update}"
    );
    let extra_root = analyze(&model, &[None, Some(2)], request("TypeSafety"));
    assert_explored(&extra_root);
    assert_eq!(extra_root["record"]["result"], "refuted", "{extra_root}");

    let mut wider_fields = split_commit();
    wider_fields.integers[0].2 = 64;
    let wider = analyze(&wider_fields, &[None], request("TypeSafety"));
    assert_explored(&wider);
    assert_eq!(wider["record"]["result"], "proved", "{wider}");

    let mut changed_noop = split_commit();
    changed_noop.body = changed_noop
        .body
        .replace("::step12 { true }", "::step12 { self.coordinator + 0 = 0 }");
    assert_ne!(changed_noop.body, model.body);
    let noop = analyze(&changed_noop, &[None], request("TypeSafety"));
    assert_explored(&noop);
    assert_eq!(noop["record"]["result"], "proved", "{noop}");

    let mut unsupported = split_commit();
    unsupported.body.push_str(
        "invariant Arithmetic using v on M::System at current { self.coordinator + 1 >= 1 }\n",
    );
    let unsupported = analyze(&unsupported, &[None], request("Arithmetic"));
    assert_explored(&unsupported);
    assert_eq!(unsupported["record"]["result"], "proved", "{unsupported}");

    let mut bounded = request("TypeSafety");
    bounded["items"][0]["temporal"] = json!({"max_depth": 1});
    let bounded = analyze(&model, &[None], bounded);
    assert_explored(&bounded);
    assert_eq!(bounded["record"]["result"], "inconclusive", "{bounded}");
    assert_eq!(
        bounded["record"]["cause"]["kind"], "bound-reached",
        "{bounded}"
    );
    assert_eq!(bounded["record"]["cause"]["depth"], 1, "{bounded}");

    for option in [
        json!({"engine_set": "linked", "items": [{"claim": "TypeSafety", "temporal": {"limits": {"max_candidates": 1000000}}}]}),
        json!({"engine_set": "linked", "items": [{"claim": "TypeSafety"}], "evidence": "checked"}),
    ] {
        assert_explored(&analyze(&model, &[None], option));
    }
}

#[test]
#[trace("FR-951-AC-6", "FSpec-FR-520-AC-28")]
fn public_commit_finite_induction_refuses_undefined_contract() {
    use crate::{route, world::World};
    use fsl_analyze::model_check::{check_model, ModelCheckRequest};
    use fsl_eval::{simulation::model::FiniteInductionSubject, temporal::UndefinedCause};
    use fsl_replay::{CounterexampleKind, InvariantClause, ModelCheckItem, ModelCheckOutcome};

    let mut model = fixture(Family::TwoPhaseCommit, 3, Variant::Split);
    model.body.push_str(
        "function q using v(x: Integer): Rational[-4,4;1,4] pure { 1 / x }\n\
         pre Guard using v on M::System::step0 { q(self.coordinator) >= rational(0,1) }\n",
    );
    // Linked checking refuses the partial helper before EN-1. On the admitted
    // kernel package, the proof route declines it and ordinary exact search
    // reports the undefined contract at its reached source position.
    assert!(World::build_with_context(&model, &Default::default()).is_err());
    let world = World::build_kernel(&model).unwrap();
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "TypeSafety")
        .map(InvariantClause::of)
        .unwrap();
    let bounds = route::bounds(fsl_foundation::setting::default_value_limits());
    let mut ctx = route::root(&bounds);
    let subject = world.subject();
    let admitted = FiniteInductionSubject::new(&subject, &mut ctx).unwrap();
    assert!(admitted
        .proves_finite_induction(invariant.name, invariant.node, invariant.claim, &ctx)
        .unwrap()
        .is_none());
    let outcome = check_model(
        ModelCheckRequest {
            workers: 1,
            temporal_clock_selections: &[],
            subject: world.subject(),
            item: ModelCheckItem::Invariant { clause: invariant },
            max_depth: None,
            limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            reductions: Default::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut ctx,
    )
    .unwrap();
    let (ModelCheckOutcome::Violated { counterexample, .. }
    | ModelCheckOutcome::ViolatedUnchecked { counterexample, .. }) = outcome
    else {
        panic!("expected undefined contract: {outcome:?}");
    };
    let CounterexampleKind::UndefinedEvaluation(undefined) = &counterexample.kind else {
        panic!("expected undefined contract: {counterexample:?}");
    };
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
    assert!(matches!(
        &undefined.site.locus,
        fsl_replay::UndefinedLocus::Contract(_)
    ));
    assert_eq!(undefined.site.position, 0);
}
