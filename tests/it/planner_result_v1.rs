// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-1879 coverage for the QSL-owned planner request/result envelope.

use filament_checked::key::DeclarationKey;
use fsl_eval::simulation::SymmetryClass;
use fsl_foundation::canonical_json::encode_value;
use fsl_replay::planner::{PairFreshness, PlannerResultPair, PAIR_FORMAT};
use fsl_replay::{
    AppliedReduction, BoundsExploration, BoundsMethod, ExactBound, ExactEntry, ExactOrBounds,
    ExactRational, Extremum, ProofBasis, Proviso, WitnessSource,
};
use fsl_replay_base::test_support::prelude::{
    fixture_rational, FixtureCheckedCopy, FixtureContext,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::sync::OnceLock;

#[path = "../../examples/planner_result_v1.rs"]
#[allow(dead_code, reason = "the example's producer is exercised directly")]
mod runtime_example;

fn pair_document() -> Value {
    static PAIR: OnceLock<Value> = OnceLock::new();
    PAIR.get_or_init(|| runtime_example::produce().expect("the real producer emits a pair"))
        .clone()
}

fn planner_result_cli() -> PathBuf {
    let path = std::env::var_os("FSL_PLANNER_RESULT_V1_EXE")
        .map(PathBuf::from)
        .expect("FSL_PLANNER_RESULT_V1_EXE names the staged planner result example");
    assert!(
        path.is_file(),
        "staged planner result example does not exist: {}",
        path.display()
    );
    path
}

fn run_planner_result_cli(args: &[&str], input: Option<&[u8]>) -> Output {
    let mut child = Command::new(planner_result_cli())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("staged planner result example starts");
    if let Some(input) = input {
        child
            .stdin
            .take()
            .expect("child stdin is piped")
            .write_all(input)
            .expect("child receives complete test input");
    } else {
        drop(child.stdin.take());
    }
    child.wait_with_output().expect("child output is collected")
}

#[trace("FR-530-AC-25")]
#[test]
#[ignore = "requires FSL_PLANNER_RESULT_V1_EXE to name a staged example binary"]
fn scoped_cli_verifier_admits_only_real_pairs() {
    let produced = run_planner_result_cli(&[], None);
    assert!(
        produced.status.success(),
        "no-argument producer failed: {}",
        String::from_utf8_lossy(&produced.stderr)
    );
    let pair: Value = serde_json::from_slice(&produced.stdout)
        .expect("no-argument invocation emits a genuine JSON pair");
    assert_eq!(pair["format"], PAIR_FORMAT);

    let accepted = run_planner_result_cli(&["--verify"], Some(&produced.stdout));
    assert!(
        accepted.status.success(),
        "real pair refused: {}",
        String::from_utf8_lossy(&accepted.stderr)
    );
    assert_eq!(
        serde_json::from_slice::<Value>(&accepted.stdout).expect("receipt is JSON"),
        json!({
            "format": "quire.planner-admission/v1",
            "pair": pair,
        })
    );

    for args in [&["--unknown"][..], &["--verify", "extra"][..]] {
        let refused = run_planner_result_cli(args, None);
        assert!(
            !refused.status.success(),
            "unexpected arguments were accepted"
        );
        assert!(refused.stdout.is_empty(), "argument refusal wrote stdout");
    }

    let mut forged = pair.clone();
    let guarantee_count = forged["request"]["guarantees"]
        .as_array()
        .expect("request guarantees are an array")
        .len() as u64;
    assert!(
        guarantee_count > 1,
        "fixture needs multiple in-range guarantees"
    );
    let discharge_rows = forged["result"]["discharge"]["discharges"]
        .as_array()
        .expect("result discharge rows are an array");
    let linked_row = discharge_rows
        .iter()
        .position(|row| row["by"]["guarantee"].as_u64().is_some())
        .expect("a discharge row names a guarantee");
    let linked_guarantee = discharge_rows[linked_row]["by"]["guarantee"]
        .as_u64()
        .expect("selected discharge names a guarantee");
    let alternate_guarantee = (linked_guarantee + 1) % guarantee_count;
    assert_ne!(alternate_guarantee, linked_guarantee);
    forged["result"]["discharge"]["discharges"][linked_row]["by"]["guarantee"] =
        json!(alternate_guarantee);
    let fixture = FixtureContext::new();
    assert!(
        PlannerResultPair::read(forged.clone(), &fixture.exec()).is_ok(),
        "structural pair reading accepts a different in-range guarantee reference"
    );
    let forged = serde_json::to_vec(&forged).expect("forged pair serializes");
    let refused = run_planner_result_cli(&["--verify"], Some(&forged));
    assert!(
        !refused.status.success(),
        "forged in-range link was accepted"
    );
    assert!(
        refused.stdout.is_empty(),
        "forged link wrote a success receipt"
    );

    let duplicate_member = br#"{"format":"quire.planner-result/v1","format":"quire.planner-result/v1","request":{},"result":{}}"#;
    let refused = run_planner_result_cli(&["--verify"], Some(duplicate_member));
    assert!(
        !refused.status.success(),
        "duplicate JSON member was accepted"
    );
    assert!(
        refused.stdout.is_empty(),
        "strict JSON refusal wrote stdout"
    );

    let over_limit = vec![b' '; fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES as usize + 1];
    let refused = run_planner_result_cli(&["--verify"], Some(&over_limit));
    assert!(!refused.status.success(), "over-limit input was accepted");
    assert!(
        refused.stdout.is_empty(),
        "input-limit refusal wrote stdout"
    );
}

#[trace("FR-530-AC-14", "FR-530-AC-18", "FSpec-FR-492-AC-20")]
#[test]
fn real_producer_consumer_path_emits_a_readable_pair_without_a_result_fixture() {
    let fixture = FixtureContext::new();
    let document = runtime_example::produce().expect("the planner settles the real composition");
    let pair = PlannerResultPair::read(document.clone(), &fixture.exec())
        .expect("the emitted pair is admitted");
    assert_eq!(document["format"], PAIR_FORMAT);
    assert_eq!(pair.request()["format"], "filament.planner-settlement/v1");
    assert_eq!(pair.result()["format"], "filament.planner-result/v1");
    assert_eq!(pair.result()["request"], *pair.request());
    assert_eq!(pair.result()["value"], "proved");
    assert_eq!(
        pair.request()["guarantees"].as_array().map(Vec::len),
        Some(2)
    );
    let links = pair.result()["discharge"]["discharges"]
        .as_array()
        .expect("the result carries its discharge rows")
        .iter()
        .filter_map(|entry| entry["by"]["guarantee"].as_u64())
        .collect::<Vec<_>>();
    assert_eq!(links, [0, 1]);
}

#[trace("FR-530-AC-15", "FSpec-FR-492-AC-20")]
#[test]
fn pair_shape_and_request_identity_use_the_complete_canonical_value() {
    let fixture = FixtureContext::new();
    let pair = PlannerResultPair::read(pair_document(), &fixture.exec())
        .expect("the pair is valid");
    let (bytes, reordered_bytes, first, second) =
        runtime_example::produce_with_reordered_members().expect("both orders settle");
    assert_ne!(
        bytes, reordered_bytes,
        "the member order differs on the wire"
    );
    assert_eq!(
        encode_value(first.request()).expect("canonical bytes encode"),
        encode_value(second.request()).expect("canonical bytes encode")
    );
    assert!(first
        .same_request(second.request())
        .expect("canonical bytes encode"));
    let reordered = pair.request().clone();
    assert!(pair
        .same_request(&reordered)
        .expect("canonical bytes encode"));
    assert_eq!(
        pair.freshness(Some(&reordered)).expect("compares"),
        PairFreshness::Current
    );

    let mut changed = reordered.clone();
    changed["package"] = json!("consumer@changed");
    assert!(!pair.same_request(&changed).expect("canonical bytes encode"));
    assert_eq!(
        pair.freshness(Some(&changed)).expect("compares"),
        PairFreshness::Stale
    );
    assert_eq!(
        pair.freshness(None).expect("unavailable is explicit"),
        PairFreshness::Unavailable
    );

    let mut extra = pair_document();
    extra["extra"] = json!(true);
    assert!(PlannerResultPair::read(extra, &fixture.exec()).is_err());
    let mut wrong_request = pair_document();
    wrong_request["request"]["format"] = json!("other");
    assert!(PlannerResultPair::read(wrong_request, &fixture.exec()).is_err());
    let mut wrong_result = pair_document();
    wrong_result["result"]["format"] = json!("other");
    assert!(PlannerResultPair::read(wrong_result, &fixture.exec()).is_err());
    let mut mismatched_inner_request = pair_document();
    mismatched_inner_request["result"]["request"]["package"] = json!("another-package");
    assert!(PlannerResultPair::read(mismatched_inner_request, &fixture.exec()).is_err());
    let mut wrong_item = pair_document();
    wrong_item["result"]["item"]["node"]["package"] = json!("another-item");
    assert!(PlannerResultPair::read(wrong_item, &fixture.exec()).is_err());
    let mut missing_result_member = pair_document();
    missing_result_member["result"]
        .as_object_mut()
        .expect("result object")
        .remove("basis");
    assert!(PlannerResultPair::read(missing_result_member, &fixture.exec()).is_err());

    let mut unknown_value = pair_document();
    unknown_value["result"]["value"] = json!("almost-proved");
    assert!(PlannerResultPair::read(unknown_value, &fixture.exec()).is_err());
    let mut mismatched_basis = pair_document();
    mismatched_basis["result"]["basis"] = json!("unavailable");
    assert!(PlannerResultPair::read(mismatched_basis, &fixture.exec()).is_err());
    let mut unknown_slot_value = pair_document();
    unknown_slot_value["result"]["slots"][0]["value"] = json!("almost-proved");
    assert!(PlannerResultPair::read(unknown_slot_value, &fixture.exec()).is_err());

    let mut incomplete_without_cause = runtime_example::produce_step_limited_prefix()
        .expect("the producer emits a real incomplete result");
    incomplete_without_cause["result"]
        .as_object_mut()
        .expect("result object")
        .remove("cause");
    assert!(PlannerResultPair::read(incomplete_without_cause, &fixture.exec()).is_err());
    let (mut refuted_without_mismatch, _) = runtime_example::produce_refuted_with_reference()
        .expect("the producer emits a real refutation");
    refuted_without_mismatch["result"]
        .as_object_mut()
        .expect("result object")
        .remove("mismatch");
    assert!(PlannerResultPair::read(refuted_without_mismatch, &fixture.exec()).is_err());

    let (mut empty_mismatch, _) = runtime_example::produce_refuted_with_reference()
        .expect("the producer emits a real refutation");
    empty_mismatch["result"]["mismatch"] = json!({});
    assert!(PlannerResultPair::read(empty_mismatch, &fixture.exec()).is_err());

    let incomplete = runtime_example::produce_step_limited_prefix()
        .expect("the producer emits a real incomplete result");
    let mut invented_cause = incomplete.clone();
    invented_cause["result"]["cause"] = json!({"type": "invented-cause"});
    assert!(PlannerResultPair::read(invented_cause, &fixture.exec()).is_err());
    let mut incomplete_limit_without_fields = incomplete.clone();
    incomplete_limit_without_fields["result"]["cause"] = json!({"type": "limit-reached"});
    assert!(PlannerResultPair::read(incomplete_limit_without_fields, &fixture.exec()).is_err());
    let mut cancelled_without_source = incomplete;
    cancelled_without_source["result"]["cause"] = json!({"type": "cancelled"});
    assert!(PlannerResultPair::read(cancelled_without_source, &fixture.exec()).is_err());
}

#[trace("FSpec-FR-492-AC-22")]
#[test]
fn changed_premises_pool_discharge_and_effective_limit_invalidate_prior_evidence() {
    let fixture = FixtureContext::new();
    let pair = PlannerResultPair::read(pair_document(), &fixture.exec())
        .expect("the pair is valid");
    let result = pair.result().clone();

    let mut changed_premise = pair.request().clone();
    changed_premise["slots"][0]["result"]["result"]["result"] = json!("inconclusive");
    assert_eq!(
        pair.freshness(Some(&changed_premise))
            .expect("compares request"),
        PairFreshness::Stale
    );

    let mut changed_pool = pair.request().clone();
    changed_pool["guarantees"][0]["result"]["result"] = json!("inconclusive");
    assert_eq!(
        pair.freshness(Some(&changed_pool))
            .expect("compares request"),
        PairFreshness::Stale
    );

    let mut changed_discharge = pair.request().clone();
    changed_discharge["discharges"][0]["guarantee"] = json!(1);
    assert_eq!(
        pair.freshness(Some(&changed_discharge))
            .expect("compares request"),
        PairFreshness::Stale
    );

    let mut changed_limit = pair.request().clone();
    changed_limit["limits"] = json!({"max_steps": 100});
    assert_eq!(
        pair.freshness(Some(&changed_limit))
            .expect("compares request"),
        PairFreshness::Stale
    );
    assert_eq!(pair.result(), &result);
}

#[trace("FR-530-AC-16", "FR-530-AC-18")]
#[test]
fn incomplete_result_slots_may_be_a_contiguous_visited_prefix() {
    let fixture = FixtureContext::new();
    let prefix = runtime_example::produce_step_limited_prefix()
        .expect("a real planner.max_steps bound emits an incomplete prefix");
    let pair = PlannerResultPair::read(prefix.clone(), &fixture.exec())
        .expect("the genuine prefix is valid");
    assert_eq!(pair.result()["value"], "incomplete");
    assert!(pair.result().get("certification").is_none());
    let visited = pair.result()["slots"]
        .as_array()
        .expect("result slots")
        .len();
    let requested = pair.request()["slots"]
        .as_array()
        .expect("request slots")
        .len();
    assert!(visited > 0 && visited < requested);
    let rows = pair.result()["discharge"]["discharges"]
        .as_array()
        .expect("step-limited discharge rows");
    assert!(!rows.is_empty());
    assert!(rows.iter().all(|row| row["slot"]
        .as_u64()
        .is_some_and(|slot| slot < visited as u64)));
    runtime_example::validate_pair(prefix.clone())
        .expect("the current request admits its matching step-limited result");

    let full = pair_document();
    let unvisited = full["result"]["discharge"]["discharges"]
        .as_array()
        .expect("complete result discharge rows")
        .iter()
        .find(|row| {
            row["slot"]
                .as_u64()
                .is_some_and(|slot| slot >= visited as u64)
        })
        .expect("the complete result has a discharge after the visited prefix")
        .clone();
    let mut contradictory = prefix;
    contradictory["result"]["discharge"]["discharges"]
        .as_array_mut()
        .expect("discharge rows")
        .push(unvisited);
    assert!(PlannerResultPair::read(contradictory, &fixture.exec()).is_err());
}

#[trace("FR-530-AC-18")]
#[test]
fn proof_not_certified_accepts_absent_or_retained_writer_basis() {
    let fixture = FixtureContext::new();
    let emitted = runtime_example::produce_require_certified_pair()
        .expect("RequireCertified settles the trusted producer evidence");
    let pair = PlannerResultPair::read(emitted.clone(), &fixture.exec())
        .expect("the real downgraded result reads");
    assert_eq!(pair.result()["value"], "inconclusive");
    assert_eq!(pair.result()["cause"]["type"], "proof-not-certified");
    assert_eq!(pair.result()["cause"]["certification"], "trusted");
    assert!(pair.result()["cause"].get("basis").is_none());

    let mut retained_basis = emitted.clone();
    retained_basis["result"]["cause"]["basis"] = json!({"type": "bounded-complete", "depth": 3});
    assert!(PlannerResultPair::read(retained_basis, &fixture.exec()).is_ok());

    let rational = ExactRational::new(fixture_rational(1, 3), fixture.bounds(), fixture.storage())
        .expect("the exact rational fixture is admitted");
    let rational_copy = || {
        ExactRational::new(
            rational.value().fixture_copy(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the copied exact rational fixture is admitted")
    };
    let exact_value = ProofBasis::ExactValue {
        value: rational_copy(),
        entries: vec![ExactEntry {
            initial: 0,
            binding: None,
            instance: None,
            value: ExactOrBounds::Exact {
                value: rational_copy(),
            },
            extremum: Some(Extremum::Min),
        }],
        reductions: vec![],
    };
    let mut exact_value_pair = emitted.clone();
    exact_value_pair["result"]["cause"]["basis"] =
        serde_json::to_value(exact_value).expect("writer serializes exact-value basis");
    assert!(PlannerResultPair::read(exact_value_pair, &fixture.exec()).is_ok());

    let value_bounds = ProofBasis::ValueBounds {
        lower: rational_copy(),
        upper: ExactBound::Finite(rational_copy()),
        method: BoundsMethod::BackwardInduction { precision_bits: 8 },
        exploration: BoundsExploration::Complete,
        entries: vec![ExactEntry {
            initial: 0,
            binding: None,
            instance: None,
            value: ExactOrBounds::Bounds {
                lower: rational_copy(),
                upper: ExactBound::Finite(rational_copy()),
            },
            extremum: Some(Extremum::Min),
        }],
        reductions: vec![],
    };
    let mut value_bounds_pair = emitted.clone();
    value_bounds_pair["result"]["cause"]["basis"] =
        serde_json::to_value(value_bounds).expect("writer serializes value-bounds basis");
    assert!(PlannerResultPair::read(value_bounds_pair, &fixture.exec()).is_ok());

    let mut empty_binding = emitted.clone();
    empty_binding["result"]["cause"]["basis"] = serde_json::to_value(ProofBasis::ExactValue {
        value: rational_copy(),
        entries: vec![ExactEntry {
            initial: 0,
            binding: None,
            instance: None,
            value: ExactOrBounds::Exact {
                value: rational_copy(),
            },
            extremum: Some(Extremum::Min),
        }],
        reductions: vec![],
    })
    .expect("writer serializes exact-value basis");
    empty_binding["result"]["cause"]["basis"]["entries"][0]["binding"] = json!({
        "identity": "61",
        "object_type": {
            "original": {"package": "model", "node": "P"},
            "owner_effective_type": null
        },
        "type": "reference",
        "universe": {"package": "model", "path": ["World"], "ordinal": 0}
    });
    assert!(PlannerResultPair::read(empty_binding.clone(), &fixture.exec()).is_ok());
    let mut excessive_nested_ordinal = empty_binding.clone();
    excessive_nested_ordinal["result"]["cause"]["basis"]["entries"][0]["binding"]["universe"] = json!({
        "package": "model",
        "path": [{
            "package": "nested",
            "path": ["World"],
            "ordinal": 9_007_199_254_740_992_u64
        }],
        "ordinal": 0
    });
    assert!(PlannerResultPair::read(excessive_nested_ordinal, &fixture.exec()).is_err());
    empty_binding["result"]["cause"]["basis"]["entries"][0]["binding"]["identity"] = json!("ff");
    assert!(PlannerResultPair::read(empty_binding.clone(), &fixture.exec()).is_err());
    empty_binding["result"]["cause"]["basis"]["entries"][0]["binding"] = json!({});
    assert!(PlannerResultPair::read(empty_binding, &fixture.exec()).is_err());

    let symmetry = AppliedReduction::Symmetry {
        groups: vec![SymmetryClass {
            population: DeclarationKey {
                package: "model".to_owned(),
                node: "P".to_owned(),
            },
            keys: vec!["a".to_owned(), "b".to_owned()],
        }],
        orbit: vec!["a".to_owned(), "b".to_owned()],
        stabiliser: vec![SymmetryClass {
            population: DeclarationKey {
                package: "model".to_owned(),
                node: "P".to_owned(),
            },
            keys: vec!["a".to_owned(), "b".to_owned()],
        }],
    };
    let reduced = ProofBasis::Reduced {
        reductions: vec![symmetry],
    };
    let mut reduced_pair = emitted.clone();
    reduced_pair["result"]["cause"]["basis"] =
        serde_json::to_value(reduced).expect("writer serializes reduced basis");
    assert!(PlannerResultPair::read(reduced_pair.clone(), &fixture.exec()).is_ok());
    let mut null_group = reduced_pair.clone();
    null_group["result"]["cause"]["basis"]["reductions"][0]["groups"][0] = Value::Null;
    assert!(PlannerResultPair::read(null_group, &fixture.exec()).is_err());
    let mut null_stabiliser = reduced_pair;
    null_stabiliser["result"]["cause"]["basis"]["reductions"][0]["stabiliser"][0] = Value::Null;
    assert!(PlannerResultPair::read(null_stabiliser, &fixture.exec()).is_err());

    let mut plugin_reduction_row = emitted.clone();
    plugin_reduction_row["result"]["cause"]["basis"] = json!({
        "type": "reduced",
        "reductions": [{
            "reduction": "partial-order",
            "parameters": {"proviso": "breadth-first-revisit"},
            "row": "plugin-row"
        }]
    });
    assert!(PlannerResultPair::read(plugin_reduction_row, &fixture.exec()).is_err());

    let mut witnessed = emitted.clone();
    witnessed["result"]["cause"]["basis"] = serde_json::to_value(ProofBasis::Witness {
        sources: vec![WitnessSource::Unrolled { depth: 9 }],
    })
    .expect("writer serializes witnessed basis");
    assert!(PlannerResultPair::read(witnessed.clone(), &fixture.exec()).is_ok());
    witnessed["result"]["cause"]["basis"]["sources"][0]["depth"] = json!("not-a-number");
    assert!(PlannerResultPair::read(witnessed, &fixture.exec()).is_err());

    let mut impossible_basis = emitted;
    impossible_basis["result"]["cause"]["basis"] = json!("decisive-witness");
    assert!(PlannerResultPair::read(impossible_basis, &fixture.exec()).is_err());
    let mut oversized_checks = runtime_example::produce_require_certified_pair()
        .expect("RequireCertified emits a real cause");
    oversized_checks["result"]["cause"]["basis"] =
        json!({"type": "bounded-proof", "checks": u64::from(u32::MAX) + 1});
    assert!(PlannerResultPair::read(oversized_checks, &fixture.exec()).is_err());
    let mut null_witness = runtime_example::produce_require_certified_pair()
        .expect("RequireCertified emits a real cause");
    null_witness["result"]["cause"]["basis"] = json!({"type": "witnessed", "sources": [null]});
    assert!(PlannerResultPair::read(null_witness, &fixture.exec()).is_err());
}

#[trace("FR-530-AC-18")]
#[test]
fn fairness_transfer_cause_uses_the_canonical_fairness_operation_wire_shape() {
    let fixture = FixtureContext::new();
    let mut canonical = pair_document();
    canonical["result"]["value"] = json!("inconclusive");
    canonical["result"]["basis"] = json!("unsettled");
    canonical["result"]
        .as_object_mut()
        .expect("result object")
        .remove("certification");
    canonical["result"]["cause"] = json!({
        "type": "transfer-not-preserving",
        "reason": "fairness",
        "constraint": {
            "kind": "weak",
            "granularity": "each",
            "operation": {
                "declaring_type": {
                    "original": {"package": "model", "node": "T"},
                    "owner_effective_type": null
                },
                "name": "send"
            }
        }
    });
    assert!(PlannerResultPair::read(canonical.clone(), &fixture.exec()).is_ok());

    canonical["result"]["cause"]["constraint"] = json!({
        "kind": "weak",
        "granularity": "each",
        "context": {"package": "model", "node": "T"},
        "operation": "send"
    });
    assert!(PlannerResultPair::read(canonical, &fixture.exec()).is_err());
}

#[trace("FR-530-AC-16", "FSpec-FR-492-AC-21")]
#[test]
fn guarantee_references_must_resolve_to_the_exact_unique_request_discharge() {
    let fixture = FixtureContext::new();
    let valid = pair_document();
    let pair = PlannerResultPair::read(valid.clone(), &fixture.exec())
        .expect("the real pair is structurally valid");
    runtime_example::validate_pair(valid.clone()).expect("the planner admits its selected links");

    let mut missing = valid.clone();
    missing["request"]["guarantees"] = json!([]);
    assert!(PlannerResultPair::read(missing, &fixture.exec()).is_err());

    let mut out_of_range = valid.clone();
    out_of_range["result"]["discharge"]["discharges"][0]["by"]["guarantee"] = json!(9);
    assert!(PlannerResultPair::read(out_of_range, &fixture.exec()).is_err());

    let mut duplicate_slot = valid.clone();
    let first = duplicate_slot["result"]["discharge"]["discharges"][0].clone();
    duplicate_slot["result"]["discharge"]["discharges"]
        .as_array_mut()
        .expect("result rows")
        .push(first);
    assert!(PlannerResultPair::read(duplicate_slot, &fixture.exec()).is_err());

    let guarantee_row = valid["result"]["discharge"]["discharges"]
        .as_array()
        .expect("discharge rows")
        .iter()
        .position(|row| row["by"]["guarantee"].is_u64())
        .expect("at least one row names a guarantee");
    let original_slot = valid["result"]["discharge"]["discharges"][guarantee_row]["slot"]
        .as_u64()
        .expect("guarantee row slot");
    assert!(matches!(original_slot, 3 | 4));
    let wrong_slot_index = 0;
    let mut wrong_slot = valid.clone();
    wrong_slot["result"]["discharge"]["discharges"][guarantee_row]["slot"] =
        json!(wrong_slot_index);
    assert!(PlannerResultPair::read(wrong_slot, &fixture.exec()).is_err());

    let original_request = pair.request().clone();
    let original_guarantee = valid["result"]["discharge"]["discharges"][guarantee_row]["by"]
        ["guarantee"]
        .as_u64()
        .expect("guarantee row reference");
    let expected_guarantee = match original_slot {
        3 => 0,
        4 => 1,
        _ => unreachable!("the fixture's guarantee rows use slots 3 and 4"),
    };
    assert_eq!(original_guarantee, expected_guarantee);
    let substitute_guarantee = if original_guarantee == 0 { 1 } else { 0 };
    let mut wrong_but_in_range = valid;
    wrong_but_in_range["result"]["discharge"]["discharges"][guarantee_row]["by"]["guarantee"] =
        json!(substitute_guarantee);
    let forged = PlannerResultPair::read(wrong_but_in_range.clone(), &fixture.exec())
        .expect("the changed reference remains in range");
    assert_eq!(
        forged
            .freshness(Some(&original_request))
            .expect("compares request only"),
        PairFreshness::Current
    );
    let rejection = runtime_example::validate_pair(wrong_but_in_range)
        .expect_err("the consumer rejects the substituted reference without settling");
    assert!(rejection
        .to_string()
        .contains("/result/discharge/discharges/by/guarantee"));
}

#[trace("FR-530-AC-17", "FR-530-AC-18", "FSpec-FR-492-AC-22")]
#[test]
fn stale_classification_never_rewrites_the_retained_result() {
    let fixture = FixtureContext::new();
    let (document, reference) = runtime_example::produce_with_reference()
        .expect("the real producer and independent FR-492 route settle");
    let pair = PlannerResultPair::read(document.clone(), &fixture.exec())
        .expect("the pair is valid");
    let result = pair.result().clone();
    assert_eq!(pair.result(), &reference);
    assert_eq!(pair.result()["value"], "proved");

    let failed = runtime_example::produce_unsupported().expect("unsupported premise path settles");
    let failed = PlannerResultPair::read(failed, &fixture.exec())
        .expect("the failed premise pair reads back");
    assert_eq!(
        failed
            .freshness(Some(failed.request()))
            .expect("same request compares"),
        PairFreshness::Current
    );
    assert_eq!(
        failed.request()["slots"][0]["result"]["result"]["result"],
        "unsupported"
    );

    let (refuted_document, refuted_reference) = runtime_example::produce_refuted_with_reference()
        .expect("the real interface mismatch produces a counterexample");
    let refuted = PlannerResultPair::read(refuted_document, &fixture.exec())
        .expect("the refuted pair reads back with its counterexample");
    assert_eq!(
        refuted
            .freshness(Some(refuted.request()))
            .expect("same request compares"),
        PairFreshness::Current
    );
    assert_eq!(refuted.result(), &refuted_reference);
    assert_eq!(refuted.result()["value"], "refuted");
    assert_eq!(refuted.result()["mismatch"]["reason"], "absent");

    let mut changed = pair.request().clone();
    changed["package"] = json!("different-package");
    assert_eq!(
        pair.freshness(Some(&changed)).expect("comparison"),
        PairFreshness::Stale
    );
    assert_eq!(pair.result(), &result);
    assert_eq!(pair.result()["value"], "proved");
}

#[trace("FR-530-AC-16", "FSpec-FR-492-AC-20")]
#[test]
fn a_selected_guarantee_discharge_row_must_be_present_and_name_the_guarantee() {
    let fixture = FixtureContext::new();
    let valid = pair_document();
    let rows = valid["result"]["discharge"]["discharges"]
        .as_array()
        .expect("discharge rows");
    let slot_three = rows
        .iter()
        .position(|row| row["slot"] == 3)
        .expect("slot 3 is discharged by the pool");

    let mut deleted = valid.clone();
    deleted["result"]["discharge"]["discharges"]
        .as_array_mut()
        .expect("discharge rows")
        .remove(slot_three);
    assert!(PlannerResultPair::read(deleted.clone(), &fixture.exec()).is_err());
    assert!(runtime_example::validate_pair(deleted).is_err());

    let mut environment = valid.clone();
    environment["result"]["discharge"]["discharges"][slot_three]["by"] =
        json!({"environment": "x"});
    assert!(runtime_example::validate_pair(environment).is_err());

    runtime_example::validate_pair(valid).expect("the unmodified pair is admitted");
}

#[trace("FR-530-AC-18")]
#[test]
fn bounded_extent_and_bounds_survive_the_pair_round_trip() {
    let fixture = FixtureContext::new();
    let document = runtime_example::produce_bounded_pool_entry().expect("the pool entry settles");
    let pair = PlannerResultPair::read(document.clone(), &fixture.exec())
        .expect("the pair is admitted");
    assert_eq!(pair.to_wire(), document);
    let bounds = json!([{"max_depth": 3}]);
    assert_eq!(
        pair.request()["guarantees"][0]["request"]["extent"]["bounds"],
        bounds
    );
    assert_eq!(
        pair.request()["guarantees"][0]["request"]["extent"]["classification"],
        "bounded"
    );
    runtime_example::validate_pair(document).expect("the consumer admits the bounded pair");
}
