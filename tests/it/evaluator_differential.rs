// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2064: the std reference and the `no_std` interpreter run the same
//! admitted cases and must give equal compared outcomes (FR-402, TC-1112).
//! Evaluator comparisons remain blocked because the pinned
//! `filament-eval-corpus` record adapter has no bounded `Stop` representation.

use std::fs;

use filament_eval_corpus::{
    Bundle, CaseEvaluator, CaseKey, CaseRecord, ComparedRecord, DivergenceKind, Pair,
};
use ix_trace_rs::trace;

use super::evaluator_harness::fixed::{self, Expected};
use super::evaluator_harness::runner::{
    completed_integer, run_bundles, AdmittedSet, NoStdSide, StdSide,
};
use super::evaluator_harness::{
    bundle_bytes, checked_in_dir, fixed_records, generated_records, generator,
};

/// Rewrites the checked-in bundle from the authored cases when
/// `EVALUATOR_CORPUS_WRITE` is set, so the file is regenerated, never edited.
fn write_checked_in_when_asked(bytes: &[u8]) {
    if std::env::var_os("EVALUATOR_CORPUS_WRITE").is_some() {
        fs::create_dir_all(checked_in_dir()).expect("create the bundle directory");
        fs::write(checked_in_dir().join("cases.jsonl"), bytes).expect("write cases.jsonl");
    }
}

fn no_std<'a>(admitted: &'a AdmittedSet) -> Box<dyn CaseEvaluator + 'a> {
    Box::new(NoStdSide { admitted })
}

/// The report lines of a run that diverged, for the failure message.
fn lines(report: &filament_eval_corpus::Report) -> String {
    report
        .divergences
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("\n")
}

/// The checked-in bundle is exactly the 22 authored fixed cases, byte for
/// byte, and loads and admits whole.
#[test]
#[trace("FR-402-AC-8")]
fn checked_in_bundle_is_the_authored_fixed_cases() {
    let authored = bundle_bytes(&fixed_records());
    write_checked_in_when_asked(&authored);
    let on_disk = fs::read(checked_in_dir().join("cases.jsonl")).expect("the checked-in bundle");
    assert_eq!(
        on_disk, authored,
        "regenerate with EVALUATOR_CORPUS_WRITE=1"
    );
    let bundle = Bundle::load("checked-in", &checked_in_dir()).expect("the bundle loads");
    assert_eq!(bundle.cases.len(), 22);
    AdmittedSet::admit(&[bundle]).expect("every checked-in case admits");
}

/// Every fixed case has the outcome derived from the spec by hand, on the std
/// reference and on the `no_std` interpreter alike.
#[test]
#[ignore = "QSL-4939: filament-eval-corpus@b1e226c has no bounded ComparedRecord adapter for EvalContext/Stop results"]
// QSL-4939: the pinned external adapter has no bounded Stop representation.
#[trace("FR-402-AC-6")]
fn fixed_cases_have_their_hand_derived_outcomes() {
    let bundle = Bundle::load("checked-in", &checked_in_dir()).expect("the bundle loads");
    let admitted = AdmittedSet::admit(std::slice::from_ref(&bundle)).expect("admits");
    let std_side = StdSide::new(&admitted);
    let no_std_side = NoStdSide {
        admitted: &admitted,
    };
    let authored = fixed::cases();
    for (case, (spec, expected)) in bundle.cases.iter().zip(&authored) {
        assert_eq!(case.case_id(), spec.case_id);
        let key = CaseKey {
            bundle: "checked-in",
            case_id: case.case_id(),
        };
        for (side, evaluator) in [
            ("std", &std_side as &dyn CaseEvaluator),
            ("no_std", &no_std_side as &dyn CaseEvaluator),
        ] {
            let record = evaluator.evaluate(key, case).expect("a record");
            let value = record.as_value();
            match expected {
                Expected::Integer(wanted) => assert_eq!(
                    completed_integer(&record).as_deref(),
                    Some(*wanted),
                    "{side} {}",
                    spec.case_id
                ),
                Expected::WorkUnitsIncomplete => {
                    let outcome = &value["result"]["outcome"];
                    assert_eq!(outcome["arm"], "incomplete", "{side} {}", spec.case_id);
                    assert_eq!(
                        outcome["limit_kind"], "work_units",
                        "{side} {}",
                        spec.case_id
                    );
                }
                Expected::WrongValueKind => {
                    let result = &value["result"];
                    assert_eq!(result["kind"], "call_failure", "{side} {}", spec.case_id);
                    assert_eq!(result["arm"], "input", "{side} {}", spec.case_id);
                    assert_eq!(
                        result["code"], "invalid_runtime_input",
                        "{side} {}",
                        spec.case_id
                    );
                    assert_eq!(
                        result["cause"], "wrong-value-kind",
                        "{side} {}",
                        spec.case_id
                    );
                }
            }
        }
    }
}

/// FR-402's pass criterion over the checked-in bundle: every case runs on both
/// sides and the compared records, outcome and charge log, are equal. The
/// records of `fr402/count-3` carry the charge log.
#[test]
#[ignore = "QSL-4939: filament-eval-corpus@b1e226c has no bounded ComparedRecord adapter for EvalContext/Stop results"]
// QSL-4939: the pinned external adapter has no bounded Stop representation.
#[trace("FR-402-AC-9")]
fn corpus_cases_give_equal_outcome_and_charge_log() {
    let report = run_bundles(&[("checked-in", checked_in_dir().as_path())], &no_std)
        .expect("the checked-in bundle loads and admits");
    assert_eq!(report.cases_run, 22);
    assert!(report.passed(), "{}", lines(&report));

    let bundle = Bundle::load("checked-in", &checked_in_dir()).expect("the bundle loads");
    let admitted = AdmittedSet::admit(std::slice::from_ref(&bundle)).expect("admits");
    let case = bundle
        .cases
        .iter()
        .find(|case| case.case_id() == "fr402/count-3")
        .expect("fr402/count-3");
    let key = CaseKey {
        bundle: "checked-in",
        case_id: "fr402/count-3",
    };
    for record in [
        StdSide::new(&admitted)
            .evaluate(key, case)
            .expect("std record"),
        NoStdSide {
            admitted: &admitted,
        }
        .evaluate(key, case)
        .expect("no_std record"),
    ] {
        let charges = record.as_value()["charges"]
            .as_array()
            .expect("a charge log");
        let calls = charges
            .iter()
            .filter(|c| c["point"] == "function.call")
            .count();
        assert_eq!(calls, 4, "count(3) applies count four times");
    }
}

/// Admission keeps equal case ids distinct when they come from different bundles.
#[test]
#[trace("FR-402-AC-8")]
fn admission_scopes_case_identity_to_its_bundle() {
    let checked_in = Bundle::load("checked-in", &checked_in_dir()).expect("the checked-in bundle");
    let case = checked_in
        .cases
        .iter()
        .find(|case| case.case_id() == "fr402/count-3")
        .expect("fr402/count-3");
    let external = tempfile::tempdir().expect("an external bundle directory");
    fs::write(
        external.path().join("cases.jsonl"),
        bundle_bytes(&[case.clone()]),
    )
    .expect("write the external case");
    let external = Bundle::load("external", external.path()).expect("the external bundle");
    let admitted = AdmittedSet::admit(&[checked_in, external]).expect("both cases admit");
    let checked = admitted
        .get(CaseKey {
            bundle: "checked-in",
            case_id: "fr402/count-3",
        })
        .expect("checked-in case is separately admitted");
    let external = admitted
        .get(CaseKey {
            bundle: "external",
            case_id: "fr402/count-3",
        })
        .expect("external case is separately admitted");
    assert_eq!(checked.name(), external.name());
    assert_eq!(checked.arguments(), external.arguments());
}

/// The same case id in two named bundles remains two distinct run entries,
/// with the external bundle's distinct semantic expected result checked.
#[test]
#[ignore = "QSL-4939: filament-eval-corpus@b1e226c has no bounded ComparedRecord adapter for EvalContext/Stop results"]
// QSL-4939: expected/std divergence needs the pinned adapter's bounded Stop representation.
#[trace("FR-402-AC-8")]
fn an_external_bundle_can_reuse_a_case_id() {
    let checked_in = Bundle::load("checked-in", &checked_in_dir()).expect("the checked-in bundle");
    let admitted = AdmittedSet::admit(std::slice::from_ref(&checked_in)).expect("admits");
    let case = checked_in
        .cases
        .iter()
        .find(|case| case.case_id() == "fr402/count-3")
        .expect("fr402/count-3");
    let key = CaseKey {
        bundle: "checked-in",
        case_id: case.case_id(),
    };
    let expected = StdSide::new(&admitted)
        .evaluate(key, case)
        .expect("the std record");
    let mut wrong_expected = expected.as_value().clone();
    wrong_expected["result"]["outcome"]["value"]["integer"] =
        serde_json::Value::String("0".to_owned());
    let wrong_expected = ComparedRecord::from_value(wrong_expected)
        .expect("the changed expected record remains well formed");

    let mut external_members = case.members().clone();
    external_members.expected = Some(wrong_expected);
    let external_case = CaseRecord::new(external_members);
    let external = tempfile::tempdir().expect("an external bundle directory");
    fs::write(
        external.path().join("cases.jsonl"),
        bundle_bytes(&[external_case]),
    )
    .expect("write the external case");
    let report = run_bundles(
        &[
            ("checked-in", checked_in_dir().as_path()),
            ("external", external.path()),
        ],
        &no_std,
    )
    .expect("both bundles load and admit");
    assert_eq!(report.cases_run, 23);
    let divergence = report
        .divergences
        .iter()
        .find(|divergence| divergence.bundle == "external")
        .expect("the external expected record diverges");
    assert_eq!(divergence.case_id, "fr402/count-3");
    assert!(matches!(
        divergence.kind,
        DivergenceKind::Differs {
            pair: Pair::ExpectedStd,
            ..
        }
    ));
}

/// FR-402: a generated unit that admission refuses is a generator defect, not a
/// skipped case. Every generated unit compiles.
#[test]
#[trace("FR-402-AC-8")]
fn every_generated_unit_compiles() {
    let refused: Vec<String> = generator::cases()
        .iter()
        .filter_map(|spec| spec.try_record().err())
        .collect();
    assert!(
        refused.is_empty(),
        "{} refused:\n{}",
        refused.len(),
        refused.join("\n")
    );
}

/// The 256 generated cases: the same seed yields the same bytes and every
/// unit admits under the bounded value limits.
#[test]
#[trace("FR-402-AC-8")]
fn generated_packages_are_deterministic_and_admit() {
    let expected_ids: Vec<String> = (0..generator::COUNT)
        .map(|index| format!("gen/{index:03}"))
        .collect();
    let generated = generated_records();
    let generated_ids: Vec<String> = generated
        .iter()
        .map(|case| case.case_id().to_owned())
        .collect();
    assert_eq!(generated_ids, expected_ids);

    let first = bundle_bytes(&generated_records());
    let second = bundle_bytes(&generated_records());
    assert_eq!(first, second, "the generator is deterministic");
    let directory = tempfile::tempdir().expect("a scratch bundle directory");
    fs::write(directory.path().join("cases.jsonl"), &first).expect("write the bundle");
    let bundle = Bundle::load("generated", directory.path()).expect("every unit loads");
    assert_eq!(
        bundle.cases.len(),
        usize::try_from(generator::COUNT).unwrap()
    );
    AdmittedSet::admit(&[bundle]).expect("every generated unit admits");
}
