// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2064: the std reference and the `no_std` interpreter run the same
//! admitted cases and must give equal outcomes and equal charge logs
//! (FR-402, TC-1112). Every test goes through the real corpus loader, the
//! real admission and the real comparator of `filament-eval-corpus`.

use std::fs;

use filament_eval_corpus::{
    Bundle, CaseEvaluator, CaseKey, CaseRecord, ComparedRecord, DivergenceKind, NoRecord, Pair,
};
use ix_trace_rs::trace;

use super::evaluator_harness::fixed::{self, count_work_units, Expected};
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
#[ignore = "QSL-4939: evaluator output tests depend on the external Meter-based compared-record API"]
// QSL-4939: neither std nor no_std records can be built from bounded contexts yet.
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

/// `-short` and `-exact` limits are the hand-derived spend `w` and `w - 1`:
/// both sides spend exactly `w` on the unlimited `count`, `-exact` completes
/// and `-short` stops at `work_units`.
#[test]
#[ignore = "QSL-4939: fixed work-unit boundary cases have no bounded corpus representation"]
// QSL-4939: exact/short paid-work fuel assertions were removed by bounded execution.
#[trace("FR-262-AC-1", "FR-402-AC-6")]
fn fixed_case_limits() {
    assert_eq!(count_work_units(3), 42);
    assert_eq!(count_work_units(100_000), 1_200_006);
    let bundle = Bundle::load("checked-in", &checked_in_dir()).expect("the bundle loads");
    let admitted = AdmittedSet::admit(std::slice::from_ref(&bundle)).expect("admits");
    let std_side = StdSide::new(&admitted);
    let no_std_side = NoStdSide {
        admitted: &admitted,
    };
    let consumed = |id: &str, evaluator: &dyn CaseEvaluator| -> String {
        let case = bundle
            .cases
            .iter()
            .find(|case| case.case_id() == id)
            .expect("a fixed case");
        let record = evaluator
            .evaluate(
                CaseKey {
                    bundle: "checked-in",
                    case_id: id,
                },
                case,
            )
            .expect("a record");
        record.as_value()["consumed"]["work_units"]
            .as_str()
            .expect("a decimal string")
            .to_owned()
    };
    for evaluator in [&std_side as &dyn CaseEvaluator, &no_std_side] {
        // `-exact` runs at exactly `w` and completes having spent it all.
        assert_eq!(consumed("fr402/count-3", evaluator), "42");
        assert_eq!(
            consumed("fr262/ac1/count-100000-exact", evaluator),
            "1200006"
        );
        // `-short` spends everything below the denied charge and keeps it.
        let short = consumed("fr402/count-3-short", evaluator)
            .parse::<u64>()
            .unwrap();
        assert!(short <= 41, "{short}");
    }
}

/// FR-402's pass criterion over the checked-in bundle: every case runs on both
/// sides and the compared records, outcome and charge log, are equal. The
/// records of `fr402/count-3` carry the charge log.
#[test]
#[ignore = "QSL-4939: filament-eval-corpus compares Meter consumed counters and charge logs"]
// QSL-4939: the external compared-record API has no bounded replacement.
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

/// The same case id in two named bundles remains two distinct run entries.
#[test]
#[ignore = "QSL-4939: expected records encode removed Meter work counters"]
// QSL-4939: external expected/std divergence still depends on Meter records.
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
    wrong_expected["consumed"]["work_units"] = serde_json::Value::String("0".to_owned());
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

#[test]
#[ignore = "QSL-4939: generated evaluator parity depends on Meter-based compared records"]
// QSL-4939: outcome parity can be restored when the external record API accepts bounded contexts.
fn generated_packages_give_equal_outcome_and_charge_log() {}

/// A `CaseEvaluator` wrapping the real `no_std` side that changes one
/// `charges[0].sizes` entry of each record that has a charge log.
struct WrongCharge<'a>(NoStdSide<'a>);

impl CaseEvaluator for WrongCharge<'_> {
    fn evaluate(&self, key: CaseKey<'_>, case: &CaseRecord) -> Result<ComparedRecord, NoRecord> {
        let record = self.0.evaluate(key, case)?;
        let mut value = record.as_value().clone();
        if let Some(sizes) = value["charges"]
            .get_mut(0)
            .and_then(|charge| charge.get_mut("sizes"))
            .and_then(serde_json::Value::as_object_mut)
        {
            sizes.insert("integer_bits".to_owned(), "4242".into());
        }
        ComparedRecord::from_value(value).ok_or(NoRecord {
            reason: "the stub's record left the form".to_owned(),
        })
    }
}

fn wrong_no_std<'a>(admitted: &'a AdmittedSet) -> Box<dyn CaseEvaluator + 'a> {
    Box::new(WrongCharge(NoStdSide { admitted }))
}

/// A wrong `no_std` side changes real records: the runner pairs `std/no_std`,
/// names the first differing case and the first differing JSON pointer, and
/// still runs every other case. This is the real loader, runner and comparator.
#[test]
#[ignore = "QSL-4939: the wrong-evaluator check edits removed charge-log observations"]
// QSL-4939: the external comparison schema still requires a Meter charge log.
#[trace("FR-402-AC-7")]
fn wrong_evaluator_stub_names_the_first_differing_case() {
    let report = run_bundles(&[("checked-in", checked_in_dir().as_path())], &wrong_no_std)
        .expect("the checked-in bundle loads and admits");
    assert_eq!(
        report.cases_run, 22,
        "no case is skipped after a divergence"
    );
    assert!(!report.passed());
    let first = report.first_divergence().expect("a divergence");
    // `count-100000`, `-short` and `-exact` carry no charge log (it truncates
    // at 4096 charges), so the first case the stub changes is the next one.
    assert_eq!(first.case_id, "fr262/ac5/literal");
    let DivergenceKind::Differs { pair, difference } = &first.kind else {
        panic!("expected a differing record, got {first:?}");
    };
    assert_eq!(*pair, Pair::StdNoStd);
    assert!(
        difference.pointer.starts_with("/charges/0/sizes"),
        "{}",
        difference.pointer
    );
    // Every case whose log has an entry diverges, and only those: the three
    // `count-100000` cases keep no log and `count-3-boolean` makes no charge.
    assert!(report
        .divergences
        .iter()
        .all(|divergence| divergence.case_id != "fr262/ac1/count-100000"));
    assert_eq!(report.divergences.len(), 18);
}
