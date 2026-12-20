// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2064: the corpus boundary (a missing bundle fails through the real
//! loader) and the `filament-eval` clause entry against the reference.

use std::fs;

use filament_eval::interp::clause::Regime;
use filament_eval_corpus::{Bundle, CaseEvaluator, LoadCode};
use ix_trace_rs::trace;

use super::evaluator_harness::runner::{
    run_bundles, run_entry, AdmittedSet, Entry, NoStdSide, RunFailure,
};
use super::evaluator_harness::{bundle_bytes, checked_in_dir, generated_records};

fn no_std<'a>(admitted: &'a AdmittedSet) -> Box<dyn CaseEvaluator + 'a> {
    Box::new(NoStdSide { admitted })
}

/// An absent required corpus is a failure of the real harness entry, through
/// `filament_eval_corpus::load`: not an empty corpus and not a skipped test.
#[test]
#[trace("FR-402-AC-4")]
fn a_missing_corpus_fails_the_test() {
    let empty = tempfile::tempdir().expect("a scratch directory");
    for directory in [empty.path().to_owned(), empty.path().join("absent")] {
        let failure = run_bundles(&[("checked-in", directory.as_path())], &no_std)
            .expect_err("a required corpus cannot silently disappear");
        let RunFailure::Load(refusal) = failure else {
            panic!("expected a load refusal, got {failure:?}");
        };
        assert_eq!(refusal.code, LoadCode::MissingBundle);
        assert_eq!(refusal.line, None);
    }
    // The bundle this build is configured to run exists and holds cases, so
    // the failure above is the absence of the bundle and nothing else.
    let present = Bundle::load("checked-in", &checked_in_dir()).expect("the checked-in bundle");
    assert!(!present.cases.is_empty());
}

/// FR-406-AC-2, the corpus half: over every case `f(args)` of the FSL-owned
/// corpus, turned into the checked expression `f(p0..pn)`, the clause entry's
/// compared record in the `Value` regime and in the `Clause` regime (the
/// corpus reads no object field, so they must agree) equals the std
/// reference's record and equals the `no_std` Value entry's record.
#[test]
#[ignore = "QSL-4939: filament-eval-corpus compared records still require Meter telemetry"]
// QSL-4939: no bounded compared-record API is available for this differential entry test.
#[trace("FR-406-AC-2")]
fn clause_entry_matches_the_reference_evaluator() {
    let directory = tempfile::tempdir().expect("a scratch bundle directory");
    fs::write(
        directory.path().join("cases.jsonl"),
        bundle_bytes(&generated_records()),
    )
    .expect("write the generated bundle");
    let bundles = [
        Bundle::load("checked-in", &checked_in_dir()).expect("the checked-in bundle"),
        Bundle::load("generated", directory.path()).expect("the generated bundle"),
    ];
    let admitted = AdmittedSet::admit(&bundles).expect("every case admits");
    let mut differences = Vec::new();
    let mut compared = 0_usize;
    for bundle in &bundles {
        for case in &bundle.cases {
            let key = filament_eval_corpus::CaseKey {
                bundle: &bundle.name,
                case_id: case.case_id(),
            };
            let case_admitted = admitted.get(key).expect("admitted");
            let run = |entry| run_entry(case_admitted, entry);
            let (reference, value, clause_value, clause_clause) = match (
                run(Entry::Reference),
                run(Entry::Value),
                run(Entry::Clause(Regime::Value)),
                run(Entry::Clause(Regime::Clause)),
            ) {
                (Ok(a), Ok(b), Ok(c), Ok(d)) => (a, b, c, d),
                (a, b, c, d) => {
                    differences.push(format!(
                        "{} {}: no record: {:?}",
                        bundle.name,
                        case.case_id(),
                        [a.err(), b.err(), c.err(), d.err()]
                    ));
                    continue;
                }
            };
            compared += 1;
            for (label, left, right) in [
                ("reference/clause(value)", &reference, &clause_value),
                ("reference/clause(clause)", &reference, &clause_clause),
                ("value/clause(value)", &value, &clause_value),
            ] {
                if let Some(difference) = left.difference(right) {
                    differences.push(format!(
                        "{} {}: {label} differ at {}: {:?} vs {:?}",
                        bundle.name,
                        case.case_id(),
                        difference.pointer,
                        difference.left,
                        difference.right
                    ));
                }
            }
        }
    }
    assert_eq!(compared, 22 + 256, "every case produced all four records");
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
