// SPDX-License-Identifier: AGPL-3.0-or-later

use std::hint::black_box;
use std::time::Instant;

use fsl_eval::execution::Interpreter;

use super::*;

const PAIRS: usize = 11;
const PATHS: [&str; 4] = ["jit-serial", "native-serial", "jit-four", "native-four"];

/// The typed diagnostic has no terminal wire projection. Emit its public
/// result and accounting fields in identical form for every timed path.
fn emit(report: &CampaignReport<'_>) -> String {
    format!(
        "{:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}",
        report.original,
        report.domain,
        report.original_rows,
        report.original_stop,
        report.mutants,
        report.distinguishable,
        report.detected,
        report.sensitivity,
        report.work,
    )
}

#[test]
#[ignore = "paired, same-host CPU measurement over checked FSL predicates"]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn paired_checked_campaign_cpu_measurement() {
    for rows in [11, 4_096] {
        measure(rows);
    }
}

fn measure(rows: usize) {
    let setup = Instant::now();
    let midpoint = rows / 2;
    let last = rows - 1;
    let domain = Domain {
        first: 0,
        last: i64::try_from(last).expect("measured domain fits an integer"),
    };
    let original = format!("x <= {midpoint}");
    let late = format!("x <= {midpoint} or x = {last}");
    let equal = format!("x < {}", midpoint + 1);
    let scenario = Scenario::with_domain(domain, &original, &["x <= 1", &late, &equal, &equal]);
    let mutants = scenario.variants();
    let fixed = [
        FixedCase {
            ordinal: 0,
            expected: true,
        },
        FixedCase {
            ordinal: midpoint,
            expected: true,
        },
        FixedCase {
            ordinal: last - 1,
            expected: false,
        },
    ];
    let ceilings = CampaignLimits {
        rows,
        proposals: 4 * rows + midpoint,
        native_calls: 5 * rows + 16,
        window_rows: 64,
        ..limits()
    };
    let setup = setup.elapsed();

    let observe = |path| {
        let started = Instant::now();
        let request = scenario.request(&mutants, &fixed);
        let report = match path {
            0 => run(request, &Jit, 1, ceilings),
            1 => run(request, &Interpreter, 1, ceilings),
            2 => run(request, &Jit, 4, ceilings),
            3 => run(request, &Interpreter, 4, ceilings),
            _ => unreachable!("a configured path"),
        }
        .expect("the checked campaign admits");
        let output = emit(black_box(&report));
        black_box(&output);
        (started.elapsed(), report, output)
    };

    let (first, reference, expected) = observe(1);
    assert_eq!(
        reference.mutants[0].disposition,
        Disposition::Stronger,
        "{reference:?}"
    );
    assert_eq!(
        reference.mutants[0]
            .semantic
            .original_only
            .as_ref()
            .unwrap()
            .ordinal,
        2
    );
    assert_eq!(reference.mutants[1].disposition, Disposition::Weaker);
    assert_eq!(
        reference.mutants[1]
            .semantic
            .mutant_only
            .as_ref()
            .unwrap()
            .ordinal,
        last
    );
    assert_eq!(reference.mutants[2].disposition, Disposition::Equivalent);
    assert_eq!(reference.mutants[3].disposition, Disposition::Unresolved);
    assert_eq!(reference.mutants[3].verified_rows, midpoint);
    assert_eq!(reference.sensitivity, Some((1, 2)));

    let mut warm = [[Duration::ZERO; PAIRS]; PATHS.len()];
    let mut cold = [Duration::ZERO; PATHS.len()];
    cold[1] = first;
    for path in [0, 2, 3] {
        let (elapsed, _, output) = observe(path);
        assert_eq!(output, expected, "first {} report", PATHS[path]);
        cold[path] = elapsed;
    }
    for round in 0..PAIRS {
        for offset in 0..PATHS.len() {
            let path = (round + offset) % PATHS.len();
            let (elapsed, _, output) = observe(path);
            assert_eq!(
                output, expected,
                "paired round {round}, {} report",
                PATHS[path]
            );
            warm[path][round] = elapsed;
        }
    }
    eprintln!(
        "rows={rows} source_setup={setup:?} result_bytes={} work={:?}",
        expected.len(),
        reference.work
    );
    for (path, samples) in warm.iter().enumerate() {
        let mut sorted = *samples;
        sorted.sort_unstable();
        eprintln!(
            "{} first={:?} median={:?} pairs={samples:?}",
            PATHS[path],
            cold[path],
            sorted[PAIRS / 2],
        );
    }
}
