// SPDX-License-Identifier: AGPL-3.0-or-later

use std::time::Instant;

use filament_eval::{FamilyOutcome, SessionLimits};
use filament_exact::{
    Cancel, CardinalityBound, CollectionKind, CollectionType, Outcome, Value, ValueType,
};
use filament_semantic_value::checking::CheckMode;
use fsl_eval::execution::PreparedEntries;
use fsl_jit::verify_scalar_population_sum;
use fsl_package::CheckedPackage;
use ix_trace_rs::trace;

use crate::common::{
    admitted_form, bounds, int, interpreted, interval, jitted, jitted_over, package_with_mode,
    prepare, rendered, with_native_deadline, ROOMY,
};

fn sums() -> CheckedPackage {
    package_with_mode(
        "type Item = Int[-3, 3];\n\
         type Narrow = Int[-3, 3];\n\
         type Total = Integer;\n\
         type Ratio = Rational[0, 4; 1, 2];\n\
         function sumWide using v(s: Sequence<Item>[0, 1000000]): Total pure { sum<Total>(x in s: x) }\n\
         function sumNarrow using v(s: Sequence<Item>[0, 1000000]): Narrow pure { sum<Narrow>(x in s: x) }\n\
         function fractions using v(): Sequence<Ratio>[2, 2] pure { sequence[1 / 2, 1 / 2] }\n\
         function sumRatio using v(): Ratio pure { sum<Ratio>(x in fractions(): x) }\n",
        CheckMode::Kernel,
    )
}

fn admitted(words: impl Iterator<Item = i64>) -> Value {
    let shape = CollectionType::new(
        CollectionKind::Sequence,
        ValueType::Int(interval(-3, 3)),
        Some(CardinalityBound::at_most(1_000_000)),
    );
    let Outcome::Completed(input) = admitted_form(&shape, words.map(int).collect()) else {
        panic!("the sequence must be admitted");
    };
    input
}

#[trace("FR-1077-AC-2")]
#[test]
fn parallel_sum_uses_exact_results_and_preserves_canonical_stops() {
    let package = sums();
    let prepared = prepare(&package, &["sumWide", "sumNarrow", "sumRatio"]);
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );
    let mixed = [admitted([2, -1].into_iter().cycle().take(4096))];
    let intermediate_overflow = [admitted(
        [3, 1, -1].into_iter().chain(std::iter::repeat_n(0, 4093)),
    )];
    for (name, input, outcome) in [
        ("sumWide", mixed.as_slice(), "Completed"),
        (
            "sumNarrow",
            intermediate_overflow.as_slice(),
            "SumOutOfDomain",
        ),
        ("sumRatio", &[][..], "Completed"),
    ] {
        let expected = interpreted(&package, name, input, ROOMY);
        assert!(expected.result.contains(outcome), "{}", expected.result);
        let actual = jitted(&prepared, &package, name, input, ROOMY);
        assert_eq!(actual.result, expected.result);
    }

    let alternating = [admitted([2, -2].into_iter().cycle().take(4096))];
    let mut narrow = ROOMY;
    narrow.integer_bits = 4;
    let call = |limits, at| {
        with_native_deadline(limits, at, |bounds| {
            rendered(jitted_over(
                &prepared,
                "sumWide",
                &alternating,
                bounds,
                SessionLimits::default(),
                None,
            ))
        })
    };
    // A 4-bit bound forbids the column proof of all reordered partial sums,
    // but the same native ordered fold remains entirely within the bound.
    let (baseline, native_polls) = call(narrow, None);
    let (normal, roomy_polls) = call(ROOMY, None);
    assert!(baseline.result.contains("Completed"), "{}", baseline.result);
    assert_eq!(normal.result, baseline.result);
    assert_eq!(roomy_polls, native_polls);
    for at in [native_polls / 2, native_polls - 1] {
        let (expected, expected_polls) = call(narrow, Some(at));
        let (actual, actual_polls) = call(ROOMY, Some(at));
        assert!(expected.cancelled, "{}", expected.result);
        assert_eq!(actual.result, expected.result);
        assert_eq!(actual.stop, expected.stop);
        assert_eq!(actual_polls, expected_polls);
    }

    let [Value::Collection(input)] = &alternating else {
        unreachable!()
    };
    let probe = Cancel::new();
    let checked = jitted_over(
        &prepared,
        "sumWide",
        &alternating,
        &bounds(ROOMY),
        SessionLimits::default(),
        None,
    )
    .unwrap();
    let FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(native))) = checked.outcome
    else {
        panic!("the native alternating sum must complete")
    };
    let parallel = std::thread::available_parallelism().is_ok_and(|lanes| lanes.get() > 1);
    assert_eq!(
        verify_scalar_population_sum(input, &native, &ValueType::Integer, &ROOMY, &probe),
        parallel.then_some(true),
    );
    assert_eq!(
        verify_scalar_population_sum(input, &native, &ValueType::Integer, &narrow, &probe),
        None,
    );
}

#[trace("FR-1077-AC-2")]
#[test]
#[ignore = "paired benchmark of the admitted FSL scalar collection route"]
fn parallel_sum_paired_measurement() {
    let cold = Instant::now();
    let package = sums();
    let prepared = prepare(&package, &["sumWide"]);
    assert!(prepared.unsupported().is_empty());
    eprintln!("package check and JIT prepare {:?}", cold.elapsed());

    for rows in [16, 4096, 65_536, 1_000_000] {
        let input = || [admitted([2, -1].into_iter().cycle().take(rows))];
        let live = input();
        let expected = interpreted(&package, "sumWide", &live, ROOMY);
        assert!(expected.result.contains("Completed"), "{}", expected.result);
        let native_bounds = bounds(ROOMY);
        let probe_cancel = Cancel::new();
        let call = |input: &[Value], verify| {
            let actual = jitted_over(
                &prepared,
                "sumWide",
                input,
                &native_bounds,
                SessionLimits::default(),
                None,
            );
            if verify {
                let [Value::Collection(values)] = input else {
                    unreachable!()
                };
                let FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(native))) =
                    &actual.as_ref().unwrap().outcome
                else {
                    panic!("native scalar sum must complete")
                };
                let check = verify_scalar_population_sum(
                    values,
                    native,
                    &ValueType::Integer,
                    &ROOMY,
                    &probe_cancel,
                );
                assert_ne!(check, Some(false));
            }
            rendered(actual)
        };
        let cold = Instant::now();
        let warm = call(&live, true);
        eprintln!("{rows} rows first verified call {:?}", cold.elapsed());
        assert_eq!(warm.result, expected.result);

        for reuse in [false, true] {
            let time = |serial: bool| {
                let start = Instant::now();
                let actual = if reuse {
                    call(&live, !serial)
                } else {
                    call(&input(), !serial)
                };
                let elapsed = start.elapsed();
                assert_eq!(actual.result, expected.result);
                elapsed
            };
            let mut serial = Vec::new();
            let mut parallel = Vec::new();
            for pair in 0..11 {
                if pair % 2 == 0 {
                    serial.push(time(true));
                    parallel.push(time(false));
                } else {
                    parallel.push(time(false));
                    serial.push(time(true));
                }
            }
            serial.sort_unstable();
            parallel.sort_unstable();
            eprintln!(
                "{rows} rows, reuse {reuse}, JIT {:?}, JIT and parallel proof {:?}",
                serial[5], parallel[5]
            );
        }
    }
}
