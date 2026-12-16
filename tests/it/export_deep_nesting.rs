// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-030 D-1: `fsl export` lowers a source expression of any nesting depth.
//! Each shape is 1,000 levels deep and is exported to TLA+ and Lean 4 on a
//! 2 MiB caller thread. The expected texts are written from the FSpec FR-812
//! and FR-813 forms: a binary operator is `(left op right)`, a negation
//! prefixes its operand, and a chain associates to the left.

use crate::plan_export_surface::{counter_request, COUNTER_UNIT};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const DEPTH: usize = 1_000;
const TLA: &str = "filament.output.tla2/v1";
const LEAN: &str = "filament.output.lean4/v1";

// Per-case limits. Both work and read-storage ceilings are rounded up to 10%
// above the exact current-head need. The tightness controls independently
// confirm work minima; read-storage controls require N to admit and N-1 to
// refuse.
// The published defaults (16 MiB read storage, 16 Mi work units) are
// unchanged; ADR-030 D-4: the deep cases set their own limits.
//
/// Fixed caller limit: the exact current-head need plus 10% headroom, rounded
/// up to a whole budget unit.
const fn with_ten_percent_headroom(need: u64) -> u64 {
    need + (need + 9) / 10
}

pub(crate) const AND_CHAIN: DeepLimits = DeepLimits {
    read_storage_bytes: with_ten_percent_headroom(46_635_225),
    work_units: with_ten_percent_headroom(18_316_932),
};
pub(crate) const NOT_NEST: DeepLimits = DeepLimits {
    read_storage_bytes: with_ten_percent_headroom(24_207_713),
    work_units: with_ten_percent_headroom(3_492_690),
};
pub(crate) const SUM: DeepLimits = DeepLimits {
    read_storage_bytes: with_ten_percent_headroom(26_593_838),
    work_units: with_ten_percent_headroom(3_485_799),
};
pub(crate) const OPERATION_CLAUSE: DeepLimits = DeepLimits {
    read_storage_bytes: with_ten_percent_headroom(46_723_224),
    work_units: with_ten_percent_headroom(18_019_155),
};
pub(crate) const TEMPORAL_FORMULAS: DeepLimits = DeepLimits {
    read_storage_bytes: with_ten_percent_headroom(62_745_282),
    work_units: with_ten_percent_headroom(24_559_809),
};
pub(crate) const PAST_OPERATORS: DeepLimits = DeepLimits {
    read_storage_bytes: with_ten_percent_headroom(25_495_306),
    work_units: with_ten_percent_headroom(5_564_379),
};
pub(crate) const UNTIL_CHAIN: DeepLimits = DeepLimits {
    read_storage_bytes: with_ten_percent_headroom(63_120_266),
    work_units: with_ten_percent_headroom(26_183_662),
};
pub(crate) const TABLEAU_CONJUNCTION: DeepLimits = DeepLimits {
    read_storage_bytes: with_ten_percent_headroom(107_301_903),
    work_units: with_ten_percent_headroom(66_684_658),
};
pub(crate) const DENSE_PREDICATE: DeepLimits = DeepLimits {
    read_storage_bytes: with_ten_percent_headroom(141_948_823),
    work_units: with_ten_percent_headroom(49_313_447),
};

/// The finite `i2.read_storage_bytes` and `i2.work_units` bounds one deep case
/// sets for itself (ADR-030 D-4).
#[derive(Clone, Copy)]
pub(crate) struct DeepLimits {
    pub(crate) read_storage_bytes: u64,
    pub(crate) work_units: u64,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum ExpectedExportOutcome {
    Exported,
    TlaTemporalFormulaCapability,
}

impl DeepLimits {
    fn settings(self) -> std::collections::BTreeMap<fsl_foundation::Setting, u64> {
        std::collections::BTreeMap::from([
            (
                fsl_foundation::Setting::I2ReadStorageBytes,
                self.read_storage_bytes,
            ),
            (fsl_foundation::Setting::I2WorkUnits, self.work_units),
        ])
    }
}

thread_local! {
    /// The bounds of the deep exports the current small-stack thread runs.
    static LIMITS: std::cell::Cell<DeepLimits> = const {
        std::cell::Cell::new(DeepLimits { read_storage_bytes: 0, work_units: 0 })
    };
}

/// Runs `check` on a 2 MiB thread with `limits` as the finite
/// `i2.read_storage_bytes` and `i2.work_units` bounds of every deep export it
/// runs. A walk that
/// recurses with the input aborts the test process.
///
/// ADR-030 D-4: the deep cases set their own limits; the published
/// 16 MiB default stays and a deep input succeeds once the caller raises the
/// limit to fit.
pub(crate) fn on_a_small_stack(limits: DeepLimits, check: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            LIMITS.set(limits);
            check()
        })
        .expect("spawn the small-stack thread")
        .join()
        .expect("the deep export succeeds");
}

/// Runs the request at `path` under the current deep case's explicit bounds.
pub(crate) fn run_deep(path: &std::path::Path) -> (u8, Value) {
    let limits = LIMITS.get();
    run_at(path, &limits.settings())
}

/// Runs the request at `path` under `limits`.
pub(crate) fn run_at_limits(path: &std::path::Path, limits: DeepLimits) -> (u8, Value) {
    run_at(path, &limits.settings())
}

/// Measure the current request's exact work requirement from the actual
/// package-read path. The configured per-case ceiling is the initial upper
/// bound; typed work refusals locate the exact requirement before admission.
fn run_at_measured_work(
    path: &std::path::Path,
    limits: DeepLimits,
    expected: ExpectedExportOutcome,
) -> (u8, Value, u64) {
    let run = |work_units| {
        run_at_limits(
            path,
            DeepLimits {
                read_storage_bytes: limits.read_storage_bytes.max(100_000_000),
                work_units,
                ..limits
            },
        )
    };
    let (ceiling_exit, ceiling_value) = run(limits.work_units);
    let (mut low, mut high, mut high_result) =
        if is_budget_refusal_at_bound(ceiling_exit, &ceiling_value, WORK, limits.work_units) {
            let mut low = limits.work_units;
            let mut high = reported_next_work(&ceiling_value, low);
            loop {
                let result = run(high);
                if !is_budget_refusal_at_bound(result.0, &result.1, WORK, high) {
                    assert_expected_outcome(result.0, &result.1, expected);
                    break (low, high, result);
                }
                low = high;
                let next = reported_next_work(&result.1, low);
                high = next.max(high.checked_mul(2).unwrap_or(u64::MAX));
                assert!(
                    high > low,
                    "the package-read work limit has no finite bound"
                );
            }
        } else {
            assert_expected_outcome(ceiling_exit, &ceiling_value, expected);
            let (zero_exit, zero_value) = run(0);
            if !is_budget_refusal_at_bound(zero_exit, &zero_value, WORK, 0) {
                assert_expected_outcome(zero_exit, &zero_value, expected);
                return (zero_exit, zero_value, 0);
            }
            (0, limits.work_units, (ceiling_exit, ceiling_value))
        };

    while high - low > 1 {
        let middle = low + (high - low) / 2;
        let result = run(middle);
        if is_budget_refusal_at_bound(result.0, &result.1, WORK, middle) {
            low = middle;
        } else {
            assert_expected_outcome(result.0, &result.1, expected);
            high = middle;
            high_result = result;
        }
    }
    (high_result.0, high_result.1, high)
}

fn reported_next_work(value: &Value, bound: u64) -> u64 {
    assert!(
        is_budget_refusal_at_bound(22, value, WORK, bound),
        "work measurement requires the exact package-read refusal at {bound}: {value}"
    );
    let details = &value["details"];
    let reported_bound = details["bound"]
        .as_str()
        .and_then(|text| text.parse::<u64>().ok())
        .expect("the work refusal reports its bound");
    let next = details["actual"]
        .as_str()
        .and_then(|text| text.parse::<u64>().ok())
        .expect("the work refusal reports its exact next requirement");
    assert_eq!(
        reported_bound, bound,
        "the refusal uses the current measurement"
    );
    assert!(next > bound, "the refusal advances the work measurement");
    next
}

/// Measures the route's first admitted storage bound for one already-written
/// request and verifies that the exact need admits while N−1 refuses.
pub(crate) fn assert_exact_read_bound_for_path(
    limits: DeepLimits,
    path: &std::path::Path,
    expected: ExpectedExportOutcome,
) {
    let need = measure_exact_read_bound_for_path(limits, path, expected);
    assert!(
        need <= limits.read_storage_bytes,
        "measured read-storage need {need} exceeds fixed ceiling {}",
        limits.read_storage_bytes
    );
}

fn measure_exact_read_bound_for_path(
    limits: DeepLimits,
    path: &std::path::Path,
    expected: ExpectedExportOutcome,
) -> u64 {
    measure_exact_read_bound_with(limits, expected, |candidate| run_at_limits(path, candidate))
}

fn run_at(
    path: &std::path::Path,
    limits: &std::collections::BTreeMap<fsl_foundation::Setting, u64>,
) -> (u8, Value) {
    let overrides = fsl_command::command::RequestOverrides {
        limits: Some(limits),
        ..fsl_command::command::RequestOverrides::default()
    };
    match fsl_command::command::run(&fsl_command::command::RunRequest {
        overrides,
        ..fsl_command::command::RunRequest::new(path, &crate::negotiation::Fr290)
    }) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).unwrap(),
        ),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

/// Exports the obligation `name` of the counter's unit with `tail` appended,
/// and returns the exit code and the result.
fn export(tail: &str, name: &str, profile: &str) -> (u8, Value) {
    export_under(LIMITS.get(), tail, name, profile)
}

/// As [`export`], under the bounds `limits`.
fn export_under(limits: DeepLimits, tail: &str, name: &str, profile: &str) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    let path = request_path(directory.path(), tail, name, profile);
    run_at_limits(&path, limits)
}

/// The target text of a successful export.
fn exported(tail: &str, name: &str, profile: &str) -> String {
    let (exit, value) = export(tail, name, profile);
    assert_eq!(exit, 0, "{value}");
    value["export"]["target_text"]
        .as_str()
        .expect("target text")
        .to_owned()
}

fn invariant(body: &str) -> String {
    format!("invariant Deep using m on Counter::Counter at current {{ {body} }}\n")
}

fn temporal(body: &str) -> String {
    format!(
        "temporal T using t over (c: Counter::Counter) clock \"model-steps\" on origin {{ {body} }}\n"
    )
}

/// `first op next op next ...` with `DEPTH` operators, left associated.
fn chain(first: &str, rest: &str) -> String {
    format!(
        "{}{first}{}",
        "(".repeat(DEPTH),
        format!("{rest})").repeat(DEPTH)
    )
}

/// The definition of the invariant `Deep` in each target, over the formula
/// `formula` of the object `r_self`.
fn assert_invariant(source: &str, tla: &str, lean: &str) {
    let text = exported(&invariant(source), "Deep", TLA);
    let line = format!("c_Deep == \\A r_self \\in DOMAIN v_Counter : ({tla})");
    assert!(
        text.lines().any(|found| found == line),
        "TLA+ c_Deep differs"
    );
    let text = exported(&invariant(source), "Deep", LEAN);
    let definition = format!(
        "def c_Deep (s : State) : Prop :=\n  forall r_self, F_has_Counter r_self s.v_Counter -> ({lean})\n"
    );
    assert!(text.contains(&definition), "Lean c_Deep differs");
}

const TLA_VALUE: &str = "v_Counter[r_self].fld_value";
const LEAN_VALUE: &str = "(F_get_Counter r_self s.v_Counter).fld_value";

#[test]
#[trace("FSpec-FR-812-AC-1")]
fn a_deep_and_chain_exports_to_both_targets() {
    on_a_small_stack(AND_CHAIN, || {
        let source = format!("self.value <= 5{}", " and self.value <= 5".repeat(DEPTH));
        let tla = format!("({TLA_VALUE} <= 5)");
        let lean = format!("({LEAN_VALUE} <= 5)");
        assert_invariant(
            &source,
            &chain(&tla, &format!(" /\\ {tla}")),
            &chain(&lean, &format!(" /\\ {lean}")),
        );
    });
}

#[test]
#[trace("FSpec-FR-812-AC-1")]
fn a_deep_not_nest_exports_to_both_targets() {
    on_a_small_stack(NOT_NEST, || {
        let source = format!("{}(self.value <= 5)", "not ".repeat(DEPTH));
        assert_invariant(
            &source,
            &format!("{}({TLA_VALUE} <= 5)", "~".repeat(DEPTH)),
            &format!("{}({LEAN_VALUE} <= 5)", "Not ".repeat(DEPTH)),
        );
    });
}

#[test]
#[trace("FSpec-FR-812-AC-1")]
fn a_deep_sum_exports_to_both_targets() {
    on_a_small_stack(SUM, || {
        let source = format!("self.value{} <= 5", " + 1".repeat(DEPTH));
        assert_invariant(
            &source,
            &format!("({} <= 5)", chain(TLA_VALUE, " + 1")),
            &format!("({} <= 5)", chain(LEAN_VALUE, " + 1")),
        );
    });
}

/// An operation clause is lowered on the same path as an invariant, and the
/// float scan of both renderers reads it.
#[test]
#[trace("FSpec-FR-812-AC-1")]
fn a_deep_operation_clause_exports_to_both_targets() {
    on_a_small_stack(OPERATION_CLAUSE, || {
        let body = format!("self.value < 5{}", " and self.value < 5".repeat(DEPTH));
        let tail = format!(
            "pre Deeply using v on Counter::Counter::inc {{ {body} }}\n{}",
            invariant("self.value <= 5")
        );
        for (profile, value) in [(TLA, TLA_VALUE), (LEAN, LEAN_VALUE)] {
            let text = exported(&tail, "Deep", profile);
            let atom = format!("({value} < 5)");
            let expected = chain(&atom, &format!(" /\\ {atom}"));
            assert!(text.contains(&expected), "{profile}: precondition differs");
        }
    });
}

/// A temporal atom over a deep expression, and deep temporal formulas.
#[test]
#[trace("FSpec-FR-813-AC-1")]
fn deep_temporal_formulas_export_to_both_targets() {
    on_a_small_stack(TEMPORAL_FORMULAS, || {
        let tla_atom = "(v_Counter[o_c].fld_value <= 5)";
        let lean_atom = "(0 <= (i + d1) /\\ at_T_0 (b.st (Int.toNat (i + d1))) o_c)";

        // A deep negation of one atom.
        let body = format!("always {}holds(c.value <= 5)", "not ".repeat(DEPTH));
        let text = exported(&temporal(&body), "T", TLA);
        let formula = format!("{}{tla_atom}{}", "~(".repeat(DEPTH), ")".repeat(DEPTH));
        assert!(
            text.contains(&format!("[](ok_T(o_c)) /\\ []({formula})")),
            "TLA+ negation differs"
        );
        let text = exported(&temporal(&body), "T", LEAN);
        let formula = format!("{}{lean_atom}{}", "Not (".repeat(DEPTH), ")".repeat(DEPTH));
        assert!(
            text.contains(&format!("(forall d1 : Int, 0 <= d1 -> {formula})")),
            "Lean negation differs"
        );

        // A deep conjunction of temporal atoms.
        let body = format!(
            "always (holds(c.value <= 5){})",
            " and holds(c.value <= 5)".repeat(DEPTH)
        );
        let text = exported(&temporal(&body), "T", TLA);
        let formula = chain(tla_atom, &format!(" /\\ {tla_atom}"));
        assert!(
            text.contains(&format!("[](ok_T(o_c)) /\\ []({formula})")),
            "TLA+ conjunction differs"
        );
        let text = exported(&temporal(&body), "T", LEAN);
        let atom = |index: usize| {
            format!("(0 <= (i + d1) /\\ at_T_{index} (b.st (Int.toNat (i + d1))) o_c)")
        };
        let mut formula = "(".repeat(DEPTH) + &atom(0);
        for index in 1..=DEPTH {
            formula.push_str(&format!(" /\\ {})", atom(index)));
        }
        assert!(
            text.contains(&format!("(forall d1 : Int, 0 <= d1 -> {formula})")),
            "Lean conjunction differs"
        );

        // A deep expression inside one atom.
        let body = format!("always holds(c.value{} <= 5)", " + 1".repeat(DEPTH));
        let text = exported(&temporal(&body), "T", TLA);
        let formula = format!("({} <= 5)", chain("v_Counter[o_c].fld_value", " + 1"));
        assert!(
            text.contains(&format!("[](ok_T(o_c)) /\\ []({formula})")),
            "TLA+ atom differs"
        );
        let text = exported(&temporal(&body), "T", LEAN);
        let formula = format!(
            "({} <= 5)",
            chain("(F_get_Counter o_c s.v_Counter).fld_value", " + 1")
        );
        assert!(
            text.contains(&format!(
                "def at_T_0 (s : State) (o_c : List Nat) : Prop :=\n  {formula}\n"
            )),
            "Lean atom differs"
        );
    });
}

/// Deep past operators: each `once` is its own history variable in TLA+, and
/// in Lean each one is an offset back from the position of the one outside it.
#[test]
#[trace("FSpec-FR-813-AC-23")]
fn deep_past_operators_export_to_both_targets() {
    on_a_small_stack(PAST_OPERATORS, || {
        let body = format!("{}holds(c.value <= 5)", "once ".repeat(DEPTH));
        let text = exported(&temporal(&body), "T", TLA);
        let last = DEPTH - 1;
        // The innermost history reads the atom; each outer one reads the
        // history inside it.
        assert!(
            text.contains(&format!(
                "m_T_h{last}' = [o_c \\in Ids_Counter |-> ((v_Counter'[o_c].fld_value <= 5) \\/ m_T_h{last}[o_c])]"
            )),
            "TLA+ innermost history differs"
        );
        assert!(
            text.contains("m_T_h0' = [o_c \\in Ids_Counter |-> (m_T_h1'[o_c] \\/ m_T_h0[o_c])]"),
            "TLA+ outermost history differs"
        );
        assert!(
            text.contains("[](ok_T(o_c)) /\\ m_T_h0[o_c]\n"),
            "TLA+ theorem differs"
        );
        let text = exported(&temporal(&body), "T", LEAN);
        assert!(
            text.contains("(exists d1 : Int, 0 <= d1 /\\ 0 <= (i - d1) /\\ (exists d2 : Int, 0 <= d2 /\\ 0 <= ((i - d1) - d2) /\\ "),
            "Lean past operators differ"
        );
        assert!(
            text.contains(&format!("(exists d{DEPTH} : Int, ")),
            "Lean innermost offset is missing"
        );
    });
}

/// A deep chain of `until` has no TLA+ monitor: the TLA+ export refuses it
/// with the typed capability, and Lean states it.
#[test]
#[trace("FSpec-FR-813-AC-2", "FSpec-FR-813-AC-24")]
fn a_deep_until_chain_reaches_an_outcome_in_both_targets() {
    on_a_small_stack(UNTIL_CHAIN, || {
        let body = format!(
            "{}holds(c.value <= 5){}",
            "holds(c.value <= 5) until (".repeat(DEPTH),
            ")".repeat(DEPTH)
        );
        let (exit, value) = export(&temporal(&body), "T", TLA);
        assert_eq!(exit, 21, "{}", value["export"]["refusal"]["detail"]);
        assert_eq!(
            value["export"]["refusal"]["code"],
            "unimplemented_capability"
        );
        let text = exported(&temporal(&body), "T", LEAN);
        assert!(
            text.contains(&format!("(exists d{} : Int, ", 2 * DEPTH - 1)),
            "Lean innermost until is missing"
        );
    });
}

const READ: &str = "i2.read_storage_bytes";
const WORK: &str = "i2.work_units";

fn expected_outcome(exit: u8, value: &Value, expected: ExpectedExportOutcome) -> bool {
    match expected {
        ExpectedExportOutcome::Exported => {
            exit == 0 && value["export"]["target_text"].as_str().is_some()
        }
        ExpectedExportOutcome::TlaTemporalFormulaCapability => {
            let refusal = &value["export"]["refusal"];
            exit == 21
                && refusal["code"] == "unimplemented_capability"
                && refusal["cause"] == "unimplemented-meaning"
                && refusal["construct"] == "temporal/formula"
                && refusal["capability"] == "export:tla:temporal/formula"
                && refusal["node"].is_string()
                && refusal["locus"].is_object()
                && value["export"]["target_text"].is_null()
        }
    }
}

fn assert_expected_outcome(exit: u8, value: &Value, expected: ExpectedExportOutcome) {
    assert!(
        expected_outcome(exit, value, expected),
        "unexpected export outcome: exit {exit}, expected {expected:?}: {value}"
    );
}

fn budget_refusal_parts(setting: &str) -> (&'static str, &'static str) {
    match setting {
        READ => ("input-bytes-exceeded", "input-bytes-exceeded"),
        WORK => ("work-budget-exceeded", "work-budget-exceeded"),
        _ => panic!("unexpected I2 setting {setting}"),
    }
}

/// Matches only the typed `package_read` refusal for this exact setting and
/// attempted bound, with an actual counter that exceeds the bound.
fn is_budget_refusal_at_bound(exit: u8, value: &Value, setting: &str, bound: u64) -> bool {
    let (cause, kind) = budget_refusal_parts(setting);
    let details = &value["details"];
    exit == 22
        && value["code"] == "stage_limit_exceeded"
        && value["stage"] == "package_read"
        && value["cause"] == cause
        && details["kind"] == kind
        && details["setting"] == setting
        && details["bound"] == bound.to_string()
        && details["actual"]
            .as_str()
            .and_then(|actual| actual.parse::<u64>().ok())
            .is_some_and(|actual| actual > bound)
}

/// N−1 must report the exact denied counter found by the independent measure.
fn is_exact_one_short_refusal(
    exit: u8,
    value: &Value,
    setting: &str,
    attempted_bound: u64,
    measured_need: u64,
) -> bool {
    is_budget_refusal_at_bound(exit, value, setting, attempted_bound)
        && value["details"]["actual"] == measured_need.to_string()
}

/// The measured read-storage bound yields the expected export outcome and
/// one byte less produces the exact typed package-read refusal.
fn assert_exact_read_bound(
    limits: DeepLimits,
    tail: &str,
    name: &str,
    profile: &str,
    expected: ExpectedExportOutcome,
) {
    assert_exact_read_bound_with(limits, expected, |candidate| {
        export_under(candidate, tail, name, profile)
    });
}

fn assert_exact_read_bound_with(
    limits: DeepLimits,
    expected: ExpectedExportOutcome,
    run: impl Fn(DeepLimits) -> (u8, Value),
) {
    let need = measure_exact_read_bound_with(limits, expected, run);
    assert!(
        need <= limits.read_storage_bytes,
        "measured read-storage need {need} exceeds fixed ceiling {}",
        limits.read_storage_bytes
    );
}

fn measure_exact_read_bound_with(
    limits: DeepLimits,
    expected: ExpectedExportOutcome,
    run: impl Fn(DeepLimits) -> (u8, Value),
) -> u64 {
    // Keep the work axis out of this measurement. Its own control pins the
    // work requirement; a larger independent ceiling lets this search reach
    // the complete read-storage total even if that separate bound changes.
    let limits = DeepLimits {
        work_units: limits.work_units.max(100_000_000),
        ..limits
    };
    let succeeds = |read_storage_bytes| {
        let candidate = DeepLimits {
            read_storage_bytes,
            ..limits
        };
        let (exit, value) = run(candidate);
        if is_budget_refusal_at_bound(exit, &value, READ, read_storage_bytes) {
            false
        } else {
            assert_expected_outcome(exit, &value, expected);
            true
        }
    };

    // Measure this source/target case at the current head. Existing measured
    // limits seed the upper bound; if accounting grows, expand until the
    // actual route admits before binary-searching the first successful value.
    let mut low = 0_u64;
    let mut high = limits.read_storage_bytes.max(1);
    while !succeeds(high) {
        low = high;
        high = high
            .checked_mul(2)
            .expect("the deep export storage measurement finds an upper bound");
    }
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if succeeds(middle) {
            high = middle;
        } else {
            low = middle;
        }
    }
    let one_short = DeepLimits {
        read_storage_bytes: high - 1,
        ..limits
    };
    let (exit, value) = run(one_short);
    assert!(
        is_exact_one_short_refusal(exit, &value, READ, high - 1, high),
        "read bound N-1 must be the exact package-read refusal at {} for need {high}: exit {exit} {value}",
        high - 1
    );
    high
}

/// The measured work bound yields the expected export outcome; one unit less
/// produces the exact typed package-read refusal for `i2.work_units`.
pub(crate) fn assert_work_bound_is_tight(
    limits: DeepLimits,
    path: &std::path::Path,
    case: &str,
    expected: ExpectedExportOutcome,
) {
    let (exit, value, needed) = run_at_measured_work(path, limits, expected);
    println!("work need {case}: {needed}");
    assert!(
        needed <= limits.work_units,
        "measured work need {needed} exceeds fixed ceiling {} for {case}",
        limits.work_units
    );
    assert!(
        expected_outcome(exit, &value, expected),
        "the measured work bound has the expected outcome for {case}: {value}"
    );
    let one_short = DeepLimits {
        read_storage_bytes: limits.read_storage_bytes.max(100_000_000),
        work_units: needed
            .checked_sub(1)
            .expect("the deep requests need some work"),
        ..limits
    };
    let (exit, value) = run_at_limits(path, one_short);
    assert!(
        is_exact_one_short_refusal(
            exit,
            &value,
            WORK,
            needed - 1,
            needed,
        ),
        "work bound N-1 must be the exact package-read refusal at {} for need {needed}: exit {exit} {value}",
        needed - 1
    );
}

fn request_path(
    directory: &std::path::Path,
    tail: &str,
    name: &str,
    profile: &str,
) -> std::path::PathBuf {
    let path = counter_request(
        directory,
        json!({"profile": profile, "obligations": [name]}),
    );
    let unit = COUNTER_UNIT.replace(
        "model Counter",
        "profile t = \"filament.temporal.infinite-trace/v1\";\nmodel Counter",
    );
    std::fs::write(directory.join("unit.native"), format!("{unit}{tail}")).unwrap();
    path
}

fn and_chain_tail() -> String {
    invariant(&format!(
        "self.value <= 5{}",
        " and self.value <= 5".repeat(DEPTH)
    ))
}

fn not_nest_tail() -> String {
    invariant(&format!("{}(self.value <= 5)", "not ".repeat(DEPTH)))
}

fn sum_tail() -> String {
    invariant(&format!("self.value{} <= 5", " + 1".repeat(DEPTH)))
}

fn operation_clause_tail() -> String {
    let body = format!("self.value < 5{}", " and self.value < 5".repeat(DEPTH));
    format!(
        "pre Deeply using v on Counter::Counter::inc {{ {body} }}\n{}",
        invariant("self.value <= 5")
    )
}

fn until_chain_tail() -> String {
    temporal(&format!(
        "{}holds(c.value <= 5){}",
        "holds(c.value <= 5) until (".repeat(DEPTH),
        ")".repeat(DEPTH)
    ))
}

fn past_operators_tail() -> String {
    temporal(&format!("{}holds(c.value <= 5)", "once ".repeat(DEPTH)))
}

/// The conjunction of temporal atoms: the export of `deep_temporal_formulas`
/// with the largest need in both settings.
fn temporal_conjunction_tail() -> String {
    temporal(&format!(
        "always (holds(c.value <= 5){})",
        " and holds(c.value <= 5)".repeat(DEPTH)
    ))
}

macro_rules! read_control {
    ($name:ident, $limits:ident, $tail:ident, $obligation:literal, $profile:ident, $expected:expr, $doc:literal) => {
        #[doc = $doc]
        #[test]
        #[trace("FR-255-AC-51")]
        fn $name() {
            on_a_small_stack($limits, || {
                assert_exact_read_bound($limits, &$tail(), $obligation, $profile, $expected);
            });
        }
    };
}

read_control!(
    the_deep_invariant_chain_read_storage_bound_is_exact,
    AND_CHAIN,
    and_chain_tail,
    "Deep",
    TLA,
    ExpectedExportOutcome::Exported,
    "FR-255-AC-51: the deep invariant chain's read-storage bound is exact: N admits, N-1 refuses."
);
read_control!(
    the_deep_not_nest_read_storage_bound_is_exact,
    NOT_NEST,
    not_nest_tail,
    "Deep",
    TLA,
    ExpectedExportOutcome::Exported,
    "FR-255-AC-51: the deep negation nest's read-storage bound is exact."
);
read_control!(
    the_deep_operation_clause_read_storage_bound_is_exact,
    OPERATION_CLAUSE,
    operation_clause_tail,
    "Deep",
    TLA,
    ExpectedExportOutcome::Exported,
    "FR-255-AC-51: the deep operation clause's read-storage bound is exact."
);
read_control!(
    the_deep_sum_read_storage_bound_is_exact,
    SUM,
    sum_tail,
    "Deep",
    TLA,
    ExpectedExportOutcome::Exported,
    "FR-255-AC-51: the deep sum's read-storage bound is exact."
);
read_control!(the_deep_until_chain_read_storage_bound_is_exact, UNTIL_CHAIN, until_chain_tail, "T", TLA,
    ExpectedExportOutcome::TlaTemporalFormulaCapability,
    "FR-255-AC-51: the deep until chain's read-storage bound is exact. The admitted TLA+ export is the typed capability refusal, exit 21.");
read_control!(
    the_deep_past_operators_read_storage_bound_is_exact,
    PAST_OPERATORS,
    past_operators_tail,
    "T",
    TLA,
    ExpectedExportOutcome::Exported,
    "FR-255-AC-51: the deep past operators' read-storage bound is exact."
);
read_control!(the_deep_temporal_conjunction_read_storage_bound_is_exact, TEMPORAL_FORMULAS, temporal_conjunction_tail, "T", TLA,
    ExpectedExportOutcome::Exported,
    "FR-255-AC-51: the read-storage bound of `deep_temporal_formulas` is the need of its conjunction export (62,518,426 bytes); N admits, N-1 refuses.");

/// The work-unit bound of each case is tight: one unit less refuses the
/// export naming `i2.work_units`. No FR-255 acceptance criterion states a
/// denied work charge for this route, so this test carries no trace tag.
#[test]
fn the_deep_work_unit_bounds_are_tight() {
    let cases: [(
        DeepLimits,
        String,
        &'static str,
        &'static str,
        ExpectedExportOutcome,
    ); 7] = [
        (
            AND_CHAIN,
            and_chain_tail(),
            "Deep",
            "AND_CHAIN",
            ExpectedExportOutcome::Exported,
        ),
        (
            NOT_NEST,
            not_nest_tail(),
            "Deep",
            "NOT_NEST",
            ExpectedExportOutcome::Exported,
        ),
        (
            OPERATION_CLAUSE,
            operation_clause_tail(),
            "Deep",
            "OPERATION_CLAUSE",
            ExpectedExportOutcome::Exported,
        ),
        (
            SUM,
            sum_tail(),
            "Deep",
            "SUM",
            ExpectedExportOutcome::Exported,
        ),
        (
            UNTIL_CHAIN,
            until_chain_tail(),
            "T",
            "UNTIL_CHAIN",
            ExpectedExportOutcome::TlaTemporalFormulaCapability,
        ),
        (
            PAST_OPERATORS,
            past_operators_tail(),
            "T",
            "PAST_OPERATORS",
            ExpectedExportOutcome::Exported,
        ),
        (
            TEMPORAL_FORMULAS,
            temporal_conjunction_tail(),
            "T",
            "TEMPORAL_FORMULAS",
            ExpectedExportOutcome::Exported,
        ),
    ];
    for (limits, tail, name, case, expected) in cases {
        on_a_small_stack(limits, move || {
            let directory = tempfile::tempdir().unwrap();
            let path = request_path(directory.path(), &tail, name, TLA);
            assert_work_bound_is_tight(limits, &path, case, expected);
        });
    }
}
