// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-420 "Windows on an idle tail": a claim predicate, `when` guard or
//! `elapsed` `A` that reads a clock can start its window at an idle-tail
//! stutter position. The sampled route reads the discrete state only, so
//! until it reads clocks (QSL-3678 step 2) the checker refuses such a claim
//! with a typed `unsupported_construct`/`not-yet-implemented` cause naming
//! the construct at the read, and a claim that reads no clock checks unchanged.

use fsl_semantics::check::SemanticCheckRefusal;
use fsl_semantics::check::{CheckCause, TimedConstruct};
use ix_trace_rs::trace;

use super::models::{PROFILES, formula, sampled};
use crate::timed_world::{self, DENSE};

/// The hand model of QSL-3678: `go` takes `phase` 0 to 1 after exactly
/// 1 ms; the clock `x` is never reset, so it equals the model time. Over the
/// sampled run the only stamps are the initial state at 0 ms, the post-state
/// of `go` at 1 ms and the idle tail from 1 ms on.
fn body(claims: &str) -> String {
    format!(
        "{DENSE}pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
         post Went using v on M::Call::go {{ self.phase = 1 }}\n\
         delay M::Call::go ~ discrete {{ 1 ms: 1 }};\n\
         workload W on M {{ weight Call::go = 1; }}\n\
         {claims}"
    )
}

fn document() -> Vec<u8> {
    timed_world::document(&["x"], &[("go", &["phase"])])
}

/// The claim of the ticket: `A` is `holds(c.x >= 2 ms)`, a clock read.
fn clock_claim() -> String {
    sampled(
        "W",
        "Clk",
        "probability >= 0.5 [elapsed from holds(c.x >= 2 ms) until holds(c.phase = 0) \
         within 2 ms <= 1 ms]",
    )
}

/// FSpec FR-420 "Windows on an idle tail": `A` reads the clock `x`, so a
/// completion with a stutter at 2 ms or later starts the window while the
/// empty completion does not, and the sampler (which reads the discrete state
/// only) would end every run `complete` as if no window ever started. The
/// check refuses the claim `unsupported_construct`/`not-yet-implemented`,
/// naming the clock-reading predicate, and never `UnknownField`.
#[trace("TC-709")]
#[test]
fn a_clock_reading_claim_predicate_is_refused_as_unsupported() {
    let refusals = timed_world::refusals(&document(), PROFILES, &body(&clock_claim()));
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(
        (refusal.cause.code(), refusal.cause.cause()),
        (
            fsl_foundation::diagnostic::Code::UnsupportedConstruct,
            Some("not-yet-implemented")
        ),
        "{refusal:?}"
    );
    assert!(is_clock_predicate_refusal(refusal), "{refusal:?}");
}

fn is_clock_predicate_refusal(refusal: &SemanticCheckRefusal) -> bool {
    matches!(
        refusal.cause.as_ref(),
        CheckCause::TimedNotChecked {
            construct: TimedConstruct::ClockReadingPredicate,
            ..
        }
    )
}

/// The claim `form` with the activation `on` and the `over` binder `c`.
fn claim_on(on: &str, form: &str) -> String {
    format!(
        "probabilistic Clk using ev on M over (c: M::Call) under W {on} \
         with alpha 0.1, beta 0.1, indifference 0.005 {{ {form} }}\n"
    )
}

/// [`claim_on`] with no `over` binder.
fn claim_free(form: &str) -> String {
    format!(
        "probabilistic Clk using ev on M under W on origin \
         with alpha 0.1, beta 0.1, indifference 0.005 {{ {form} }}\n"
    )
}

/// The guard test: no checked claim reads a clock in a predicate. A claim
/// whose `A`, `B`, predicate or `when` guard reads a clock is refused at the
/// check, so it cannot reach the sampler's window start, which reads
/// `state.discrete()` only and ends a run with no started window `complete`.
/// Each form fails this test if the refusal is bypassed, that is if the claim
/// checks.
#[trace("TC-709")]
#[test]
fn a_clock_reading_claim_never_reaches_the_sampler() {
    let elapsed = "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.phase = 1) \
                   within 2 ms <= 1 ms]";
    for (on, form) in [
        (
            "on origin",
            "probability >= 0.5 [elapsed from holds(c.x >= 2 ms) until holds(c.phase = 0) \
             within 2 ms <= 1 ms]",
        ),
        (
            "on origin",
            "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.x >= 2 ms) \
             within 2 ms <= 1 ms]",
        ),
        (
            "on origin",
            "mean of (fraction holds(c.x >= 2 ms) over [0, 4 ms]) <= 0.25",
        ),
        ("on each (q: M::Call) when (q.x >= 2 ms)", elapsed),
        ("on each (q: M::Call) when (c.x >= 2 ms)", elapsed),
    ] {
        let claim = claim_on(on, form);
        let refusals = timed_world::try_refusals(&document(), PROFILES, &body(&claim))
            .expect_err("the clock-reading claim must be refused, not checked");
        assert!(
            refusals.iter().any(is_clock_predicate_refusal),
            "{on} {form}: {refusals:?}"
        );
    }
    // A claim with no `over` binder reads objects through a population.
    for form in [
        "probability >= 0.5 [elapsed from holds(exists(d in M::calls: d.x >= 2 ms)) \
         until holds(exists(d in M::calls: d.phase = 1)) within 2 ms <= 1 ms]",
        "mean of (fraction holds(forall(d in M::calls: d.x >= 2 ms)) over [0, 4 ms]) <= 0.25",
    ] {
        let refusals = timed_world::try_refusals(&document(), PROFILES, &body(&claim_free(form)))
            .expect_err("the clock-reading claim must be refused, not checked");
        assert!(
            refusals.iter().any(is_clock_predicate_refusal),
            "{form}: {refusals:?}"
        );
    }
}

/// A clock in a measure's threshold is no predicate or guard. A threshold is
/// checked with no binder in scope, so `c.x` there is an unbound name, as it
/// was before this refusal existed; it is not a clock-reading predicate.
#[trace("TC-709")]
#[test]
fn a_clock_in_a_threshold_is_not_a_clock_reading_predicate() {
    let claim = claim_on(
        "on origin",
        "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.phase = 1) \
         within 2 ms <= c.x]",
    );
    let refusals = timed_world::refusals(&document(), PROFILES, &body(&claim));
    assert!(
        matches!(
            refusals.as_slice(),
            [refusal] if matches!(refusal.cause.as_ref(), CheckCause::MissingName(name) if name == "c")
        ),
        "{refusals:?}"
    );
}

/// The refusal is at the read: its span is the text `c.x`, not the start of
/// the unit.
#[trace("TC-709")]
#[test]
fn the_refusal_is_located_at_the_clock_read() {
    let claim = clock_claim();
    let body = body(&claim);
    let refusals = timed_world::refusals(&document(), PROFILES, &body);
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    let CheckCause::TimedNotChecked { span, .. } = refusal.cause.as_ref() else {
        panic!("a timed refusal: {refusal:?}");
    };
    let unit = timed_world::unit_text(timed_world::PACKAGE, PROFILES, &body);
    assert_eq!(&unit[span.start..span.end], "c.x");
}

/// The same claim over the discrete `phase` reads no clock and checks.
#[trace("TC-709")]
#[test]
fn a_claim_predicate_reading_no_clock_checks() {
    let claims = sampled(
        "W",
        "Idle",
        "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.phase = 1) \
         within 2 ms <= 1 ms]",
    ) + &formula("Moved", "holds(c.phase = 1)");
    let _ = timed_world::world(&document(), PROFILES, &body(&claims));
}
