// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-3496 step S1: the falsifier vectors of ADR-038 Argument M (the mixed
//! race over class rows). Each hand-valued model has a `_hand` test, which
//! runs now: the dense falsifier's extrema over the walked behaviours equal
//! the hand values. Its `_routes` twin reads the region route and stays
//! ignored until the class rows are built (steps S2 and S3), when it must
//! give the hand verdict and value. The two count tests recompute the number
//! of class rows by brute force over a rational grid.

use super::*;

use crate::timed_world::{self, DENSE};

/// The formula every vector reads: `late` somewhere in the window.
const FORM: &str = "eventually[0 ms, 4 ms] holds(c.late)";

/// The three extrema claims of [`FORM`] (or `form`) with the hand extrema.
fn extrema_claims_with(form: &str, min: Rational, max: Rational) -> (String, Vec<Claim>) {
    let text = extrema_claims(form) + &formula("F", form);
    let claims = [
        ("Max", AtMost(ratio(999, 1000))),
        ("Min", AtLeast(ratio(1, 1000))),
        ("Half", AtMost(half())),
    ]
    .map(|(name, bound)| claim(name, Payoff::Holds("F"), bound, min.clone(), max.clone()))
    .into();
    (text, claims)
}

fn model(clocks: &[&str], operations: &[(&str, &[&str])], body: &str) -> World {
    timed_world::world(
        &timed_world::document(clocks, operations),
        models::PROFILES,
        &format!("{DENSE}{body}"),
    )
}

fn given(space: &mut Space, delays: &[(&'static str, &[Rational])]) {
    space.given = delays
        .iter()
        .map(|(name, delays)| (*name, delays.to_vec()))
        .collect();
}

// --- vector 1: Overtake -----------------------------------------------------

/// TC-374 `Overtake`: `a` and `c` take exactly 1 ms, `b` and `d` are free,
/// `d` after `b` with `x >= 1 ms`. Densely `b` at 1/2 ms lets `d` fire at 1 ms
/// before `c` (maximum 1); `a` at 1 ms with `b` later reaches nothing
/// (minimum 0). At integer times the maximum is 1/2.
fn overtake() -> Row {
    let (text, claims) = extrema_claims_with(FORM, zero(), one());
    let mut space = Space::new(3, Lock::Frozen);
    given(&mut space, &[("a", &[whole(1)]), ("c", &[whole(1)])]);
    Row {
        name: "3496-overtake",
        world: super::super::admission::overtake(&text),
        space,
        claims,
    }
}

#[test]
fn row_3496_overtake_hand() {
    assert_hand(&overtake());
}

#[trace("FSpec-FR-421-AC-8", "FR-204-AC-6")]
#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_overtake_routes() {
    assert_routes(&overtake());
}

// --- vector 1b: the narrower mixed shape ------------------------------------

/// `b`, free, at `Init` under `x <= 1 ms` leads to `S`; `c` at `S` has guard
/// `x >= 1 ms` and `delay ~ discrete { 0 ms: 1, 1 ms: 1 }`; no free identity
/// competes with it. `b` at `t` in (0, 1) conditions `c` onto delay 1, so
/// `late` is reached after 1 ms and `eventually[0, 1]` of it is false
/// (minimum 0); `b` at 0 gives `c` only delay 1 (value 1); `b` at 1 gives 1/2.
/// At integer times the minimum is 1/2.
fn narrower() -> Row {
    let form = "eventually[0 ms, 1 ms] holds(c.late)";
    let (text, claims) = extrema_claims_with(form, zero(), one());
    let mut space = Space::new(2, Lock::Frozen);
    given(&mut space, &[("c", &[whole(0), whole(1)])]);
    Row {
        name: "3496-narrower",
        world: model(
            &["x"],
            &[("b", &["phase"]), ("c", &["phase", "late"])],
            &format!(
                "pre B using v on M::Call::b {{ self.phase = 0 }}\n\
                 post DidB using v on M::Call::b {{ self.phase = 1 }}\n\
                 pre C using v on M::Call::c {{ self.phase = 1 and self.x >= 1 ms }}\n\
                 post DidC using v on M::Call::c {{ self.phase = 2 and self.late = true }}\n\
                 delay M::Call::c ~ discrete {{ 0 ms: 1, 1 ms: 1 }};\n\
                 time invariant Init when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                 {text}"
            ),
        ),
        space,
        claims,
    }
}

#[test]
fn row_3496_narrower_shape_hand() {
    assert_hand(&narrower());
}

#[trace("FSpec-FR-421-AC-8", "FR-204-AC-6")]
#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_narrower_shape_routes() {
    assert_routes(&narrower());
}

// --- vector 2: two free identities in one open cell -------------------------

/// FR-204-AC-11's shape: `a` is given at 2 ms, `b` (sets `late`) and `c`
/// (does not) are free with windows `[1, 3]`. `b` before `c` reaches `late`,
/// `c` before `b` does not, and equal delays are the scheduler's tie.
fn two_free() -> Row {
    let (text, claims) = extrema_claims_with(FORM, zero(), one());
    let mut space = Space::new(3, Lock::Frozen);
    given(&mut space, &[("a", &[whole(2)])]);
    Row {
        name: "3496-two-free",
        world: model(
            &["x"],
            &[
                ("a", &["phase"]),
                ("b", &["phase", "late"]),
                ("c", &["phase"]),
            ],
            &format!(
                "pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                 post DidA using v on M::Call::a {{ self.phase = 1 }}\n\
                 delay M::Call::a ~ discrete {{ 2 ms: 1 }};\n\
                 pre B using v on M::Call::b {{ self.phase = 0 and self.x >= 1 ms }}\n\
                 post DidB using v on M::Call::b {{ self.phase = 1 and self.late = true }}\n\
                 pre C using v on M::Call::c {{ self.phase = 0 and self.x >= 1 ms }}\n\
                 post DidC using v on M::Call::c {{ self.phase = 1 }}\n\
                 time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 3 ms }}\n\
                 {text}"
            ),
        ),
        space,
        claims,
    }
}

#[test]
fn row_3496_two_free_identities_hand() {
    assert_hand(&two_free());
}

#[trace("FSpec-FR-421-AC-8", "FR-204-AC-11")]
#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_two_free_identities_routes() {
    assert_routes(&two_free());
}

/// `b` and `c` both given at fixed delays inside the open cell (1, 2): the
/// order `b` before `c`, the exact tie and `c` before `b`, each with its hand
/// value (`late` is `b`'s effect and the first to fire disables the other).
fn ordered(b: &Rational, c: &Rational, min: Rational, max: Rational) -> Row {
    let (text, claims) = extrema_claims_with(FORM, min, max);
    let mut space = Space::new(3, Lock::Frozen);
    given(
        &mut space,
        &[
            ("b", std::slice::from_ref(b)),
            ("c", std::slice::from_ref(c)),
        ],
    );
    let delay = |name: &str, at: &Rational| {
        format!(
            "delay M::Call::{name} ~ discrete {{ rational({}, {}) ms: 1 }};\n",
            at.numerator(),
            at.denominator()
        )
    };
    Row {
        name: "3496-ordered",
        world: model(
            &["x"],
            &[("b", &["phase", "late"]), ("c", &["phase"])],
            &format!(
                "pre B using v on M::Call::b {{ self.phase = 0 }}\n\
                 post DidB using v on M::Call::b {{ self.phase = 1 and self.late = true }}\n\
                 {}\
                 pre C using v on M::Call::c {{ self.phase = 0 }}\n\
                 post DidC using v on M::Call::c {{ self.phase = 1 }}\n\
                 {}\
                 {text}",
                delay("b", b),
                delay("c", c)
            ),
        ),
        space,
        claims,
    }
}

#[test]
fn row_3496_orders_within_one_open_cell_hand() {
    let (low, high) = (ratio(3, 2), ratio(7, 4));
    assert_hand(&ordered(&low, &high, one(), one()));
    assert_hand(&ordered(&low, &low, zero(), one()));
    assert_hand(&ordered(&high, &low, zero(), zero()));
}

// --- vector 3: an empty conditioned window and a reachable time-lock --------

/// `b`, free, leads to `S` under `x <= 1 ms` while `Init`; at `S` `c` is given
/// at 0 ms with guard `x >= 1 ms` and `e` is free with the same guard; `f`,
/// free at `Init`, leads to a state whose time stops at 2 ms with nothing
/// enabled (a reachable time-lock). `b` at `t < 1` leaves `c` an empty window
/// (it does not race) and `e` fires at `x = 1` (`late`); `b` at 1 makes `c`
/// race at 0 ms against `e`, a tie. Through `f` the run locks, no `late`.
fn empty_window_and_lock() -> Row {
    let (text, claims) = extrema_claims_with(FORM, zero(), one());
    let mut space = Space::new(3, Lock::Frozen);
    given(&mut space, &[("c", &[whole(0)])]);
    Row {
        name: "3496-empty-window",
        world: model(
            &["x"],
            &[
                ("b", &["phase"]),
                ("c", &["phase"]),
                ("e", &["phase", "late"]),
                ("f", &["phase"]),
            ],
            &format!(
                "pre B using v on M::Call::b {{ self.phase = 0 }}\n\
                 post DidB using v on M::Call::b {{ self.phase = 1 }}\n\
                 pre C using v on M::Call::c {{ self.phase = 1 and self.x >= 1 ms }}\n\
                 post DidC using v on M::Call::c {{ self.phase = 2 }}\n\
                 delay M::Call::c ~ discrete {{ 0 ms: 1 }};\n\
                 pre E using v on M::Call::e {{ self.phase = 1 and self.x >= 1 ms }}\n\
                 post DidE using v on M::Call::e {{ self.phase = 3 and self.late = true }}\n\
                 pre F using v on M::Call::f {{ self.phase = 0 }}\n\
                 post DidF using v on M::Call::f {{ self.phase = 3 }}\n\
                 time invariant Init when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                 time invariant Mid when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
                 time invariant Stuck when {{ self.phase = 3 and not self.late }} {{ self.x <= 2 ms }}\n\
                 {text}"
            ),
        ),
        space,
        claims,
    }
}

#[test]
fn row_3496_empty_window_and_time_lock_hand() {
    assert_hand(&empty_window_and_lock());
}

#[trace("FSpec-FR-421-AC-8", "FR-204-AC-6")]
#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_empty_window_and_time_lock_routes() {
    assert_routes(&empty_window_and_lock());
}

// --- vector 4: several clocks with distinct fractions -----------------------

/// `p` (free) resets `x` and `q` (free) moves on, with `y` never reset, so at
/// the race state `x = t_q - t_p` and `y = t_q` are two fractions. `g` is
/// given at 1 ms; `f` (free, sets `late`) needs `x >= 1 ms` and `y < 2 ms`:
/// its window is `[1 - x, 1)` before `g`'s integer crossing and is nonempty
/// only where `x > 0`, which the class placed against both fractions decides.
fn fractions() -> Row {
    let (text, claims) = extrema_claims_with(FORM, zero(), one());
    let mut space = Space::new(3, Lock::Frozen);
    given(&mut space, &[("g", &[whole(1)])]);
    Row {
        name: "3496-fractions",
        world: model(
            &["x", "y"],
            &[
                ("p", &["phase", "x"]),
                ("q", &["phase"]),
                ("g", &["phase"]),
                ("f", &["phase", "late"]),
            ],
            &format!(
                "pre P using v on M::Call::p {{ self.phase = 0 }}\n\
                 post DidP using v on M::Call::p {{ self.phase = 1 and self.x = 0 ms }}\n\
                 pre Q using v on M::Call::q {{ self.phase = 1 }}\n\
                 post DidQ using v on M::Call::q {{ self.phase = 2 }}\n\
                 pre G using v on M::Call::g {{ self.phase = 2 }}\n\
                 post DidG using v on M::Call::g {{ self.phase = 3 }}\n\
                 delay M::Call::g ~ discrete {{ 1 ms: 1 }};\n\
                 pre F using v on M::Call::f {{ self.phase = 2 and self.x >= 1 ms and self.y < 2 ms }}\n\
                 post DidF using v on M::Call::f {{ self.phase = 3 and self.late = true }}\n\
                 time invariant Init when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                 time invariant Mid when {{ self.phase = 1 }} {{ self.y <= 1 ms }}\n\
                 {text}"
            ),
        ),
        space,
        claims,
    }
}

#[test]
fn row_3496_distinct_fractions_hand() {
    assert_hand(&fractions());
}

#[trace("FSpec-FR-421-AC-8", "FR-204-AC-6")]
#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_distinct_fractions_routes() {
    assert_routes(&fractions());
}

// --- vector 5: a strict guard at the boundary -------------------------------

/// `g` is given at 1 ms; `f` (free, sets `late`) has the strict guard
/// `x > 0 ms` under `x <= 1 ms`: it cannot fire at 0, wins at any delay in
/// (0, 1), and ties `g` at 1.
fn strict_guard() -> Row {
    let (text, claims) = extrema_claims_with(FORM, zero(), one());
    let mut space = Space::new(2, Lock::Frozen);
    given(&mut space, &[("g", &[whole(1)])]);
    Row {
        name: "3496-strict-guard",
        world: model(
            &["x"],
            &[("g", &["phase"]), ("f", &["phase", "late"])],
            &format!(
                "pre G using v on M::Call::g {{ self.phase = 0 }}\n\
                 post DidG using v on M::Call::g {{ self.phase = 1 }}\n\
                 delay M::Call::g ~ discrete {{ 1 ms: 1 }};\n\
                 pre F using v on M::Call::f {{ self.phase = 0 and self.x > 0 ms }}\n\
                 post DidF using v on M::Call::f {{ self.phase = 2 and self.late = true }}\n\
                 time invariant Init when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                 {text}"
            ),
        ),
        space,
        claims,
    }
}

#[test]
fn row_3496_strict_guard_hand() {
    assert_hand(&strict_guard());
}

#[trace("FSpec-FR-421-AC-8", "FR-204-AC-6")]
#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_strict_guard_routes() {
    assert_routes(&strict_guard());
}

// --- the class counts -------------------------------------------------------

/// The joint class of free delays `delays` (in units of `1/DENOMINATOR`
/// ms): each delay's integer part and whether its fraction is zero, and the
/// weak order of the nonzero fractions, the placement against which a region
/// time successor chain advances.
const DENOMINATOR: u64 = 12;

/// The class of `delays`: each one's integer part and whether it is whole,
/// and the weak order of the nonzero fractions: against every other fraction
/// (`global`, the region of the clocks) or only against those in its own cell
/// (the class delta's `rank`: delays in different cells are ordered by their
/// integer parts).
fn class_of(delays: &[u64], global: bool) -> Vec<(u64, bool, usize)> {
    let fractions: Vec<u64> = delays.iter().map(|d| d % DENOMINATOR).collect();
    delays
        .iter()
        .zip(&fractions)
        .map(|(delay, fraction)| {
            let cell = delay / DENOMINATOR;
            let mut distinct: Vec<u64> = delays
                .iter()
                .zip(&fractions)
                .filter(|(d, f)| **f > 0 && (global || *d / DENOMINATOR == cell))
                .map(|(_, f)| *f)
                .collect();
            distinct.sort_unstable();
            distinct.dedup();
            let rank = distinct
                .iter()
                .position(|f| f == fraction)
                .map_or(0, |p| p + 1);
            (cell, *fraction == 0, rank)
        })
        .collect()
}

/// How many joint classes `count` free delays in `[low, high]` ms have.
fn classes(count: usize, low: u64, high: u64) -> usize {
    let mut seen = std::collections::BTreeSet::new();
    let mut delays = vec![low * DENOMINATOR; count];
    loop {
        seen.insert(class_of(&delays, false));
        let Some(position) = (0..count).find(|at| delays[*at] < high * DENOMINATOR) else {
            break;
        };
        delays[position] += 1;
        delays[..position]
            .iter_mut()
            .for_each(|delay| *delay = low * DENOMINATOR);
    }
    seen.len()
}

/// FR-204-AC-9 and AC-11's counts, by brute force over delays on a grid of
/// twelfths (every order of two fractions is realised): one free identity in
/// `[1, 3]` has five classes (1, (1,2), 2, (2,3), 3), so the two given rows of
/// `Race` give 5 x 5 = 25 actions (3 x 3 = 9 of them whole delays); two free
/// identities have 29 joint classes.
#[trace("FR-204-AC-9", "FR-204-AC-11")]
#[test]
fn the_class_row_counts_are_25_and_29() {
    assert_eq!(classes(1, 1, 3), 5);
    assert_eq!(classes(1, 1, 3).pow(2), 25);
    assert_eq!(3_usize.pow(2), 9);
    assert_eq!(classes(2, 1, 3), 29);
}

/// The class delta's `steps` (FR-204 "Class rows"): from a state whose clocks
/// `x` and `y` have the distinct nonzero fractions 1/4 and 1/2, the delays
/// pass four regions: both open (0), `y` whole (at 1/2), `y` open again after
/// the fractions swap order (in (1/2, 3/4]) and `x` whole (at 3/4).
#[trace("FR-204-AC-11")]
#[test]
fn the_steps_of_a_class_are_the_regions_a_delay_passes() {
    // Delays in units of 1/DENOMINATOR; a clock is (integer, nonzero fraction rank).
    let (x0, y0) = (DENOMINATOR / 4, DENOMINATOR / 2);
    let region = |delay: u64| class_of(&[x0 + delay, y0 + delay], true);
    let mut regions: Vec<Vec<(u64, bool, usize)>> = Vec::new();
    for delay in 0..=(3 * DENOMINATOR / 4) {
        let class = region(delay);
        if regions.last() != Some(&class) {
            regions.push(class);
        }
    }
    assert_eq!(regions.len(), 4);
    assert_eq!(regions[3], vec![(1, true, 0), (1, false, 1)]);
}
