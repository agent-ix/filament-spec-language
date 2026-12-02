// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-3496 step S1: the falsifier vectors of ADR-038 Argument M (the mixed
//! race over class rows). Each hand-valued model has a `_hand` test, which
//! runs now: the dense falsifier's extrema over the walked behaviours equal
//! the hand values, and the extrema over integer delays only equal the stated
//! integer values (a vector whose integer value equals the dense one is a
//! structural control: it exercises the race but does not discriminate class
//! rows from integer rows). The `_routes` tests read the region route and
//! stay ignored until the class rows are built (steps S2 and S3). They carry
//! no FR-204 criterion tag: none of these models is the `Race` of AC-6 to
//! AC-12, and an ignored test is not evidence.

use super::*;

use crate::timed_world::{self, DENSE};

/// The formula every vector reads: `late` somewhere in the window.
const FORM: &str = "eventually[0 ms, 4 ms] holds(c.late)";

/// The three extrema claims of `form` with the hand extrema.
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

/// The extrema of the row's first claim when only whole delays are walked.
fn integer_only(row: &Row) -> Extrema {
    let mut space = row.space.clone();
    space.delays = Some((0..=space.bound).map(whole).collect());
    let system = row.world.system();
    let claim = &row.claims[0];
    falsifier::extrema(&system, &space, &|b| {
        pay(&claim.payoff, &row.world, &system, b)
    })
    .expect("a decided row")
}

/// The dense extrema equal the hand values and the integer-only ones equal
/// `integer` (`None`: the integer-only value is the dense one, a structural
/// control).
fn assert_vector(row: &Row, integer: Option<(Rational, Rational)>) {
    assert_hand(row);
    let dense = Extrema {
        min: row.claims[0].min.clone(),
        max: row.claims[0].max.clone(),
    };
    let found = integer_only(row);
    match integer {
        Some((min, max)) => {
            assert_eq!(found, Extrema { min, max }, "{} integer-only", row.name);
            assert_ne!(found, dense, "{}: not a control", row.name);
        }
        None => assert_eq!(found, dense, "{}: control", row.name),
    }
}

/// A `Row` for a model whose claims are the extrema claims of `form`.
fn vector(
    name: &'static str,
    form: &str,
    min: Rational,
    max: Rational,
    space: Space,
    world: impl FnOnce(&str) -> World,
) -> Row {
    let (text, claims) = extrema_claims_with(form, min, max);
    Row {
        name,
        world: world(&text),
        space,
        claims,
    }
}

const NOT_BUILT: &str = "QSL-3496 S2/S3: the mixed class rows are not built";

// --- vector 1: Overtake, as a structural control under every scheduler ------

/// TC-374 `Overtake`: `a` and `c` take exactly 1 ms, `b` and `d` are free,
/// `d` after `b` with `x >= 1 ms`. Densely `b` at 1/2 ms lets `d` fire at 1 ms
/// before `c` (maximum 1), `a` at 1 ms with `b` later reaches nothing
/// (minimum 0). Under `every scheduler` the ties are the scheduler's, so the
/// integer maximum is also 1: this row is a structural control. The
/// discriminating `Overtake` is the one under a workload (vector D).
fn overtake() -> Row {
    let mut space = Space::new(3, Lock::Frozen);
    given(&mut space, &[("a", &[whole(1)]), ("c", &[whole(1)])]);
    vector("3496-overtake", FORM, zero(), one(), space, |text| {
        super::super::admission::overtake(text)
    })
}

#[test]
fn row_3496_overtake_every_scheduler_control_hand() {
    assert_vector(&overtake(), None);
}

/// Vector D: `Overtake` under the workload `W` (weights decide each tie):
/// dense maximum 1 (`b` at 1/2, `d` wins alone), integer maximum 1/2 (`b` at
/// 0: `c` and `d` tie at 1, weights 1/2 each; `b` at 1: `a` and `b` tie), dense
/// minimum 0. The oracle values ties as the scheduler's, so this is a hand
/// value read by the routes test only: `<= 0.5` is false on dense time.
fn overtake_workload() -> Row {
    let form = FORM;
    let text = under("W", "Max", &format!("probability <= 0.999 [ {form} ]"))
        + &under("W", "Min", &format!("probability >= 0.001 [ {form} ]"))
        + &under("W", "Half", &format!("probability <= 0.5 [ {form} ]"))
        + &formula("F", form);
    let claims = [
        ("Max", AtMost(ratio(999, 1000))),
        ("Min", AtLeast(ratio(1, 1000))),
        ("Half", AtMost(half())),
    ]
    .map(|(name, bound)| claim(name, Payoff::Holds("F"), bound, zero(), one()))
    .into();
    Row {
        name: "3496-overtake-workload",
        world: super::super::admission::overtake(&text),
        space: Space::new(3, Lock::Frozen),
        claims,
    }
}

#[trace("FSpec-FR-421-AC-8")]
#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_overtake_workload_routes() {
    assert_routes(&overtake_workload());
}

// --- vector 1b: the narrower mixed shape ------------------------------------

/// `b`, free, at `Init` under `x <= 1 ms` leads to `S`; `c` at `S` has guard
/// `x >= 1 ms` and `delay ~ discrete` over `support` (equal weights), no free
/// identity competes with it. `b` at `t` in (0, 1) conditions `c` onto the
/// support points of at least 1 - t, so `late` comes after 1 ms.
fn narrower(name: &'static str, support: &[i64], min: Rational, max: Rational) -> Row {
    let form = "eventually[0 ms, 1 ms] holds(c.late)";
    let mut space = Space::new(2, Lock::Frozen);
    let points: Vec<Rational> = support.iter().map(|d| whole(*d)).collect();
    given(&mut space, &[("c", &points)]);
    let draws = support
        .iter()
        .map(|d| format!("{d} ms: 1"))
        .collect::<Vec<_>>()
        .join(", ");
    vector(name, form, min, max, space, |text| {
        model(
            &["x"],
            &[("b", &["phase"]), ("c", &["phase", "late"])],
            &format!(
                "pre B using v on M::Call::b {{ self.phase = 0 }}\n\
                 post DidB using v on M::Call::b {{ self.phase = 1 }}\n\
                 pre C using v on M::Call::c {{ self.phase = 1 and self.x >= 1 ms }}\n\
                 post DidC using v on M::Call::c {{ self.phase = 2 and self.late = true }}\n\
                 delay M::Call::c ~ discrete {{ {draws} }};\n\
                 time invariant Init when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                 {text}"
            ),
        )
    })
}

/// Support {0, 1}: dense 0..1, integer 1/2..1.
#[test]
fn row_3496_narrower_shape_hand() {
    assert_vector(
        &narrower("3496-narrower", &[0, 1], zero(), one()),
        Some((ratio(1, 2), one())),
    );
}

/// Vector C, support {0, 1, 2, 3}: `b` at 0 leaves draws 1, 2, 3 (one counts,
/// 1/3); `b` at 1 leaves 0, 1, 2, 3 (one counts, 1/4); `b` in (0, 1) leaves 1,
/// 2, 3 after 1 ms (0). Dense 0..1/3, integer 1/4..1/3: a fractional gap
/// with no 0 or 1 extremum.
#[test]
fn row_3496_narrower_four_point_support_hand() {
    assert_vector(
        &narrower("3496-narrower-four", &[0, 1, 2, 3], zero(), ratio(1, 3)),
        Some((ratio(1, 4), ratio(1, 3))),
    );
}

#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_narrower_shape_routes() {
    assert_routes(&narrower("3496-narrower", &[0, 1], zero(), one()));
    assert_routes(&narrower(
        "3496-narrower-four",
        &[0, 1, 2, 3],
        zero(),
        ratio(1, 3),
    ));
}

// --- vector A: a free identity against a given one inside one region --------

/// `p` (free, `Init`, under `x <= 1 ms`, `x` never reset) leads to `S`, where
/// `g` is given at `at` and `f` is free with the strict guard `x > 1 ms`
/// and no window end: its class over the model clocks alone (`x` saturated)
/// holds delays before and after `g`. Max 1 (`f` before `g`), min 0 (`g`
/// first). With `at` 3 every clock constant is at most 1, below `g`.
fn inside_one_region(name: &'static str, at: i64) -> Row {
    let mut space = Space::new(at + 1, Lock::Frozen);
    given(&mut space, &[("g", &[whole(at)])]);
    vector(name, FORM, zero(), one(), space, |text| {
        model(
            &["x"],
            &[
                ("p", &["phase"]),
                ("g", &["phase"]),
                ("f", &["phase", "late"]),
            ],
            &format!(
                "pre P using v on M::Call::p {{ self.phase = 0 }}\n\
                 post DidP using v on M::Call::p {{ self.phase = 1 }}\n\
                 pre G using v on M::Call::g {{ self.phase = 1 }}\n\
                 post DidG using v on M::Call::g {{ self.phase = 2 }}\n\
                 delay M::Call::g ~ discrete {{ {at} ms: 1 }};\n\
                 pre F using v on M::Call::f {{ self.phase = 1 and self.x > 1 ms }}\n\
                 post DidF using v on M::Call::f {{ self.phase = 3 and self.late = true }}\n\
                 time invariant Init when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                 {text}"
            ),
        )
    })
}

/// `g` at 3/2 against `f` free in [1, 2] (guard `x >= 1 ms` under
/// `x <= 2 ms`, constants 1 and 2): the class (1, 2) of `f` holds delays on
/// both sides of 3/2.
fn fractional_given() -> Row {
    let mut space = Space::new(3, Lock::Frozen);
    given(&mut space, &[("g", &[ratio(3, 2)])]);
    vector("3496-given-3-2", FORM, zero(), one(), space, |text| {
        model(
            &["x"],
            &[("g", &["phase"]), ("f", &["phase", "late"])],
            &format!(
                "pre G using v on M::Call::g {{ self.phase = 0 }}\n\
                 post DidG using v on M::Call::g {{ self.phase = 1 }}\n\
                 delay M::Call::g ~ discrete {{ rational(3, 2) ms: 1 }};\n\
                 pre F using v on M::Call::f {{ self.phase = 0 and self.x >= 1 ms }}\n\
                 post DidF using v on M::Call::f {{ self.phase = 2 and self.late = true }}\n\
                 time invariant Wait when {{ self.phase = 0 }} {{ self.x <= 2 ms }}\n\
                 {text}"
            ),
        )
    })
}

/// The dense and integer extrema agree on all three (structural controls for
/// the dense walk): what they pin is the race against `g` in one region.
#[test]
fn row_3496_a_free_identity_against_a_given_one_hand() {
    assert_vector(&inside_one_region("3496-inside-one-region", 1), None);
    assert_vector(&inside_one_region("3496-given-above-caps", 3), None);
    assert_vector(&fractional_given(), None);
}

#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_a_free_identity_against_a_given_one_routes() {
    assert_routes(&inside_one_region("3496-inside-one-region", 1));
    assert_routes(&inside_one_region("3496-given-above-caps", 3));
    assert_routes(&fractional_given());
}

// --- vector B: a strict guard excludes class 0 ------------------------------

/// `h` is given at `{0, 1}`, `f` is free with the guard `x > 0 ms` under
/// `x <= 1 ms` and sets `late`. Draw 0: `h` fires at 0, `f` cannot; draw 1:
/// `f` in (0, 1] wins. Max 1/2, min 0; a builder that admits class 0 gets 1.
fn strict_guard() -> Row {
    let mut space = Space::new(2, Lock::Frozen);
    given(&mut space, &[("h", &[whole(0), whole(1)])]);
    vector("3496-strict-guard", FORM, zero(), half(), space, |text| {
        model(
            &["x"],
            &[("h", &["phase"]), ("f", &["phase", "late"])],
            &format!(
                "pre H using v on M::Call::h {{ self.phase = 0 }}\n\
                 post DidH using v on M::Call::h {{ self.phase = 1 }}\n\
                 delay M::Call::h ~ discrete {{ 0 ms: 1, 1 ms: 1 }};\n\
                 pre F using v on M::Call::f {{ self.phase = 0 and self.x > 0 ms }}\n\
                 post DidF using v on M::Call::f {{ self.phase = 2 and self.late = true }}\n\
                 time invariant Init when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                 {text}"
            ),
        )
    })
}

/// Dense and integer both 0..1/2: a structural control.
#[test]
fn row_3496_strict_guard_excludes_class_zero_hand() {
    assert_vector(&strict_guard(), None);
}

#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_strict_guard_excludes_class_zero_routes() {
    assert_routes(&strict_guard());
}

// --- vector 2: two free identities in one open cell -------------------------

/// FR-204-AC-11's shape: `a` is given at 2 ms, `b` (sets `late`) and `c`
/// (does not) are free with windows `[1, 3]`. `b` before `c` reaches `late`,
/// `c` before `b` does not, and equal delays are the scheduler's tie.
fn two_free() -> Row {
    let mut space = Space::new(3, Lock::Frozen);
    given(&mut space, &[("a", &[whole(2)])]);
    vector("3496-two-free", FORM, zero(), one(), space, |text| {
        model(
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
        )
    })
}

/// Control: integer-only delays give the dense extrema (`b` first at 1).
#[test]
fn row_3496_two_free_identities_hand() {
    assert_vector(&two_free(), None);
}

#[trace("FR-204-AC-11")]
#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_two_free_identities_routes() {
    assert_routes(&two_free());
}

/// Two given identities `b` and `c` at fixed delays in the open cell (1, 2):
/// `b` before `c`, a tie and `c` before `b`. No free identity, so no class
/// row: a control of the falsifier's race rule (least given delay wins, a
/// tie is the scheduler's), not a test of class rows.
fn ordered(b: &Rational, c: &Rational, min: Rational, max: Rational) -> Row {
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
    vector("3496-ordered", FORM, min, max, space, |text| {
        model(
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
        )
    })
}

#[test]
fn row_3496_two_given_in_one_cell_control_hand() {
    let (low, high) = (ratio(3, 2), ratio(7, 4));
    assert_vector(&ordered(&low, &high, one(), one()), None);
    assert_vector(&ordered(&low, &low, zero(), one()), None);
    assert_vector(&ordered(&high, &low, zero(), zero()), None);
}

// --- vector 3 and F: an empty conditioned window and a reachable time-lock --

/// `b`, free, leads to `S` while `Init` (`x <= 1 ms`); at `S`, `c` is given
/// over `support` with guard `x >= 1 ms` and `e` is free with the same guard
/// and sets `late`; `f`, free at `Init`, leads to a state whose time stops at
/// 2 ms with nothing enabled (a reachable time-lock). With `b` at `t` below 1
/// the support {0} leaves `c` an empty window (it does not race) while {0, 1}
/// leaves it the point 1 (no invariant at `S`); at 1 both `c` and `e` are
/// enabled at 0. `e` is the scheduler's, so `late` is reachable (max 1); `f`
/// and `c` first reach nothing (min 0).
fn empty_window_and_lock(name: &'static str, support: &[i64]) -> Row {
    let points: Vec<Rational> = support.iter().map(|d| whole(*d)).collect();
    let mut space = Space::new(3, Lock::Frozen);
    given(&mut space, &[("c", &points)]);
    let draws = support
        .iter()
        .map(|d| format!("{d} ms: 1"))
        .collect::<Vec<_>>()
        .join(", ");
    let mid = if support.len() == 1 {
        "time invariant Mid when { self.phase = 1 } { self.x <= 1 ms }\n"
    } else {
        ""
    };
    vector(name, FORM, zero(), one(), space, |text| {
        model(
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
                 delay M::Call::c ~ discrete {{ {draws} }};\n\
                 pre E using v on M::Call::e {{ self.phase = 1 and self.x >= 1 ms }}\n\
                 post DidE using v on M::Call::e {{ self.phase = 3 and self.late = true }}\n\
                 pre F using v on M::Call::f {{ self.phase = 0 }}\n\
                 post DidF using v on M::Call::f {{ self.phase = 3 }}\n\
                 time invariant Init when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                 {}\
                 time invariant Stuck when {{ self.phase = 3 and not self.late }} {{ self.x <= 2 ms }}\n\
                 {text}",
                mid
            ),
        )
    })
}

/// Controls: integer-only delays give the dense extrema 0..1 on both.
#[test]
fn row_3496_empty_window_and_time_lock_hand() {
    assert_vector(&empty_window_and_lock("3496-empty-window", &[0]), None);
    assert_vector(&empty_window_and_lock("3496-empty-some", &[0, 1]), None);
}

#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_empty_window_and_time_lock_routes() {
    assert_routes(&empty_window_and_lock("3496-empty-window", &[0]));
    assert_routes(&empty_window_and_lock("3496-empty-some", &[0, 1]));
}

// --- vector 4: several clocks with distinct fractions -----------------------

/// `p` (free) resets `x` and `q` (free) moves on, with `y` never reset, so at
/// the race state `x = t_q - t_p` and `y = t_q` are two fractions. `g` is
/// given at 1 ms; `f` (free, sets `late`) needs `x >= 1 ms` and `y < 2 ms`.
fn fractions() -> Row {
    let mut space = Space::new(3, Lock::Frozen);
    given(&mut space, &[("g", &[whole(1)])]);
    vector("3496-fractions", FORM, zero(), one(), space, |text| {
        model(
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
        )
    })
}

/// Control: integer-only delays give the dense extrema.
#[test]
fn row_3496_distinct_fractions_hand() {
    assert_vector(&fractions(), None);
}

#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_distinct_fractions_routes() {
    assert_routes(&fractions());
}

// --- vector E: two free identities against a live fraction ------------------

/// `p` (free, `Init`, under `x <= 1 ms`) resets `y` and leads to `S`; at `S`
/// `g` is given at 1 ms, `b` (free, `x >= 1 ms`, sets `late`) and `c` (free,
/// `y >= 1 ms`) race. `late` needs `b` before `c` and before `g`: from `p` at
/// `t` in (0, 1] `b` is enabled from `1 - t` before `g`, so max 1; `g` first
/// gives min 0.
fn live_fraction() -> Row {
    let mut space = Space::new(3, Lock::Frozen);
    given(&mut space, &[("g", &[whole(1)])]);
    vector("3496-live-fraction", FORM, zero(), one(), space, |text| {
        model(
            &["x", "y"],
            &[
                ("p", &["phase", "y"]),
                ("g", &["phase"]),
                ("b", &["phase", "late"]),
                ("c", &["phase"]),
            ],
            &format!(
                "pre P using v on M::Call::p {{ self.phase = 0 }}\n\
                 post DidP using v on M::Call::p {{ self.phase = 1 and self.y = 0 ms }}\n\
                 pre G using v on M::Call::g {{ self.phase = 1 }}\n\
                 post DidG using v on M::Call::g {{ self.phase = 2 }}\n\
                 delay M::Call::g ~ discrete {{ 1 ms: 1 }};\n\
                 pre B using v on M::Call::b {{ self.phase = 1 and self.x >= 1 ms }}\n\
                 post DidB using v on M::Call::b {{ self.phase = 3 and self.late = true }}\n\
                 pre C using v on M::Call::c {{ self.phase = 1 and self.y >= 1 ms }}\n\
                 post DidC using v on M::Call::c {{ self.phase = 2 }}\n\
                 time invariant Init when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                 {text}"
            ),
        )
    })
}

/// Control: integer-only delays give the dense extrema.
#[test]
fn row_3496_live_fraction_hand() {
    assert_vector(&live_fraction(), None);
}

#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_live_fraction_routes() {
    assert_routes(&live_fraction());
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

/// FR-204 AC-9 and AC-11's counts (a cross-check of the spec numbers by
/// test-local brute force, not evidence for either criterion), by brute force over delays on a grid of
/// twelfths (every order of two fractions is realised): one free identity in
/// `[1, 3]` has five classes (1, (1,2), 2, (2,3), 3), so the two given rows of
/// `Race` give 5 x 5 = 25 actions (3 x 3 = 9 of them whole delays); two free
/// identities have 29 joint classes.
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

/// Vector E's hand counts: the number of classes (regions of the chain over
/// `x`, `y` and the race timer `w`, all with constant 1) in which an identity
/// enabled by `enabled` can fire, from the state reached by `p` at `t`
/// (`x = t`, `y = w = 0`). A clock above 1 is saturated. The two identities
/// are `b` (`x >= 1`) and `c` (`y >= 1`). The count is by brute force over a
/// grid of twelfths; it is a test-local cross-check of the spec's chain
/// definition, not evidence for a criterion.
fn chain_classes(start: [u64; 3], enabled: impl Fn(&[u64; 3]) -> bool) -> usize {
    let mut seen: Vec<Vec<(bool, u64, bool, usize)>> = Vec::new();
    for delay in 0..=(3 * DENOMINATOR) {
        let values = start.map(|value| value + delay);
        if !enabled(&values) {
            continue;
        }
        let fractions: Vec<u64> = values
            .iter()
            .filter(|v| **v <= DENOMINATOR)
            .map(|v| v % DENOMINATOR)
            .filter(|f| *f > 0)
            .collect();
        let mut distinct = fractions;
        distinct.sort_unstable();
        distinct.dedup();
        let signature: Vec<(bool, u64, bool, usize)> = values
            .iter()
            .map(|v| {
                if *v > DENOMINATOR {
                    (true, 0, false, 0)
                } else {
                    let fraction = v % DENOMINATOR;
                    let rank = distinct
                        .iter()
                        .position(|f| *f == fraction)
                        .map_or(0, |p| p + 1);
                    (false, v / DENOMINATOR, fraction == 0, rank)
                }
            })
            .collect();
        if !seen.contains(&signature) {
            seen.push(signature);
        }
    }
    seen.len()
}

/// Vector E: `b` has 4 classes and `c` 2 when `p` fires at 1/2 or at 1/4
/// (`x` has one nonzero fraction, `y` and `w` are whole: the chain is
/// R0 = `x` open, `y`, `w` whole; `y = w` open below `x`; `x = 1`; `x`
/// saturated with `y = w` open; `y = w = 1`; all saturated, `b` enabled from
/// the third region on, `c` from the fifth), and `b` 2 and `c` 2 when `p`
/// fires at 0 (all whole: R0, all open equal, all 1, all saturated). The
/// class count follows the live fraction, which the integer rows cannot see.
#[test]
fn the_classes_of_a_free_identity_follow_the_live_fraction() {
    let b = |v: &[u64; 3]| v[0] >= DENOMINATOR;
    let c = |v: &[u64; 3]| v[1] >= DENOMINATOR;
    for t in [DENOMINATOR / 2, DENOMINATOR / 4] {
        assert_eq!(chain_classes([t, 0, 0], b), 4);
        assert_eq!(chain_classes([t, 0, 0], c), 2);
    }
    assert_eq!(chain_classes([0, 0, 0], b), 2);
    assert_eq!(chain_classes([0, 0, 0], c), 2);
}

// --- saturated region: two free identities ordered by their delays ----------

/// `p` (free, `Init`, under `x <= 1 ms`, `x` never reset) leads to `S`;
/// there `b` (sets `late`) and `c` are free with the strict guard `x > 1 ms`
/// and no window end, so both fire only in the saturated region (`x` past its
/// constant) and nothing else races. `b` before `c` reaches `late`, `c`
/// before `b` does not, equal delays are the scheduler's tie: dense and
/// integer 0..1 (a control).
fn saturated_pair() -> Row {
    let space = Space::new(3, Lock::Frozen);
    vector("3496-saturated-pair", FORM, zero(), one(), space, |text| {
        model(
            &["x"],
            &[
                ("p", &["phase"]),
                ("b", &["phase", "late"]),
                ("c", &["phase"]),
            ],
            &format!(
                "pre P using v on M::Call::p {{ self.phase = 0 }}\n\
                 post DidP using v on M::Call::p {{ self.phase = 1 }}\n\
                 pre B using v on M::Call::b {{ self.phase = 1 and self.x > 1 ms }}\n\
                 post DidB using v on M::Call::b {{ self.phase = 2 and self.late = true }}\n\
                 pre C using v on M::Call::c {{ self.phase = 1 and self.x > 1 ms }}\n\
                 post DidC using v on M::Call::c {{ self.phase = 2 }}\n\
                 time invariant Init when {{ self.phase = 0 }} {{ self.x <= 1 ms }}\n\
                 {text}"
            ),
        )
    })
}

#[test]
fn row_3496_saturated_pair_hand() {
    assert_vector(&saturated_pair(), None);
}

#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_saturated_pair_routes() {
    assert_routes(&saturated_pair());
}

/// The weak orders of `k` delays (before, equal, after): 1, 3 and 13 for
/// `k` = 1, 2 and 3, counted by brute force over delays 0..k. A test-local
/// cross-check of the spec's count rule for identities in one saturated
/// region.
#[test]
fn identities_in_one_saturated_region_have_the_weak_orders_as_classes() {
    let orders = |k: usize| {
        let mut seen = std::collections::BTreeSet::new();
        let mut delays = vec![0_usize; k];
        loop {
            let mut distinct = delays.clone();
            distinct.sort_unstable();
            distinct.dedup();
            seen.insert(
                delays
                    .iter()
                    .map(|d| distinct.iter().position(|e| e == d).expect("present"))
                    .collect::<Vec<_>>(),
            );
            let Some(at) = (0..k).find(|at| delays[*at] + 1 < k) else {
                break;
            };
            delays[at] += 1;
            delays[..at].iter_mut().for_each(|d| *d = 0);
        }
        seen.len()
    };
    assert_eq!([orders(1), orders(2), orders(3)], [1, 3, 13]);
}

// --- a strict invariant ------------------------------------------------------

/// The location invariant `x < 1 ms` is strict: `h` is given at `{0, 1}` and
/// `f` is free with the guard `x > 0 ms` and sets `late`. Draw 1 is outside
/// the window (the state would need `x = 1`), so `h` always draws 0 and fires
/// first: `f` is never reached, dense and integer 0..0. With the closed
/// `x <= 1 ms` of vector B the maximum is 1/2.
fn strict_invariant() -> Row {
    let mut space = Space::new(2, Lock::Frozen);
    given(&mut space, &[("h", &[whole(0), whole(1)])]);
    vector(
        "3496-strict-invariant",
        FORM,
        zero(),
        zero(),
        space,
        |text| {
            model(
                &["x"],
                &[("h", &["phase"]), ("f", &["phase", "late"])],
                &format!(
                    "pre H using v on M::Call::h {{ self.phase = 0 }}\n\
                 post DidH using v on M::Call::h {{ self.phase = 1 }}\n\
                 delay M::Call::h ~ discrete {{ 0 ms: 1, 1 ms: 1 }};\n\
                 pre F using v on M::Call::f {{ self.phase = 0 and self.x > 0 ms }}\n\
                 post DidF using v on M::Call::f {{ self.phase = 2 and self.late = true }}\n\
                 time invariant Init when {{ self.phase = 0 }} {{ self.x < 1 ms }}\n\
                 {text}"
                ),
            )
        },
    )
}

#[test]
fn row_3496_strict_invariant_hand() {
    assert_vector(&strict_invariant(), None);
}

#[test]
#[ignore = "QSL-3496 S2/S3: the mixed class rows are not built"]
fn row_3496_strict_invariant_routes() {
    assert_routes(&strict_invariant());
}
