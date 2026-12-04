// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-693: the engine's DBM operations, and their agreement with a
//! reference that reads zones as sets of rational grid points.

use ix_trace_rs::trace;
use num_bigint::BigInt;

use super::{Bound, ConstraintEffect, Dbm, DbmError};

fn le(value: i64) -> Bound {
    Bound::le(BigInt::from(value))
}

fn lt(value: i64) -> Bound {
    Bound::lt(BigInt::from(value))
}

const X: usize = 1;
const Y: usize = 2;

/// `0 <= x = y <= 3` over clocks `x, y`.
fn x_equals_y_up_to_three() -> Dbm {
    let mut zone = Dbm::zero(3);
    zone.up();
    zone.constrain(X, 0, le(3)).expect("x is a clock");
    zone
}

/// The closed matrix of `zone`, row by row.
fn rows(zone: &Dbm) -> Vec<Vec<Bound>> {
    (0..zone.dim())
        .map(|i| {
            (0..zone.dim())
                .map(|j| zone.bound(i, j).expect("in range").clone())
                .collect()
        })
        .collect()
}

/// FR-238-AC-2: `zero`, `up` and `constrain(x <= 3)` give `0 <= x = y <=
/// 3`; `reset(x, 0)` gives `x = 0, 0 <= y <= 3`; `y > 3` empties it and
/// `y >= 3` does not.
#[trace("TC-693", "FR-238-AC-2")]
#[test]
fn tc_693_zero_up_constrain_reset_give_the_stated_zones() {
    let zone = x_equals_y_up_to_three();
    assert_eq!(
        rows(&zone),
        [
            [le(0), le(0), le(0)],
            [le(3), le(0), le(0)],
            [le(3), le(0), le(0)],
        ]
    );

    let mut reset = zone.clone();
    reset.reset(X, &BigInt::from(0)).expect("x is a clock");
    assert_eq!(
        rows(&reset),
        [
            [le(0), le(0), le(0)],
            [le(0), le(0), le(0)],
            [le(3), le(3), le(0)],
        ]
    );
    assert!(!reset.is_empty());

    let mut above = reset.clone();
    above.constrain(0, Y, lt(-3)).expect("y is a clock");
    assert!(above.is_empty());

    let mut at = reset.clone();
    at.constrain(0, Y, le(-3)).expect("y is a clock");
    assert!(!at.is_empty());
    assert_eq!(at.bound(Y, 0), Ok(&le(3)));
    assert_eq!(at.bound(0, Y), Ok(&le(-3)));
}

#[trace("TC-693", "FR-238-AC-2")]
#[test]
fn read_only_cut_classification_preserves_strict_boundaries_and_index_errors() {
    let zone = x_equals_y_up_to_three();
    let before = rows(&zone);
    assert!(matches!(
        zone.constraint_effect(Y, 0, &le(4)),
        Ok(ConstraintEffect::Implied)
    ));
    assert!(matches!(
        zone.constraint_effect(0, Y, &le(-3)),
        Ok(ConstraintEffect::Tightens)
    ));
    assert!(matches!(
        zone.constraint_effect(0, Y, &lt(-3)),
        Ok(ConstraintEffect::Empty)
    ));
    assert!(matches!(
        zone.constraint_effect(3, 0, &le(0)),
        Err(DbmError::ClockOutOfRange { clock: 3, dim: 3 })
    ));
    assert_eq!(rows(&zone), before);

    let mut empty = zone;
    empty.constrain(0, Y, lt(-3)).expect("empties the zone");
    let before = rows(&empty);
    assert!(matches!(
        empty.constraint_effect(Y, 0, &le(0)),
        Ok(ConstraintEffect::Implied)
    ));
    empty.constrain(Y, 0, le(0)).expect("already empty");
    assert!(matches!(
        empty.constraint_effect(0, 3, &le(0)),
        Err(DbmError::ClockOutOfRange { clock: 3, dim: 3 })
    ));
    assert_eq!(rows(&empty), before);
}

#[trace("TC-685", "FR-230-AC-20")]
#[test]
fn carried_clock_updates_are_simultaneous_and_have_an_exact_preimage() {
    let mut before = Dbm::zero(4);
    before.reset(X, &BigInt::from(2)).expect("x is a clock");
    before.reset(Y, &BigInt::from(7)).expect("y is a clock");
    before.reset(3, &BigInt::from(9)).expect("z is a clock");

    // Slot 0 takes the old slot 1 value while slot 1 is fresh. Both outputs
    // are assigned from the same pre-update valuation.
    let carries = [(X, Y)];
    let resets = [(Y, BigInt::from(5))];
    let mut after = before.clone();
    after
        .assign_clocks(&carries, &resets)
        .expect("valid model clock updates");
    assert_eq!(after.bound(X, 0), Ok(&le(7)));
    assert_eq!(after.bound(0, X), Ok(&le(-7)));
    assert_eq!(after.bound(Y, 0), Ok(&le(5)));
    assert_eq!(after.bound(0, Y), Ok(&le(-5)));
    assert_eq!(after.bound(3, 0), Ok(&le(9)));

    let mut target = Dbm::zero(4);
    target.reset(X, &BigInt::from(7)).expect("x is a clock");
    target.reset(Y, &BigInt::from(5)).expect("y is a clock");
    target.reset(3, &BigInt::from(9)).expect("z is a clock");
    let predecessors = target
        .preimage_clocks(&carries, &resets)
        .expect("valid model clock updates");
    assert!(predecessors.includes(&before).expect("matching dimensions"));
}

#[trace("TC-685", "FR-230-AC-20")]
#[test]
fn a_carried_place_can_copy_one_pre_clock_to_two_post_places() {
    let mut before = Dbm::zero(3);
    before.reset(X, &BigInt::from(4)).expect("x is a clock");
    let mut after = before.clone();
    after
        .assign_clocks(&[(Y, X)], &[])
        .expect("valid model clock update");
    assert_eq!(after.bound(X, Y), Ok(&le(0)));
    assert_eq!(after.bound(Y, X), Ok(&le(0)));
}

/// FR-238-AC-2: `includes` holds for `x <= 3` over `x < 3` and not the
/// reverse; a strict and a non-strict bound stay distinct; out-of-shape
/// operations refuse and leave the DBM unchanged.
#[trace("TC-693", "FR-238-AC-2")]
#[test]
fn tc_693_includes_orders_a_strict_bound_inside_its_non_strict_twin() {
    let mut non_strict = Dbm::zero(2);
    non_strict.up();
    non_strict.constrain(X, 0, le(3)).expect("x is a clock");
    let mut strict = Dbm::zero(2);
    strict.up();
    strict.constrain(X, 0, lt(3)).expect("x is a clock");
    assert_ne!(non_strict, strict);
    assert_eq!(non_strict.includes(&strict), Ok(true));
    assert_eq!(strict.includes(&non_strict), Ok(false));
    assert_eq!(
        strict.includes(&Dbm::zero(3)),
        Err(DbmError::DimensionMismatch { left: 2, right: 3 })
    );
    let before = strict.clone();
    assert_eq!(
        strict.constrain(2, 0, le(1)),
        Err(DbmError::ClockOutOfRange { clock: 2, dim: 2 })
    );
    assert_eq!(strict, before);
    assert_eq!(
        strict.reset(0, &BigInt::from(1)),
        Err(DbmError::ResetReferenceClock)
    );
    assert_eq!(strict, before);
}

/// The reference: a zone as a list of constraints, never closed, read by
/// membership of points `p / s` with `p[0] = 0`. Time elapse and reset are
/// Fourier-Motzkin eliminations of the delay and of the reset clock.
mod reference {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(super) enum Plain {
        Lt(i64),
        Le(i64),
        Inf,
    }

    impl Plain {
        pub(super) fn plus(self, other: Self) -> Self {
            match (self, other) {
                (Self::Inf, _) | (_, Self::Inf) => Self::Inf,
                (Self::Le(a), Self::Le(b)) => Self::Le(a + b),
                (Self::Lt(a) | Self::Le(a), Self::Lt(b) | Self::Le(b)) => Self::Lt(a + b),
            }
        }

        pub(super) fn holds(self, diff: i64, s: i64) -> bool {
            match self {
                Self::Inf => true,
                Self::Le(c) => diff <= c * s,
                Self::Lt(c) => diff < c * s,
            }
        }
    }

    pub(super) type Constraints = Vec<(usize, usize, Plain)>;

    pub(super) fn holds(constraints: &Constraints, p: &[i64], s: i64) -> bool {
        constraints
            .iter()
            .all(|&(i, j, bound)| bound.holds(p[i] - p[j], s))
    }

    pub(super) fn of_matrix(dim: usize, bounds: &[Plain]) -> Constraints {
        (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j, bounds[i * dim + j])))
            .collect()
    }

    /// `{p | ∃d >= 0. p - d ∈ Z}`.
    pub(super) fn up(dim: usize, bounds: &[Plain]) -> Constraints {
        let at = |i: usize, j: usize| bounds[i * dim + j];
        let mut out = vec![(0, 0, at(0, 0))];
        for i in 1..dim {
            out.push((0, i, at(0, i)));
            for j in 1..dim {
                out.push((i, j, at(i, j)));
                out.push((i, j, at(i, 0).plus(at(0, j))));
            }
        }
        out
    }

    /// `{p | p_x = v ∧ ∃y. p[x := y] ∈ Z}`.
    pub(super) fn reset(dim: usize, bounds: &[Plain], x: usize, v: i64) -> Constraints {
        let at = |i: usize, j: usize| bounds[i * dim + j];
        let mut out = vec![
            (x, x, at(x, x)),
            (x, 0, Plain::Le(v)),
            (0, x, Plain::Le(-v)),
        ];
        for i in (0..dim).filter(|&i| i != x) {
            for j in (0..dim).filter(|&j| j != x) {
                out.push((i, j, at(i, j)));
                out.push((i, j, at(i, x).plus(at(x, j))));
            }
        }
        out
    }

    /// Whether a post-update point has a source valuation in the input zone
    /// that maps to it under the bounded subtraction. This oracle reconstructs
    /// the source point and checks the original constraints; it does not
    /// transform DBM rows or columns.
    pub(super) fn subtract_bounded_image_contains(
        constraints: &Constraints,
        x: usize,
        amount: i64,
        ceiling: i64,
        post: &[i64],
        scale: i64,
    ) -> bool {
        let mut source = post.to_vec();
        source[x] += amount * scale;
        let source_clock = source[x];
        source_clock >= amount * scale
            && source_clock <= ceiling * scale
            && holds(constraints, &source, scale)
    }
}

use reference::{Constraints, Plain};

fn to_bound(plain: Plain) -> Bound {
    match plain {
        Plain::Lt(c) => lt(c),
        Plain::Le(c) => le(c),
        Plain::Inf => Bound::Infinite,
    }
}

/// Whether the point `p / s` lies in the engine's matrix.
fn engine_holds(zone: &Dbm, p: &[i64], s: i64) -> bool {
    let s = BigInt::from(s);
    (0..zone.dim()).all(|i| {
        (0..zone.dim()).all(|j| {
            let diff = BigInt::from(p[i] - p[j]);
            match zone.at(i, j) {
                Bound::Infinite => true,
                Bound::Finite {
                    value,
                    strict: true,
                } => diff < value * &s,
                Bound::Finite {
                    value,
                    strict: false,
                } => diff <= value * &s,
            }
        })
    })
}

/// A seeded generator (xorshift64*), so every run checks the same DBMs.
struct Seeded(u64);

impl Seeded {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(n).expect("small")).expect("small")
    }

    fn constant(&mut self) -> i64 {
        i64::try_from(self.below(41)).expect("small") - 20
    }

    fn bound(&mut self) -> Plain {
        match self.below(3) {
            0 => Plain::Inf,
            1 => Plain::Lt(self.constant()),
            _ => Plain::Le(self.constant()),
        }
    }
}

/// Every grid point `p / s` with `p` in `corner + [0, span]` per clock.
fn window(corner: &[i64], span: i64) -> Vec<Vec<i64>> {
    let mut points = vec![vec![0_i64]];
    for &low in corner.iter().skip(1) {
        points = points
            .into_iter()
            .flat_map(|p| {
                (low..=low + span).map(move |c| {
                    let mut q = p.clone();
                    q.push(c);
                    q
                })
            })
            .collect();
    }
    points
}

/// The least point of a closed non-empty zone at scale `s`: each clock at
/// its lower bound.
fn least_corner(zone: &Dbm, s: i64) -> Vec<i64> {
    (0..zone.dim())
        .map(|k| match zone.at(0, k) {
            Bound::Finite { value, .. } => -i64::try_from(value).expect("a small bound") * s,
            Bound::Infinite => 0,
        })
        .collect()
}

/// FR-238-AC-3: on 10,000 seeded DBMs of dimension at most 5 with bounds in
/// `[-20, 20]`, `close`, `constrain`, `reset`, `up`, `is_empty` and
/// `includes` agree with the reference on every point of a `1/dim` grid in
/// one-unit windows at the least corner of each zone involved and at a
/// seeded anchor. The least-corner window of a non-empty zone always holds
/// one of its points, so emptiness is checked in both directions.
#[trace("TC-693", "FR-238-AC-3")]
#[test]
fn tc_693_operations_agree_with_the_grid_reference() {
    let mut rng = Seeded(0x0693_5eed);
    let mut non_empty = 0_u32;
    let mut included = 0_u32;
    for _ in 0..10_000 {
        let dim = 1 + rng.below(5);
        let s = i64::try_from(dim).expect("small");
        let raw_of = |rng: &mut Seeded| {
            let mut bounds: Vec<Plain> = (0..dim * dim).map(|_| rng.bound()).collect();
            // Clocks are non-negative.
            for bound in bounds.iter_mut().take(dim) {
                if !matches!(bound, Plain::Le(c) | Plain::Lt(c) if *c < 0) {
                    *bound = Plain::Le(0);
                }
            }
            bounds
        };
        let raw = raw_of(&mut rng);
        let matrix = reference::of_matrix(dim, &raw);
        let mut zone = Dbm {
            dim,
            bounds: raw.iter().copied().map(to_bound).collect(),
        };
        zone.close();

        let anchor: Vec<i64> = (0..dim)
            .map(|k| {
                if k == 0 {
                    0
                } else {
                    i64::try_from(rng.below(21)).expect("small") * s
                }
            })
            .collect();
        let mut points = window(&anchor, s);
        if !zone.is_empty() {
            points.extend(window(&least_corner(&zone, s), s));
        }
        let agree = |result: &Dbm, expected: &Constraints, points: &[Vec<i64>], what: &str| {
            for p in points {
                assert_eq!(
                    engine_holds(result, p, s),
                    reference::holds(expected, p, s),
                    "{what} of {raw:?} at {p:?}"
                );
            }
        };

        // close: the same points, at a fixpoint, with no shorter path.
        agree(&zone, &matrix, &points, "close");
        let mut again = zone.clone();
        again.close();
        assert_eq!(again, zone, "close is idempotent on {raw:?}");
        let found = points.iter().any(|p| reference::holds(&matrix, p, s));
        assert_eq!(zone.is_empty(), !found, "is_empty of {raw:?}");
        if zone.is_empty() {
            continue;
        }
        non_empty += 1;

        // constrain
        let (i, j) = (rng.below(dim), rng.below(dim));
        let bound = match rng.bound() {
            Plain::Inf => Plain::Le(rng.constant()),
            finite => finite,
        };
        let mut constrained = zone.clone();
        constrained
            .constrain(i, j, to_bound(bound))
            .expect("in range");
        let mut expected = matrix.clone();
        expected.push((i, j, bound));
        let mut at = points.clone();
        if !constrained.is_empty() {
            at.extend(window(&least_corner(&constrained, s), s));
        }
        agree(&constrained, &expected, &at, "constrain");
        assert_eq!(
            constrained.is_empty(),
            !at.iter().any(|p| reference::holds(&expected, p, s)),
            "is_empty after constrain of {raw:?}"
        );
        let mut closed = constrained.clone();
        closed.close();
        assert_eq!(closed, constrained, "constrain leaves {raw:?} canonical");

        // up
        let mut elapsed = zone.clone();
        elapsed.up();
        let mut at = points.clone();
        at.extend(window(&least_corner(&elapsed, s), s));
        agree(&elapsed, &reference::up(dim, &raw), &at, "up");
        let mut closed = elapsed.clone();
        closed.close();
        assert_eq!(closed, elapsed, "up leaves {raw:?} canonical");

        // reset
        if dim > 1 {
            let x = 1 + rng.below(dim - 1);
            let v = i64::try_from(rng.below(21)).expect("small");
            let mut reset = zone.clone();
            reset.reset(x, &BigInt::from(v)).expect("a clock");
            let mut at = points.clone();
            at.extend(window(&least_corner(&reset, s), s));
            agree(&reset, &reference::reset(dim, &raw, x, v), &at, "reset");
            let mut closed = reset.clone();
            closed.close();
            assert_eq!(closed, reset, "reset leaves {raw:?} canonical");
        }

        // includes: against the constrained zone (a subset) and a fresh one.
        assert_eq!(
            zone.includes(&constrained),
            Ok(true),
            "{raw:?} includes its constraint"
        );
        let other_raw = raw_of(&mut rng);
        let other_matrix = reference::of_matrix(dim, &other_raw);
        let mut other = Dbm {
            dim,
            bounds: other_raw.iter().copied().map(to_bound).collect(),
        };
        other.close();
        let mut at = points.clone();
        if !other.is_empty() {
            at.extend(window(&least_corner(&other, s), s));
        }
        let verdict = zone.includes(&other).expect("equal dimensions");
        let outside = at
            .iter()
            .any(|p| reference::holds(&other_matrix, p, s) && !reference::holds(&matrix, p, s));
        if verdict {
            included += 1;
            assert!(
                !outside,
                "{raw:?} includes {other_raw:?} yet a point of it is outside"
            );
        } else {
            // A refusal must be shown by a point of `other` outside the
            // zone. It lies past an entry where `other` is looser, so look
            // at the least corner of `other` beyond that entry's bound.
            let shown = (0..dim)
                .flat_map(|a| (0..dim).map(move |b| (a, b)))
                .filter_map(|(a, b)| match zone.at(a, b) {
                    Bound::Finite { value, strict } if other.at(a, b) > zone.at(a, b) => {
                        let mut beyond = other.clone();
                        let negated = if *strict {
                            Bound::le(-value)
                        } else {
                            Bound::lt(-value)
                        };
                        beyond.constrain(b, a, negated).expect("in range");
                        (!beyond.is_empty()).then(|| window(&least_corner(&beyond, s), s))
                    }
                    _ => None,
                })
                .flatten()
                .any(|p| {
                    reference::holds(&other_matrix, &p, s) && !reference::holds(&matrix, &p, s)
                });
            assert!(
                shown,
                "{raw:?} excludes {other_raw:?} with no point to show it"
            );
        }
    }
    // The generator reaches both outcomes often enough to matter.
    assert!(non_empty > 2_000, "{non_empty} non-empty zones");
    assert!(included > 100, "{included} inclusions");
}

/// FR-238-AC-4: bounded subtraction agrees with an independent semantic
/// image oracle over the source zone's full scaled grid, including diagonal
/// constraints and both ends of the bounded guard.
#[trace("TC-693", "FR-238-AC-4")]
#[test]
fn bounded_subtraction_matches_reference_with_diagonal_constraints() {
    // Values are scaled by six, so amount=5 represents 5/6 and ceiling=24
    // represents 4. The source zone has x in [0, 5], y in [0, 3], and two
    // diagonal bounds. The update clips x to [5, 24], then subtracts 5.
    let dim = 3;
    let mut raw = vec![Plain::Inf; dim * dim];
    for clock in 0..dim {
        raw[clock * dim + clock] = Plain::Le(0);
        raw[clock] = Plain::Le(0);
    }
    raw[X * dim] = Plain::Le(30);
    raw[Y * dim] = Plain::Le(18);
    raw[X * dim + Y] = Plain::Le(6);
    raw[Y * dim + X] = Plain::Lt(12);

    let mut result = Dbm {
        dim,
        bounds: raw.iter().copied().map(to_bound).collect(),
    };
    result.close();
    let source_constraints = reference::of_matrix(dim, &raw);
    result
        .subtract_bounded(X, &BigInt::from(5), &BigInt::from(24))
        .expect("a valid task-product update");

    assert_eq!(result.bound(X, 0), Ok(&le(19)));
    assert_eq!(result.bound(0, X), Ok(&le(0)));
    assert_eq!(result.bound(X, Y), Ok(&le(1)));
    assert_eq!(result.bound(Y, X), Ok(&lt(17)));
    let scale = 6;
    // All source clocks are bounded to [0, 5] in this fixture; enumerate a
    // 1/6-grid over that full rectangle, including exact guard endpoints.
    let points = window(&[0, 0, 0], 30 * scale);
    for point in &points {
        assert_eq!(
            engine_holds(&result, point, scale),
            reference::subtract_bounded_image_contains(&source_constraints, X, 5, 24, point, scale,),
            "bounded subtraction at {point:?}"
        );
    }
    let lower_boundary = [0, 0, 0]; // post x=0 came from source x=amount.
    let upper_boundary = [0, 19 * scale, 18 * scale]; // post x=19 came from source x=ceiling.
    assert!(reference::subtract_bounded_image_contains(
        &source_constraints,
        X,
        5,
        24,
        &lower_boundary,
        scale,
    ));
    assert!(reference::subtract_bounded_image_contains(
        &source_constraints,
        X,
        5,
        24,
        &upper_boundary,
        scale,
    ));
    let mut closed = result.clone();
    closed.close();
    assert_eq!(closed, result, "bounded subtraction leaves a canonical DBM");

    // A zero subtraction remains the identity on values under its ceiling.
    let mut zero_amount = Dbm {
        dim,
        bounds: raw.iter().copied().map(to_bound).collect(),
    };
    zero_amount.close();
    zero_amount
        .subtract_bounded(X, &BigInt::from(0), &BigInt::from(12))
        .expect("zero is a valid non-negative subtraction");
    assert_eq!(zero_amount.bound(X, 0), Ok(&le(12)));
    for point in window(&[0, 0, 0], 30 * scale) {
        assert_eq!(
            engine_holds(&zero_amount, &point, scale),
            reference::subtract_bounded_image_contains(
                &source_constraints,
                X,
                0,
                12,
                &point,
                scale,
            ),
            "zero subtraction at {point:?}"
        );
    }

    // A changed subtraction constant has a different exact image, and an
    // input entirely above its ceiling has no successor.
    let mut changed_amount = Dbm {
        dim,
        bounds: raw.iter().copied().map(to_bound).collect(),
    };
    changed_amount.close();
    changed_amount
        .subtract_bounded(X, &BigInt::from(6), &BigInt::from(24))
        .expect("a valid task-product update");
    let changed_rows = rows(&changed_amount);
    assert_eq!(changed_rows[X][0], le(18));
    assert_eq!(changed_rows[X][Y], le(0));
    assert_eq!(changed_rows[Y][X], lt(18));
    for point in window(&[0, 0, 0], 30 * scale) {
        assert_eq!(
            engine_holds(&changed_amount, &point, scale),
            reference::subtract_bounded_image_contains(
                &source_constraints,
                X,
                6,
                24,
                &point,
                scale,
            ),
            "changed amount at {point:?}"
        );
    }

    // When amount equals the ceiling, only the boundary x=amount=ceiling is
    // enabled and every successor has the subtracted clock exactly zero.
    let mut ceiling_amount = Dbm {
        dim,
        bounds: raw.iter().copied().map(to_bound).collect(),
    };
    ceiling_amount.close();
    ceiling_amount
        .subtract_bounded(X, &BigInt::from(12), &BigInt::from(12))
        .expect("amount may equal the positive ceiling");
    assert_eq!(ceiling_amount.bound(X, 0), Ok(&le(0)));
    assert_eq!(ceiling_amount.bound(0, X), Ok(&le(0)));
    for point in window(&[0, 0, 0], 30 * scale) {
        assert_eq!(
            engine_holds(&ceiling_amount, &point, scale),
            reference::subtract_bounded_image_contains(
                &source_constraints,
                X,
                12,
                12,
                &point,
                scale,
            ),
            "amount equals ceiling at {point:?}"
        );
    }

    // TC-371 ZC-15's representative subtraction is by one with a finite
    // ceiling. Both service/deadline clocks and their diagonal relation take
    // part in the independent semantic comparison.
    let dim = 3;
    let mut one_work_raw = vec![Plain::Inf; dim * dim];
    for clock in 0..dim {
        one_work_raw[clock * dim + clock] = Plain::Le(0);
        one_work_raw[clock] = Plain::Le(0);
    }
    one_work_raw[X * dim] = Plain::Le(2);
    one_work_raw[Y * dim] = Plain::Le(2);
    one_work_raw[X * dim + Y] = Plain::Le(1);
    one_work_raw[Y * dim + X] = Plain::Le(1);
    let one_work_constraints = reference::of_matrix(dim, &one_work_raw);
    let mut one_work = Dbm {
        dim,
        bounds: one_work_raw.iter().copied().map(to_bound).collect(),
    };
    one_work.close();
    one_work
        .subtract_bounded(X, &BigInt::from(1), &BigInt::from(2))
        .expect("the ZC-15 subtraction by one is in range");
    assert_eq!(one_work.bound(X, 0), Ok(&le(1)));
    for point in window(&[0, 0, 0], 2 * scale) {
        assert_eq!(
            engine_holds(&one_work, &point, scale),
            reference::subtract_bounded_image_contains(
                &one_work_constraints,
                X,
                1,
                2,
                &point,
                scale,
            ),
            "ZC-15 subtraction at {point:?}"
        );
    }

    let mut disabled = Dbm::zero(2);
    disabled.up();
    disabled.constrain(X, 0, le(1)).expect("x is a clock");
    disabled
        .subtract_bounded(X, &BigInt::from(2), &BigInt::from(4))
        .expect("the product update has a valid range");
    assert!(disabled.is_empty(), "no valuation satisfies x >= amount");

    let mut above_ceiling = Dbm::zero(2);
    above_ceiling
        .reset(X, &BigInt::from(5))
        .expect("x is a clock");
    above_ceiling
        .subtract_bounded(X, &BigInt::from(1), &BigInt::from(4))
        .expect("the product update has a valid range");
    assert!(
        above_ceiling.is_empty(),
        "no valuation satisfies x <= ceiling"
    );
}

#[trace("TC-693", "FR-238-AC-4")]
#[test]
fn bounded_subtraction_refuses_malformed_ranges_and_clock_indices_transactionally() {
    let mut zone = x_equals_y_up_to_three();
    let before = zone.clone();
    assert_eq!(
        zone.subtract_bounded(3, &BigInt::from(1), &BigInt::from(3)),
        Err(DbmError::ClockOutOfRange { clock: 3, dim: 3 })
    );
    assert_eq!(zone, before);
    assert_eq!(
        zone.subtract_bounded(0, &BigInt::from(1), &BigInt::from(3)),
        Err(DbmError::SubtractReferenceClock)
    );
    assert_eq!(zone, before);
    for (amount, ceiling) in [(-1, 3), (4, 3), (1, 0)] {
        assert_eq!(
            zone.subtract_bounded(X, &BigInt::from(amount), &BigInt::from(ceiling)),
            Err(DbmError::InvalidSubtractionRange {
                amount: BigInt::from(amount),
                ceiling: BigInt::from(ceiling),
            })
        );
        assert_eq!(zone, before);
    }
}

/// FR-239 "Abstraction": `x = 7` is covered by `x = 6` under the aLU
/// simulation when `x` is compared with nothing above 5, and not when `U`
/// is 10; the empty zone is covered by any zone, and a zone of another
/// dimension is refused.
#[trace("TC-693")]
#[test]
fn alu_coverage_forgets_values_above_the_bounds() {
    let at = |value: i64| {
        let mut zone = Dbm::zero(2);
        zone.up();
        zone.constrain(X, 0, le(value)).expect("x is a clock");
        zone.constrain(0, X, le(-value)).expect("x is a clock");
        zone
    };
    let five = [Some(BigInt::from(5))];
    let ten = [Some(BigInt::from(10))];
    assert!(at(7)
        .alu_covered_by(&at(6), &five, &five)
        .expect("one shape"));
    assert!(!at(7).alu_covered_by(&at(6), &ten, &ten).expect("one shape"));
    assert!(at(6).alu_covered_by(&at(6), &ten, &ten).expect("one shape"));
    let mut empty = at(1);
    empty.constrain(X, 0, lt(1)).expect("x is a clock");
    assert!(empty
        .alu_covered_by(&at(6), &five, &five)
        .expect("one shape"));
    assert!(matches!(
        at(1).alu_covered_by(&Dbm::zero(3), &five, &five),
        Err(DbmError::DimensionMismatch { .. })
    ));
}

/// `down` of `1 <= x <= 2` is `x <= 2`; `universe` holds every valuation
/// and is canonical; `scale_by(2)` doubles every finite bound.
#[trace("TC-693")]
#[test]
fn down_universe_and_scaling() {
    let mut zone = Dbm::zero(2);
    zone.up();
    zone.constrain(X, 0, le(2)).expect("x is a clock");
    zone.constrain(0, X, le(-1)).expect("x is a clock");
    zone.down();
    assert_eq!(zone.bound(0, X).expect("in range"), &le(0));
    assert_eq!(zone.bound(X, 0).expect("in range"), &le(2));

    let universe = Dbm::universe(3);
    let mut closed = universe.clone();
    closed.close();
    assert_eq!(closed, universe);
    assert!(universe
        .includes(&x_equals_y_up_to_three())
        .expect("one shape"));

    let mut scaled = x_equals_y_up_to_three();
    scaled.scale_by(&BigInt::from(2));
    assert_eq!(scaled.bound(X, 0).expect("in range"), &le(6));
    assert_eq!(scaled.bound(X, Y).expect("in range"), &le(0));
}

/// FSpec FR-430: a renaming swaps clocks' rows and columns and keeps the
/// zone closed; one that maps two clocks to one is refused, so no row is
/// silently overwritten.
#[trace("TC-1170", "FR-430-AC-3")]
#[test]
fn a_renaming_must_be_a_permutation() {
    let mut zone = Dbm::zero(3);
    zone.up();
    zone.constrain(0, Y, le(-2)).expect("y is a clock");
    let swapped = zone.renamed(&[1, 0]).expect("a permutation");
    assert_eq!(swapped.bound(0, X).expect("x"), &le(-2));
    assert_eq!(swapped.renamed(&[1, 0]).expect("a permutation"), zone);
    assert_eq!(
        zone.renamed(&[0, 0]),
        Err(DbmError::NotAPermutation {
            first: 1,
            second: 2
        })
    );
    assert_eq!(
        zone.renamed(&[2, 0]),
        Err(DbmError::ClockOutOfRange { clock: 3, dim: 3 })
    );
}

#[test]
fn reindex_preserves_relations_and_can_split_a_clock_block() {
    let mut zone = Dbm::universe(3);
    zone.up();
    zone.constrain(X, 0, le(4)).expect("x is a clock");
    zone.constrain(Y, X, le(-2)).expect("y is a clock");

    let split = zone.reindex(&[0, X, Y, X]).expect("all clocks exist");
    assert_eq!(split.dim(), 4);
    assert_eq!(split.bound(3, 1).expect("in range"), &le(0));
    assert_eq!(split.bound(1, 3).expect("in range"), &le(0));
    assert_eq!(split.bound(2, 1).expect("in range"), &le(-2));

    let appended = zone.append_zero_clocks(2);
    assert_eq!(appended.dim(), 5);
    assert_eq!(appended.bound(3, 0).expect("in range"), &le(0));
    assert_eq!(appended.bound(4, 0).expect("in range"), &le(0));
}

/// Exhaustive enumeration over every small raw matrix, and the properties
/// closure and inclusion must hold on all of them.
mod exhaustive {
    use std::collections::BTreeSet;

    use super::super::{Bound, Dbm};
    use super::{le, lt};
    use ix_trace_rs::trace;

    /// `{-2..2} x {strict, non-strict}` and the absent bound.
    fn full_alphabet() -> Vec<Bound> {
        let mut bounds = vec![Bound::Infinite];
        for value in -2..=2 {
            bounds.push(lt(value));
            bounds.push(le(value));
        }
        bounds
    }

    /// `{0, 1} x {strict, non-strict}` and the absent bound.
    fn small_alphabet() -> Vec<Bound> {
        let mut bounds = vec![Bound::Infinite];
        for value in 0..=1 {
            bounds.push(lt(value));
            bounds.push(le(value));
        }
        bounds
    }

    fn off_diagonal(dim: usize) -> Vec<(usize, usize)> {
        (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .filter(|(i, j)| i != j)
            .collect()
    }

    fn diagonal(dim: usize) -> Vec<(usize, usize)> {
        (0..dim).map(|i| (i, i)).collect()
    }

    /// The raw matrices that vary exactly `cells` over `alphabet`: every
    /// other off-diagonal entry is `∞` and every other diagonal entry is
    /// `(0, <=)`. Returns the first one `bad` accepts.
    fn first_matrix(
        dim: usize,
        cells: &[(usize, usize)],
        alphabet: &[Bound],
        mut bad: impl FnMut(&Dbm) -> bool,
    ) -> Option<Dbm> {
        let mut raw = Dbm::zero(dim);
        for (i, j) in off_diagonal(dim) {
            raw.set(i, j, Bound::Infinite);
        }
        let mut digits = vec![0_usize; cells.len()];
        loop {
            for (&(i, j), &digit) in cells.iter().zip(&digits) {
                raw.set(i, j, alphabet[digit].clone());
            }
            if bad(&raw) {
                return Some(raw);
            }
            let mut place = 0;
            loop {
                if place == digits.len() {
                    return None;
                }
                digits[place] += 1;
                if digits[place] < alphabet.len() {
                    break;
                }
                digits[place] = 0;
                place += 1;
            }
        }
    }

    /// The shapes enumerated for closure: every dimension-2 matrix; every
    /// dimension-3 matrix over its six off-diagonal entries with the diagonal
    /// at `(0, <=)`; and every dimension-3 diagonal over absent off-diagonal
    /// bounds. The split loses nothing: the diagonal of a non-empty closed
    /// matrix is `(0, <=)`, so a positive diagonal entry is clamped to it,
    /// and a negative diagonal entry is the empty case, which the third shape
    /// covers for every diagonal value. Enumerating all nine dimension-3
    /// entries at once would be `11^9` matrices.
    fn closure_shapes() -> Vec<(usize, Vec<(usize, usize)>)> {
        let all2: Vec<_> = (0..2).flat_map(|i| (0..2).map(move |j| (i, j))).collect();
        vec![(2, all2), (3, off_diagonal(3)), (3, diagonal(3))]
    }

    /// The first raw matrix on which `close` is not idempotent.
    fn first_not_idempotent(close: fn(&mut Dbm)) -> Option<Dbm> {
        let alphabet = full_alphabet();
        closure_shapes().into_iter().find_map(|(dim, cells)| {
            first_matrix(dim, &cells, &alphabet, |raw| {
                let mut once = raw.clone();
                close(&mut once);
                let mut twice = once.clone();
                close(&mut twice);
                once != twice
            })
        })
    }

    /// `close` with the relax step of the diagonal skipped, so a negative
    /// cycle is never seen on the way and keeps shortening later entries.
    fn close_without_the_diagonal_relax(dbm: &mut Dbm) {
        let zero = Bound::zero_le();
        for k in 0..dbm.dim {
            if *dbm.at(k, k) > zero {
                dbm.set(k, k, zero.clone());
            }
        }
        for k in 0..dbm.dim {
            for i in 0..dbm.dim {
                for j in (0..dbm.dim).filter(|&j| j != i) {
                    dbm.relax(i, k, j);
                }
                if *dbm.at(i, i) < zero {
                    dbm.set_empty();
                    return;
                }
            }
        }
    }

    /// FR-238-AC-3: `close(close(m)) == close(m)` for every raw matrix of
    /// dimension 2 over bounds `{-2..2, ∞} x {<, <=}`, and of dimension 3
    /// over every off-diagonal entry and over every diagonal.
    #[trace("TC-693", "FR-238-AC-3")]
    #[test]
    fn closure_is_idempotent_over_every_small_matrix() {
        if let Some(raw) = first_not_idempotent(Dbm::close) {
            panic!("close is not idempotent on {raw:?}");
        }
    }

    /// FR-238-AC-3: the idempotence check has teeth. A copy of `close` that
    /// skips the diagonal relax step is caught by it.
    #[trace("TC-693", "FR-238-AC-3")]
    #[test]
    fn a_close_that_skips_a_relax_step_fails_the_idempotence_check() {
        let caught = first_not_idempotent(close_without_the_diagonal_relax);
        assert!(caught.is_some(), "the broken close passed the check");
    }

    /// A bound as a pair `(value, strict)`; `None` is `∞`.
    fn plain(bound: &Bound) -> Option<(i64, bool)> {
        match bound {
            Bound::Infinite => None,
            Bound::Finite { value, strict } => {
                Some((i64::try_from(value).expect("a small bound"), *strict))
            }
        }
    }

    /// Whether the cycle `nodes[0] -> nodes[1] -> ... -> nodes[0]` of raw
    /// bounds sums below `(0, <=)`: a negative total, or a zero total with
    /// a strict step.
    fn cycle_is_negative(raw: &Dbm, nodes: &[usize]) -> bool {
        let mut total = 0_i64;
        let mut any_strict = false;
        for (index, &from) in nodes.iter().enumerate() {
            let to = nodes[(index + 1) % nodes.len()];
            let Some((value, strict)) = plain(raw.at(from, to)) else {
                return false;
            };
            total += value;
            any_strict |= strict;
        }
        total < 0 || (total == 0 && any_strict)
    }

    /// Every simple cycle of the complete graph on `dim` nodes, once per
    /// starting node and direction; a negative closed walk contains a
    /// negative simple cycle, so these decide emptiness.
    fn simple_cycles(dim: usize) -> Vec<Vec<usize>> {
        let mut cycles: Vec<Vec<usize>> = (0..dim).map(|i| vec![i]).collect();
        for a in 0..dim {
            for b in 0..dim {
                if a != b {
                    cycles.push(vec![a, b]);
                    for c in 0..dim {
                        if c != a && c != b {
                            cycles.push(vec![a, b, c]);
                        }
                    }
                }
            }
        }
        cycles
    }

    /// FR-238-AC-3: after `close`, a matrix is empty exactly when some
    /// simple cycle of its raw bounds sums below `(0, <=)`. The reference
    /// walks the cycles and never relaxes a path.
    #[trace("TC-693", "FR-238-AC-3")]
    #[test]
    fn emptiness_matches_the_negative_cycle_reference() {
        let alphabet = full_alphabet();
        let mut empty = 0_u32;
        for (dim, cells) in closure_shapes() {
            let cycles = simple_cycles(dim);
            let mismatch = first_matrix(dim, &cells, &alphabet, |raw| {
                let mut closed = raw.clone();
                closed.close();
                let expected = cycles.iter().any(|cycle| cycle_is_negative(raw, cycle));
                empty += u32::from(expected);
                closed.is_empty() != expected
            });
            assert!(mismatch.is_none(), "emptiness disagrees on {mismatch:?}");
        }
        assert!(empty > 1_000, "{empty} empty matrices");
    }

    /// The distinct closed matrices of the raw matrices that vary `cells`
    /// over `alphabet`, the empty form among them.
    fn closed_matrices(dim: usize, cells: &[(usize, usize)], alphabet: &[Bound]) -> Vec<Dbm> {
        let mut seen: BTreeSet<Vec<Bound>> = BTreeSet::new();
        first_matrix(dim, cells, alphabet, |raw| {
            let mut closed = raw.clone();
            closed.close();
            seen.insert(closed.bounds);
            false
        });
        seen.into_iter().map(|bounds| Dbm { dim, bounds }).collect()
    }

    /// `rows[a][b]`: whether `zones[a]` includes `zones[b]`.
    fn inclusion_table(zones: &[Dbm]) -> Vec<Vec<bool>> {
        zones
            .iter()
            .map(|a| {
                zones
                    .iter()
                    .map(|b| a.includes(b).expect("equal dimensions"))
                    .collect()
            })
            .collect()
    }

    /// The grid points `p / dim` with `p[0] = 0` and every other clock in
    /// `-3 * dim..=3 * dim`, as a bit set per zone, read from the zone's own
    /// bounds as plain integers. Constants are at most 2 and a raw matrix may
    /// put a clock below 0, so the range spans both sides; a grid of `1 / dim`
    /// tells every region of `dim - 1` clocks apart, so two closed zones
    /// have the same grid points exactly when they are the same set.
    fn point_sets(zones: &[Dbm]) -> Vec<Vec<u64>> {
        let dim = zones[0].dim;
        let s = i64::try_from(dim).expect("small");
        let mut points = vec![vec![0_i64]];
        for _ in 1..dim {
            points = points
                .into_iter()
                .flat_map(|p| {
                    (-3 * s..=3 * s).map(move |c| {
                        let mut q = p.clone();
                        q.push(c);
                        q
                    })
                })
                .collect();
        }
        zones
            .iter()
            .map(|zone| {
                let mut bits = vec![0_u64; points.len().div_ceil(64)];
                for (index, p) in points.iter().enumerate() {
                    let inside = (0..dim).all(|i| {
                        (0..dim).all(|j| match plain(zone.at(i, j)) {
                            None => true,
                            Some((c, strict)) => {
                                let diff = p[i] - p[j];
                                if strict {
                                    diff < c * s
                                } else {
                                    diff <= c * s
                                }
                            }
                        })
                    });
                    if inside {
                        bits[index / 64] |= 1 << (index % 64);
                    }
                }
                bits
            })
            .collect()
    }

    /// Reflexivity, antisymmetry and transitivity of the table over `zones`,
    /// and the table against inclusion of the grid points, so a reversed or
    /// weakened comparison in `includes` fails. Distinct matrices must also
    /// have distinct point sets, which makes antisymmetry of the point sets
    /// the antisymmetry of the matrices.
    fn assert_partial_order(zones: &[Dbm]) {
        let table = inclusion_table(zones);
        let sets = point_sets(zones);
        for (a, row) in table.iter().enumerate() {
            assert!(row[a], "{:?} does not include itself", zones[a]);
            for (b, &a_over_b) in row.iter().enumerate() {
                let subset = sets[a].iter().zip(&sets[b]).all(|(x, y)| y & !x == 0);
                assert_eq!(
                    a_over_b, subset,
                    "includes of {:?} over {:?} against their points",
                    zones[a], zones[b]
                );
                assert!(
                    a == b || sets[a] != sets[b],
                    "{:?} and {:?} have the same points",
                    zones[a],
                    zones[b]
                );
                if a_over_b && table[b][a] {
                    assert_eq!(zones[a], zones[b], "inclusion both ways, unequal");
                }
                if a_over_b {
                    for (c, &b_over_c) in table[b].iter().enumerate() {
                        assert!(
                            !b_over_c || row[c],
                            "{:?} over {:?} over {:?}, not {:?} over {:?}",
                            zones[a],
                            zones[b],
                            zones[c],
                            zones[a],
                            zones[c]
                        );
                    }
                }
            }
        }
    }

    /// FR-238-AC-3: `includes` is a partial order on closed matrices, the
    /// empty form included, and agrees with inclusion of grid points. Every
    /// dimension-2 matrix over the full alphabet is checked. Dimension 3 uses
    /// the alphabet `{0, 1, ∞} x {<, <=}`: the check compares every pair and
    /// follows every inclusion chain, cubic in the number of closed matrices,
    /// and the full alphabet would raise that number from about 3,000 to tens
    /// of thousands.
    #[trace("TC-693", "FR-238-AC-3")]
    #[test]
    fn inclusion_is_a_partial_order_over_closed_small_matrices() {
        let all2: Vec<_> = (0..2).flat_map(|i| (0..2).map(move |j| (i, j))).collect();
        let dim2 = closed_matrices(2, &all2, &full_alphabet());
        assert!(dim2.len() > 50, "{} closed matrices", dim2.len());
        assert_partial_order(&dim2);

        let dim3 = closed_matrices(3, &off_diagonal(3), &small_alphabet());
        assert!(dim3.len() > 1_000, "{} closed matrices", dim3.len());
        assert_partial_order(&dim3);
    }
}
