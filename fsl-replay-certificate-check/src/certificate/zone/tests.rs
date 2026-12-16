// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's zone code against its reference, on seeded random zones:
//! every operation pointwise over a grid, and the aLU test against the
//! simulation's own definition, which the Kani harness's plain-bound
//! transcription does not reach.

use ix_trace_rs::trace;

use super::reference::{self, RawZone, RefBound, Update};
use super::{Integer, Zone, ZoneError};

#[test]
fn reindex_preserves_relations_and_can_split_a_clock_block() {
    let mut zone = Zone::universe(3);
    zone.constrain(1, 0, &Integer::from(4_i64), false)
        .expect("x is a clock");
    zone.constrain(2, 1, &Integer::from(-2_i64), false)
        .expect("y is a clock");
    let split = zone.reindex(&[0, 1, 2, 1]).expect("all clocks exist");
    assert_eq!(split.dim(), 4);
    assert!(
        !split.is_empty(),
        "reindexing must preserve a non-empty zone"
    );
    assert_eq!(
        split.bound(3, 1).expect("in range"),
        Some((Integer::from(0_i64), false))
    );
    assert_eq!(
        split.bound(1, 3).expect("in range"),
        Some((Integer::from(0_i64), false))
    );
    assert_eq!(
        split.bound(2, 1).expect("in range"),
        Some((Integer::from(-2_i64), false))
    );

    let appended = zone.append_zero_clocks(2);
    assert_eq!(appended.dim(), 5);
    assert_eq!(
        appended.bound(3, 0).expect("in range"),
        Some((Integer::from(0_i64), false))
    );
    assert_eq!(
        appended.bound(4, 0).expect("in range"),
        Some((Integer::from(0_i64), false))
    );
}

/// A small seeded generator (xorshift64*), so every run checks the same
/// zones.
struct Seeded(u64);

impl Seeded {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn constant(&mut self, max: i64) -> i64 {
        let span = u64::try_from(2 * max + 1).expect("a positive span");
        i64::try_from(self.below(span)).expect("a small value") - max
    }

    fn bound(&mut self, max: i64) -> RefBound {
        match self.below(3) {
            0 => RefBound::Inf,
            1 => RefBound::Lt(self.constant(max)),
            _ => RefBound::Le(self.constant(max)),
        }
    }

    /// A raw zone whose clocks are non-negative.
    fn raw(&mut self, dim: usize, max: i64) -> RawZone {
        let mut bounds: Vec<RefBound> = (0..dim * dim).map(|_| self.bound(max)).collect();
        for bound in bounds.iter_mut().take(dim) {
            if !bound.tighter(RefBound::Le(0)) {
                *bound = RefBound::Le(0);
            }
        }
        RawZone { dim, bounds }
    }
}

/// Every grid point with coordinates in `[0, top]` at scale `s`.
fn grid(dim: usize, top: i64) -> Vec<Vec<i64>> {
    let mut points = vec![vec![0_i64]];
    for _ in 1..dim {
        points = points
            .into_iter()
            .flat_map(|p| {
                (0..=top).map(move |c| {
                    let mut q = p.clone();
                    q.push(c);
                    q
                })
            })
            .collect();
    }
    points
}

/// `close`, `constrain`, `reset`, `up`, `is_empty`, `includes` and the aLU
/// test agree with the reference on 600 seeded zones of dimension at most 3
/// with bounds in `[-4, 4]`, on every point of a `1/3` grid over `[0, 6]`;
/// the aLU test is checked against the simulation's definition.
#[trace("TC-700", "FR-245-AC-4")]
#[test]
fn tc_700_checker_zone_agrees_with_the_reference_on_a_grid() {
    const S: i64 = 3;
    const TOP: i64 = 6 * S;
    let mut rng = Seeded(0x5eed_0700);
    let mut outcomes = [0_u32; 2];
    for _ in 0..600 {
        let dim = usize::try_from(rng.below(3) + 1).expect("a small dimension");
        let points = grid(dim, TOP);
        let raw = rng.raw(dim, 4);
        let mut zone: Zone = raw.to_zone();
        zone.close();
        let in_zone: Vec<bool> = points.iter().map(|p| raw.contains(p, S)).collect();
        for (p, expected) in points.iter().zip(&in_zone) {
            assert_eq!(
                reference::zone_contains(&zone, p, S),
                *expected,
                "close {raw:?} at {p:?}"
            );
        }
        assert_eq!(
            zone.is_empty(),
            !in_zone.iter().any(|&inside| inside),
            "is_empty {raw:?}"
        );

        let (i, j) = (
            rng.below(dim as u64) as usize,
            rng.below(dim as u64) as usize,
        );
        let c = rng.constant(4);
        let is_strict = rng.below(2) == 0;
        let bound = if is_strict {
            RefBound::Lt(c)
        } else {
            RefBound::Le(c)
        };
        let mut constrained = zone.clone();
        constrained
            .constrain(i, j, &Integer::from(c), is_strict)
            .expect("indices in range");
        for (p, inside) in points.iter().zip(&in_zone) {
            assert_eq!(
                reference::zone_contains(&constrained, p, S),
                *inside && bound.holds(p[i] - p[j], S),
                "constrain {raw:?} by x{i} - x{j} {bound:?} at {p:?}"
            );
        }

        let mut elapsed = zone.clone();
        elapsed.up();
        let up = raw.up_constraints();
        for p in &points {
            assert_eq!(
                reference::zone_contains(&elapsed, p, S),
                reference::constraints_hold(up.clone(), p, S),
                "up {raw:?} at {p:?}"
            );
        }

        if dim > 1 {
            let x = 1 + rng.below(dim as u64 - 1) as usize;
            let v = rng.constant(2).abs();
            let mut reset = zone.clone();
            reset.reset(x, &Integer::from(v)).expect("a clock");
            let expected = raw.reset_constraints(x, v);
            for p in &points {
                assert_eq!(
                    reference::zone_contains(&reset, p, S),
                    reference::constraints_hold(expected.clone(), p, S),
                    "reset x{x} := {v} on {raw:?} at {p:?}"
                );
            }
        }

        let other_raw = rng.raw(dim, 4);
        let mut other: Zone = other_raw.to_zone();
        other.close();
        let in_other: Vec<bool> = points.iter().map(|p| other_raw.contains(p, S)).collect();
        let grid_included = in_other.iter().zip(&in_zone).all(|(o, z)| !o || *z);
        assert_eq!(
            zone.includes(&other).expect("equal dimensions"),
            grid_included,
            "{raw:?} includes {other_raw:?}"
        );
        assert_eq!(
            reference::includes(&reference::raw_of(&zone), &reference::raw_of(&other)),
            grid_included,
            "transcribed inclusion of {other_raw:?} in {raw:?}"
        );

        let lower: Vec<Option<i64>> = (1..dim)
            .map(|_| (rng.below(3) > 0).then(|| rng.constant(4)))
            .collect();
        let upper: Vec<Option<i64>> = (1..dim)
            .map(|_| (rng.below(3) > 0).then(|| rng.constant(4)))
            .collect();
        let covered = zone
            .alu_covered_by(&other, &reference::lu_of::<Integer>(&lower, &upper))
            .expect("matching shapes");
        // Every point of the zone is simulated by some point of the target;
        // the target's points range over a finer grid so a strict bound
        // never hides one.
        // Both grids reach past every closed bound (at most 8), so no
        // point that decides the answer lies outside them.
        let zone_points = grid(dim, 10 * S);
        let target_points: Vec<Vec<i64>> = grid(dim, 24 * S)
            .into_iter()
            .filter(|q| other_raw.contains(q, 2 * S))
            .collect();
        let by_definition = zone_points.iter().all(|p| {
            let doubled: Vec<i64> = p.iter().map(|c| 2 * c).collect();
            !raw.contains(p, S)
                || target_points
                    .iter()
                    .any(|q| reference::simulated(&doubled, q, &lower, &upper, 2 * S))
        });
        // The Kani harness's plain-bound transcription agrees too.
        assert_eq!(
            reference::alu_covered(
                &reference::raw_of(&zone),
                &reference::raw_of(&other),
                &lower,
                &upper
            ),
            by_definition,
            "transcribed aLU on {raw:?} and {other_raw:?}"
        );
        outcomes[usize::from(covered)] += 1;
        assert_eq!(
            covered, by_definition,
            "{raw:?} aLU-covered by {other_raw:?} under L {lower:?} U {upper:?}"
        );
    }
    // Both verdicts of the aLU test occur, so neither half is vacuous.
    assert!(
        outcomes.iter().all(|&count| count > 50),
        "aLU outcomes {outcomes:?}"
    );
}

#[trace("TC-685", "FR-230-AC-20")]
#[test]
fn carried_clock_updates_are_simultaneous_and_have_an_exact_preimage() {
    let mut before = Zone::zero(4);
    before
        .reset(1, &Integer::from(2_i64))
        .expect("x is a clock");
    before
        .reset(2, &Integer::from(7_i64))
        .expect("y is a clock");
    before
        .reset(3, &Integer::from(9_i64))
        .expect("z is a clock");

    let carries = [(1, 2)];
    let resets = [(2, Integer::from(5_i64))];
    let mut after = before.clone();
    after
        .assign_clocks(&carries, &resets)
        .expect("valid model clock updates");
    assert_eq!(after.bound(1, 0), Ok(Some((Integer::from(7_i64), false))));
    assert_eq!(after.bound(0, 1), Ok(Some((Integer::from(-7_i64), false))));
    assert_eq!(after.bound(2, 0), Ok(Some((Integer::from(5_i64), false))));
    assert_eq!(after.bound(0, 2), Ok(Some((Integer::from(-5_i64), false))));
    assert_eq!(after.bound(3, 0), Ok(Some((Integer::from(9_i64), false))));

    let mut target = Zone::zero(4);
    target
        .reset(1, &Integer::from(7_i64))
        .expect("x is a clock");
    target
        .reset(2, &Integer::from(5_i64))
        .expect("y is a clock");
    target
        .reset(3, &Integer::from(9_i64))
        .expect("z is a clock");
    let predecessors = target
        .preimage_clocks(&carries, &resets)
        .expect("valid model clock updates");
    assert!(predecessors.includes(&before).expect("matching dimensions"));
}

#[trace("TC-685", "FR-230-AC-20")]
#[test]
fn a_carried_place_can_copy_one_pre_clock_to_two_post_places() {
    let mut before = Zone::zero(3);
    before
        .reset(1, &Integer::from(4_i64))
        .expect("x is a clock");
    let mut after = before;
    after
        .assign_clocks(&[(2, 1)], &[])
        .expect("valid model clock update");
    assert_eq!(after.bound(1, 2), Ok(Some((Integer::from(0_i64), false))));
    assert_eq!(after.bound(2, 1), Ok(Some((Integer::from(0_i64), false))));
}

/// Operations naming a clock outside the zone, the reference clock as a
/// reset target or zones of different shapes refuse.
#[trace("TC-700", "FR-245-AC-4")]
#[test]
fn tc_700_checker_zone_refuses_out_of_shape_operations() {
    let mut zone = Zone::zero(2);
    assert_eq!(
        zone.constrain(2, 0, &Integer::one(), false),
        Err(ZoneError::ClockOutOfRange { clock: 2, dim: 2 })
    );
    assert_eq!(
        zone.reset(0, &Integer::one()),
        Err(ZoneError::ResetReferenceClock)
    );
    assert_eq!(
        zone.includes(&Zone::zero(3)),
        Err(ZoneError::DimensionMismatch { left: 2, right: 3 })
    );
    assert_eq!(
        zone.alu_covered_by(&Zone::zero(2), &reference::lu_of::<Integer>(&[], &[])),
        Err(ZoneError::LuLength {
            lower: 0,
            upper: 0,
            clocks: 1
        })
    );
}

/// `Extra_M` drops what only separates values above a clock's constant, so
/// a clock that grows without bound reaches finitely many zones: 0, 1, 2
/// and every value above 2. On two clocks at `x = 5, y = 1`, both
/// constants 2, `y - x` becomes `< -2` and `x`'s upper bound and `x - y`
/// are dropped, while the closure tightens `x`'s weakened lower bound back
/// through `y` to `x > 3`. Part of FR-237's fresh exploration (TC-692).
/// Not covered: the exploration itself, tested through the replay.
#[trace("TC-692")]
#[test]
fn extrapolation_bounds_the_zones_of_a_growing_clock() {
    let point = |values: &[i64]| {
        let mut zone = Zone::<Integer>::zero(values.len() + 1);
        for (clock, value) in values.iter().enumerate() {
            zone.reset(clock + 1, &Integer::from(*value))
                .expect("a clock");
        }
        zone
    };
    let mut seen: Vec<Zone> = Vec::new();
    for value in 0..10 {
        let mut zone = point(&[value]);
        zone.extrapolate(&[Some(Integer::from(2_i64))])
            .expect("one constant per clock");
        if !seen.contains(&zone) {
            seen.push(zone);
        }
    }
    assert_eq!(seen.len(), 4);
    let above = seen.last().expect("a zone");
    assert_eq!(above.bound(1, 0), Ok(None));
    assert_eq!(above.bound(0, 1), Ok(Some((Integer::from(-2_i64), true))));

    let mut two = point(&[5, 1]);
    two.extrapolate(&[Some(Integer::from(2_i64)), Some(Integer::from(2_i64))])
        .expect("one constant per clock");
    assert_eq!(two.bound(0, 1), Ok(Some((Integer::from(-3_i64), true))));
    assert_eq!(two.bound(2, 1), Ok(Some((Integer::from(-2_i64), true))));
    assert_eq!(two.bound(1, 0), Ok(None));
    assert_eq!(two.bound(1, 2), Ok(None));
    assert_eq!(two.bound(2, 0), Ok(Some((Integer::from(1_i64), false))));
    assert_eq!(two.bound(0, 2), Ok(Some((Integer::from(-1_i64), false))));
    assert_eq!(
        two.extrapolate(&[None]),
        Err(ZoneError::ExtrapolationLength { max: 1, clocks: 2 })
    );
}

/// `extrapolate` against the reference's entrywise `Extra_M` on 600 seeded
/// zones of dimension at most 3 with bounds in `[-4, 4]` and constants in
/// `[0, 4]` or none: a grid point is in the extrapolated zone exactly when
/// it satisfies the reference's bounds, every point of the zone stays in
/// it, and the result is canonical.
#[trace("TC-692")]
#[test]
fn extrapolation_agrees_with_the_reference_on_a_grid() {
    const S: i64 = 3;
    let mut rng = Seeded(0x5eed_0692);
    for _ in 0..600 {
        let dim = usize::try_from(rng.below(3) + 1).expect("a small dimension");
        let points = grid(dim, 10 * S);
        let raw = rng.raw(dim, 4);
        let mut zone: Zone = raw.to_zone();
        zone.close();
        let before: Vec<bool> = points
            .iter()
            .map(|p| reference::zone_contains(&zone, p, S))
            .collect();
        let max: Vec<Option<i64>> = (1..dim)
            .map(|_| (rng.below(3) > 0).then(|| rng.constant(4).abs()))
            .collect();
        let expected = reference::extrapolate(&reference::raw_of(&zone), &max);
        let mut extrapolated = zone.clone();
        extrapolated
            .extrapolate(&max.iter().map(|m| m.map(Integer::from)).collect::<Vec<_>>())
            .expect("one constant per clock");
        for (p, inside) in points.iter().zip(&before) {
            let found = reference::zone_contains(&extrapolated, p, S);
            assert_eq!(
                found,
                expected.contains(p, S),
                "extrapolate {raw:?} under {max:?} at {p:?}"
            );
            assert!(!inside || found, "{raw:?} loses {p:?} under {max:?}");
        }
        let mut closed = extrapolated.clone();
        closed.close();
        assert_eq!(closed, extrapolated, "canonical after {max:?}");
    }
}

/// `free` agrees with the reference's elimination of the clock on 300
/// seeded zones, and leaves the zone canonical. Part of FR-245's checker
/// (TC-700), which recomputes predecessors with it.
#[trace("TC-700")]
#[test]
fn free_agrees_with_the_reference_on_a_grid() {
    const S: i64 = 3;
    let mut rng = Seeded(0x5eed_f7ee);
    for _ in 0..300 {
        let dim = usize::try_from(rng.below(2) + 2).expect("a small dimension");
        let points = grid(dim, 6 * S);
        let raw = rng.raw(dim, 4);
        let mut zone: Zone = raw.to_zone();
        zone.close();
        let x = 1 + rng.below(dim as u64 - 1) as usize;
        let mut freed = zone.clone();
        freed.free(x).expect("a clock");
        let expected = raw.free_constraints(x);
        for p in &points {
            assert_eq!(
                reference::zone_contains(&freed, p, S),
                !zone.is_empty() && reference::constraints_hold(expected.clone(), p, S),
                "free x{x} of {raw:?} at {p:?}"
            );
        }
        let mut closed = freed.clone();
        closed.close();
        assert_eq!(closed, freed);
    }
}

/// `down`, `minus` and `from_matrix`, the deadlock check's operations,
/// against point membership on 300 seeded zones of dimension at most 3:
/// a grid point is in `down(Z)` exactly when some delay of it on the half
/// grid is in `Z`; it is in `Z minus Z'` exactly when it is in `Z` and not
/// in `Z'`, in at most one piece; and a matrix read back is its zone.
/// Part of FR-245's checker (TC-700). Not covered: a Kani harness for
/// them, which FR-245-AC-4's list does not name.
#[trace("TC-700")]
#[test]
fn down_and_minus_agree_with_point_membership() {
    const S: i64 = 3;
    let mut rng = Seeded(0x5eed_0245);
    for _ in 0..300 {
        let dim = usize::try_from(rng.below(3) + 1).expect("a small dimension");
        let points = grid(dim, 6 * S);
        let raw = rng.raw(dim, 4);
        let mut zone: Zone = raw.to_zone();
        zone.close();
        let mut down = zone.clone();
        down.down();
        for p in &points {
            let doubled: Vec<i64> = p.iter().map(|c| 2 * c).collect();
            let reachable = (0..=24 * S).any(|d| {
                let later: Vec<i64> = doubled
                    .iter()
                    .enumerate()
                    .map(|(k, c)| if k == 0 { 0 } else { c + d })
                    .collect();
                reference::zone_contains(&zone, &later, 2 * S)
            });
            assert_eq!(
                reference::zone_contains(&down, p, S),
                reachable,
                "down {raw:?} at {p:?}"
            );
        }

        let other_raw = rng.raw(dim, 4);
        let mut other: Zone = other_raw.to_zone();
        other.close();
        let pieces = zone.minus(&other).expect("equal dimensions");
        for p in &points {
            let count = pieces
                .iter()
                .filter(|piece| reference::zone_contains(piece, p, S))
                .count();
            let expected =
                reference::zone_contains(&zone, p, S) && !reference::zone_contains(&other, p, S);
            assert_eq!(
                count,
                usize::from(expected),
                "{raw:?} minus {other_raw:?} at {p:?}"
            );
        }

        let read = Zone::<Integer>::from_matrix(
            dim,
            (0..dim).flat_map(|i| {
                let zone = &zone;
                (0..dim).map(move |j| zone.bound(i, j).expect("in range"))
            }),
        )
        .expect("a square matrix");
        assert_eq!(read, zone);
    }
    assert_eq!(
        Zone::<Integer>::from_matrix(2, [None]),
        Err(ZoneError::MatrixShape { cells: 1, dim: 2 })
    );
}

/// A large stored bound copies only its actual owned limb payload, while all
/// attempts retain the same caller's consumed prefix and cancellation cause.
#[trace("FR-204-AC-45")]
#[test]
fn checker_zone_copy_preserves_actual_limb_storage_and_spent_prefix() {
    use crate::{ProbabilityDocumentError, ProbabilityDocumentLimit};
    let cancel = filament_exact::Cancel::new();
    let mut meter = filament_exact::Meter::new(crate::AccountingLimits::default().0)
        .with_cancel(cancel.clone());
    let mut zone = Zone::universe(2);
    let large: Integer = "1361129467683753853853498429727072845824".parse().unwrap();
    let payload = large.copy_footprint().bytes;
    assert!(payload > 0);
    zone.cells[2] = Some(large);
    let original = zone.clone();
    let array = zone.cells.len() * std::mem::size_of::<Option<Integer>>();
    let copy_bytes = u64::try_from(array + payload).unwrap();
    let mut storage = 17;
    let bound = storage + copy_bytes - 1;
    let mut admission =
        crate::ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
    let error = zone.clone_with_budget(&mut admission, &cancel).unwrap_err();
    assert!(matches!(admission.refusal(error),
        ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound: actual_bound, actual }
        if actual_bound == bound && actual == bound + 1));
    drop(admission);
    assert_eq!(storage, 17 + u64::try_from(array).unwrap());
    assert_eq!(
        zone, original,
        "a denied copy never mutates the original matrix"
    );
    let exact = storage + copy_bytes;
    let mut admission =
        crate::ProbabilityKeyAdmission::new(&mut meter, &mut storage, exact, &cancel);
    assert_eq!(
        zone.clone_with_budget(&mut admission, &cancel).unwrap(),
        original
    );
    drop(admission);
    assert_eq!(
        storage, exact,
        "continue from the denied prefix without refunding it"
    );
    cancel.cancel(filament_exact::CancelCause::Deadline);
    let mut admission =
        crate::ProbabilityKeyAdmission::new(&mut meter, &mut storage, exact, &cancel);
    let error = zone.clone_with_budget(&mut admission, &cancel).unwrap_err();
    assert!(matches!(
        admission.refusal(error),
        ProbabilityDocumentError::Cancelled(filament_exact::CancelCause::Deadline)
    ));
    drop(admission);
    assert_eq!(storage, exact);
}

/// The existing independently closed matrix reader is the oracle for forgetting
/// strictness, including empty cells whose relaxed atoms alone would be feasible.
#[trace("FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn checker_zone_closed_hull_matches_independent_matrix_closure() {
    let cancel = filament_exact::Cancel::new();
    let mut meter = filament_exact::Meter::new(crate::AccountingLimits::default().0)
        .with_cancel(cancel.clone());
    let mut storage = 0;
    let mut rng = Seeded(0x0007_25c1_05ed);
    let mut nonempty = 0;
    for _ in 0..400 {
        let dim = usize::try_from(rng.below(3) + 1).unwrap();
        let mut zone: Zone = rng.raw(dim, 4).to_zone();
        zone.close();
        let before = storage;
        let actual = {
            let mut admission =
                crate::ProbabilityKeyAdmission::new(&mut meter, &mut storage, 8_000_000, &cancel);
            zone.nonempty_closed_hull(&mut admission, &cancel).unwrap()
        };
        if zone.is_empty() {
            assert_eq!(actual, None);
            assert_eq!(
                storage, before,
                "empty strict cells have no closed hull allocation"
            );
            continue;
        }
        nonempty += 1;
        let bounds = (0..dim).flat_map(|left| {
            let zone = &zone;
            (0..dim).map(move |right| {
                zone.bound(left, right)
                    .unwrap()
                    .map(|(value, _)| (value, false))
            })
        });
        let expected = Zone::from_matrix(dim, bounds).unwrap();
        let actual = actual.unwrap();
        assert_eq!(
            actual, expected,
            "forgetting strictness preserves canonical triangle bounds"
        );
        let mut closed_again = actual.clone();
        closed_again.close();
        assert_eq!(actual, closed_again);
    }
    assert!(nonempty > 0);
    let mut strict = Zone::universe(2);
    strict.constrain(1, 0, &Integer::from(2_i64), true).unwrap();
    strict
        .constrain(0, 1, &Integer::from(-1_i64), true)
        .unwrap();
    let mut admission =
        crate::ProbabilityKeyAdmission::new(&mut meter, &mut storage, 8_000_000, &cancel);
    let hull = strict
        .nonempty_closed_hull(&mut admission, &cancel)
        .unwrap()
        .unwrap();
    for boundary in [1, 2] {
        assert!(!reference::zone_contains(&strict, &[0, boundary], 1));
        assert!(reference::zone_contains(&hull, &[0, boundary], 1));
    }
}

#[trace("FR-204-AC-45", "FSpec-FR-725-AC-16")]
#[test]
fn checker_zone_universe_and_reindex_keep_actual_storage_and_spent_prefix() {
    use crate::{ProbabilityDocumentError, ProbabilityDocumentLimit, ProbabilityKeyAdmission};
    let cancel = filament_exact::Cancel::new();
    let mut meter = filament_exact::Meter::new(crate::AccountingLimits::default().0)
        .with_cancel(cancel.clone());
    let mut storage = 17;
    let bytes = u64::try_from(4 * std::mem::size_of::<Option<Integer>>()).unwrap();
    let mut admission =
        ProbabilityKeyAdmission::new(&mut meter, &mut storage, 17 + bytes - 1, &cancel);
    let error = Zone::universe_with_budget(2, &mut admission, &cancel).unwrap_err();
    assert!(matches!(
        admission.refusal(error),
        ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            ..
        }
    ));
    drop(admission);
    assert_eq!(storage, 17);
    let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, 17 + bytes, &cancel);
    assert_eq!(
        Zone::universe_with_budget(2, &mut admission, &cancel).unwrap(),
        Zone::universe(2)
    );
    drop(admission);
    assert_eq!(
        storage,
        17 + bytes,
        "universe has only its actual cell buffer"
    );

    let large = Integer::from_big(num_bigint::BigInt::from(1_u64) << 200_usize);
    let mut zone = Zone::universe(2);
    zone.constrain(0, 1, &large.neg(), true).unwrap();
    let clocks = [0, 1, 1];
    let expected = zone.reindex(&clocks).unwrap();
    let copy_bytes = expected
        .cells
        .iter()
        .flatten()
        .map(|value| value.copy_footprint().bytes)
        .sum::<usize>()
        + expected.cells.len() * std::mem::size_of::<Option<Integer>>();
    let copy_bytes = u64::try_from(copy_bytes).unwrap();
    let bound = storage + copy_bytes - 1;
    let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
    let error = zone
        .reindex_with_budget(&clocks, &mut admission, &cancel)
        .unwrap_err();
    assert!(matches!(
        admission.refusal(error),
        ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            ..
        }
    ));
    drop(admission);
    assert!(
        storage > 17 + bytes,
        "the failed copy retains its admitted cell buffer prefix"
    );
    let exact = storage + copy_bytes;
    let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, exact, &cancel);
    assert_eq!(
        zone.reindex_with_budget(&clocks, &mut admission, &cancel)
            .unwrap()
            .unwrap(),
        expected
    );
    drop(admission);
    assert_eq!(storage, exact);
    cancel.cancel(filament_exact::CancelCause::Deadline);
    let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, exact, &cancel);
    let error = zone
        .reindex_with_budget(&clocks, &mut admission, &cancel)
        .unwrap_err();
    assert!(matches!(
        admission.refusal(error),
        ProbabilityDocumentError::Cancelled(filament_exact::CancelCause::Deadline)
    ));
    drop(admission);
    assert_eq!(storage, exact);
}

#[trace("FR-204-AC-45")]
#[test]
fn checker_zone_universe_preserves_original_work_and_integer_denials() {
    use crate::{ProbabilityDocumentError, ProbabilityKeyAdmission};
    for work in [true, false] {
        let cancel = filament_exact::Cancel::new();
        let mut limits = crate::AccountingLimits::default().0;
        if work {
            limits.work_units = 0;
        } else {
            limits.integer_bits = 0;
        }
        let mut meter = filament_exact::Meter::new(limits).with_cancel(cancel.clone());
        let mut storage = 29;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, 8_000_000, &cancel);
        let error = Zone::universe_with_budget(2, &mut admission, &cancel).unwrap_err();
        assert!(
            matches!(admission.refusal(error), ProbabilityDocumentError::Accounting(issue)
            if issue.limit_kind == if work { filament_exact::LimitKind::WorkUnits } else { filament_exact::LimitKind::IntegerBits })
        );
        drop(admission);
        assert_eq!(
            storage, 29,
            "original policy denial precedes the cell buffer allocation"
        );
    }
}

/// A strict large bound needs a real native Exact output allocation. The
/// caller's cell-buffer prefix remains consumed when that next request fails.
#[trace("FR-204-AC-45", "FSpec-FR-725-AC-16")]
#[test]
fn checker_zone_closed_hull_preserves_native_denial_and_cancellation() {
    use crate::{ProbabilityDocumentError, ProbabilityDocumentLimit, ProbabilityKeyAdmission};
    let large = Integer::from_big(num_bigint::BigInt::from(1_u64) << 200_usize);
    let mut zone = Zone::universe(2);
    zone.constrain(0, 1, &large.neg(), true).unwrap();
    let original = zone.clone();
    let cancel = filament_exact::Cancel::new();
    let mut meter = filament_exact::Meter::new(crate::AccountingLimits::default().0)
        .with_cancel(cancel.clone());
    let mut storage = 31;
    let buffer = u64::try_from(zone.cells.len() * std::mem::size_of::<Option<Integer>>()).unwrap();
    let bound = storage + buffer;
    let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
    let error = zone
        .nonempty_closed_hull(&mut admission, &cancel)
        .unwrap_err();
    assert!(
        matches!(admission.refusal(error), ProbabilityDocumentError::Limit {
        limit: ProbabilityDocumentLimit::StorageBytes, bound: actual, actual: requested
    } if actual == bound && requested > bound)
    );
    drop(admission);
    assert_eq!(
        storage, bound,
        "the cell buffer is retained before native limb denial"
    );
    assert_eq!(zone, original);
    let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, 8_000_000, &cancel);
    let hull = zone
        .nonempty_closed_hull(&mut admission, &cancel)
        .unwrap()
        .unwrap();
    drop(admission);
    assert!(
        storage > bound + buffer,
        "the strict bound reserves its native result limbs"
    );
    assert_eq!(hull.bound(0, 1).unwrap(), Some((large.neg(), false)));
    let spent = storage;
    cancel.cancel(filament_exact::CancelCause::Deadline);
    let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, spent, &cancel);
    let error = zone
        .nonempty_closed_hull(&mut admission, &cancel)
        .unwrap_err();
    assert!(matches!(
        admission.refusal(error),
        ProbabilityDocumentError::Cancelled(filament_exact::CancelCause::Deadline)
    ));
    drop(admission);
    assert_eq!(storage, spent);
    assert_eq!(zone, original);
}

/// The matrix of `x1 in [0, 2]` and `x2 - x1 <= 3` over the reference clock
/// `x0`, closed by hand: `x2 - x0 <= 5` and `x1 - x2 <= 2` follow from the
/// two given bounds.
fn closed_three_clock_matrix() -> Vec<Option<(Integer, bool)>> {
    let bound = |value: i64| Some((Integer::from(value), false));
    vec![
        bound(0),
        bound(0),
        bound(0),
        bound(2),
        bound(0),
        bound(2),
        bound(5),
        bound(3),
        bound(0),
    ]
}

/// A zone a writer stores as its own matrix is canonical exactly when it is
/// its own shortest-path closure: the hand-closed matrix is, the same matrix
/// with the implied bound `x2 - x0 <= 5` missing or loosened to `9` is not,
/// and neither is a matrix of the wrong cell count.
#[trace("FR-245-AC-14")]
#[test]
fn a_stored_zone_is_canonical_only_when_it_is_its_own_closure() {
    let honest = Zone::<Integer>::from_matrix(3, closed_three_clock_matrix()).expect("3 x 3");
    assert!(honest.is_canonical());
    let stored = |cell: Option<Integer>| {
        let mut zone = honest.clone();
        zone.cells[6] = cell;
        zone
    };
    // `x2 - x0 <= 5` is the cell `(2, 0)`, stored as `2 * 5 + 1`.
    assert_eq!(honest.cells[6], Some(Integer::from(11_i64)));
    assert!(stored(Some(Integer::from(11_i64))).is_canonical());
    assert!(!stored(None).is_canonical());
    assert!(!stored(Some(Integer::from(19_i64))).is_canonical());
    let mut short = honest;
    short.cells.pop();
    assert!(!short.is_canonical());
}

/// The scale and extent of the points the assertion functions below are
/// tried at.
const ASSERTION_SCALE: i64 = 2;
const ASSERTION_TOP: i64 = 6 * ASSERTION_SCALE;

/// The preimage assertion accepts the checker's preimage at every grid point
/// and rejects a preimage one tighter, one looser, or refused.
#[test]
fn the_preimage_assertion_rejects_an_off_by_one_preimage() {
    let mut zone = Zone::universe(3);
    zone.constrain(1, 0, &Integer::from(4_i64), false)
        .expect("x is a clock");
    zone.constrain(2, 0, &Integer::from(2_i64), false)
        .expect("y is a clock");
    let updates = [Update::Carry(2), Update::Reset(1)];
    let carries = [(1, 2)];
    let resets = [(2, Integer::from(1_i64))];
    let exact = zone.preimage_clocks(&carries, &resets);
    let points = grid(3, ASSERTION_TOP);
    let agrees = |result: &Result<Zone, ZoneError>, p: &[i64]| {
        reference::preimage_agrees(&zone, &updates, result, p, ASSERTION_SCALE)
    };
    assert!(points.iter().all(|p| agrees(&exact, p)));

    let shifted = |limit: i64| {
        let mut moved = exact.clone().expect("a valid assignment");
        moved
            .constrain(2, 0, &Integer::from(limit), false)
            .expect("y is a clock");
        Ok(moved)
    };
    assert!(
        points.iter().any(|p| !agrees(&shifted(3), p)),
        "a preimage that is tighter by one must fail the assertion"
    );
    let mut looser = Zone::universe(3);
    looser
        .constrain(2, 0, &Integer::from(5_i64), false)
        .expect("y is a clock");
    assert!(
        points.iter().any(|p| !agrees(&Ok(looser.clone()), p)),
        "a preimage that is looser by one must fail the assertion"
    );
    let refused = Err(ZoneError::ReassignReferenceClock);
    assert!(!agrees(&refused, &points[0]));
}

/// The `from_matrix` assertion accepts the checker's zone and the shape
/// refusal, and rejects a zone built from one bound off by one and an
/// acceptance of a matrix with a missing cell.
#[test]
fn the_from_matrix_assertion_rejects_an_off_by_one_zone() {
    let matrix = |upper: i64| -> Vec<Option<(i64, bool)>> {
        vec![
            Some((0, false)),
            Some((0, false)),
            Some((upper, false)),
            Some((0, false)),
        ]
    };
    let build = |cells: &[Option<(i64, bool)>]| {
        Zone::from_matrix(
            2,
            cells
                .iter()
                .map(|bound| bound.map(|(c, strict)| (Integer::from(c), strict))),
        )
    };
    let points = grid(2, ASSERTION_TOP);
    let exact = matrix(4);
    let agrees = |cells: &[Option<(i64, bool)>], result: &Result<Zone, ZoneError>, p: &[i64]| {
        reference::from_matrix_agrees(2, cells, result, p, ASSERTION_SCALE)
    };
    assert!(points.iter().all(|p| agrees(&exact, &build(&exact), p)));
    assert!(
        points
            .iter()
            .any(|p| !agrees(&exact, &build(&matrix(5)), p)),
        "a zone one looser must fail the assertion"
    );
    assert!(
        points
            .iter()
            .any(|p| !agrees(&exact, &build(&matrix(3)), p)),
        "a zone one tighter must fail the assertion"
    );
    let short = &exact[..3];
    assert_eq!(
        build(short),
        Err(ZoneError::MatrixShape { cells: 3, dim: 2 })
    );
    assert!(agrees(short, &build(short), &points[0]));
    assert!(
        !agrees(short, &build(&exact), &points[0]),
        "accepting a matrix with a missing cell must fail the assertion"
    );
    assert!(!agrees(&exact, &build(short), &points[0]));
}

/// The `bound` assertion accepts the checker's decoding and its range
/// refusal, and rejects a decoded constant or strictness off by one and a
/// refusal naming the wrong clock.
#[test]
fn the_bound_assertion_rejects_an_off_by_one_decoding() {
    let mut zone = Zone::universe(2);
    zone.constrain(1, 0, &Integer::from(4_i64), true)
        .expect("x is a clock");
    let agrees = |i: usize, j: usize, result: &Result<Option<(Integer, bool)>, ZoneError>| {
        reference::bound_agrees(&zone, i, j, result)
    };
    for i in 0..4 {
        for j in 0..4 {
            assert!(agrees(i, j, &zone.bound(i, j)), "({i}, {j})");
        }
    }
    let four = |constant: i64, strict: bool| Ok(Some((Integer::from(constant), strict)));
    assert!(agrees(1, 0, &four(4, true)));
    assert!(!agrees(1, 0, &four(5, true)), "the constant is off by one");
    assert!(!agrees(1, 0, &four(3, true)), "the constant is off by one");
    assert!(!agrees(1, 0, &four(4, false)), "the strictness is flipped");
    assert!(!agrees(1, 0, &Ok(None)), "a bounded cell is not infinite");
    assert!(!agrees(
        1,
        0,
        &Err(ZoneError::ClockOutOfRange { clock: 1, dim: 2 })
    ));
    assert!(agrees(
        2,
        0,
        &Err(ZoneError::ClockOutOfRange { clock: 2, dim: 2 })
    ));
    assert!(!agrees(
        2,
        0,
        &Err(ZoneError::ClockOutOfRange { clock: 3, dim: 2 })
    ));
    assert!(
        !agrees(0, 2, &four(0, false)),
        "an index past the dimension is refused"
    );
    assert!(agrees(
        3,
        2,
        &Err(ZoneError::ClockOutOfRange { clock: 3, dim: 2 })
    ));
}
