// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's zone code against its reference, on seeded random zones:
//! every operation pointwise over a grid, and the aLU test against the
//! simulation's own definition, which the Kani harness's plain-bound
//! transcription does not reach.

use filament_exact::{Cancel, CancelCause};
use fsl_foundation::stop_record::StopCause;
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

use crate::exec_fixture::Root;

use super::reference::{self, RawZone, RefBound, Update};
use super::{Integer, Zone, ZoneError};

fn universe(dim: usize) -> Zone {
    let fixture = FixtureContext::new();
    Zone::universe(dim, &fixture.exec()).expect("a fixture zone fits its bounded context")
}

fn same_zone(left: &Zone, right: &Zone, ctx: &(impl super::Route + ?Sized)) -> bool {
    left.dim() == right.dim()
        && (0..left.dim())
            .all(|i| (0..left.dim()).all(|j| left.bound(i, j, ctx) == right.bound(i, j, ctx)))
}

fn large_power_of_two(ctx: &(impl super::Route + ?Sized), shift: usize) -> Integer {
    let two = fixture_integer_value(2);
    (0..shift).fold(Integer::one(), |value, _| {
        crate::certificate::exact_ops::integer(
            filament_exact::IntegerArithmetic::Multiply(&value, &two),
            ctx,
        )
        .expect("the fixture's exact context admits the power")
    })
}

#[test]
fn reindex_preserves_relations_and_can_split_a_clock_block() {
    let root = FixtureContext::new();
    let ctx = root.exec();
    let mut zone = universe(3);
    zone.constrain(1, 0, &fixture_integer_value(4), false, &ctx)
        .expect("x is a clock");
    zone.constrain(2, 1, &fixture_integer_value(-2), false, &ctx)
        .expect("y is a clock");
    let split = zone.reindex(&[0, 1, 2, 1], &ctx).expect("all clocks exist");
    assert_eq!(split.dim(), 4);
    assert!(
        !split.is_empty(),
        "reindexing must preserve a non-empty zone"
    );
    assert_eq!(
        split.bound(3, 1, &ctx).expect("in range"),
        Some((fixture_integer_value(0), false))
    );
    assert_eq!(
        split.bound(1, 3, &ctx).expect("in range"),
        Some((fixture_integer_value(0), false))
    );
    assert_eq!(
        split.bound(2, 1, &ctx).expect("in range"),
        Some((fixture_integer_value(-2), false))
    );

    let appended = zone.append_zero_clocks(2, &ctx).unwrap();
    assert_eq!(appended.dim(), 5);
    assert_eq!(
        appended.bound(3, 0, &ctx).expect("in range"),
        Some((fixture_integer_value(0), false))
    );
    assert_eq!(
        appended.bound(4, 0, &ctx).expect("in range"),
        Some((fixture_integer_value(0), false))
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
    let root = FixtureContext::new();
    let ctx = root.exec();
    let mut rng = Seeded(0x5eed_0700);
    let mut outcomes = [0_u32; 2];
    for _ in 0..600 {
        let dim = usize::try_from(rng.below(3) + 1).expect("a small dimension");
        let points = grid(dim, TOP);
        let raw = rng.raw(dim, 4);
        let mut zone: Zone = raw.to_zone(&ctx);
        zone.close(&ctx).unwrap();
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
        let mut constrained = zone.copy(&ctx).unwrap();
        constrained
            .constrain(i, j, &fixture_integer_value(i128::from(c)), is_strict, &ctx)
            .expect("indices in range");
        for (p, inside) in points.iter().zip(&in_zone) {
            assert_eq!(
                reference::zone_contains(&constrained, p, S),
                *inside && bound.holds(p[i] - p[j], S),
                "constrain {raw:?} by x{i} - x{j} {bound:?} at {p:?}"
            );
        }

        let mut elapsed = zone.copy(&ctx).unwrap();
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
            let mut reset = zone.copy(&ctx).unwrap();
            reset
                .reset(x, &fixture_integer_value(i128::from(v)), &ctx)
                .expect("a clock");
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
        let mut other: Zone = other_raw.to_zone(&ctx);
        other.close(&ctx).unwrap();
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
            .alu_covered_by(&other, &reference::lu_of::<Integer>(&lower, &upper), &ctx)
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
    let root = FixtureContext::new();
    let ctx = root.exec();
    let mut before = Zone::zero(4, &ctx).unwrap();
    before
        .reset(1, &fixture_integer_value(2), &ctx)
        .expect("x is a clock");
    before
        .reset(2, &fixture_integer_value(7), &ctx)
        .expect("y is a clock");
    before
        .reset(3, &fixture_integer_value(9), &ctx)
        .expect("z is a clock");

    let carries = [(1, 2)];
    let resets = [(2, fixture_integer_value(5))];
    let mut after = before.copy(&ctx).unwrap();
    after
        .assign_clocks(&carries, &resets, &ctx)
        .expect("valid model clock updates");
    assert_eq!(
        after.bound(1, 0, &ctx),
        Ok(Some((fixture_integer_value(7), false)))
    );
    assert_eq!(
        after.bound(0, 1, &ctx),
        Ok(Some((fixture_integer_value(-7), false)))
    );
    assert_eq!(
        after.bound(2, 0, &ctx),
        Ok(Some((fixture_integer_value(5), false)))
    );
    assert_eq!(
        after.bound(0, 2, &ctx),
        Ok(Some((fixture_integer_value(-5), false)))
    );
    assert_eq!(
        after.bound(3, 0, &ctx),
        Ok(Some((fixture_integer_value(9), false)))
    );

    let mut target = Zone::zero(4, &ctx).unwrap();
    target
        .reset(1, &fixture_integer_value(7), &ctx)
        .expect("x is a clock");
    target
        .reset(2, &fixture_integer_value(5), &ctx)
        .expect("y is a clock");
    target
        .reset(3, &fixture_integer_value(9), &ctx)
        .expect("z is a clock");
    let predecessors = target
        .preimage_clocks(&carries, &resets, &ctx)
        .expect("valid model clock updates");
    assert!(predecessors.includes(&before).expect("matching dimensions"));
}

#[trace("TC-685", "FR-230-AC-20")]
#[test]
fn a_carried_place_can_copy_one_pre_clock_to_two_post_places() {
    let root = FixtureContext::new();
    let ctx = root.exec();
    let mut before = Zone::zero(3, &ctx).unwrap();
    before
        .reset(1, &fixture_integer_value(4), &ctx)
        .expect("x is a clock");
    let mut after = before;
    after
        .assign_clocks(&[(2, 1)], &[], &ctx)
        .expect("valid model clock update");
    assert_eq!(
        after.bound(1, 2, &ctx),
        Ok(Some((fixture_integer_value(0), false)))
    );
    assert_eq!(
        after.bound(2, 1, &ctx),
        Ok(Some((fixture_integer_value(0), false)))
    );
}

/// Operations naming a clock outside the zone, the reference clock as a
/// reset target or zones of different shapes refuse.
#[trace("TC-700", "FR-245-AC-4")]
#[test]
fn tc_700_checker_zone_refuses_out_of_shape_operations() {
    let root = FixtureContext::new();
    let ctx = root.exec();
    let mut zone = Zone::zero(2, &ctx).unwrap();
    assert_eq!(
        zone.constrain(2, 0, &Integer::one(), false, &ctx),
        Err(ZoneError::ClockOutOfRange { clock: 2, dim: 2 })
    );
    assert_eq!(
        zone.reset(0, &Integer::one(), &ctx),
        Err(ZoneError::ResetReferenceClock)
    );
    assert_eq!(
        zone.includes(&Zone::zero(3, &ctx).unwrap()),
        Err(ZoneError::DimensionMismatch { left: 2, right: 3 })
    );
    assert_eq!(
        zone.alu_covered_by(
            &Zone::zero(2, &ctx).unwrap(),
            &reference::lu_of::<Integer>(&[], &[]),
            &ctx,
        ),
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
    let root = FixtureContext::new();
    let ctx = root.exec();
    let point = |values: &[i64]| {
        let mut zone = Zone::<Integer>::zero(values.len() + 1, &ctx).unwrap();
        for (clock, value) in values.iter().enumerate() {
            zone.reset(clock + 1, &fixture_integer_value(i128::from(*value)), &ctx)
                .expect("a clock");
        }
        zone
    };
    let mut seen: Vec<Zone> = Vec::new();
    for value in 0..10 {
        let mut zone = point(&[value]);
        zone.extrapolate(&[Some(fixture_integer_value(2))], &ctx)
            .expect("one constant per clock");
        if !seen.iter().any(|old| {
            (0..zone.dim())
                .all(|i| (0..zone.dim()).all(|j| old.bound(i, j, &ctx) == zone.bound(i, j, &ctx)))
        }) {
            seen.push(zone);
        }
    }
    assert_eq!(seen.len(), 4);
    let above = seen.last().expect("a zone");
    assert_eq!(above.bound(1, 0, &ctx), Ok(None));
    assert_eq!(
        above.bound(0, 1, &ctx),
        Ok(Some((fixture_integer_value(-2), true)))
    );

    let mut two = point(&[5, 1]);
    two.extrapolate(
        &[
            Some(fixture_integer_value(2)),
            Some(fixture_integer_value(2)),
        ],
        &ctx,
    )
    .expect("one constant per clock");
    assert_eq!(
        two.bound(0, 1, &ctx),
        Ok(Some((fixture_integer_value(-3), true)))
    );
    assert_eq!(
        two.bound(2, 1, &ctx),
        Ok(Some((fixture_integer_value(-2), true)))
    );
    assert_eq!(two.bound(1, 0, &ctx), Ok(None));
    assert_eq!(two.bound(1, 2, &ctx), Ok(None));
    assert_eq!(
        two.bound(2, 0, &ctx),
        Ok(Some((fixture_integer_value(1), false)))
    );
    assert_eq!(
        two.bound(0, 2, &ctx),
        Ok(Some((fixture_integer_value(-1), false)))
    );
    assert_eq!(
        two.extrapolate(&[None], &ctx),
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
    let root = FixtureContext::new();
    let ctx = root.exec();
    let mut rng = Seeded(0x5eed_0692);
    for _ in 0..600 {
        let dim = usize::try_from(rng.below(3) + 1).expect("a small dimension");
        let points = grid(dim, 10 * S);
        let raw = rng.raw(dim, 4);
        let mut zone: Zone = raw.to_zone(&ctx);
        zone.close(&ctx).unwrap();
        let before: Vec<bool> = points
            .iter()
            .map(|p| reference::zone_contains(&zone, p, S))
            .collect();
        let max: Vec<Option<i64>> = (1..dim)
            .map(|_| (rng.below(3) > 0).then(|| rng.constant(4).abs()))
            .collect();
        let expected = reference::extrapolate(&reference::raw_of(&zone), &max);
        let mut extrapolated = zone.copy(&ctx).unwrap();
        extrapolated
            .extrapolate(
                &max.iter().map(|m| m.map(Integer::from)).collect::<Vec<_>>(),
                &ctx,
            )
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
        let mut closed = extrapolated.copy(&ctx).unwrap();
        closed.close(&ctx).unwrap();
        assert!(
            same_zone(&closed, &extrapolated, &ctx),
            "canonical after {max:?}"
        );
    }
}

/// `free` agrees with the reference's elimination of the clock on 300
/// seeded zones, and leaves the zone canonical. Part of FR-245's checker
/// (TC-700), which recomputes predecessors with it.
#[trace("TC-700")]
#[test]
fn free_agrees_with_the_reference_on_a_grid() {
    const S: i64 = 3;
    let root = FixtureContext::new();
    let ctx = root.exec();
    let mut rng = Seeded(0x5eed_f7ee);
    for _ in 0..300 {
        let dim = usize::try_from(rng.below(2) + 2).expect("a small dimension");
        let points = grid(dim, 6 * S);
        let raw = rng.raw(dim, 4);
        let mut zone: Zone = raw.to_zone(&ctx);
        zone.close(&ctx).unwrap();
        let x = 1 + rng.below(dim as u64 - 1) as usize;
        let mut freed = zone.copy(&ctx).unwrap();
        freed.free(x, &ctx).expect("a clock");
        let expected = raw.free_constraints(x);
        for p in &points {
            assert_eq!(
                reference::zone_contains(&freed, p, S),
                !zone.is_empty() && reference::constraints_hold(expected.clone(), p, S),
                "free x{x} of {raw:?} at {p:?}"
            );
        }
        let mut closed = freed.copy(&ctx).unwrap();
        closed.close(&ctx).unwrap();
        assert!(same_zone(&closed, &freed, &ctx));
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
    let root = FixtureContext::new();
    let ctx = root.exec();
    let mut rng = Seeded(0x5eed_0245);
    for _ in 0..300 {
        let dim = usize::try_from(rng.below(3) + 1).expect("a small dimension");
        let points = grid(dim, 6 * S);
        let raw = rng.raw(dim, 4);
        let mut zone: Zone = raw.to_zone(&ctx);
        zone.close(&ctx).unwrap();
        let mut down = zone.copy(&ctx).unwrap();
        down.down(&ctx).unwrap();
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
        let mut other: Zone = other_raw.to_zone(&ctx);
        other.close(&ctx).unwrap();
        let pieces = zone.minus(&other, &ctx).expect("equal dimensions");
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
                let ctx = &ctx;
                (0..dim).map(move |j| zone.bound(i, j, ctx).expect("in range"))
            }),
            &ctx,
        )
        .expect("a square matrix");
        assert!(same_zone(&read, &zone, &ctx));
    }
    assert_eq!(
        Zone::<Integer>::from_matrix(2, [None], &ctx),
        Err(ZoneError::MatrixShape { cells: 1, dim: 2 })
    );
}

fn stopped_by(error: &fsl_eval::simulation::model::ModelKeyError, cause: StopCause) -> bool {
    matches!(error, fsl_eval::simulation::model::ModelKeyError::Stopped(stop)
    if matches!((cause, stop),
        (StopCause::StorageLimit, filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { .. }))
            | (StopCause::Deadline, filament_exact::Stop::Cancelled { cause: CancelCause::Deadline })
            | (StopCause::ValueLimit, filament_exact::Stop::ValueLimit { .. })
    ))
}

/// A large stored bound copies exactly; a byte bound or a deadline stops the
/// copy as a stop and leaves the original matrix untouched.
#[trace("FR-204-AC-45")]
#[test]
fn checker_zone_copy_stops_on_a_byte_bound_and_a_deadline() {
    let root = FixtureContext::new();
    let ctx = root.exec();
    let mut zone = universe(2);
    let large = large_power_of_two(&ctx, 130);
    zone.cells[2] = Some(large);
    let original = zone.copy(&ctx).unwrap();
    let starved = Root::new().with_retained_bytes(1);
    let starved = starved.ctx();
    let error = zone.clone_with_budget(&starved).unwrap_err();
    assert!(stopped_by(&error, StopCause::StorageLimit), "{error:?}");
    assert!(
        same_zone(&zone, &original, &ctx),
        "a denied copy never mutates the original matrix"
    );
    let cancel = Cancel::new();
    let root = FixtureContext::new().with_cancel(cancel.clone());
    let exec = root.exec();
    assert!(same_zone(
        &zone.clone_with_budget(&exec).unwrap(),
        &original,
        &ctx
    ));
    cancel.cancel(CancelCause::Deadline);
    let error = zone.clone_with_budget(&exec).unwrap_err();
    assert!(stopped_by(&error, StopCause::Deadline), "{error:?}");
}

/// The existing independently closed matrix reader is the oracle for forgetting
/// strictness, including empty cells whose relaxed atoms alone would be feasible.
#[trace("FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn checker_zone_closed_hull_matches_independent_matrix_closure() {
    let root = FixtureContext::new();
    let exec = root.exec();
    let mut rng = Seeded(0x0007_25c1_05ed);
    let mut nonempty = 0;
    for _ in 0..400 {
        let dim = usize::try_from(rng.below(3) + 1).unwrap();
        let mut zone: Zone = rng.raw(dim, 4).to_zone(&exec);
        zone.close(&exec).unwrap();
        let actual = zone.nonempty_closed_hull(&exec).unwrap();
        if zone.is_empty() {
            assert_eq!(actual, None);
            continue;
        }
        nonempty += 1;
        let bounds = (0..dim).flat_map(|left| {
            let zone = &zone;
            let exec = &exec;
            (0..dim).map(move |right| {
                zone.bound(left, right, exec)
                    .unwrap()
                    .map(|(value, _)| (value, false))
            })
        });
        let expected = Zone::from_matrix(dim, bounds, &exec).unwrap();
        let actual = actual.unwrap();
        assert!(
            same_zone(&actual, &expected, &exec),
            "forgetting strictness preserves canonical triangle bounds"
        );
        let mut closed_again = actual.copy(&exec).unwrap();
        closed_again.close(&exec).unwrap();
        assert!(same_zone(&actual, &closed_again, &exec));
    }
    assert!(nonempty > 0);
    let mut strict = universe(2);
    strict
        .constrain(1, 0, &fixture_integer_value(2), true, &exec)
        .unwrap();
    strict
        .constrain(0, 1, &fixture_integer_value(-1), true, &exec)
        .unwrap();
    let hull = strict.nonempty_closed_hull(&exec).unwrap().unwrap();
    for boundary in [1, 2] {
        assert!(!reference::zone_contains(&strict, &[0, boundary], 1));
        assert!(reference::zone_contains(&hull, &[0, boundary], 1));
    }
}

#[trace("FR-204-AC-45", "FSpec-FR-725-AC-16")]
#[test]
fn checker_zone_universe_and_reindex_stop_on_a_byte_bound_and_a_deadline() {
    let root = FixtureContext::new();
    let exec = root.exec();
    assert!(same_zone(
        &Zone::universe_with_budget(2, &exec).unwrap(),
        &universe(2),
        &exec
    ));
    let starved = Root::new().with_retained_bytes(1);
    let starved = starved.ctx();
    let error = Zone::universe_with_budget(2, &starved).unwrap_err();
    assert!(stopped_by(&error, StopCause::StorageLimit), "{error:?}");

    let large = large_power_of_two(&exec, 200);
    let mut zone = universe(2);
    let negative = crate::certificate::exact_ops::integer(
        filament_exact::IntegerArithmetic::Negate(&large),
        &exec,
    )
    .unwrap();
    zone.constrain(0, 1, &negative, true, &exec).unwrap();
    let clocks = [0, 1, 1];
    let expected = zone.reindex(&clocks, &exec).unwrap();
    assert!(same_zone(
        &zone.reindex_with_budget(&clocks, &exec).unwrap().unwrap(),
        &expected,
        &exec
    ));
    let error = zone.reindex_with_budget(&clocks, &starved).unwrap_err();
    assert!(stopped_by(&error, StopCause::StorageLimit), "{error:?}");

    let cancel = Cancel::new();
    let root = FixtureContext::new().with_cancel(cancel.clone());
    let exec = root.exec();
    cancel.cancel(CancelCause::Deadline);
    let error = zone.reindex_with_budget(&clocks, &exec).unwrap_err();
    assert!(stopped_by(&error, StopCause::Deadline), "{error:?}");
}

#[trace("FR-204-AC-45")]
#[test]
fn checker_zone_universe_stops_on_an_integer_value_limit() {
    let limits = filament_exact::ValueLimits {
        integer_bits: 0,
        ..crate::exec_fixture::LIMITS
    };
    let root = FixtureContext::new().with_limits(limits);
    let exec = root.exec();
    let error = Zone::universe_with_budget(2, &exec).unwrap_err();
    assert!(stopped_by(&error, StopCause::ValueLimit), "{error:?}");
}

/// A strict large bound needs a real native Exact output allocation; a byte
/// bound or a deadline stops the hull as a stop and leaves the zone untouched.
#[trace("FR-204-AC-45", "FSpec-FR-725-AC-16")]
#[test]
fn checker_zone_closed_hull_stops_on_a_byte_bound_and_a_deadline() {
    let root = FixtureContext::new();
    let ctx = root.exec();
    let large = large_power_of_two(&ctx, 200);
    let mut zone = universe(2);
    let negative = crate::certificate::exact_ops::integer(
        filament_exact::IntegerArithmetic::Negate(&large),
        &ctx,
    )
    .unwrap();
    zone.constrain(0, 1, &negative, true, &ctx).unwrap();
    let original = zone.copy(&ctx).unwrap();
    let starved = Root::new().with_retained_bytes(1);
    let starved = starved.ctx();
    let error = zone.nonempty_closed_hull(&starved).unwrap_err();
    assert!(stopped_by(&error, StopCause::StorageLimit), "{error:?}");
    assert!(same_zone(&zone, &original, &ctx));
    let cancel = Cancel::new();
    let root = FixtureContext::new().with_cancel(cancel.clone());
    let exec = root.exec();
    let hull = zone.nonempty_closed_hull(&exec).unwrap().unwrap();
    let negative = crate::certificate::exact_ops::integer(
        filament_exact::IntegerArithmetic::Negate(&large),
        &exec,
    )
    .unwrap();
    assert_eq!(hull.bound(0, 1, &exec).unwrap(), Some((negative, false)));
    cancel.cancel(CancelCause::Deadline);
    let error = zone.nonempty_closed_hull(&exec).unwrap_err();
    assert!(stopped_by(&error, StopCause::Deadline), "{error:?}");
    assert!(same_zone(&zone, &original, &exec));
}

/// The matrix of `x1 in [0, 2]` and `x2 - x1 <= 3` over the reference clock
/// `x0`, closed by hand: `x2 - x0 <= 5` and `x1 - x2 <= 2` follow from the
/// two given bounds.
fn closed_three_clock_matrix() -> Vec<Option<(Integer, bool)>> {
    let bound = |value: i64| Some((fixture_integer_value(i128::from(value)), false));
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
    let root = FixtureContext::new();
    let ctx = root.exec();
    let honest = Zone::<Integer>::from_matrix(3, closed_three_clock_matrix(), &ctx).expect("3 x 3");
    assert!(honest.is_canonical(&ctx).unwrap());
    let stored = |cell: Option<Integer>| {
        let mut zone = honest.copy(&ctx).unwrap();
        zone.cells[6] = cell;
        zone
    };
    // `x2 - x0 <= 5` is the cell `(2, 0)`, stored as `2 * 5 + 1`.
    assert_eq!(honest.cells[6], Some(fixture_integer_value(11)));
    assert!(stored(Some(fixture_integer_value(11)))
        .is_canonical(&ctx)
        .unwrap());
    assert!(!stored(None).is_canonical(&ctx).unwrap());
    assert!(!stored(Some(fixture_integer_value(19)))
        .is_canonical(&ctx)
        .unwrap());
    let mut short = honest;
    short.cells.pop();
    assert!(!short.is_canonical(&ctx).unwrap());
}

/// The scale and extent of the points the assertion functions below are
/// tried at.
const ASSERTION_SCALE: i64 = 2;
const ASSERTION_TOP: i64 = 6 * ASSERTION_SCALE;

/// The preimage assertion accepts the checker's preimage at every grid point
/// and rejects a preimage one tighter, one looser, or refused.
#[test]
fn the_preimage_assertion_rejects_an_off_by_one_preimage() {
    let root = FixtureContext::new();
    let ctx = root.exec();
    let mut zone = universe(3);
    zone.constrain(1, 0, &fixture_integer_value(4), false, &ctx)
        .expect("x is a clock");
    zone.constrain(2, 0, &fixture_integer_value(2), false, &ctx)
        .expect("y is a clock");
    let updates = [Update::Carry(2), Update::Reset(1)];
    let carries = [(1, 2)];
    let resets = [(2, fixture_integer_value(1))];
    let exact = zone.preimage_clocks(&carries, &resets, &ctx);
    let points = grid(3, ASSERTION_TOP);
    let agrees = |result: &Result<Zone, ZoneError>, p: &[i64]| {
        reference::preimage_agrees(&zone, &updates, result, p, ASSERTION_SCALE)
    };
    assert!(points.iter().all(|p| agrees(&exact, p)));

    let shifted = |limit: i64| {
        let mut moved = exact.as_ref().unwrap().copy(&ctx).unwrap();
        moved
            .constrain(2, 0, &fixture_integer_value(i128::from(limit)), false, &ctx)
            .expect("y is a clock");
        Ok(moved)
    };
    assert!(
        points.iter().any(|p| !agrees(&shifted(3), p)),
        "a preimage that is tighter by one must fail the assertion"
    );
    let mut looser = universe(3);
    looser
        .constrain(2, 0, &fixture_integer_value(5), false, &ctx)
        .expect("y is a clock");
    let looser = looser.copy(&ctx);
    assert!(
        points.iter().any(|p| !agrees(&looser, p)),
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
    let root = FixtureContext::new();
    let ctx = root.exec();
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
            cells.iter().map(|bound| {
                bound.map(|(c, strict)| (fixture_integer_value(i128::from(c)), strict))
            }),
            &ctx,
        )
    };
    let points = grid(2, ASSERTION_TOP);
    let exact = matrix(4);
    let agrees = |cells: &[Option<(i64, bool)>], result: &Result<Zone, ZoneError>, p: &[i64]| {
        reference::from_matrix_agrees(2, cells, result, p, ASSERTION_SCALE, &ctx)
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
    let root = FixtureContext::new();
    let ctx = root.exec();
    let mut zone = universe(2);
    zone.constrain(1, 0, &fixture_integer_value(4), true, &ctx)
        .expect("x is a clock");
    let agrees = |i: usize, j: usize, result: &Result<Option<(Integer, bool)>, ZoneError>| {
        reference::bound_agrees(&zone, i, j, result)
    };
    for i in 0..4 {
        for j in 0..4 {
            assert!(agrees(i, j, &zone.bound(i, j, &ctx)), "({i}, {j})");
        }
    }
    let four = |constant: i64, strict: bool| {
        Ok(Some((fixture_integer_value(i128::from(constant)), strict)))
    };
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
