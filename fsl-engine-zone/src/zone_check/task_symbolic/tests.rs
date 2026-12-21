// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ownership and exact boundaries of task-region intersections.

use super::*;
use fsl_eval::context::EvalContext;
use ix_trace_rs::trace;

fn cut(i: usize, j: usize, value: i64, strict: bool) -> Cut {
    (i, j, BigInt::from(value), strict)
}

#[trace("FR-238-AC-2", "FR-249-AC-8")]
#[test]
fn implied_sibling_cuts_borrow_even_an_owned_parent() {
    let parent: Cow<'_, Dbm> = Cow::Owned(Dbm::zero(2));
    let (region, meet) = narrowed_views(parent.as_ref(), parent.as_ref(), &[cut(1, 0, 3, false)])
        .expect("valid cut")
        .expect("nonempty");
    assert!(matches!(region, Cow::Borrowed(_)));
    assert!(matches!(meet, Cow::Borrowed(_)));
    assert!(std::ptr::eq(region.as_ref(), parent.as_ref()));
    assert!(std::ptr::eq(meet.as_ref(), parent.as_ref()));
    assert!(
        narrowed_views(parent.as_ref(), parent.as_ref(), &[cut(0, 1, 0, true)])
            .expect("valid strict cut")
            .is_none()
    );
    assert_eq!(parent.as_ref(), &Dbm::zero(2));
}

#[trace("FR-238-AC-2", "FR-249-AC-8")]
#[test]
fn tightening_siblings_own_distinct_matrices_and_keep_their_parent() {
    let parent: Cow<'_, Dbm> = Cow::Owned(Dbm::universe(2));
    let original = parent.as_ref().clone();
    let point = |value| {
        narrowed_views(
            parent.as_ref(),
            parent.as_ref(),
            &[cut(1, 0, value, false), cut(0, 1, -value, false)],
        )
        .expect("valid whole-clock class")
        .expect("nonempty")
    };
    let (one, meet_one) = point(1);
    let (two, meet_two) = point(2);
    assert!(matches!(one, Cow::Owned(_)));
    assert!(matches!(meet_one, Cow::Owned(_)));
    for (value, region, meet) in [(1, &one, &meet_one), (2, &two, &meet_two)] {
        assert_eq!(region.as_ref(), meet.as_ref());
        assert_eq!(region.bound(1, 0), Ok(&Bound::le(BigInt::from(value))));
        assert_eq!(region.bound(0, 1), Ok(&Bound::le(BigInt::from(-value))));
    }
    let (child, _) = narrowed_views(one.as_ref(), meet_one.as_ref(), &[cut(1, 0, 3, false)])
        .expect("implied child")
        .expect("nonempty");
    assert!(matches!(child, Cow::Borrowed(_)));
    assert!(std::ptr::eq(child.as_ref(), one.as_ref()));
    assert_eq!(parent.as_ref(), &original);
}

#[trace("FR-238-AC-2", "FR-238-AC-4")]
#[test]
fn saturated_and_strict_diagonal_meets_keep_their_correlations() {
    let region = Dbm::universe(3);
    let mut correlated = Dbm::zero(3);
    correlated.up();
    let (saturated, meet) = narrowed_views(
        &region,
        &correlated,
        &[cut(0, 1, -2, true), cut(0, 2, -2, true)],
    )
    .expect("valid saturated classes")
    .expect("nonempty");
    assert_eq!(saturated.bound(1, 2), Ok(&Bound::Infinite));
    assert_eq!(meet.bound(1, 2), Ok(&Bound::le(BigInt::zero())));
    assert_eq!(meet.bound(2, 1), Ok(&Bound::le(BigInt::zero())));
    assert!(
        narrowed_views(saturated.as_ref(), meet.as_ref(), &[cut(1, 2, 0, true)])
            .expect("strict diagonal")
            .is_none()
    );
    let (equal, _) = narrowed_views(
        saturated.as_ref(),
        meet.as_ref(),
        &[cut(1, 2, 0, false), cut(2, 1, 0, false)],
    )
    .expect("equal fractional parts")
    .expect("equality remains admitted");
    assert_eq!(equal.bound(1, 2), Ok(&Bound::le(BigInt::zero())));
}

#[trace("FR-238-AC-2")]
#[test]
fn empty_and_invalid_cut_controls_keep_the_existing_order() {
    let universe = Dbm::universe(2);
    let mut empty = universe.clone();
    empty
        .constrain(1, 0, Bound::lt(BigInt::zero()))
        .expect("valid empty cut");
    assert!(matches!(
        narrowed_views(&empty, &empty, &[cut(2, 0, 0, false)]),
        Err(super::super::dbm::DbmError::ClockOutOfRange { clock: 2, dim: 2 })
    ));
    assert!(narrowed_views(&universe, &empty, &[cut(1, 0, 3, false)])
        .expect("already empty meet")
        .is_none());
    let (region, meet) = narrowed_views(&empty, &universe, &[cut(0, 1, 0, false)])
        .expect("valid cut outside the subset invariant")
        .expect("an empty region alone does not prune");
    assert!(region.is_empty());
    assert!(!meet.is_empty());
    assert!(narrowed_views(
        &universe,
        &universe,
        &[cut(1, 0, 1, false), cut(0, 1, -2, false)],
    )
    .expect("sequential contradiction")
    .is_none());
    let (region, meet) = narrowed_views(&empty, &empty, &[])
        .expect("no cuts")
        .expect("no cut probes emptiness");
    assert!(region.is_empty() && meet.is_empty());
}

/// The recursive region walk [`RegionWalk::regions`] replaces, kept as the
/// oracle it is compared with.
impl RegionWalk<'_, '_, '_> {
    fn regions_recursive(&self, zone: &Dbm) -> Done<Vec<Dbm>> {
        let mut out = Vec::new();
        if zone.is_empty() {
            return Ok(out);
        }
        self.walk_clock(
            1,
            Cow::Owned(Dbm::universe(self.dim)),
            Cow::Borrowed(zone),
            &mut Vec::new(),
            &mut out,
        )?;
        Ok(out)
    }

    fn walk_clock(
        &self,
        clock: usize,
        region: Cow<'_, Dbm>,
        meet: Cow<'_, Dbm>,
        places: &mut Vec<Place>,
        out: &mut Vec<Dbm>,
    ) -> Done<()> {
        if clock == self.dim {
            return self.walk_fractions(places, region, meet, out);
        }
        let ceiling = self.ceilings[clock - 1].clone();
        let lowest = match meet.bound(0, clock)? {
            Bound::Finite { value, .. } if -value > BigInt::zero() => -value,
            _ => BigInt::zero(),
        };
        let highest = match meet.bound(clock, 0)? {
            Bound::Finite { value, .. } => Some(value.clone()),
            Bound::Infinite => None,
        };
        let mut k = if lowest < ceiling {
            lowest
        } else {
            ceiling.clone()
        };
        loop {
            let whole = [(clock, 0, k.clone(), false), (0, clock, -k.clone(), false)];
            if let Some((r, m)) = self.narrow(&region, &meet, &whole)? {
                places.push(Place::Whole);
                self.walk_clock(clock + 1, r, m, places, out)?;
                places.pop();
            }
            if k >= ceiling {
                let above = [(0, clock, -ceiling.clone(), true)];
                if let Some((r, m)) = self.narrow(&region, &meet, &above)? {
                    places.push(Place::Saturated);
                    self.walk_clock(clock + 1, r, m, places, out)?;
                    places.pop();
                }
                return Ok(());
            }
            let upper = &k + BigInt::one();
            let open = [
                (0, clock, -k.clone(), true),
                (clock, 0, upper.clone(), true),
            ];
            if let Some((r, m)) = self.narrow(&region, &meet, &open)? {
                places.push(Place::Open(k.clone()));
                self.walk_clock(clock + 1, r, m, places, out)?;
                places.pop();
            }
            if highest.as_ref().is_some_and(|top| k >= *top) {
                return Ok(());
            }
            k = upper;
        }
    }

    fn walk_fractions(
        &self,
        places: &[Place],
        region: Cow<'_, Dbm>,
        meet: Cow<'_, Dbm>,
        out: &mut Vec<Dbm>,
    ) -> Done<()> {
        let open: Vec<(usize, &BigInt)> = places
            .iter()
            .enumerate()
            .filter_map(|(k, place)| match place {
                Place::Open(base) => Some((k + 1, base)),
                _ => None,
            })
            .collect();
        let mut pairs = Vec::new();
        for (position, &(a, base_a)) in open.iter().enumerate() {
            for &(b, base_b) in &open[position + 1..] {
                pairs.push((a, b, base_a - base_b));
            }
        }
        self.walk_pairs(&pairs, region, meet, out)
    }

    fn walk_pairs(
        &self,
        pairs: &[(usize, usize, BigInt)],
        region: Cow<'_, Dbm>,
        meet: Cow<'_, Dbm>,
        out: &mut Vec<Dbm>,
    ) -> Done<()> {
        let Some(((a, b, gap), rest)) = pairs.split_first() else {
            return self.walk_diagonals(0, region, meet, out);
        };
        let minus = -gap.clone();
        let orders: [Vec<Cut>; 3] = [
            vec![(*a, *b, gap.clone(), true)],
            vec![(*a, *b, gap.clone(), false), (*b, *a, minus.clone(), false)],
            vec![(*b, *a, minus, true)],
        ];
        for cuts in orders {
            if let Some((r, m)) = self.narrow(&region, &meet, &cuts)? {
                self.walk_pairs(rest, r, m, out)?;
            }
        }
        Ok(())
    }

    fn walk_diagonals(
        &self,
        index: usize,
        region: Cow<'_, Dbm>,
        meet: Cow<'_, Dbm>,
        out: &mut Vec<Dbm>,
    ) -> Done<()> {
        let Some(diagonal) = self.diagonals.get(index) else {
            out.push(region.into_owned());
            return Ok(());
        };
        let truths: [Vec<Cut>; 2] = [
            vec![(
                diagonal.left,
                diagonal.right,
                diagonal.value.clone(),
                diagonal.strict,
            )],
            vec![(
                diagonal.right,
                diagonal.left,
                -diagonal.value.clone(),
                !diagonal.strict,
            )],
        ];
        for cuts in truths {
            if let Some((r, m)) = self.narrow(&region, &meet, &cuts)? {
                self.walk_diagonals(index + 1, r, m, out)?;
            }
        }
        Ok(())
    }
}

/// A ledger over `ctx` whose `zone_check.max_check_work` is `work`.
fn ledger<'e, 'b>(ctx: &'e mut EvalContext<'b>, work: u64) -> Ledger<'e, 'b> {
    Ledger::new(
        ctx,
        ZoneCheckLimits {
            max_check_work: Some(work),
            ..ZoneCheckLimits::default()
        },
    )
}

/// The walk's result in a comparable form.
#[derive(Debug, Eq, PartialEq)]
enum OutcomeFailure {
    Stopped {
        cause: fsl_foundation::stop_record::StopCause,
        setting: Option<&'static str>,
        bound: Option<u64>,
    },
    Other(String),
}

fn outcome(result: Done<Vec<Dbm>>) -> Result<Vec<Dbm>, OutcomeFailure> {
    result.map_err(|failure| match failure {
        Failure::Stop(SymbolicStop::Stopped(record)) => OutcomeFailure::Stopped {
            cause: record.cause,
            setting: record.setting,
            bound: record.bound,
        },
        Failure::Stop(other) => OutcomeFailure::Other(format!("{other:?}")),
        Failure::Rescale(Rescale(denominator)) => {
            OutcomeFailure::Other(format!("rescale {denominator}"))
        }
    })
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
    }

    fn int(&mut self, low: i64, high: i64) -> BigInt {
        let span = usize::try_from(high - low + 1).expect("span fits");
        BigInt::from(low + i64::try_from(self.below(span)).expect("fits"))
    }
}

const SMALL_STACK: usize = 512 * 1024;
const DEPTH: usize = 100_000;

fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(run)
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

/// The heap-stack region walk equals the recursive one on random zones,
/// ceilings and diagonals: the same regions in the same order, the same
/// work charged, and the same budget stop at the same charge when the work
/// bound is short.
#[trace("FR-249-AC-8", "TC-902")]
#[test]
fn the_region_walk_matches_the_recursive_walk() {
    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    let mut stopped = 0;
    let mut regions = 0;
    for _ in 0..1500 {
        let clocks = 1 + rng.below(3);
        let dim = clocks + 1;
        let ceilings: Vec<BigInt> = (0..clocks).map(|_| rng.int(0, 2)).collect();
        let diagonals: Vec<Diagonal> = (0..rng.below(3))
            .map(|_| {
                let left = 1 + rng.below(clocks);
                let right = 1 + rng.below(clocks);
                Diagonal {
                    left,
                    right,
                    value: rng.int(-2, 2),
                    strict: rng.below(2) == 0,
                }
            })
            .collect();
        let mut zone = Dbm::zero(dim);
        if rng.below(2) == 0 {
            zone.up();
        }
        for _ in 0..rng.below(3) {
            let i = rng.below(dim);
            let j = rng.below(dim);
            if i != j {
                let value = rng.int(-3, 3);
                let bound = if rng.below(2) == 0 {
                    Bound::lt(value)
                } else {
                    Bound::le(value)
                };
                zone.constrain(i, j, bound).expect("in range");
            }
        }
        let work = if rng.below(4) == 0 {
            u64::try_from(rng.below(12)).expect("fits")
        } else {
            u64::MAX
        };
        let bounds = crate::zone_check::test_exec::bounds(filament_exact::Cancel::new());
        let mut expected_ctx = crate::zone_check::test_exec::context(&bounds);
        let mut actual_ctx = crate::zone_check::test_exec::context(&bounds);
        let (expected_ledger, actual_ledger) = (
            ledger(&mut expected_ctx, work),
            ledger(&mut actual_ctx, work),
        );
        let expected = outcome(
            RegionWalk {
                ledger: &expected_ledger,
                dim,
                ceilings: &ceilings,
                diagonals: &diagonals,
            }
            .regions_recursive(&zone),
        );
        let actual = outcome(
            RegionWalk {
                ledger: &actual_ledger,
                dim,
                ceilings: &ceilings,
                diagonals: &diagonals,
            }
            .regions(&zone),
        );
        assert_eq!(actual, expected);
        assert_eq!(actual_ledger.work(), expected_ledger.work());
        stopped += usize::from(expected.is_err());
        regions += expected.map_or(0, |found| found.len());
    }
    assert!(
        stopped > 50,
        "the generator exercises budget stops: {stopped}"
    );
    assert!(regions > 1000, "the generator finds regions: {regions}");
}

// Public route (QSL-4039, FR-356-AC-9): `explore_task_symbolic` reaches
// `RegionWalk::regions` with one level per declared diagonal, and an EDF task
// set declares two diagonals for each pair of tasks' deadline clocks (8 tasks:
// 224 diagonals; 9: 288). No public input reaches a depth that overflows the
// recursive body, so this route has no public-entry deep test:
//   * the recursive oracle `regions_recursive` overflows 512 KiB at between
//     250 diagonals (passes) and 300 (overflows) in the debug profile, about
//     1.9 KiB a frame, so a source needs 9 tasks or more;
//   * the refinement is exponential in the diagonals that cut a zone: with
//     EDF sets of 3, 4, 5 and 6 tasks (24 to 120 diagonals, periods 1,000 ms
//     and up, 1 ms of work each) `explore_task_symbolic` did not finish in
//     120 s each, so a 9-task set is out of reach by orders of magnitude.
// The in-module test below drives the walk at the depth the public inputs
// cannot reach.
/// 100,000 declared diagonals refine a zone on a 512 KiB stack: one heap
/// level per diagonal, and the regions equal those of the one diagonal they
/// all repeat.
#[trace("FR-249-AC-8", "TC-902")]
#[test]
fn a_hundred_thousand_diagonals_refine_on_a_small_stack() {
    on_small_stack(|| {
        let ceilings = vec![BigInt::from(1); 2];
        let diagonal = || Diagonal {
            left: 1,
            right: 2,
            value: BigInt::zero(),
            strict: false,
        };
        let one = [diagonal()];
        let many: Vec<Diagonal> = (0..DEPTH).map(|_| diagonal()).collect();
        let zone = Dbm::universe(3);
        let walk = |diagonals: &[Diagonal], work| {
            let bounds = crate::zone_check::test_exec::bounds(filament_exact::Cancel::new());
            let mut ctx = crate::zone_check::test_exec::context(&bounds);
            let ledger = ledger(&mut ctx, work);
            let found = RegionWalk {
                ledger: &ledger,
                dim: 3,
                ceilings: &ceilings,
                diagonals,
            }
            .regions(&zone);
            (outcome(found), ledger.work())
        };
        let (expected, _) = walk(&one, u64::MAX);
        let (found, spent) = walk(&many, u64::MAX);
        assert_eq!(found, expected);
        assert!(
            spent > u64::try_from(DEPTH).expect("fits"),
            "each diagonal level charges its narrowings: {spent}"
        );
        // A bound the walk cannot meet stops it on its way down with the
        // budget stop naming the setting, and charges nothing past it.
        let (stopped, charged) = walk(&many, 50_000);
        let Err(OutcomeFailure::Stopped {
            cause,
            setting,
            bound,
        }) = stopped
        else {
            panic!("a 50,000-unit bound stops a walk that needs more");
        };
        assert_eq!(cause, fsl_foundation::stop_record::StopCause::SearchLimit);
        assert_eq!(setting, Some("zone_check.max_check_work"));
        assert_eq!(bound, Some(50_000));
        assert_eq!(charged, 50_000);
    });
}
