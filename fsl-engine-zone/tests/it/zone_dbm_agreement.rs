// SPDX-License-Identifier: AGPL-3.0-or-later
//! The analysis DBM's `up`, `reset`, `free` and `includes` against a
//! reference that reads a zone as a list of constraints, never closed, by
//! membership of grid points. Time elapse, reset and free are
//! Fourier-Motzkin eliminations of the delay or of the clock, so the
//! reference shares no code or algorithm with the matrix closure.
//!
//! The input zones are every dimension-2 zone and a dimension-3 zone family
//! built from the same bound alphabet by `Dbm::universe` and `constrain`.
//! Each result is compared with the reference at every point `p / s` with
//! `s` the dimension and `p` up to `LIMIT` per clock, in both directions.

use fsl_engine_zone::zone_check::{Bound, Dbm};
use ix_trace_rs::trace;
use num_bigint::BigInt;

/// The largest clock value a grid point reaches. Every constant in play is
/// at most 2 and a reset value at most 1, so no sum exceeds 4.
const LIMIT: i64 = 5;

/// A plain bound `(c, <)`, `(c, <=)` or `∞` on `x_i - x_j`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Plain {
    Lt(i64),
    Le(i64),
    Inf,
}

impl Plain {
    fn plus(self, other: Self) -> Self {
        match (self, other) {
            (Self::Inf, _) | (_, Self::Inf) => Self::Inf,
            (Self::Le(a), Self::Le(b)) => Self::Le(a + b),
            (Self::Lt(a) | Self::Le(a), Self::Lt(b) | Self::Le(b)) => Self::Lt(a + b),
        }
    }

    /// The tighter of two bounds.
    fn min(self, other: Self) -> Self {
        let rank = |bound: Self| match bound {
            Self::Inf => (i64::MAX, 1),
            Self::Lt(c) => (c, 0),
            Self::Le(c) => (c, 1),
        };
        if rank(other) < rank(self) {
            other
        } else {
            self
        }
    }

    /// Whether the scaled difference `diff`, the value `diff / s`, meets
    /// this bound.
    fn holds(self, diff: i64, s: i64) -> bool {
        match self {
            Self::Inf => true,
            Self::Le(c) => diff <= c * s,
            Self::Lt(c) => diff < c * s,
        }
    }

    fn engine(self) -> Bound {
        match self {
            Self::Inf => Bound::Infinite,
            Self::Lt(c) => Bound::lt(BigInt::from(c)),
            Self::Le(c) => Bound::le(BigInt::from(c)),
        }
    }
}

/// A zone as constraints `x_i - x_j ≺ b`, never closed.
type Constraints = Vec<(usize, usize, Plain)>;

fn holds(constraints: &Constraints, p: &[i64], s: i64) -> bool {
    constraints
        .iter()
        .all(|&(i, j, bound)| bound.holds(p[i] - p[j], s))
}

/// A raw matrix, row by row.
struct Raw {
    dim: usize,
    bounds: Vec<Plain>,
}

impl Raw {
    /// Every clock at least 0 and nothing else.
    fn universe(dim: usize) -> Self {
        let mut bounds = vec![Plain::Inf; dim * dim];
        for k in 0..dim {
            bounds[k * dim + k] = Plain::Le(0);
            bounds[k] = Plain::Le(0);
        }
        Self { dim, bounds }
    }

    fn at(&self, i: usize, j: usize) -> Plain {
        self.bounds[i * self.dim + j]
    }

    fn constraints(&self) -> Constraints {
        (0..self.dim)
            .flat_map(|i| (0..self.dim).map(move |j| (i, j, self.at(i, j))))
            .collect()
    }

    /// `{p | ∃d >= 0. p - d ∈ Z}`.
    fn up(&self) -> Constraints {
        let mut out = vec![(0, 0, self.at(0, 0))];
        for i in 1..self.dim {
            out.push((0, i, self.at(0, i)));
            for j in 1..self.dim {
                out.push((i, j, self.at(i, j)));
                out.push((i, j, self.at(i, 0).plus(self.at(0, j))));
            }
        }
        out
    }

    /// `{p | p_x = v ∧ ∃y. p[x := y] ∈ Z}`.
    fn reset(&self, x: usize, v: i64) -> Constraints {
        let mut out = vec![
            (x, x, self.at(x, x)),
            (x, 0, Plain::Le(v)),
            (0, x, Plain::Le(-v)),
        ];
        out.extend(self.eliminate(x));
        out
    }

    /// `{p | p_x >= 0 ∧ ∃y. p[x := y] ∈ Z}`.
    fn free(&self, x: usize) -> Constraints {
        let mut out = vec![(0, x, Plain::Le(0))];
        out.extend(self.eliminate(x));
        out
    }

    /// The constraints among the other clocks that remain once `x` is
    /// eliminated.
    fn eliminate(&self, x: usize) -> Constraints {
        let mut out = Vec::new();
        for i in (0..self.dim).filter(|&i| i != x) {
            for j in (0..self.dim).filter(|&j| j != x) {
                out.push((i, j, self.at(i, j)));
                out.push((i, j, self.at(i, x).plus(self.at(x, j))));
            }
        }
        out
    }
}

/// An engine zone and the constraints that define the same set.
struct Zone {
    engine: Dbm,
    reference: Constraints,
}

/// The engine matrix read back as plain bounds.
fn read(dbm: &Dbm) -> Constraints {
    (0..dbm.dim())
        .flat_map(|i| (0..dbm.dim()).map(move |j| (i, j)))
        .map(|(i, j)| {
            let bound = match dbm.bound(i, j).expect("in range") {
                Bound::Infinite => Plain::Inf,
                Bound::Finite { value, strict } => {
                    let c = i64::try_from(value).expect("a small bound");
                    if *strict {
                        Plain::Lt(c)
                    } else {
                        Plain::Le(c)
                    }
                }
            };
            (i, j, bound)
        })
        .collect()
}

/// Every grid point `p / s`, `p[0] = 0`, other clocks in `0..=LIMIT * s`.
fn grid(dim: usize) -> Vec<Vec<i64>> {
    let s = i64::try_from(dim).expect("small");
    let mut points = vec![vec![0_i64]];
    for _ in 1..dim {
        points = points
            .into_iter()
            .flat_map(|p| {
                (0..=LIMIT * s).map(move |c| {
                    let mut q = p.clone();
                    q.push(c);
                    q
                })
            })
            .collect();
    }
    points
}

/// The engine zone built from `universe` and one `constrain` per finite
/// entry, and the reference holding the same entries.
fn build(dim: usize, entries: &[((usize, usize), Plain)]) -> (Zone, Raw) {
    let mut engine = Dbm::universe(dim);
    let mut raw = Raw::universe(dim);
    for &((i, j), bound) in entries {
        if bound != Plain::Inf {
            engine.constrain(i, j, bound.engine()).expect("in range");
            raw.bounds[i * dim + j] = raw.bounds[i * dim + j].min(bound);
        }
    }
    let zone = Zone {
        engine,
        reference: raw.constraints(),
    };
    (zone, raw)
}

fn assert_agree(zone: &Dbm, reference: &Constraints, points: &[Vec<i64>], what: &str) {
    let dim = zone.dim();
    let s = i64::try_from(dim).expect("small");
    let engine = read(zone);
    let mut any = false;
    for p in points {
        let in_reference = holds(reference, p, s);
        any |= in_reference;
        assert_eq!(
            holds(&engine, p, s),
            in_reference,
            "{what}: engine {engine:?} against {reference:?} at {p:?}"
        );
    }
    assert_eq!(
        zone.is_empty(),
        !any,
        "{what}: emptiness of {engine:?} against {reference:?}"
    );
}

/// `up`, `reset` of each clock to 0 and 1, and `free` of each clock, from
/// `zone`, as engine and reference results.
fn successors(zone: &Zone, raw: &Raw) -> Vec<(String, Zone)> {
    let mut out = Vec::new();
    let mut up = zone.engine.clone();
    up.up();
    out.push((
        "up".to_owned(),
        Zone {
            engine: up,
            reference: raw.up(),
        },
    ));
    for x in 1..raw.dim {
        for v in 0..=1 {
            let mut reset = zone.engine.clone();
            reset.reset(x, &BigInt::from(v)).expect("a clock");
            out.push((
                format!("reset x{x} to {v}"),
                Zone {
                    engine: reset,
                    reference: raw.reset(x, v),
                },
            ));
        }
        let mut free = zone.engine.clone();
        free.free(x).expect("a clock");
        out.push((
            format!("free x{x}"),
            Zone {
                engine: free,
                reference: raw.free(x),
            },
        ));
    }
    out
}

/// Whether the reference holds a grid point of `b` outside `a`.
fn reference_escapes(a: &Constraints, b: &Constraints, points: &[Vec<i64>], s: i64) -> bool {
    points.iter().any(|p| holds(b, p, s) && !holds(a, p, s))
}

fn assert_inclusion(a: &Zone, b: &Zone, points: &[Vec<i64>], what: &str) {
    let s = i64::try_from(a.engine.dim()).expect("small");
    let verdict = a.engine.includes(&b.engine).expect("equal dimensions");
    let escapes = reference_escapes(&a.reference, &b.reference, points, s);
    assert_eq!(
        verdict, !escapes,
        "{what}: includes of {:?} over {:?}",
        a.reference, b.reference
    );
}

/// The alphabet `{-2..2} x {<, <=}` and `∞`.
fn full_alphabet() -> Vec<Plain> {
    let mut bounds = vec![Plain::Inf];
    for c in -2..=2 {
        bounds.push(Plain::Lt(c));
        bounds.push(Plain::Le(c));
    }
    bounds
}

/// Every assignment of one alphabet per cell.
fn assignments(alphabets: &[Vec<Plain>]) -> Vec<Vec<Plain>> {
    let mut all = vec![Vec::new()];
    for alphabet in alphabets {
        all = all
            .into_iter()
            .flat_map(|prefix| {
                alphabet.iter().map(move |&bound| {
                    let mut next = prefix.clone();
                    next.push(bound);
                    next
                })
            })
            .collect();
    }
    all
}

/// The zones enumerated, dimension 2 over the full alphabet and dimension 3
/// over a reduced one per entry kind: lower bounds, upper bounds and
/// differences.
fn zones() -> Vec<(Zone, Raw)> {
    let mut out = Vec::new();
    let full = full_alphabet();
    for values in assignments(&[full.clone(), full]) {
        out.push(build(2, &[((0, 1), values[0]), ((1, 0), values[1])]));
    }
    let lower = vec![Plain::Inf, Plain::Lt(0), Plain::Le(-1), Plain::Lt(-1)];
    let upper = vec![Plain::Inf, Plain::Lt(1), Plain::Le(1), Plain::Le(2)];
    let diff = vec![
        Plain::Inf,
        Plain::Lt(0),
        Plain::Le(0),
        Plain::Lt(1),
        Plain::Le(1),
    ];
    let cells = [(0, 1), (0, 2), (1, 0), (2, 0), (1, 2), (2, 1)];
    let alphabets = [
        lower.clone(),
        lower,
        upper.clone(),
        upper,
        diff.clone(),
        diff,
    ];
    for values in assignments(&alphabets) {
        let entries: Vec<_> = cells.iter().copied().zip(values).collect();
        out.push(build(3, &entries));
    }
    out
}

/// FR-238-AC-3: on every enumerated zone, the engine's closed matrix has
/// the grid points of the unclosed constraints, and `up`, `reset` to 0 and
/// 1, and `free` of each clock have the points of their Fourier-Motzkin
/// references; emptiness agrees with the grid in both directions.
#[trace("TC-693", "FR-238-AC-3")]
#[test]
fn up_reset_and_free_agree_with_the_point_reference_on_every_small_zone() {
    let grids = [grid(2), grid(3)];
    let mut nonempty = 0_u32;
    for (zone, raw) in zones() {
        let points = &grids[raw.dim - 2];
        assert_agree(&zone.engine, &zone.reference, points, "close");
        nonempty += u32::from(!zone.engine.is_empty());
        for (what, result) in successors(&zone, &raw) {
            assert_agree(&result.engine, &result.reference, points, &what);
        }
    }
    assert!(nonempty > 3_000, "{nonempty} nonempty zones");
}

/// FR-238-AC-3: `includes` returns true exactly when no grid point of the
/// other zone lies outside this one. Every dimension-2 pair is checked, and
/// for dimension 3 each zone against two fixed partners and against each of
/// its own successors, in both directions.
#[trace("TC-693", "FR-238-AC-3")]
#[test]
fn includes_agrees_with_the_point_reference() {
    let grids = [grid(2), grid(3)];
    let zones = zones();
    let (dim2, dim3): (Vec<_>, Vec<_>) = zones.iter().partition(|(_, raw)| raw.dim == 2);
    let mut included = 0_u32;
    let mut refused = 0_u32;
    let mut tally = |a: &Zone, b: &Zone, points: &[Vec<i64>], what: &str| {
        assert_inclusion(a, b, points, what);
        if a.engine.includes(&b.engine) == Ok(true) {
            included += 1;
        } else {
            refused += 1;
        }
    };
    for (a, _) in &dim2 {
        for (b, _) in &dim2 {
            tally(a, b, &grids[0], "dimension 2");
        }
    }
    let count = dim3.len();
    for (index, (zone, raw)) in dim3.iter().enumerate() {
        for partner in [(index * 31 + 7) % count, (index + 1) % count] {
            tally(zone, &dim3[partner].0, &grids[1], "partner");
            tally(&dim3[partner].0, zone, &grids[1], "partner");
        }
        for (what, result) in successors(zone, raw) {
            tally(zone, &result, &grids[1], &what);
            tally(&result, zone, &grids[1], &what);
        }
    }
    assert!(included > 1_000, "{included} inclusions");
    assert!(refused > 1_000, "{refused} refusals");
}
