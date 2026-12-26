// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kani harnesses for the checker's zone code (ADR-026 CF-6, FR-245).
//!
//! Each harness takes a zone of dimension at most 3 with every bound
//! symbolic in `[-8, 8]` or `∞`, applies one operation, and proves the
//! operation free of overflow and panics and in agreement with the
//! [`reference`](super::reference): pointwise for `close`, `constrain`,
//! `reset`, `up`, `extrapolate` and `preimage_clocks`, where a symbolic point is in
//! the result exactly when it is in the reference set; `from_matrix` and
//! `bound` by their decoded cells and typed errors; entry by entry for `includes` and the aLU
//! test, against their plain-bound transcriptions.
//!
//! The harnesses run the checker's matrix code over `i64`, where Kani checks
//! every addition and subtraction for overflow; the checker runs the same
//! code over `filament_exact::Integer`. Bounds come from the harness inputs
//! only; the loop unwinding is a Kani setting, not a limit of the checker.

use super::reference::{self, RawZone, RefBound, Update};
use super::{Route, Zone};
use crate::certificate::exact_ops::RouteParts;
use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass};

/// Bound magnitudes the harnesses cover.
const MAX_BOUND: i64 = 8;
/// The scale symbolic points are read at: a grid of `1 / SCALE`.
const SCALE: i64 = 6;
/// Largest scaled point coordinate magnitude: a closed bound over two
/// clocks is a sum of at most two input bounds, and `up` and `reset` add
/// two.
const MAX_COORD: i64 = 4 * MAX_BOUND * SCALE;

fn any_constant() -> i64 {
    kani::any_where(|c: &i64| (-MAX_BOUND..=MAX_BOUND).contains(c))
}

fn any_bound() -> RefBound {
    match kani::any::<u8>() % 3 {
        0 => RefBound::Inf,
        1 => RefBound::Lt(any_constant()),
        _ => RefBound::Le(any_constant()),
    }
}

fn any_raw(dim: usize) -> RawZone {
    let mut bounds = Vec::with_capacity(dim * dim);
    for _ in 0..dim * dim {
        bounds.push(any_bound());
    }
    RawZone { dim, bounds }
}

/// A symbolic point with the reference clock at 0.
fn any_point(dim: usize) -> Vec<i64> {
    let mut point = vec![0_i64; dim];
    for coordinate in point.iter_mut().skip(1) {
        *coordinate = kani::any_where(|c: &i64| (-MAX_COORD..=MAX_COORD).contains(c));
    }
    point
}

/// A symbolic zone, closed by the checker.
fn any_closed(dim: usize, route: &impl Route) -> (RawZone, Zone<i64>) {
    let raw = any_raw(dim);
    let mut zone = raw.to_zone(route);
    zone.close(route).expect("the bounded zone closes");
    (raw, zone)
}

fn with_route(check: impl FnOnce(&RouteParts<'_>)) {
    let bounds = Bounds::new(fsl_foundation::default_value_limits(), Cancel::new());
    let route = RouteParts {
        bounds: &bounds,
        storage: StorageBudget::new(StorageClass::Builder, 1024 * 1024),
    };
    check(&route);
}

fn assert_canonical(zone: &Zone<i64>, route: &impl Route) {
    let mut closed = zone.copy(route).expect("the bounded zone fits a copy");
    closed.close(route).expect("the bounded zone closes");
    assert_eq!(&closed, zone);
}

/// `close` keeps exactly the raw zone's points and reaches a fixpoint.
fn close_agrees_with_the_reference(dim: usize, route: &impl Route) {
    let (raw, zone) = any_closed(dim, route);
    let point = any_point(dim);
    assert_eq!(
        reference::zone_contains(&zone, &point, SCALE),
        raw.contains(&point, SCALE)
    );
    assert_canonical(&zone, route);
}

/// `constrain` keeps exactly the points of the zone that satisfy the
/// constraint, and leaves the zone canonical.
fn constrain_agrees_with_the_reference(dim: usize, route: &impl Route) {
    let (raw, mut zone) = any_closed(dim, route);
    let i = kani::any_where(|i: &usize| *i < dim);
    let j = kani::any_where(|j: &usize| *j < dim);
    let constant = any_constant();
    let is_strict: bool = kani::any();
    let point = any_point(dim);
    let bound = if is_strict {
        RefBound::Lt(constant)
    } else {
        RefBound::Le(constant)
    };
    zone.constrain(i, j, &constant, is_strict, route)
        .expect("indices are in range");
    assert_eq!(
        reference::zone_contains(&zone, &point, SCALE),
        raw.contains(&point, SCALE) && bound.holds(point[i] - point[j], SCALE)
    );
    assert_canonical(&zone, route);
}

/// `reset` gives exactly the points of the eliminated reference, and
/// leaves the zone canonical.
fn reset_agrees_with_the_reference(dim: usize, clock: usize, route: &impl Route) {
    let (raw, mut zone) = any_closed(dim, route);
    let value = kani::any_where(|v: &i64| (0..=MAX_BOUND).contains(v));
    let point = any_point(dim);
    zone.reset(clock, &value, route)
        .expect("a clock other than the reference");
    let expected = reference::constraints_hold(raw.reset_constraints(clock, value), &point, SCALE);
    assert_eq!(reference::zone_contains(&zone, &point, SCALE), expected);
    assert_canonical(&zone, route);
}

/// `free` gives exactly the points of the eliminated reference, and leaves
/// the zone canonical.
fn free_agrees_with_the_reference(dim: usize, clock: usize, route: &impl Route) {
    let (raw, mut zone) = any_closed(dim, route);
    let point = any_point(dim);
    zone.free(clock, route)
        .expect("a clock other than the reference");
    let expected = reference::constraints_hold(raw.free_constraints(clock), &point, SCALE);
    assert_eq!(reference::zone_contains(&zone, &point, SCALE), expected);
    assert_canonical(&zone, route);
}

/// `up` gives exactly the points of the eliminated reference, and leaves
/// the zone canonical.
fn up_agrees_with_the_reference(dim: usize, route: &impl Route) {
    let (raw, mut zone) = any_closed(dim, route);
    let point = any_point(dim);
    zone.up();
    let expected = reference::constraints_hold(raw.up_constraints(), &point, SCALE);
    assert_eq!(reference::zone_contains(&zone, &point, SCALE), expected);
    assert_canonical(&zone, route);
}

/// `includes` agrees with the entrywise reference, and an included zone's
/// points are points of the including zone.
fn includes_agrees_with_the_reference(dim: usize, route: &impl Route) {
    let (_, big) = any_closed(dim, route);
    let (_, small) = any_closed(dim, route);
    let point = any_point(dim);
    let included = big.includes(&small).expect("equal dimensions");
    assert_eq!(
        included,
        reference::includes(&reference::raw_of(&big), &reference::raw_of(&small))
    );
    if included && reference::zone_contains(&small, &point, SCALE) {
        assert!(reference::zone_contains(&big, &point, SCALE));
    }
}

/// The aLU test agrees with its plain-bound transcription.
fn alu_agrees_with_the_reference(dim: usize, route: &impl Route) {
    let (_, zone) = any_closed(dim, route);
    let (_, target) = any_closed(dim, route);
    let mut lower = Vec::new();
    let mut upper = Vec::new();
    for _ in 1..dim {
        lower.push(kani::any::<bool>().then(any_constant));
        upper.push(kani::any::<bool>().then(any_constant));
    }
    let covered = zone
        .alu_covered_by(&target, &reference::lu_of::<i64>(&lower, &upper), route)
        .expect("matching shapes");
    assert_eq!(
        covered,
        reference::alu_covered(
            &reference::raw_of(&zone),
            &reference::raw_of(&target),
            &lower,
            &upper
        )
    );
}

/// `extrapolate` keeps exactly the points of the reference's entrywise
/// `Extra_M` rule, keeps every point of the zone, and leaves it canonical.
fn extrapolate_agrees_with_the_reference(dim: usize, route: &impl Route) {
    let (_, mut zone) = any_closed(dim, route);
    let mut max = Vec::new();
    for _ in 1..dim {
        max.push(
            kani::any::<bool>().then(|| kani::any_where(|c: &i64| (0..=MAX_BOUND).contains(c))),
        );
    }
    let point = any_point(dim);
    let inside = reference::zone_contains(&zone, &point, SCALE);
    let expected = reference::extrapolate(&reference::raw_of(&zone), &max);
    zone.extrapolate(&max, route)
        .expect("one constant per clock");
    let found = reference::zone_contains(&zone, &point, SCALE);
    assert_eq!(found, expected.contains(&point, SCALE));
    assert!(!inside || found);
    assert_canonical(&zone, route);
}

/// `preimage_clocks` agrees with the reference preimage: each clock keeps its
/// value, takes another clock's pre-state value or is set to a constant, and
/// the result holds exactly the points whose assigned point is in the zone.
/// The update of each clock is chosen on its own path, so every clock index
/// the operation sees is a constant.
fn preimage_agrees_with_the_reference(dim: usize, route: &impl Route) {
    let mut updates = Vec::with_capacity(dim);
    choose_updates(dim, &mut updates, route);
}

fn choose_updates(dim: usize, updates: &mut Vec<Update>, route: &impl Route) {
    if updates.len() + 1 == dim {
        return check_preimage(dim, updates, route);
    }
    let choice = usize::from(kani::any::<u8>()) % (dim + 2);
    let update = if choice == 0 {
        Update::Keep
    } else if choice <= dim {
        Update::Carry(choice - 1)
    } else {
        Update::Reset(kani::any_where(|v: &i64| (0..=MAX_BOUND).contains(v)))
    };
    updates.push(update);
    choose_updates(dim, updates, route);
    updates.pop();
}

fn check_preimage(dim: usize, updates: &[Update], route: &impl Route) {
    let (_, zone) = any_closed(dim, route);
    let mut carries = Vec::with_capacity(dim);
    let mut resets = Vec::with_capacity(dim);
    for (index, update) in updates.iter().enumerate() {
        match *update {
            Update::Keep => {}
            Update::Carry(source) => carries.push((index + 1, source)),
            Update::Reset(value) => resets.push((index + 1, value)),
        }
    }
    let point = any_point(dim);
    let result = zone.preimage_clocks(&carries, &resets, route);
    assert!(reference::preimage_agrees(
        &zone, updates, &result, &point, SCALE
    ));
}

/// Dimension 3 uses one fixed update pair per harness to keep Kani's
/// symbolic path space bounded while covering the complete update domain.
fn check_preimage_dim_3(
    updates: [Update; 2],
    carries: &[(usize, usize)],
    resets: &[(usize, i64)],
    route: &impl Route,
) {
    let (_, zone) = any_closed(3, route);
    let point = any_point(3);
    let result = zone.preimage_clocks(carries, resets, route);
    assert!(reference::preimage_agrees(
        &zone, &updates, &result, &point, SCALE
    ));
}

macro_rules! preimage_dim_3_case {
    ($name:ident, $first:ident, $second:ident,
     $first_reset:ident, $second_reset:ident, $carries:expr, $resets:expr) => {
        #[kani::proof]
        #[kani::unwind(12)]
        fn $name() {
            let $first_reset = kani::any_where(|v: &i64| (0..=MAX_BOUND).contains(v));
            let $second_reset = kani::any_where(|v: &i64| (0..=MAX_BOUND).contains(v));
            let updates = [
                update_for!($first, 1, $first_reset),
                update_for!($second, 2, $second_reset),
            ];
            with_route(|route| check_preimage_dim_3(updates, $carries, $resets, route));
        }
    };
}

macro_rules! update_for {
    (Keep, $target:literal, $reset:ident) => {
        Update::Keep
    };
    (Carry0, $target:literal, $reset:ident) => {
        Update::Carry(0)
    };
    (Carry1, $target:literal, $reset:ident) => {
        Update::Carry(1)
    };
    (Carry2, $target:literal, $reset:ident) => {
        Update::Carry(2)
    };
    (Reset, $target:literal, $reset:ident) => {
        Update::Reset($reset)
    };
}

/// `from_matrix` refuses a matrix of the wrong cell count with the typed
/// error and otherwise returns the canonical zone of its bounds. Each cell
/// count is its own call, so every allocation has a fixed size.
fn from_matrix_agrees_with_the_reference(dim: usize, route: &impl Route) {
    match kani::any::<u8>() % 3 {
        0 => from_matrix_with_cells(dim, dim * dim, route),
        1 => from_matrix_with_cells(dim, dim * dim + 1, route),
        _ => from_matrix_with_cells(dim, dim * dim - 1, route),
    }
}

fn from_matrix_with_cells(dim: usize, cells: usize, route: &impl Route) {
    let mut matrix = Vec::with_capacity(cells);
    for _ in 0..cells {
        matrix.push(kani::any::<bool>().then(|| (any_constant(), kani::any::<bool>())));
    }
    let point = any_point(dim);
    let result = Zone::<i64>::from_matrix(dim, matrix.iter().copied(), route);
    assert!(reference::from_matrix_agrees(
        dim, &matrix, &result, &point, SCALE, route
    ));
}

/// `bound` names the first clock outside the zone, and otherwise decodes the
/// cell, for every index pair up to two past the dimension.
fn bound_agrees_with_the_reference(dim: usize, route: &impl Route) {
    let (_, zone) = any_closed(dim, route);
    let i = kani::any_where(|i: &usize| *i < dim + 2);
    let j = kani::any_where(|j: &usize| *j < dim + 2);
    assert!(reference::bound_agrees(
        &zone,
        i,
        j,
        &zone.bound(i, j, route)
    ));
}

/// One harness per operation and dimension (and reset clock), so each runs
/// over a matrix of fixed shape. A dimension of at most 3 is the harness input FR-245-AC-4
/// names, not a limit of the checker.
macro_rules! harnesses {
    ($($name:ident => $check:ident($($argument:expr),+);)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(12)]
            fn $name() {
                with_route(|route| $check($($argument),+, route));
            }
        )*
    };
}

harnesses! {
    close_dim_1 => close_agrees_with_the_reference(1);
    close_dim_2 => close_agrees_with_the_reference(2);
    close_dim_3 => close_agrees_with_the_reference(3);
    constrain_dim_1 => constrain_agrees_with_the_reference(1);
    constrain_dim_2 => constrain_agrees_with_the_reference(2);
    constrain_dim_3 => constrain_agrees_with_the_reference(3);
    reset_dim_2 => reset_agrees_with_the_reference(2, 1);
    reset_dim_3_clock_1 => reset_agrees_with_the_reference(3, 1);
    reset_dim_3_clock_2 => reset_agrees_with_the_reference(3, 2);
    free_dim_2 => free_agrees_with_the_reference(2, 1);
    free_dim_3_clock_1 => free_agrees_with_the_reference(3, 1);
    free_dim_3_clock_2 => free_agrees_with_the_reference(3, 2);
    up_dim_1 => up_agrees_with_the_reference(1);
    up_dim_2 => up_agrees_with_the_reference(2);
    up_dim_3 => up_agrees_with_the_reference(3);
    includes_dim_1 => includes_agrees_with_the_reference(1);
    includes_dim_2 => includes_agrees_with_the_reference(2);
    includes_dim_3 => includes_agrees_with_the_reference(3);
    alu_dim_1 => alu_agrees_with_the_reference(1);
    alu_dim_2 => alu_agrees_with_the_reference(2);
    alu_dim_3 => alu_agrees_with_the_reference(3);
    extrapolate_dim_1 => extrapolate_agrees_with_the_reference(1);
    extrapolate_dim_2 => extrapolate_agrees_with_the_reference(2);
    extrapolate_dim_3 => extrapolate_agrees_with_the_reference(3);
    preimage_dim_1 => preimage_agrees_with_the_reference(1);
    preimage_dim_2 => preimage_agrees_with_the_reference(2);
    from_matrix_dim_1 => from_matrix_agrees_with_the_reference(1);
    from_matrix_dim_2 => from_matrix_agrees_with_the_reference(2);
    from_matrix_dim_3 => from_matrix_agrees_with_the_reference(3);
    bound_dim_1 => bound_agrees_with_the_reference(1);
    bound_dim_2 => bound_agrees_with_the_reference(2);
    bound_dim_3 => bound_agrees_with_the_reference(3);
}

// Each target clock has five legal updates: Keep, three carries, and Reset.
// These 25 harnesses are the Cartesian product, with symbolic zone, point,
// and reset values in every case.
preimage_dim_3_case!(
    preimage_dim_3,
    Keep,
    Keep,
    first_reset,
    second_reset,
    &[],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_keep_carry0,
    Keep,
    Carry0,
    first_reset,
    second_reset,
    &[(2, 0)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_keep_carry1,
    Keep,
    Carry1,
    first_reset,
    second_reset,
    &[(2, 1)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_keep_carry2,
    Keep,
    Carry2,
    first_reset,
    second_reset,
    &[(2, 2)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_keep_reset,
    Keep,
    Reset,
    first_reset,
    second_reset,
    &[],
    &[(2, second_reset)]
);
preimage_dim_3_case!(
    preimage_dim_3_carry0_keep,
    Carry0,
    Keep,
    first_reset,
    second_reset,
    &[(1, 0)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry0_carry0,
    Carry0,
    Carry0,
    first_reset,
    second_reset,
    &[(1, 0), (2, 0)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry0_carry1,
    Carry0,
    Carry1,
    first_reset,
    second_reset,
    &[(1, 0), (2, 1)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry0_carry2,
    Carry0,
    Carry2,
    first_reset,
    second_reset,
    &[(1, 0), (2, 2)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry0_reset,
    Carry0,
    Reset,
    first_reset,
    second_reset,
    &[(1, 0)],
    &[(2, second_reset)]
);
preimage_dim_3_case!(
    preimage_dim_3_carry1_keep,
    Carry1,
    Keep,
    first_reset,
    second_reset,
    &[(1, 1)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry1_carry0,
    Carry1,
    Carry0,
    first_reset,
    second_reset,
    &[(1, 1), (2, 0)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry1_carry1,
    Carry1,
    Carry1,
    first_reset,
    second_reset,
    &[(1, 1), (2, 1)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry1_carry2,
    Carry1,
    Carry2,
    first_reset,
    second_reset,
    &[(1, 1), (2, 2)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry1_reset,
    Carry1,
    Reset,
    first_reset,
    second_reset,
    &[(1, 1)],
    &[(2, second_reset)]
);
preimage_dim_3_case!(
    preimage_dim_3_carry2_keep,
    Carry2,
    Keep,
    first_reset,
    second_reset,
    &[(1, 2)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry2_carry0,
    Carry2,
    Carry0,
    first_reset,
    second_reset,
    &[(1, 2), (2, 0)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry2_carry1,
    Carry2,
    Carry1,
    first_reset,
    second_reset,
    &[(1, 2), (2, 1)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry2_carry2,
    Carry2,
    Carry2,
    first_reset,
    second_reset,
    &[(1, 2), (2, 2)],
    &[]
);
preimage_dim_3_case!(
    preimage_dim_3_carry2_reset,
    Carry2,
    Reset,
    first_reset,
    second_reset,
    &[(1, 2)],
    &[(2, second_reset)]
);
preimage_dim_3_case!(
    preimage_dim_3_reset_keep,
    Reset,
    Keep,
    first_reset,
    second_reset,
    &[],
    &[(1, first_reset)]
);
preimage_dim_3_case!(
    preimage_dim_3_reset_carry0,
    Reset,
    Carry0,
    first_reset,
    second_reset,
    &[(2, 0)],
    &[(1, first_reset)]
);
preimage_dim_3_case!(
    preimage_dim_3_reset_carry1,
    Reset,
    Carry1,
    first_reset,
    second_reset,
    &[(2, 1)],
    &[(1, first_reset)]
);
preimage_dim_3_case!(
    preimage_dim_3_reset_carry2,
    Reset,
    Carry2,
    first_reset,
    second_reset,
    &[(2, 2)],
    &[(1, first_reset)]
);
preimage_dim_3_case!(
    preimage_dim_3_reset_reset,
    Reset,
    Reset,
    first_reset,
    second_reset,
    &[],
    &[(1, first_reset), (2, second_reset)]
);
