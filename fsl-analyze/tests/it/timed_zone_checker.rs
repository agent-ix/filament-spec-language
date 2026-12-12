// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker zone views over the shared native timed fixture.

/// The checker's reading of `zone`, as stored.
pub(crate) fn zone_of(zone: &fsl_replay::StoredZone) -> fsl_replay::Zone {
    fsl_replay::Zone::from_stored_bounds(zone.dim(), zone.bounds().iter().cloned())
        .expect("a matrix")
}

/// The stored matrix of `zone`.
pub(crate) fn stored_of(zone: &fsl_replay::Zone) -> fsl_replay::StoredZone {
    let dim = zone.dim();
    let bounds = (0..dim * dim)
        .map(|at| zone.bound(at / dim, at % dim).expect("a clock"))
        .collect();
    fsl_replay::StoredZone::new(dim, bounds).expect("a matrix")
}

/// `zone` after `edit` has changed the checker's reading of it.
pub(crate) fn edit_zone(
    zone: &mut fsl_replay::StoredZone,
    edit: impl FnOnce(&mut fsl_replay::Zone),
) {
    let mut read = zone_of(zone);
    edit(&mut read);
    *zone = stored_of(&read);
}
