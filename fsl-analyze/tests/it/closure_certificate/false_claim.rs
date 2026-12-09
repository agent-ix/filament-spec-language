// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 false-claim corpus entries for the EN-1 closure routes (QSL-3550).
//! A child of `closure_certificate`, so it reads that fixture's items.

use super::*;

/// R-33, EN-1 closure: the Counter counts 0 to 3 and then stutters, and the
/// atom `p` reads `value <= 1`.
///
/// Hand derivation: `p` reads true, true, false, false at values 0 to 3. The
/// claim `always (p or once[1,1] p)` holds at value 2 (`p` was true at
/// value 1) and fails at value 3, where `p` is false and so was it at value
/// 2. The claim is false. A self-consistent closure for it lists the
/// monitor's carried keys of values 0 to 2, the states a true neighbour
/// claim would close over; the check recomputes the reached state at value
/// 3 and rejects the candidate `BadState` there, and EN-1 does not hold the
/// claim.
#[trace("FR-1051-AC-16")]
#[test]
fn r33_a_closure_for_a_violated_monitored_clause_is_rejected_bad_state() {
    let world = world(CONTRACT, &[("c", 0)]);
    let object = world.objects().remove(0);
    let later = world.invariant(
        "always (holds(c.value <= 1) or once[1,1] holds(c.value <= 1))",
        |v| Some(v <= 1),
    );
    assert!(matches!(
        later.run(&world),
        ModelCheckOutcome::Violated { .. }
    ));
    let prefix = later.candidate(&world, &object, &[true, true, false]);
    super::assert_temporal_check(
        &check(&later.request(&world, UNLIMITED), &prefix),
        &rejected(
            CertificateRule::BadState,
            later.rejecting(&world, &object, 3),
        ),
    );
}
