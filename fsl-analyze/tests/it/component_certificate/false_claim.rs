// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 false-claim corpus entries for the EN-1 component routes
//! (QSL-3550). A child of `component_certificate`.

use super::*;
use crate::liveness_support::is_zero;

/// R-34, SCC components: the Counter counts 0 to 3 and then stutters at 3,
/// under `always eventually holds(c.value = 3)`.
///
/// Hand derivation: the one behaviour reaches 3 and stays, so `value = 3`
/// recurs and the claim holds. Read with the atom `value = 0` the same claim
/// is false: after position 0 the value is never 0 again. The proof of the
/// true claim partitions the same product states into the same components;
/// its terminal component, which accepts for `value = 3`, is offered for the
/// atom `value = 0`, where it has no accepting state, and the checker rejects
/// it at a product state by the rule `SuccessorMissing`: the atom splits the
/// product differently, so a listed state lacks the successor the atom needs.
#[trace("FR-1051-AC-16")]
#[test]
fn r34_a_component_certificate_forged_for_an_atom_that_never_recurs_is_rejected() {
    let fixture = counter(
        crate::counter::document(false),
        "",
        "always eventually holds(c.value = 3)",
    );
    let (certificate, _) = fixture.certified(is_three);
    let letters = fixture.letters(is_zero);
    let checked = check(
        &fixture.certificate_request(&letters, UNLIMITED),
        &certificate,
        &ModelCheckLimits::default(),
        &Cancel::new(),
    );
    let TemporalCertificateCheck::Rejected(rejection) = checked else {
        panic!("the forged certificate is rejected: {checked:?}");
    };
    assert_eq!(rejection.rule, CertificateRule::SuccessorMissing, "{rejection:?}");
}
