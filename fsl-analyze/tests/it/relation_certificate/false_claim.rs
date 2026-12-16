// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 false-claim corpus entries for the model-relation closure route
//! R-39 (QSL-3550). A child of `relation_certificate`.

use super::*;

/// R-39, model-relation closure: the Vault's `step` sets `l = i or l = 1 -
/// i`, and the claim is that the relation `Det` (two steps from one state
/// with one transition agree on their post-state) holds.
///
/// Hand derivation: `step` with `i = 0` leaves `l = 0` or `l = 1` from the
/// same pre-state under the same transition, two different post-states, so
/// `Det` is false. The product closure of the true relation `true` over the
/// same two-copy product is self-consistent for `Det`'s subject (the same
/// states and edge sequences); checked for `Det` it is rejected
/// `ViolatingMember`, and the settled record is an inconclusive
/// certificate rejection, never a proof.
#[trace("FR-1051-AC-16")]
#[test]
fn r39_a_closure_forged_for_a_false_relation_is_rejected_violating_member() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    const NONDETERMINISTIC: &str =
        "post Step using v on V::Vault::step { self.l = i or self.l = 1 - i }\n";
    let vault = Vault::Custom(NONDETERMINISTIC);
    let true_text = "relation Det using v over (x: V::Vault::step, y: V::Vault::step) { true }";
    let proof = Fixture::new(vault, true_text).proof(ModelCheckLimits::default());
    let fixture = Fixture::new(vault, DETERMINISTIC);
    let ProductClosureCheck::Rejected(rejection) = fixture
        .check(&proof, ModelCheckLimits::default())
        .expect("the body verdict")
    else {
        panic!("a false relation cannot certify");
    };
    assert_eq!(rejection.rule, CertificateRule::ViolatingMember);
    let record = fixture.settle(proof, ModelCheckLimits::default(), &mut output_admission);
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::CertificateRejected { .. })
    ));
}
