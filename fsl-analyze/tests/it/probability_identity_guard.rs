// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 guard tests for the in-process EN-5 entry's claim identity
//! (QSL-3501): the identity the caller names is re-derived by the checker
//! from the checked claim, so a wrong ordinal, a wrong node or a `Some`
//! owning model is refused as an identity mismatch. They pass on today's
//! `ptr::eq` entries and must stay green when the entries take a checker
//! subject.
use super::long_run_certificate::produce;
use crate::long_run_support::limits;
use crate::prob_world::{self, World};
use filament_exact::Cancel;
use fsl_analyze::analyze::claim_identity;
use fsl_package::{ModelIdentity, ObligationIdentity};
use fsl_replay::ProbabilityDocumentError;
use ix_trace_rs::trace;

const CLAIM: &str = "probabilistic Likely using ev on M over (m: M::Msg) under every scheduler fair weak Msg::send_a fair strong each Msg::send_b on origin { probability >= 0.95 [ eventually[0,2] holds(m.delivered) ] }\n";

fn check_as(item: &ObligationIdentity) -> Result<(), ProbabilityDocumentError> {
    let world = World::new(&prob_world::link(CLAIM));
    let bytes = produce(&world, "Likely");
    let subject = world.checker();
    subject
        .check_document(
            world.package.checked().probabilistic_model().claims(),
            item,
            &bytes,
            limits(),
            &Cancel::new(),
        )
        .map(|_| ())
}

fn actual() -> ObligationIdentity {
    let world = World::new(&prob_world::link(CLAIM));
    claim_identity(world.claim("Likely")).unwrap()
}

#[trace("FR-1051-AC-24")]
#[test]
fn the_identity_the_claim_derives_is_accepted() {
    check_as(&actual()).expect("the claim's own identity binds");
}

#[trace("FR-1051-AC-24")]
#[test]
fn an_identity_with_a_wrong_ordinal_is_refused() {
    let item = actual();
    let wrong = ObligationIdentity::new(item.node().clone(), None, item.ordinal() + 1);
    assert!(matches!(
        check_as(&wrong),
        Err(ProbabilityDocumentError::IdentityMismatch)
    ));
}

#[trace("FR-1051-AC-24")]
#[test]
fn an_identity_naming_an_owning_model_is_refused_in_process() {
    let item = actual();
    let held = ObligationIdentity::new(
        item.node().clone(),
        Some(ModelIdentity::new("M")),
        item.ordinal(),
    );
    assert!(matches!(
        check_as(&held),
        Err(ProbabilityDocumentError::IdentityMismatch)
    ));
}

#[trace("FR-1051-AC-24")]
#[test]
fn an_identity_with_a_different_node_is_refused() {
    let item = actual();
    let node = item.node();
    let other = fsl_replay_base::test_support::fixture_key(
        "other-package",
        vec![filament_exact::PathSegment::Text("other-node".into())],
        0,
    );
    assert_ne!(&other, node);
    let wrong = ObligationIdentity::new(other, None, item.ordinal());
    assert!(matches!(
        check_as(&wrong),
        Err(ProbabilityDocumentError::IdentityMismatch)
    ));
}
