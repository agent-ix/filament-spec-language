// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-49 (model trace replay, source route): a lasso
//! forged for a true claim is not reproduced.

use fsl_replay::{DisagreementCause, ModelCheckOutcome, ModelTraceObservation};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use ix_trace_rs::trace;

use super::{found, is_three, replay_with, FORMULA};
use crate::liveness_support::{counter, is_zero};

/// R-49: over the `Counter` the one behaviour reaches 3 and stays there, so
/// `always eventually holds(c.value = 3)` is true.
///
/// Hand derivation: from some position on `value = 3` at every position, so
/// `value = 3` recurs. The separate claim with `value = 0` is false
/// (after position 0 the value is never 0 again), and EN-1
/// returns a lasso for it that loops at 3. That lasso is forged for the true
/// claim: replayed with the claim's own atom it is not reproduced, because
/// the formula holds on it, so the replay settles `Inconclusive` with the
/// disagreement `Verdicts`. Analysis of the true claim holds.
#[trace("FR-1051-AC-16")]
#[test]
fn r49_a_lasso_forged_for_a_true_claim_is_not_reproduced_verdicts() {
    let fixture = counter(crate::counter::document(false), "", FORMULA);
    assert!(
        matches!(
            fixture.decide(is_three).expect("decided"),
            ModelCheckOutcome::Holds { .. }
        ),
        "the claim is true"
    );
    let false_claim = counter(
        crate::counter::document(false), "", "always eventually holds(c.value = 0)",
    );
    let forged = found(&false_claim, is_zero);
    let settlement = replay_with(&fixture, forged)
        .expect("replays")
        .into_observations()
        .0;
    let ModelTraceObservation::Inconclusive(cause) = settlement else {
        panic!("the forged lasso is not reproduced: {settlement:?}");
    };
    assert!(
        matches!(cause, DisagreementCause::Verdicts { .. }),
        "{cause:?}"
    );
}

/// R-50 (model trace replay, byte route): the lasso of R-49, forged for the
/// true claim `always eventually holds(c.value = 3)`, replayed from the
/// package bytes and the handoff rows alone, with the unit's source removed
/// from the request.
///
/// Hand derivation: as for R-49, the forged lasso loops at value 3, where the
/// claim's own atom holds at every position, so the formula is true on it and
/// the replay cannot reproduce a violation. The package route recompiles
/// nothing, but recomputes the same verdicts from the checked package: it
/// settles `Inconclusive` with the disagreement `Verdicts`, the same as the
/// source route. Analysis of the true claim holds.
#[trace("FR-1051-AC-16")]
#[test]
fn r50_a_lasso_forged_for_a_true_claim_is_not_reproduced_from_the_package_bytes() {
    let fixture = counter(crate::counter::document(false), "", FORMULA);
    assert!(
        matches!(
            fixture.decide(is_three).expect("decided"),
            ModelCheckOutcome::Holds { .. }
        ),
        "the claim is true"
    );
    let false_claim = counter(
        crate::counter::document(false), "", "always eventually holds(c.value = 0)",
    );
    let forged = found(&false_claim, is_zero);
    let (node, occurrence) = super::clause_identity(&fixture);
    let envelope = crate::model_settle_support::envelope_at(forged, node, occurrence);
    let mut wire = crate::model_settle_support::request(
        &fixture.package,
        &fixture.temporal_clock_selections,
        &fixture.documents.document,
        fixture.documents.snapshot_bytes(),
        &fixture.unit,
    );
    wire.byte_provision.clear();
    let emission = fsl_package::emit(
        &fixture.package,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&fixture.temporal_clock_selections),
            ..fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
        },
    )
    .expect("the package emits");
    let package_root = crate::route::TestRoot::new();
    let package_exec = package_root.exec();
    let packages = crate::shared_world::package_input_or_panic(fsl_model_intake::package_input(
        [fixture.documents.document.as_slice()],
        package_root.bounds(),
        package_exec.builder(),
    ));
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &packages,
        fsl_package::V2ReadLimits::fixture(),
    )
    .expect("the strict reader admits the bytes");
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        fixture_bounds(),
        fixture_storage(),
    )
        .expect("identity rows")
        .to_bytes(&admitted, fixture_bounds(), fixture_storage())
        .expect("identities.json");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        fixture_bounds(),
        fixture_storage(),
    )
        .expect("equality rows")
        .to_bytes(&admitted, fixture_bounds(), fixture_storage())
        .expect("equality.json");
    let result = crate::model_intake_support::replay_model_trace_from_package(
        wire,
        fsl_replay::HandoffSupply {
            dependencies: &[],
            identities: &identities,
            equality: Some(&equality),
            definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        },
        &super::subject_of(&fixture),
        &envelope,
        None,
        fsl_replay::ReplayLimits::default(),
        &filament_exact::Cancel::new(),
    )
    .expect("the package route replays");
    let ModelTraceObservation::Inconclusive(cause) = result.settlement() else {
        panic!(
            "the forged lasso is not reproduced: {:?}",
            result.settlement()
        );
    };
    assert!(
        matches!(cause, DisagreementCause::Verdicts { .. }),
        "{cause:?}"
    );
}
