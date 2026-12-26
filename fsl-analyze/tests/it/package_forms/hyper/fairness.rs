// SPDX-License-Identifier: AGPL-3.0-or-later
//! The strict reader establishes visibility. The checked model input also
//! verifies the declaring owner, and reconstruction enforces the profile.

use super::*;
use filament_checked::model::temporal::TemporalProfile;
use fsl_eval::simulation::model::{PackageModelInput, PendingClauseForm};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_semantics::source::{package_hyper_clause, PackageClauseRefusal};
use serde_json::{json, Value as Json};

/// Child declares tick and inherits inc from Counter. The operations have
/// identical signatures, so the distinguishing fact is declaration ownership.
fn counter_with_child() -> Vec<u8> {
    let mut model: Json = serde_json::from_slice(&document(false)).expect("counter model");
    let mut child = model["types"][1].clone();
    let parent = child["identity"].clone();
    let id = crate::counter::key("Child").node;
    child["identity"] = json!(id);
    child["displayName"] = json!(id);
    child["origin"]["generated"]["generatorIdentity"] = json!(id);
    child["origin"]["generated"]["inputIdentities"] = json!([id]);
    child["supertypes"] = json!([parent]);
    child["fields"] = json!([]);
    child["operations"][0]["identity"] = json!(format!("{id}/tick"));
    child["operations"][0]["name"] = json!("tick");
    model["types"].as_array_mut().expect("types").push(child);
    serde_json::to_vec(&model).expect("model bytes")
}

#[trace("FR-940-AC-82", "FR-940-AC-19")]
#[test]
fn both_model_inputs_require_the_declaring_fairness_owner() {
    let model = counter_with_child();
    let packages =
        fsl_model_intake::package_input([model.as_slice()], fixture_bounds(), fixture_storage())
            .expect("inheritance model");
    let source = crate::counter::package(
        &model,
        "hyper Fair using t0 over behaviours (c: M::Counter) \
         forall trace a of M fair weak M::Child::tick; forall trace b of M \
         { always holds(c.value @ a <= 3 and c.value @ b <= 3) }",
    );
    let clause = &source.checked().hyper_clauses()[0];
    let claim = clause.occurrence().expect("claim occurrence");
    let emission = fsl_package::emit(
        &source,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("fair clause emits");
    // The slot is read after the fairness declaration. The combined defect
    // must keep the same first refusal as the inherited-only case.
    for (inherited_only, unknown_trace) in
        [(false, false), (true, false), (false, true), (true, true)]
    {
        let mut wire: Json = serde_json::from_slice(emission.package().bytes()).expect("wire");
        let nodes = wire["semantic_graph"]["nodes"]
            .as_array_mut()
            .expect("nodes");
        if inherited_only {
            let fairness = nodes
                .iter_mut()
                .find(|node| node["semantic_form"] == "fairness")
                .expect("fairness node");
            let name = &mut fairness["body"]["operation"]["member"]["target"]["name"];
            assert_eq!(*name, "tick");
            *name = json!("inc");
        }
        if unknown_trace {
            let slot = nodes
                .iter_mut()
                .filter(|node| node["semantic_form"] == "parameter")
                .flat_map(|node| {
                    node["body"]["members"]
                        .as_array_mut()
                        .expect("parameter members")
                })
                .find(|member| member["name"] == "name" && member["value"]["value"] == "slot_sc_sb")
                .expect("slot for trace b");
            slot["value"]["value"] = json!("slot_sc_sz");
        }
        let bytes = serde_json::to_vec(&wire).expect("package bytes");
        let limits = fsl_package::V2ReadLimits::fixture();
        let admitted = fsl_package::admit_checked_package(&bytes, &packages, limits)
            .expect("both names are visible in Child");
        let identities =
            fsl_package::identity_rows(&emission, &admitted, fixture_bounds(), fixture_storage())
                .expect("original owner identities");
        let equality = fsl_package::equality_witness(
            &emission,
            &admitted,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("equality rows");
        let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
        let (_, witness_storage) = limits.execution_resources(witness_bounds.cancel());
        let bare = BarePackage::new(&admitted)
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                witness_bounds,
                &witness_storage,
            )
            .expect("supply joins");
        let input = PackageModelInput::of_bounded(
            &bare,
            &packages,
            ModelNormalizationLimits::default(),
            witness_bounds,
            &witness_storage,
        )
        .expect("model input");
        for result in [
            input.hyper_clause(claim, 10_000, fixture_bounds(), fixture_storage()),
            input
                .hyper_clause_with_source(claim, 10_000, fixture_bounds(), fixture_storage())
                .map(|(clause, _)| clause),
        ] {
            if inherited_only {
                assert!(
                    matches!(
                        result,
                        Err(PendingClauseForm::Build(PackageClauseRefusal::Shape))
                    ),
                    "unexpected reconstruction error: {:?}",
                    result.err()
                );
            } else if unknown_trace {
                assert!(
                    matches!(
                        &result,
                        Err(PendingClauseForm::Read(fsl_package::BareClauseRefusal::Selection(
                            fsl_package::BareSelectionFailure::Slot(
                                fsl_package::SlotSelectionFailure::MalformedNode(node)
                            )
                        ))) if node == claim.node()
                    ),
                    "unexpected slot error: {:?}",
                    result.err()
                );
            } else {
                assert_eq!(
                    result.expect("declared tick").quantifiers(),
                    clause.quantifiers()
                );
            }
        }
    }
}

#[trace("FR-940-AC-82")]
#[test]
fn fair_forms_still_refuse_bounded_aligned_and_existential_tail_cases() {
    let (_ws, handoff, witness_bounds, witness_storage) = handoff_of(
        "package-hyper-fair-limits",
        "hyper Fair using t0 over behaviours (c: M::Counter) \
         forall trace a of M forall trace b of M fair weak M::Counter::inc; \
         { always holds(c.value @ a <= 3 and c.value @ b <= 3) }",
    );
    let bare = BarePackage::new(&handoff.admitted)
        .with_supply(
            BareSupply {
                identities: &handoff.identities,
                equality: handoff.equality.as_ref(),
            },
            &witness_bounds,
            &witness_storage,
        )
        .expect("supply joins");
    let clause = &handoff.compiled.checked().checked().hyper_clauses()[0];
    let claim = clause.occurrence().expect("claim occurrence");
    let form = || {
        bare.hyper_clause_form(claim, fixture_bounds(), fixture_storage())
            .expect("universal fair form")
    };
    let world = bare
        .world(fixture_bounds(), fixture_storage())
        .expect("world");
    package_hyper_clause(
        form(),
        world.types(),
        10_000,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("supported control");
    let mut bounded = form();
    bounded.profile = TemporalProfile::EventPositionFalseExtension;
    let mut aligned = form();
    aligned
        .align_skip
        .push(fsl_semantics::source::PackageAlignSkip {
            operation: filament_checked::model::operation::OperationKey {
                declaring: crate::counter::key("Counter"),
                operation: fixture_identifier("inc"),
            },
            anchor: claim.node().clone(),
        });
    let mut existential = form();
    existential.quantifiers[1].kind = fsl_forms::QuantifierKind::Exists;
    for unsupported in [bounded, aligned, existential] {
        assert!(matches!(
            package_hyper_clause(
                unsupported,
                world.types(),
                10_000,
                fixture_bounds(),
                fixture_storage()
            ),
            Err(PackageClauseRefusal::Shape)
        ));
    }
}
