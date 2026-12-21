// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed roots over the existing multi-population model fixture.

use super::*;
use crate::fill::CellStarts as _;
use crate::route::TestRoot;
use filament_contract_model::NativeJoinBudget;
use filament_exact::{Cancel, CancelCause, ObjectReference, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyError, PackageModelInput};
use fsl_package::{BarePackage, BareSupply, EmitLimits};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_object_reference, fixture_storage, prelude::FixtureContext,
};

const VISITS: u64 = 1_000_000_000;
const STORAGE: u64 = 1_000_000_000;

fn identity() -> IdentityLimits {
    IdentityLimits {
        input_bytes: 8_000_000,
    }
}

fn member(
    system: &ModelSystem<'_>,
    cancel: &Cancel,
    reference: &ObjectReference,
) -> Result<bool, ModelKeyError> {
    let root = TestRoot::with_cancel(cancel);
    system.recording_root_reference_with_budget(reference, identity(), &root.exec())
}

fn with_models(inspect: impl Fn(&str, &ModelSystem<'_>, &Cancel)) {
    let ws = Workspace::new("recording-root-model-membership");
    let mut world = world(
        &[
            ("lamps", &["Thing"]),
            ("switches", &["Thing"]),
            ("others", &["Other"]),
        ],
        &[
            ("lamps", &[("shared", "Lamp")]),
            ("switches", &[("shared", "Switch")]),
            ("others", &[("outside", "Other")]),
        ],
    );
    let path = request_over(
        &ws,
        &unit_text_in(PACKAGE, ""),
        &world.documents.document,
        &world
            .documents
            .snapshots
            .values()
            .cloned()
            .collect::<Vec<_>>(),
        json!({"items":[]}),
    );
    let request: Json = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    crate::analyze_cli_support::package_selection(&ws, &request["request"]);
    let compiled =
        fsl_command::checked_handoff::compile(&ws.path(crate::analyze_cli_support::HANDOFF))
            .expect("the existing public compiler handoff admits the original model");
    world.documents.packages = compiled.packages().clone();
    let selected = universes(&[("lamps", &["shared"]), ("switches", &["shared"])]);
    let source_cancel = Cancel::new();
    let source = world
        .subject(compiled.checked(), selected.clone())
        .simulation;
    let source_system = ModelSystem::new(source, &mut TestRoot::new().exec())
        .expect("actual source model with split member types");
    inspect("source", &source_system, &source_cancel);

    let mut native = NativeJoinBudget::new(VISITS, STORAGE);
    let package_cancel = Cancel::new();
    let emission = fsl_package::emit(
        compiled.checked(),
        &fsl_package::EmitRequest {
            temporal_selections: Some(compiled.sources().temporal_selections()),
            ..fsl_package::EmitRequest::new(EmitLimits::fixture())
        }
        .through_original_operation(),
    )
    .expect("the same original source emits its package");
    let identities = fsl_package::identity_rows(
        &emission,
        compiled.admitted(),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let equality = fsl_package::equality_witness(
        &emission,
        compiled.admitted(),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let bare = BarePackage::new(compiled.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut native,
        )
        .unwrap();
    let root = TestRoot::with_cancel(&package_cancel);
    let input_ctx = root.exec();
    let input = PackageModelInput::of_bounded(
        &bare,
        &world.documents.packages,
        ModelNormalizationLimits::default(),
        input_ctx.bounds(),
        input_ctx.builder(),
    )
    .expect("actual admitted package model owner");
    let mut packaged = world.subject(compiled.checked(), selected).simulation;
    packaged.input = input.input();
    assert!(packaged.source_package().is_none());
    std::fs::remove_file(ws.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path("handoff/sources")).unwrap();
    let package_system = ModelSystem::new(packaged, &mut TestRoot::new().exec())
        .expect("actual package model with split member types");
    inspect("package", &package_system, &package_cancel);
}

fn held(system: &ModelSystem<'_>, population: &str, object_type: &str) -> ObjectReference {
    let declared = system
        .reference_model()
        .type_identity(&key(object_type))
        .unwrap();
    system
        .written_reference(
            declared,
            &ModelInstance {
                population: key(population),
                key: "shared".to_owned(),
            },
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the fixture reference fits")
        .unwrap()
}

fn foreign_root() -> ObjectReference {
    let package = crate::fill::package("");
    let mut documents = crate::fill::documents();
    let initial = documents.start("foreign-root", &[("shared", 0)]);
    let model = ModelSystem::new(
        crate::fill::model_subject(&package, &documents, vec![initial], &["shared"]).simulation,
        &mut TestRoot::new().exec(),
    )
    .expect("an actual unrelated model owner");
    let declared = model
        .reference_model()
        .type_identity(&crate::fill::key("Cell"))
        .unwrap();
    model
        .written_reference(
            declared,
            &ModelInstance {
                population: crate::fill::key("cells"),
                key: "shared".to_owned(),
            },
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the fixture reference fits")
        .unwrap()
}

#[test]
#[trace("FR-896-AC-12", "FR-895-AC-57", "FR-895-AC-58")]
fn recording_root_membership_disambiguates_actual_split_types_and_rejects_foreign_triples() {
    with_models(|route, system, cancel| {
        let lamp = held(system, "lamps", "Lamp");
        let switch = held(system, "switches", "Switch");
        assert_eq!(
            lamp.universe(),
            switch.universe(),
            "one actual hierarchy universe"
        );
        assert_eq!(lamp.object(), switch.object(), "one shared authored key");
        assert_ne!(
            lamp.object_type(),
            switch.object_type(),
            "actual admitted member types differ"
        );
        assert_eq!(member(system, cancel, &lamp), Ok(true), "{route}");
        assert_eq!(member(system, cancel, &switch), Ok(true), "{route}");
        let actual = system.reference_model();
        let outside = actual
            .object_reference(
                &key("Other"),
                "outside",
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap();
        let base = actual
            .object_reference(&key("Thing"), "shared", fixture_bounds(), fixture_storage())
            .unwrap();
        let foreign = foreign_root();
        let copy_universe = |universe: &filament_exact::UniverseId| {
            filament_exact::UniverseId::construct(
                universe.root_type().clone(),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the fixture universe fits")
        };
        let copy_type = |object_type: &filament_exact::EffectiveId| {
            let owner = object_type
                .checked_owner_effective_type(fixture_bounds(), fixture_storage())
                .expect("the fixture type owner fits");
            filament_exact::EffectiveId::construct(
                owner.as_ref(),
                object_type.original().clone(),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the fixture declared type fits")
        };
        let wrong_universe = fixture_object_reference(
            copy_universe(foreign.universe()),
            copy_type(lamp.object_type()),
            lamp.object().as_str(),
        );
        let wrong_type = fixture_object_reference(
            copy_universe(lamp.universe()),
            copy_type(foreign.object_type()),
            lamp.object().as_str(),
        );
        let wrong_key = actual
            .object_reference(&key("Lamp"), "absent", fixture_bounds(), fixture_storage())
            .unwrap();
        for reference in [
            &outside,
            &base,
            &foreign,
            &wrong_universe,
            &wrong_type,
            &wrong_key,
        ] {
            assert_eq!(
                member(system, cancel, reference),
                Ok(false),
                "{route}: {reference:?}"
            );
        }
    });
}

#[test]
#[trace("FR-896-AC-12", "FR-895-AC-57")]
fn recording_root_membership_preserves_requested_and_deadline_sources() {
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        with_models(|route, system, _| {
            let reference = held(system, "lamps", "Lamp");
            let fixture = match cause {
                CancelCause::Requested => {
                    let cancel = Cancel::new();
                    cancel.cancel(cause);
                    FixtureContext::new().with_cancel(cancel)
                }
                CancelCause::Deadline => FixtureContext::new().with_deadline(),
            };
            assert_eq!(
                member(system, fixture.bounds().cancel(), &reference),
                Err(ModelKeyError::Stopped(Stop::Cancelled { cause })),
                "{route}"
            );
        });
    }
}
