// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed roots over the existing multi-population model fixture.

use super::*;
use crate::fill::CellStarts as _;
use filament_contract_model::{
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{IntegerDecimalBudget, ObjectReference, Reservation, ReservationDenied};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{
    ModelKeyBudget, ModelKeyError, PackageModelInput, ReferenceBudget,
};
use fsl_package::{BarePackage, BareSupply, EmitLimits};
use std::sync::{Arc, Mutex};

const WORK: u64 = 1_000_000_000;
const STORAGE: u64 = 1_000_000_000;

fn allowance() -> ReferenceBudget {
    (
        Arc::new(Mutex::new(NativeJoinBudget::new(WORK, STORAGE))),
        IdentityLimits {
            input_bytes: 8_000_000,
        },
    )
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::PreparationOutput(0),
        form: "recording-root-membership",
    }
}

struct OriginalBudget<'a> {
    ledger: &'a mut NativeJoinBudget,
    cancel_on_denial: Option<&'a Cancel>,
}

impl Reservation for OriginalBudget<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.ledger
            .accounted_charge(NativeJoinChargeKind::Storage, bytes as u128, locus())
            .map_err(|_| ReservationDenied)
    }
}

impl IntegerDecimalBudget for OriginalBudget<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.ledger
            .accounted_charge(NativeJoinChargeKind::Work, u128::from(units), locus())
            .map_err(|_| {
                if let Some(cancel) = self.cancel_on_denial {
                    cancel.cancel(filament_exact::CancelCause::Deadline);
                }
                ReservationDenied
            })
    }
}

impl ModelKeyBudget for OriginalBudget<'_> {
    fn integer(&mut self, _: &filament_exact::Integer) -> Result<(), ReservationDenied> {
        self.work(1)
    }
}

fn member(
    system: &ModelSystem<'_>,
    allowance: &ReferenceBudget,
    cancel: &Cancel,
    reference: &ObjectReference,
) -> Result<bool, ModelKeyError> {
    let mut original = allowance.0.lock().unwrap();
    let mut budget = OriginalBudget {
        ledger: &mut original,
        cancel_on_denial: None,
    };
    system.recording_root_reference_with_budget(reference, allowance.1, &mut budget, cancel)
}

fn with_models(inspect: impl Fn(&str, &ModelSystem<'_>, &ReferenceBudget, &Cancel)) {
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
    let source_budget = allowance();
    let source_cancel = Cancel::new();
    let mut source = world
        .subject(compiled.checked(), selected.clone())
        .simulation;
    source.input = source
        .input
        .clone()
        .with_reference_budget(Arc::clone(&source_budget.0), source_budget.1);
    let source_system =
        ModelSystem::new(source).expect("actual source model with split member types");
    source_system.cancel_plan_with(&source_cancel);
    inspect("source", &source_system, &source_budget, &source_cancel);

    let package_budget = allowance();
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
        &mut package_budget.0.lock().unwrap(),
    )
    .unwrap();
    let equality = fsl_package::equality_witness(
        &emission,
        compiled.admitted(),
        &mut package_budget.0.lock().unwrap(),
    )
    .unwrap();
    let bare = BarePackage::new(compiled.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut package_budget.0.lock().unwrap(),
        )
        .unwrap();
    let input = PackageModelInput::of_with_native_budget(
        &bare,
        &world.documents.packages,
        ModelNormalizationLimits::default(),
        &package_cancel,
        Some(&mut package_budget.0.lock().unwrap()),
    )
    .expect("actual admitted package model owner");
    let mut packaged = world.subject(compiled.checked(), selected).simulation;
    packaged.input = input
        .input()
        .with_reference_budget(Arc::clone(&package_budget.0), package_budget.1);
    assert!(packaged.source_package().is_none());
    std::fs::remove_file(ws.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path("handoff/sources")).unwrap();
    let package_system =
        ModelSystem::new(packaged).expect("actual package model with split member types");
    package_system.cancel_plan_with(&package_cancel);
    inspect("package", &package_system, &package_budget, &package_cancel);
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
        )
        .unwrap()
}

fn foreign_root() -> ObjectReference {
    let package = crate::fill::package("");
    let mut documents = crate::fill::documents();
    let initial = documents.start("foreign-root", &[("shared", 0)]);
    let model = ModelSystem::new(
        crate::fill::model_subject(&package, &documents, vec![initial], &["shared"]).simulation,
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
        )
        .unwrap()
}

#[test]
#[trace("FR-896-AC-12", "FR-895-AC-57", "FR-895-AC-58")]
fn recording_root_membership_disambiguates_actual_split_types_and_rejects_foreign_triples() {
    with_models(|route, system, allowance, cancel| {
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
        let before = allowance.0.lock().unwrap().consumed();
        assert_eq!(
            member(system, allowance, cancel, &lamp),
            Ok(true),
            "{route}"
        );
        assert_eq!(
            member(system, allowance, cancel, &switch),
            Ok(true),
            "{route}"
        );
        let actual = system.reference_model();
        let outside = actual.object_reference(&key("Other"), "outside").unwrap();
        let base = actual.object_reference(&key("Thing"), "shared").unwrap();
        let foreign = foreign_root();
        let wrong_universe = ObjectReference::new(
            foreign.universe().clone(),
            lamp.object_type().clone(),
            lamp.object().clone(),
        );
        let wrong_type = ObjectReference::new(
            lamp.universe().clone(),
            foreign.object_type().clone(),
            lamp.object().clone(),
        );
        let wrong_key = actual.object_reference(&key("Lamp"), "absent").unwrap();
        for reference in [
            &outside,
            &base,
            &foreign,
            &wrong_universe,
            &wrong_type,
            &wrong_key,
        ] {
            assert_eq!(
                member(system, allowance, cancel, reference),
                Ok(false),
                "{route}: {reference:?}"
            );
        }
        assert!(
            allowance.0.lock().unwrap().consumed().work > before.work,
            "same original work owner advances"
        );
    });
}

#[test]
#[trace("FR-896-AC-12", "FR-895-AC-57", "FR-895-AC-58")]
fn recording_root_membership_preserves_original_denial_before_later_cancellation() {
    with_models(|route, system, allowance, cancel| {
        let reference = held(system, "lamps", "Lamp");
        let mut original = allowance.0.lock().unwrap();
        let before = original.consumed();
        let remaining = WORK - original.consumed().work;
        original
            .accounted_charge(NativeJoinChargeKind::Work, u128::from(remaining), locus())
            .unwrap();
        let mut budget = OriginalBudget {
            ledger: &mut original,
            cancel_on_denial: Some(cancel),
        };
        assert_eq!(
            system.recording_root_reference_with_budget(
                &reference,
                allowance.1,
                &mut budget,
                cancel
            ),
            Err(ModelKeyError::Denied),
            "{route}"
        );
        assert_eq!(cancel.cause(), Some(filament_exact::CancelCause::Deadline));
        // The first refusal returns before another cancellation poll. A
        // requested deadline is distinct from an observed cancellation denial.
        assert_eq!(cancel.tripped(), None);
        assert_eq!(original.consumed().work, WORK);
        assert_eq!(original.consumed().storage, before.storage);
    });
}

#[test]
#[trace("FR-896-AC-12", "FR-895-AC-57")]
fn recording_root_membership_preserves_requested_and_deadline_sources() {
    for cause in [
        filament_exact::CancelCause::Requested,
        filament_exact::CancelCause::Deadline,
    ] {
        with_models(|route, system, allowance, cancel| {
            let reference = held(system, "lamps", "Lamp");
            let before = allowance.0.lock().unwrap().consumed();
            cancel.cancel(cause);
            assert_eq!(
                member(system, allowance, cancel, &reference),
                Err(ModelKeyError::Cancelled(cause)),
                "{route}"
            );
            assert_eq!(allowance.0.lock().unwrap().consumed(), before);
        });
    }
}
