// SPDX-License-Identifier: AGPL-3.0-or-later
//! Observe the actual second admission, after funded dense tables succeed.

use super::{PackageModelInput, PendingPackageForm, TraceInputRequest};
use filament_contract_model::NativeJoinBudget;
use filament_exact::{Cancel, CancelCause};
use fsl_package_read::BarePackage;
use fsl_semantics::check::ModelTimeSource;
use fsl_semantics::model::accounting::{ModelNormalizationLimits, NormalizationLimitKind};
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::trace;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Stage {
    Before,
    Admitted,
    Refused,
}

pub(super) type Observer<'a> =
    dyn FnMut(Stage, &StateModel, &[ModelTimeSource], Option<&NativeJoinBudget>, &Cancel) + 'a;

fn fixture(run: impl FnOnce(&BarePackage<'_>, &fsl_semantics::model::intake::ModelPackageInput)) {
    use serde_json::json;
    let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../examples/config-version/model.semantic-ir.json"
    ))
    .unwrap();
    // Use the existing typed clock fixture's physical-clock declaration and
    // a bounded ordered DATA sibling. No untyped or omitted member is involved.
    let fields = document["types"][1]["fields"].as_array_mut().unwrap();
    let template = fields[0].clone();
    for (name, target, upper, ordered) in [
        ("clock", "ix://filament/native/Clock", 1, false),
        ("samples", "ix://filament/native/Integer", 2, true),
    ] {
        let identity = format!("ix://example/config-version/ConfigVersion/{name}");
        let mut field = template.clone();
        field["identity"] = json!(identity);
        field["name"] = json!(name);
        field["typeRef"] = json!(target);
        field["multiplicity"] =
            json!({"lower": 1, "upper": upper, "ordered": ordered, "unique": false});
        field["origin"]["generated"]["generatorIdentity"] = json!(identity);
        field["origin"]["generated"]["inputIdentities"] = json!([identity]);
        fields.push(field);
    }
    let document = serde_json::to_vec(&document).unwrap();
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
    let (checked, packages) = super::tests::owner_fixture_with_packages(
        "profile t = \"filament.temporal.complete/v1\";",
        "dimension Time; unit ms : Time = rational(1,1); time M dense unit ms;",
        packages,
    );
    let emission = fsl_package::emit(
        &checked,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            .through_original_operation(),
    )
    .unwrap();
    let limits = fsl_package::V2ReadLimits::fixture();
    let admitted =
        fsl_package::admit_checked_package(emission.package().bytes(), &packages, limits).unwrap();
    let mut witness_budget = limits.native_join_budget();
    let identities = fsl_package::identity_rows(&emission, &admitted, &mut witness_budget).unwrap();
    let equality =
        fsl_package::equality_witness(&emission, &admitted, &mut witness_budget).unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut witness_budget,
        )
        .unwrap();
    run(&bare, &packages);
}

fn prepare<'p>(
    bare: &'p BarePackage<'p>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    budget: &mut NativeJoinBudget,
    normalization: ModelNormalizationLimits,
    cancel: &Cancel,
    observer: &mut Observer<'_>,
) -> Result<PackageModelInput<'p>, PendingPackageForm> {
    PackageModelInput::of_trace_input_for_refinements(TraceInputRequest {
        dense_observer: Some(observer),
        package: bare,
        packages,
        normalization,
        cancel,
        timed_trace: false,
        source_objects: false,
        retain_unavailable_sources: false,
        native_budget: Some(budget),
        refinements: None,
        selected_tasks: None,
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Snapshot {
    stage: Stage,
    native: (u64, u64),
    normalized: Vec<u64>,
    polls: u32,
}

fn snapshot(
    stage: Stage,
    model: &StateModel,
    sources: &[ModelTimeSource],
    budget: Option<&NativeJoinBudget>,
    cancel: &Cancel,
) -> Snapshot {
    assert_eq!(
        sources.len(),
        1,
        "the real dense source reached the second admission"
    );
    assert_eq!(sources[0].model, "example/config-version");
    let owners = model.shared_normalized_models().unwrap();
    assert_eq!(owners.len(), 1, "the original imported owner is retained");
    let paid = budget.unwrap().consumed();
    Snapshot {
        stage,
        native: (paid.work, paid.storage),
        normalized: owners
            .iter()
            .map(|owner| owner.consumed(NormalizationLimitKind::WorkUnits))
            .collect(),
        polls: cancel.charges(),
    }
}

fn generous(
    bare: &BarePackage<'_>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
) -> Vec<Snapshot> {
    let cancel = Cancel::new();
    let _count = cancel.count_charges();
    let mut budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let mut seen = Vec::new();
    let mut observe = |stage,
                       model: &StateModel,
                       sources: &[ModelTimeSource],
                       budget: Option<&NativeJoinBudget>,
                       cancel: &Cancel| {
        seen.push(snapshot(stage, model, sources, budget, cancel));
    };
    let input = prepare(
        bare,
        packages,
        &mut budget,
        ModelNormalizationLimits::default(),
        &cancel,
        &mut observe,
    )
    .unwrap();
    assert_eq!(input.time_sources.len(), 1);
    assert_eq!(input.timed_models.len(), 1);
    assert_eq!(
        input.timed_models[0].clocks().len(),
        1,
        "the physical clock survives DATA admission"
    );
    let types = input.input().types;
    let names: Vec<_> = types
        .object_types()
        .flat_map(|object| object.attributes().iter())
        .map(|field| field.name().to_owned())
        .collect();
    assert!(names.iter().any(|name| name == "samples"));
    assert!(names.iter().any(|name| name == "versionNumber"));
    assert_eq!(seen.len(), 2);
    assert_eq!(seen[1].stage, Stage::Admitted);
    seen
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-78")]
fn dense_restoration_uses_original_native_and_normalization_allowance() {
    fixture(|bare, packages| {
        let generous = generous(bare, packages);
        eprintln!("generous second-admission snapshots: {generous:?}");
        let mut stages = Vec::new();
        let mut observe = |stage,
                           model: &StateModel,
                           sources: &[ModelTimeSource],
                           budget: Option<&NativeJoinBudget>,
                           cancel: &Cancel| {
            stages.push(snapshot(stage, model, sources, budget, cancel))
        };
        let mut budget = NativeJoinBudget::new(generous[0].native.0, u64::MAX);
        let result = prepare(
            bare,
            packages,
            &mut budget,
            ModelNormalizationLimits::default(),
            &Cancel::new(),
            &mut observe,
        );
        eprintln!(
            "exact original native prefix: {stages:?}; public result: {:?}",
            result.as_ref().err()
        );
        assert_eq!(
            stages.first().map(|s| s.stage),
            Some(Stage::Before),
            "prior preparation must finish under the measured original grant"
        );
        assert_eq!(stages.last().map(|s| s.stage), Some(Stage::Refused), "the second dense admission must refuse its first unpaid native charge, before committing dense types");
        assert!(
            result.is_err(),
            "no model input is published on dense admission denial"
        );
    });
}

fn cancellation(cause: CancelCause) {
    fixture(|bare, packages| {
        let generous = generous(bare, packages);
        eprintln!("generous second-admission snapshots: {generous:?}");
        let cancel = Cancel::new();
        let _count = cancel.count_charges();
        let mut budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
        let mut stages = Vec::new();
        let mut observe = |stage,
                           model: &StateModel,
                           sources: &[ModelTimeSource],
                           budget: Option<&NativeJoinBudget>,
                           original: &Cancel| {
            stages.push(snapshot(stage, model, sources, budget, original));
            if stage == Stage::Before {
                original.cancel(cause);
            }
        };
        let result = prepare(
            bare,
            packages,
            &mut budget,
            ModelNormalizationLimits::default(),
            &cancel,
            &mut observe,
        );
        eprintln!(
            "{cause:?} at second admission: {stages:?}; public result: {:?}; tripped: {:?}",
            result.as_ref().err(),
            cancel.tripped()
        );
        assert_eq!(cancel.cause(), Some(cause));
        assert_eq!(stages.first().map(|s| s.stage), Some(Stage::Before));
        assert_eq!(stages.last().map(|s| s.stage), Some(Stage::Refused), "dense declaration admission must poll the original {cause:?} token and refuse before committing types; a later cancellation refusal is insufficient");
        assert_eq!(cancel.tripped(), Some(cause));
        assert!(
            result.is_err(),
            "no model input is published after cancellation"
        );
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-78")]
fn dense_restoration_retains_requested_at_second_admission() {
    cancellation(CancelCause::Requested);
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-78")]
fn dense_restoration_retains_deadline_at_second_admission() {
    cancellation(CancelCause::Deadline);
}
