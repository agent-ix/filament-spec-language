// SPDX-License-Identifier: AGPL-3.0-or-later
//! Observe the actual second admission, after funded dense tables succeed.

use super::{PackageModelInput, PendingPackageForm, TraceInputRequest};
use filament_contract_model::NativeJoinBudget;
use filament_exact::{Cancel, CancelCause};
use fsl_package_read::BarePackage;
use fsl_semantics::source::ModelTimeSource;
use fsl_semantics::model::accounting::{
    ModelNormalizationLimits, NormalizationChargePoint, NormalizationLimitKind,
};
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
    fixture_models(false, false, |bare, packages, _checked| run(bare, packages));
}

const FIRST_MODEL: &str = "example/config-version";
const SECOND_MODEL: &str = "example/other-version";

fn fixture_models(
    second: bool,
    rich: bool,
    run: impl FnOnce(
        &BarePackage<'_>,
        &fsl_semantics::model::intake::ModelPackageInput,
        &fsl_package::CheckedPackage,
    ),
) {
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
    if rich {
        let types = document["types"].as_array_mut().unwrap();
        let prototype = types[1].clone();
        for (name, payload) in [("Payload", true), ("Plain", false)] {
            let mut variant_type = prototype.clone();
            let identity = format!("ix://example/config-version/{name}");
            variant_type["identity"] = json!(identity);
            variant_type["displayName"] = json!(identity);
            variant_type["kind"] = json!({"module":"example/config-version", "name":"mode"});
            variant_type.as_object_mut().unwrap().remove("fields");
            variant_type.as_object_mut().unwrap().remove("operations");
            let mut case = json!({
                "identity": format!("ix://example/config-version/variant/{name}-Active"),
                "name": "Active",
                "origin": {"source": {"sourceIdentity": "ix://example/config-version/spec",
                    "path": "config-version.fspec", "startLine": 1, "startColumn": 1}},
            });
            if payload {
                case["payloadType"] = json!("ix://filament/native/Clock");
            }
            variant_type["variants"] = json!([case]);
            types.push(variant_type);
        }
        let mut record = prototype;
        record["identity"] = json!("ix://example/config-version/DataRecord");
        record["displayName"] = record["identity"].clone();
        record["kind"] = json!({"module":"example/config-version", "name":"value_record"});
        record["fields"] = json!([]);
        record.as_object_mut().unwrap().remove("operations");
        types.push(record);
        for (name, meaning, shape, members) in [
            (
                "mode",
                fsl_semantics::model::intake::meaning::VARIANT_TYPE,
                "enumeration",
                json!({"variants":"required"}),
            ),
            (
                "value_record",
                fsl_semantics::model::intake::meaning::RECORD_VALUE_TYPE,
                "record",
                json!({}),
            ),
        ] {
            document["constructs"].as_array_mut().unwrap().push(json!({
                "kind": {"module":"example/config-version", "name":name}, "moduleVersion":"1.0.0",
                "construct": {"identity":"none", "shape":shape, "members":members, "meaning":meaning}
            }));
        }
    }
    let document = serde_json::to_vec(&document).unwrap();
    let other = String::from_utf8(document.clone())
        .unwrap()
        .replace(FIRST_MODEL, SECOND_MODEL)
        .into_bytes();
    let documents = if second {
        vec![document.as_slice(), other.as_slice()]
    } else {
        vec![document.as_slice()]
    };
    let packages = fsl_model_intake::package_input(documents).unwrap();
    with_dense_package(FIRST_MODEL, &packages, |bare, checked| {
        run(bare, &packages, checked);
    });
}

fn with_dense_package(
    model: &str,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    run: impl FnOnce(&BarePackage<'_>, &fsl_package::CheckedPackage),
) {
    let checked = super::tests::owner_fixture_for_model(
        "profile t = \"filament.temporal.complete/v1\";",
        "dimension Time; unit ms : Time = rational(1,1); time M dense unit ms;",
        model,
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
        fsl_package::admit_checked_package(emission.package().bytes(), packages, limits).unwrap();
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
    run(&bare, &checked);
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
        held_keys: None,
        ordinary_item_scope: false,
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Snapshot {
    stage: Stage,
    native: (u64, u64),
    normalized: Vec<u64>,
    polls: u32,
    objects: Vec<filament_semantic_value::declaration::ObjectTypeDeclaration>,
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
        objects: type_rows(&model.types),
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
        assert!(matches!(result, Err(PendingPackageForm::Operations(_))));
        assert_eq!(stages[0].objects, stages[1].objects);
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

fn dense_sources(
    bare: &BarePackage<'_>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
) -> Vec<ModelTimeSource> {
    let mut sources = Vec::new();
    let mut observe = |stage,
                       _model: &StateModel,
                       selected: &[ModelTimeSource],
                       _budget: Option<&NativeJoinBudget>,
                       _cancel: &Cancel| {
        if stage == Stage::Before {
            sources = selected.to_vec();
        }
    };
    prepare(
        bare,
        packages,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        ModelNormalizationLimits::default(),
        &Cancel::new(),
        &mut observe,
    )
    .unwrap();
    sources
}

fn selections(
    sources: &[ModelTimeSource],
) -> Vec<filament_checked::model::domain_package::DomainPackageRef> {
    sources
        .iter()
        .map(
            |source| filament_checked::model::domain_package::DomainPackageRef {
                identity: source.model.clone(),
            },
        )
        .collect()
}

fn retained(
    bare: &BarePackage<'_>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    sources: &[ModelTimeSource],
    limits: &[ModelNormalizationLimits],
) -> StateModel {
    use fsl_semantics::model::observation::ModelSelections;
    let selected = selections(sources);
    let mut owners = Vec::new();
    for (selection, limits) in selected.iter().zip(limits) {
        let owner = StateModel::prepare_normalized_models(
            ModelSelections::new(std::slice::from_ref(selection), &[]),
            packages,
            *limits,
        )
        .unwrap();
        owners.extend(std::sync::Arc::try_unwrap(owner).unwrap());
    }
    let world = bare.world().unwrap();
    StateModel::from_prepared_models(
        ModelSelections::new(&selected, &[]),
        world.types(),
        &std::sync::Arc::new(owners),
    )
    .unwrap()
}

fn paid(model: &StateModel) -> Vec<u64> {
    model
        .normalized_models()
        .unwrap()
        .iter()
        .map(|owner| owner.consumed(NormalizationLimitKind::WorkUnits))
        .collect()
}

fn type_rows(
    types: &filament_semantic_value::declaration::TypeEnvironment,
) -> Vec<filament_semantic_value::declaration::ObjectTypeDeclaration> {
    types.object_types().cloned().collect()
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-78")]
fn dense_native_exact_and_one_short_keep_original_denial_and_paid_prefix() {
    fixture(|bare, packages| {
        let generous = generous(bare, packages);
        assert_eq!(
            generous[1].native,
            (generous[0].native.0 + 1, generous[0].native.1)
        );
        assert_eq!(generous[1].normalized, [generous[0].normalized[0] + 1]);
        for (allowance, expected) in [
            (generous[1].native.0, Stage::Admitted),
            (generous[1].native.0 - 1, Stage::Refused),
        ] {
            let mut budget = NativeJoinBudget::new(allowance, u64::MAX);
            let mut seen = Vec::new();
            let mut observe = |stage,
                               model: &StateModel,
                               sources: &[ModelTimeSource],
                               budget: Option<&NativeJoinBudget>,
                               cancel: &Cancel| {
                seen.push(snapshot(stage, model, sources, budget, cancel));
            };
            let result = prepare(
                bare,
                packages,
                &mut budget,
                ModelNormalizationLimits::default(),
                &Cancel::new(),
                &mut observe,
            );
            assert_eq!(seen[1].stage, expected);
            assert!(
                result.is_err(),
                "the dense-only exact grant is denied by later unrelated preparation"
            );
            let denial = budget.first_unpaid().unwrap();
            assert_eq!(
                denial.kind,
                filament_contract_model::NativeJoinChargeKind::Work
            );
            assert_eq!(denial.amount, 1);
            assert_eq!(budget.work_limit(), allowance);
            assert_eq!(budget.consumed().work, allowance);
            if expected == Stage::Refused {
                assert_eq!(
                    budget.first_unpaid_locus().unwrap().form,
                    "dense-model-data-environment"
                );
                assert_eq!(seen[1].normalized, seen[0].normalized);
                assert!(matches!(result, Err(PendingPackageForm::World(_))));
            } else {
                assert_ne!(
                    budget.first_unpaid_locus().unwrap().form,
                    "dense-model-data-environment"
                );
            }
        }
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-78")]
fn dense_original_owner_exact_remainder_and_one_short_are_bounded() {
    use filament_semantic_value::declaration::{TypeEnvironment, TypeEnvironmentLimits};
    use fsl_semantics::check::AssemblyCause;
    fixture(|bare, packages| {
        let sources = dense_sources(bare, packages);
        let mut model = retained(
            bare,
            packages,
            &sources,
            &[ModelNormalizationLimits::default()],
        );
        let selected = selections(&sources);
        let _sibling = StateModel::from_prepared_models(
            fsl_semantics::model::observation::ModelSelections::new(&selected, &[]),
            bare.world().unwrap().types(),
            model.shared_normalized_models().unwrap(),
        )
        .unwrap();
        let prefix = paid(&model)[0];
        let mut world = bare.world().unwrap();
        world
            .read_dense_model_data(
                &mut model,
                &sources,
                &Default::default(),
                &Cancel::new(),
                None,
            )
            .unwrap();
        let mut internal = 0u64;
        TypeEnvironment::bounded_with_work(
            world.types().composites().cloned(),
            world.types().object_types().cloned(),
            TypeEnvironmentLimits::default(),
            |units| {
                internal += units as u64;
                Ok::<_, ()>(())
            },
        )
        .unwrap();
        let exact = prefix + 1 + internal;
        for (limit, succeeds) in [(exact, true), (exact - 1, false)] {
            let mut model = retained(
                bare,
                packages,
                &sources,
                &[ModelNormalizationLimits::default().with_work_units(limit)],
            );
            let owners = model.shared_normalized_models().unwrap().clone();
            let selected = selections(&sources);
            let sibling = StateModel::from_prepared_models(
                fsl_semantics::model::observation::ModelSelections::new(&selected, &[]),
                bare.world().unwrap().types(),
                &owners,
            )
            .unwrap();
            let sibling_prefix = paid(&sibling)[0];
            assert_eq!(sibling_prefix, prefix);
            let before = type_rows(&model.types);
            let mut world = bare.world().unwrap();
            let before_world = type_rows(world.types());
            let mut native = NativeJoinBudget::new(1, u64::MAX);
            let result = world.read_dense_model_data(
                &mut model,
                &sources,
                &Default::default(),
                &Cancel::new(),
                Some(&mut native),
            );
            assert_eq!(
                result.is_ok(),
                succeeds,
                "original limit {limit}, prefix {prefix}, internal {internal}"
            );
            assert_eq!(native.consumed().work, 1);
            assert_eq!(paid(&model), [prefix + 1]);
            assert_eq!(paid(&sibling), [prefix + 1]);
            assert_eq!(
                model.normalized_models().unwrap()[0]
                    .normalization_limits()
                    .work_units,
                limit
            );
            if let Err(fsl_package_read::BareStateObjectFailure::Assembly(refusal)) = result {
                let AssemblyCause::TypeLimit(denial) = &refusal.errors()[0].cause else {
                    panic!("{refusal:?}");
                };
                assert_eq!(denial.configured_bound(), internal - 1);
                assert_eq!(type_rows(&model.types), before);
                assert_eq!(type_rows(world.types()), before_world);
            } else {
                assert!(succeeds);
            }
        }
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-78")]
fn dense_package_preparation_uses_exact_original_normalization_remainder() {
    use filament_semantic_value::declaration::{TypeEnvironment, TypeEnvironmentLimits};
    fixture(|bare, packages| {
        let mut prefix = None;
        let mut observe = |stage,
                           model: &StateModel,
                           sources: &[ModelTimeSource],
                           budget: Option<&NativeJoinBudget>,
                           cancel: &Cancel| {
            if stage == Stage::Before {
                prefix = Some(snapshot(stage, model, sources, budget, cancel));
            }
        };
        let mut budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
        let input = prepare(
            bare,
            packages,
            &mut budget,
            ModelNormalizationLimits::default(),
            &Cancel::new(),
            &mut observe,
        )
        .unwrap();
        let mut internal = 0u64;
        TypeEnvironment::bounded_with_work(
            input.input().types.composites().cloned(),
            input.input().types.object_types().cloned(),
            TypeEnvironmentLimits::default(),
            |units| {
                internal += units as u64;
                Ok::<_, ()>(())
            },
        )
        .unwrap();
        let prefix = prefix.unwrap();
        let exact = prefix.normalized[0] + 1 + internal;
        for (limit, expected) in [(exact, Stage::Admitted), (exact - 1, Stage::Refused)] {
            let mut budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
            let mut seen = Vec::new();
            let mut observe = |stage,
                               model: &StateModel,
                               sources: &[ModelTimeSource],
                               budget: Option<&NativeJoinBudget>,
                               cancel: &Cancel| {
                seen.push(snapshot(stage, model, sources, budget, cancel));
            };
            let result = prepare(
                bare,
                packages,
                &mut budget,
                ModelNormalizationLimits::default().with_work_units(limit),
                &Cancel::new(),
                &mut observe,
            );
            assert_eq!(seen.len(), 2, "both original grants reach the dense seam");
            assert_eq!(seen[0].normalized, prefix.normalized);
            assert_eq!(
                seen[1].stage, expected,
                "limit {limit}, internal {internal}"
            );
            assert_eq!(seen[1].normalized, [prefix.normalized[0] + 1]);
            if expected == Stage::Refused {
                let Err(PendingPackageForm::Operations(refusal)) = result else {
                    panic!("expected an operations refusal, got {:?}", result.err());
                };
                let fsl_semantics::check::AssemblyCause::TypeLimit(denial) =
                    &refusal.errors()[0].cause
                else {
                    panic!("{refusal:?}");
                };
                assert_eq!(denial.configured_bound(), internal - 1);
                assert_eq!(seen[0].objects, seen[1].objects);
            }
        }
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-78")]
fn dense_two_original_owners_keep_distinct_limits_and_atomic_publication() {
    fixture_models(true, false, |bare, packages, _checked| {
        // Each source is joined through its own checked, emitted and strictly
        // admitted package before both take part in one restoration call.
        let mut sources = dense_sources(bare, packages);
        with_dense_package(SECOND_MODEL, packages, |second, _checked| {
            sources.extend(dense_sources(second, packages));
        });
        assert_eq!(sources.len(), 2);
        assert_eq!(sources[0].model, FIRST_MODEL);
        assert_eq!(sources[1].model, SECOND_MODEL);
        assert_ne!(sources[0].model_node, sources[1].model_node);
        let defaults = ModelNormalizationLimits::default();
        let model = retained(bare, packages, &sources, &[defaults, defaults]);
        let prefix = paid(&model);
        let limits = [defaults, defaults.with_work_units(prefix[1])];
        let mut model = retained(bare, packages, &sources, &limits);
        let absent = [filament_checked::model::domain_package::DomainPackageRef {
            identity: "example/absent".to_owned(),
        }];
        let cached = StateModel::new(
            fsl_semantics::model::observation::ModelSelections::new(&absent, &[]),
            &model.types,
            packages,
            defaults,
        )
        .unwrap_err();
        model.observation_facts.set(Err(cached.clone())).unwrap();
        let original_owners = model.shared_normalized_models().unwrap().clone();
        let before = type_rows(&model.types);
        let mut world = bare.world().unwrap();
        let before_world = type_rows(world.types());
        let mut native = NativeJoinBudget::new(2, u64::MAX);
        let result = world.read_dense_model_data(
            &mut model,
            &sources,
            &Default::default(),
            &Cancel::new(),
            Some(&mut native),
        );
        let Err(fsl_package_read::BareStateObjectFailure::Admission(
            fsl_semantics::model::observation::AdmissionFailure::Refused(record),
        )) = result
        else {
            panic!("{result:?}");
        };
        assert_eq!(record.fields["limit"], prefix[1].to_string());
        assert_eq!(record.fields["consumed"], prefix[1].to_string());
        assert_eq!(record.fields["next_charge"], "1");
        assert_eq!(
            record.fields["charge_point"],
            NormalizationChargePoint::NormalizeDeclaration.as_str()
        );
        assert_eq!(paid(&model), [prefix[0] + 1, prefix[1]]);
        assert_eq!(
            original_owners[0].consumed(NormalizationLimitKind::WorkUnits),
            prefix[0] + 1
        );
        assert_eq!(native.consumed().work, 2);
        assert_eq!(type_rows(&model.types), before);
        assert_eq!(type_rows(world.types()), before_world);
        assert_eq!(
            model.observation_facts.get().unwrap().as_ref().err(),
            Some(&cached)
        );
        let mut model = retained(
            bare,
            packages,
            &sources,
            &[defaults, defaults.with_work_units(1_000_000)],
        );
        let before = paid(&model);
        world
            .read_dense_model_data(
                &mut model,
                &sources,
                &Default::default(),
                &Cancel::new(),
                None,
            )
            .unwrap();
        assert_eq!(paid(&model), [before[0] + 1, before[1] + 1]);
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-78")]
fn dense_repeated_sources_pay_each_pass_and_ownerless_and_empty_stay_typed() {
    use fsl_semantics::check::StateModelAssembly;
    use fsl_semantics::model::observation::ModelSelections;
    fixture(|bare, packages| {
        let sources = dense_sources(bare, packages);
        let repeated = vec![sources[0].clone(), sources[0].clone()];
        let mut model = retained(
            bare,
            packages,
            &sources,
            &[ModelNormalizationLimits::default()],
        );
        let owners = model.shared_normalized_models().unwrap().clone();
        let before = paid(&model);
        assert_eq!(model.dense_data_declaration_count(&repeated).unwrap(), 2);
        let mut budget = NativeJoinBudget::new(2, 0);
        let mut world = bare.world().unwrap();
        world
            .read_dense_model_data(
                &mut model,
                &repeated,
                &Default::default(),
                &Cancel::new(),
                Some(&mut budget),
            )
            .unwrap();
        assert_eq!(paid(&model), [before[0] + 2]);
        assert_eq!(
            owners[0].consumed(NormalizationLimitKind::WorkUnits),
            before[0] + 2
        );
        assert_eq!(budget.consumed().work, 2);
        let selected = selections(&sources);
        let mut ownerless = StateModel::new(
            ModelSelections::new(&selected, &[]),
            world.types(),
            packages,
            ModelNormalizationLimits::default(),
        )
        .unwrap();
        let Err(fsl_package_read::BareStateObjectFailure::Admission(missing)) = world
            .read_dense_model_data(
                &mut ownerless,
                &sources,
                &Default::default(),
                &Cancel::new(),
                None,
            )
        else {
            panic!("a nonempty dense pass requires its original owner");
        };
        ownerless.observation_facts.set(Err(missing)).unwrap();
        let cancel = Cancel::new();
        let _count = cancel.count_charges();
        cancel.cancel(CancelCause::Requested);
        let mut empty_budget = NativeJoinBudget::new(0, 0);
        world
            .read_dense_model_data(
                &mut ownerless,
                &[],
                &Default::default(),
                &cancel,
                Some(&mut empty_budget),
            )
            .unwrap();
        assert_eq!(cancel.charges(), 0);
        assert_eq!(empty_budget.consumed().work, 0);
        assert_eq!(cancel.tripped(), None);
        assert!(ownerless.observation_facts.get().is_none());
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-78", "FR-940-AC-29")]
fn dense_count_and_source_package_parity_preserve_payload_union_and_clock_identities() {
    use filament_semantic_value::declaration::CompositeShape;
    use fsl_semantics::check::StateModelAssembly;
    fixture_models(false, true, |bare, packages, checked| {
        let sources = dense_sources(bare, packages);
        let mut model = retained(
            bare,
            packages,
            &sources,
            &[ModelNormalizationLimits::default()],
        );
        // One object, one record, one payload union; Plain has no payload.
        // Fields, scalar VersionNumber, cases and ClockReference are excluded.
        assert_eq!(model.dense_data_declaration_count(&sources).unwrap(), 3);
        let before = paid(&model);
        let mut native = NativeJoinBudget::new(3, 0);
        let mut world = bare.world().unwrap();
        world
            .read_dense_model_data(
                &mut model,
                &sources,
                &Default::default(),
                &Cancel::new(),
                Some(&mut native),
            )
            .unwrap();
        assert_eq!(paid(&model), [before[0] + 3]);
        assert_eq!(native.consumed().work, 3);
        let source = super::ModelCheckInput::source(checked);
        let mut budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
        let mut observe = |_stage,
                           _model: &StateModel,
                           _sources: &[ModelTimeSource],
                           _budget: Option<&NativeJoinBudget>,
                           _cancel: &Cancel| {};
        let package = prepare(
            bare,
            packages,
            &mut budget,
            ModelNormalizationLimits::default(),
            &Cancel::new(),
            &mut observe,
        )
        .unwrap();
        let admitted = package.input();
        assert_eq!(
            source.types.object_types().count(),
            admitted.types.object_types().count()
        );
        for original in source.types.object_types() {
            let restored = admitted.types.object_type(original.key()).unwrap();
            assert_eq!(original.attributes(), restored.attributes());
            assert_eq!(original.supertypes(), restored.supertypes());
        }
        assert_eq!(source.types.composites().count(), 2);
        assert_eq!(admitted.types.composites().count(), 2);
        for original in source.types.composites() {
            let restored = admitted.types.composite(original.key()).unwrap();
            assert_eq!(original.supertypes(), restored.supertypes());
            match (original.shape(), restored.shape()) {
                (CompositeShape::Union(original), CompositeShape::Union(restored)) => {
                    assert_eq!(original.len(), 1);
                    assert_eq!(restored.len(), 1);
                    assert_eq!(original[0].identifier(), restored[0].identifier());
                    assert_eq!(original[0].positions(), restored[0].positions());
                }
                (original, restored) => assert_eq!(original, restored),
            }
        }
        assert_eq!(source.time_sources.len(), 1);
        assert_eq!(admitted.time_sources.len(), 1);
        let (original, restored) = (&source.time_sources[0], &admitted.time_sources[0]);
        assert_eq!(original.model_node(), restored.model_node());
        assert_eq!(original.source(), restored.source());
        assert_eq!(original.unit(), restored.unit());
        assert_eq!(original.unit_node(), restored.unit_node());
        assert_eq!(original.time_dimension(), restored.time_dimension());
        assert_eq!(
            source.timed_models[0].clocks(),
            admitted.timed_models[0].clocks()
        );
    });
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-78")]
fn dense_selection_and_prior_native_denial_preserve_the_original_error() {
    fixture(|bare, packages| {
        let sources = dense_sources(bare, packages);
        let mut model = retained(
            bare,
            packages,
            &sources,
            &[ModelNormalizationLimits::default()],
        );
        let before = paid(&model);
        let mut world = bare.world().unwrap();
        let mut invalid = sources[0].clone();
        invalid.model = "example/absent".to_owned();
        let mut budget = NativeJoinBudget::new(0, 0);
        let result = world.read_dense_model_data(
            &mut model,
            &[invalid.clone()],
            &Default::default(),
            &Cancel::new(),
            Some(&mut budget),
        );
        let Err(fsl_package_read::BareStateObjectFailure::Assembly(refusal)) = result else {
            panic!("{result:?}");
        };
        assert_eq!(refusal.errors()[0].span, invalid.span);
        assert!(
            matches!(&refusal.errors()[0].cause, fsl_semantics::check::AssemblyCause::ModelType { alias, .. } if alias == "example/absent")
        );
        assert!(budget.first_unpaid().is_none());
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "original-denial",
        };
        budget
            .accounted_charge(
                filament_contract_model::NativeJoinChargeKind::Work,
                7,
                locus,
            )
            .unwrap_err();
        assert!(matches!(
            world.read_dense_model_data(
                &mut model,
                &sources,
                &Default::default(),
                &Cancel::new(),
                Some(&mut budget)
            ),
            Err(fsl_package_read::BareStateObjectFailure::Native(_))
        ));
        assert_eq!(budget.first_unpaid().unwrap().amount, 7);
        assert_eq!(budget.first_unpaid_locus(), Some(locus));
        assert_eq!(paid(&model), before);
    });
}
