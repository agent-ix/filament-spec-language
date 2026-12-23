// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use fsl_analyze::plan::plan_consumers;
use fsl_eval::simulation::model::{
    run_model_based_test, run_model_based_test_in_model, ModelBasedTestError,
    ModelBasedTestEvidence, ModelBasedTestInput, ModelBasedTestRecord, ModelBasedTestRequest,
    ModelBasedTestSubject, ModelCheckInput, ModelOperationCoverageStatus, NativeAdmission,
    PopulationUniverse,
};
use fsl_eval::simulation::ExplorationLimits;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};

const PROGRAM: &str = r#"language "ix:native" edition "1-draft";
profile p = "filament.temporal.infinite-trace/v1";
profile v = "filament.value.complete/v1";
model Config = "acme/orders";
temporal Reaches using p over (c: Config::Widget) clock "model-steps" on origin { eventually holds(true) }
verify Release using p {
  check tested claim Reaches method model_based_test domain Config::Widget bound 8;
}
"#;

fn widget(model: &mut Value) -> &mut Value {
    model["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["identity"] == WIDGET)
        .expect("Widget is declared")
}

fn universe(package: &str, population: &str) -> PopulationUniverse {
    PopulationUniverse {
        population: filament_checked::key::DeclarationKey {
            package: package.into(),
            node: population.into(),
        },
        keys: vec!["widget".into()],
    }
}

fn plan_inputs<'a>(
    documents: &'a ModelDocuments,
    initial: Vec<DocumentRef>,
    package: &CheckedPackage,
    source: &str,
) -> PlanInputs<'a> {
    let mut request = inputs(SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &documents.packages,
        snapshots: &documents.snapshots,
        initial,
        universes: vec![universe(MODEL_ID, WIDGETS)],
    });
    request.bindings.retain(|name, _| name == "tested");
    request.max_trace_length = Some(2);
    request.max_value_bits = None;
    request.provision.insert(
        package.checker_record().source(),
        source.as_bytes().to_vec(),
    );
    request
}

fn direct_request<'a>(
    package: &CheckedPackage,
    document: &VerificationPlan,
    inputs: &PlanInputs<'a>,
    limits: &AnalyzeLimits,
) -> ModelBasedTestRequest<'a> {
    let [step] = document.nodes.as_slice() else {
        panic!("the matrix fixture has exactly one tester");
    };
    let clause = package
        .checker_record()
        .semantic_graph()
        .nodes()
        .find(|node| {
            step.claim
                .node
                .matches_structural(&fsl_package_base::wire_id::structural_id(&node.key()))
        })
        .expect("the emitted claim has a checked owner");
    let binding = &inputs.bindings[&step.name];
    ModelBasedTestRequest {
        clause: Some(clause.key()),
        profile: filament_semantic_value::selection::DefinitionRef::new(
            "agent-ix",
            "filament.simulation.sampler/v1",
        )
        .unwrap(),
        seed: inputs.seed.unwrap(),
        max_cases: step.bound.as_ref().unwrap().parse().unwrap(),
        max_trace_length: inputs.max_trace_length,
        max_steps: limits.simulation.max_steps,
        max_value_bits: inputs.max_value_bits,
        subject: Some(ModelBasedTestSubject {
            packages: binding.packages,
            snapshots: binding.snapshots,
            initial: binding.initial.clone(),
            universes: binding.universes.clone(),
        }),
        expansion: limits.subject.expansion,
        normalization: limits.subject.normalization,
        observation: limits.subject.observation,
        emit: limits.subject.emit,
        exploration: ExplorationLimits {
            max_states: usize::try_from(limits.simulation.max_states).unwrap_or(usize::MAX),
            max_transitions: usize::try_from(limits.simulation.max_transitions)
                .unwrap_or(usize::MAX),
        },
        position_limit: limits.position_limit,
    }
}

fn assert_direct_refusal(failure: ModelBasedTestError, member: &str, cause: &str) {
    let ModelBasedTestError::RequestRefused(record) = failure else {
        panic!("the direct tester must refuse the bound: {failure:?}");
    };
    assert_eq!(
        (record.code, record.cause, record.member),
        ("invalid_runtime_input", cause, member)
    );
}

fn plan_record(mut outcome: PlanOutcome) -> Box<ModelBasedTestRecord> {
    assert_eq!(outcome.dispositions.len(), 1, "{:?}", outcome.dispositions);
    let (name, disposition) = outcome.dispositions.pop().unwrap();
    assert_eq!(name, "tested");
    assert_eq!(disposition.status, PlanStatus::Tested, "{disposition:?}");
    let Some(PlanResult::ModelBasedTest(record)) = disposition.result else {
        panic!("expected a native tester record");
    };
    record
}

fn paired(
    package: &CheckedPackage,
    inputs: &mut PlanInputs<'_>,
    bound_consumed: bool,
    assert_record: impl Fn(&ModelBasedTestRecord),
) {
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let cancel = Cancel::new();
    let plans = emit_verification_plans(
        package,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the checked plan emits");
    let plan = ResolvedPlan::admit(PlanPackage::Source(package), &plans[0], &limits, &cancel)
        .expect("the plan's references are admitted");
    let consumers =
        plan_consumers(&plan, inputs, &limits, &cancel).expect("the subject is admitted");
    assert_eq!(consumers.max_trace_length, ["tested"]);
    let mut request = direct_request(package, &plans[0], inputs, &limits);
    let direct = |request: &ModelBasedTestRequest<'_>| {
        run_model_based_test(
            ModelBasedTestInput::Source(Box::new(ModelCheckInput::source(package))),
            request,
            &NativeAdmission,
            &mut crate::route::TestRoot::with_limits(limits.value, &cancel).exec(),
        )
    };
    let negotiate = std::cell::RefCell::new(SingleCandidate::default());
    let mut execute = |inputs: &PlanInputs<'_>| {
        execute_resolved_plan(
            &plan,
            inputs,
            &Engines::default(),
            &mut *negotiate.borrow_mut(),
            &limits,
            &cancel,
        )
    };
    if bound_consumed {
        assert_eq!(consumers.max_value_bits, ["tested"]);
        let supplied = inputs.max_value_bits.take();
        let trace_length = inputs.max_trace_length.take();
        assert!(
            matches!(execute(inputs), Err(StageFailure::Refused(PlanRefusal::MissingMember {
            member: "max_trace_length", step,
        })) if step == "tested")
        );
        inputs.max_trace_length = trace_length;
        assert!(
            matches!(execute(inputs), Err(StageFailure::Refused(PlanRefusal::MissingMember {
            member: "max_value_bits", step,
        })) if step == "tested")
        );
        inputs.max_value_bits = supplied;
        request.max_value_bits = None;
        request.max_trace_length = None;
        assert_direct_refusal(
            direct(&request).expect_err("trace bound is required first"),
            "max_trace_length",
            "missing-member",
        );
        request.max_trace_length = trace_length;
        assert_direct_refusal(
            direct(&request).expect_err("size bound is required"),
            "max_value_bits",
            "missing-member",
        );
        request.max_value_bits = supplied;
    } else {
        assert!(consumers.max_value_bits.is_empty());
        request.max_value_bits = Some(1);
        assert_direct_refusal(
            direct(&request).expect_err("size bound is unused"),
            "max_value_bits",
            "unknown-member",
        );
        request.max_value_bits = None;
    }
    assert!(negotiate.borrow().calls.borrow().is_empty());
    let plan = plan_record(
        execute(inputs)
            .expect("the plan runs on the admitted input")
            .into_value(),
    );
    let direct = direct(&request).expect("the direct tester runs on the same input");
    for record in [plan.as_ref(), &direct] {
        assert_eq!(record.result, ModelBasedTestEvidence::Tested);
        assert!(
            record.counts.passing > 0,
            "a decided case is required: {record:?}"
        );
        assert_record(record);
    }
    assert_eq!(plan.counts, direct.counts);
    assert_eq!(plan.provenance, direct.provenance);
    assert_eq!(plan.operations, direct.operations);
}

#[test]
#[trace("FR-753-AC-5", "FR-752-AC-12", "FSpec-FR-824-AC-7")]
fn passive_integer_size_bound_depends_on_whether_the_initial_values_are_supplied() {
    let mut model = widget_model();
    widget(&mut model)["operations"] = json!([]);
    let (documents, initial) = widget_documents_from(model);
    let package = checked(PROGRAM, &documents.packages);
    let mut supplied = plan_inputs(&documents, vec![initial], &package, PROGRAM);
    paired(&package, &mut supplied, false, |record| {
        assert!(record.provenance.size_bounded.is_empty());
        assert_eq!(record.max_value_bits, None);
    });
    let mut generated = plan_inputs(&documents, Vec::new(), &package, PROGRAM);
    generated.max_value_bits = Some(1);
    paired(&package, &mut generated, true, |record| {
        assert_three_values(record, &[0, 0])
    });
}

fn assert_three_values(record: &ModelBasedTestRecord, path: &[u32]) {
    let [root] = record.provenance.size_bounded.as_slice() else {
        panic!(
            "one generated Integer root: {:?}",
            record.provenance.size_bounded
        );
    };
    assert_eq!(root.path, path);
    assert_eq!(root.measures, ["value"]);
    assert_eq!(root.values, "3");
    assert_eq!(record.max_value_bits, Some(1));
}

fn inspect_applied(record: &ModelBasedTestRecord) -> bool {
    let operations = record
        .operations
        .as_ref()
        .expect("state tester operation coverage");
    let inspect = operations
        .iter()
        .find(|entry| entry.operation.name == "inspect")
        .expect("inspect has an entry in operation coverage");
    matches!(inspect.status, ModelOperationCoverageStatus::Covered { .. })
}

#[test]
#[trace("FR-753-AC-5", "FR-752-AC-12", "FSpec-FR-824-AC-7")]
fn active_integer_argument_is_generated_by_both_routes() {
    let (documents, initial) = widget_documents();
    let package = checked(PROGRAM, &documents.packages);
    let mut inputs = plan_inputs(&documents, vec![initial], &package, PROGRAM);
    inputs.max_value_bits = Some(1);
    paired(&package, &mut inputs, true, |record| {
        assert_three_values(record, &[1, 0, 0]);
        assert!(
            inspect_applied(record),
            "a generated argument must reach inspect"
        );
    });
}

#[test]
#[trace("FR-753-AC-5", "FR-752-AC-12", "FSpec-FR-824-AC-7")]
fn size_bound_excludes_then_admits_an_operation_result_without_generated_arguments() {
    let mut model = widget_model();
    let inspect = &mut widget(&mut model)["operations"][0];
    inspect["params"] = json!([]);
    inspect["returns"] = json!({"typeRef": "ix://filament/native/Integer", "nullable": false,
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}});
    let (documents, initial) = widget_documents_from(model);
    let source = format!(
        "{PROGRAM}\npost MustReturnTwo using v on Config::Widget::inspect {{ result = 2 }}\n"
    );
    let package = checked(&source, &documents.packages);
    let mut inputs = plan_inputs(&documents, vec![initial], &package, &source);
    for (bits, applied) in [(1, false), (2, true)] {
        inputs.max_value_bits = Some(bits);
        paired(&package, &mut inputs, true, |record| {
            assert_eq!(record.max_value_bits, Some(bits));
            let [root] = record.provenance.size_bounded.as_slice() else {
                panic!("only the operation result needs a size bound");
            };
            assert_eq!(root.path, [2, 0]);
            assert_eq!(root.values, if applied { "7" } else { "3" });
            assert_eq!(
                inspect_applied(record),
                applied,
                "the sole allowed result is 2"
            );
        });
    }
}

#[test]
#[trace("FR-753-AC-5", "FR-752-AC-12", "FSpec-FR-824-AC-7")]
fn finite_generated_roots_consume_no_value_bound() {
    let mut model = widget_model();
    let widget = widget(&mut model);
    widget["fields"][0]["typeRef"] = json!("ix://filament/native/Boolean");
    widget["operations"][0]["params"][0]["typeRef"] = json!("ix://filament/native/Boolean");
    let mut documents = ModelDocuments::new(serde_json::to_vec(&model).unwrap());
    let initial = documents.write(
        "finite-start",
        MODEL_ID,
        vec![json!({
            "population": WIDGETS, "complete": true,
            "objects": [{"key": "widget", "type": WIDGET, "fields": {"code": {"boolean": true}}}]
        })],
    );
    let package = checked(PROGRAM, &documents.packages);
    let mut inputs = plan_inputs(&documents, vec![initial], &package, PROGRAM);
    paired(&package, &mut inputs, false, |record| {
        assert!(record.provenance.size_bounded.is_empty());
        assert!(
            inspect_applied(record),
            "a finite Boolean argument must reach inspect"
        );
    });
}

fn gauge_program(amount_type: &str, guard: &str) -> String {
    PROGRAM.replacen(
        "temporal Reaches",
        &format!(
            r#"dimension Length;
unit metre : Length = rational(1, 1);
object Gauge {{
    amount: {amount_type};
    population gauges;
    operation inspect();
}}
pre AdmittedAmount using v on Gauge::inspect {{ {guard} }}
temporal Reaches"#
        ),
        1,
    )
}

fn gauge_documents(with_integer: bool) -> ModelDocuments {
    let mut model = widget_model();
    let widget = widget(&mut model);
    widget["operations"] = json!([]);
    if !with_integer {
        widget["fields"][0]["typeRef"] = json!("ix://filament/native/Boolean");
    }
    ModelDocuments::new(serde_json::to_vec(&model).unwrap())
}

fn gauge_inputs<'a>(
    documents: &'a ModelDocuments,
    initial: Vec<DocumentRef>,
    package: &CheckedPackage,
    source: &str,
) -> PlanInputs<'a> {
    let mut inputs = plan_inputs(documents, initial, package, source);
    inputs
        .bindings
        .get_mut("tested")
        .unwrap()
        .universes
        .push(PopulationUniverse {
            population: crate::prob_world::source_population(package, "gauges"),
            keys: vec!["gauge".into()],
        });
    inputs
}

fn assert_gauge_value_bound(record: &ModelBasedTestRecord, with_integer: bool) {
    assert!(
        inspect_applied(record),
        "the quantity must satisfy its inspect guard"
    );
    if with_integer {
        assert_three_values(record, &[0, 0]);
        let integer_owner = fsl_semantics::model::key::model_node_key(
            MODEL_ID,
            "model",
            "object_type",
            WIDGET,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the selected Widget has a structural model identity");
        assert_eq!(record.provenance.size_bounded[0].node, integer_owner);
    } else {
        assert!(record.provenance.size_bounded.is_empty());
        assert_eq!(record.max_value_bits, None);
    }
}

#[test]
#[trace("FR-753-AC-5", "FR-752-AC-12", "FSpec-FR-824-AC-7")]
fn generated_bounded_quantity_keeps_its_domain_with_or_without_an_integer_sibling() {
    let source = gauge_program("Quantity<metre>[1 metre, 1 metre]", "self.amount = 1 metre");
    for with_integer in [false, true] {
        let documents = gauge_documents(with_integer);
        let package = checked(&source, &documents.packages);
        let mut inputs = gauge_inputs(&documents, Vec::new(), &package, &source);
        inputs.max_value_bits = with_integer.then_some(1);
        paired(&package, &mut inputs, with_integer, |record| {
            assert_gauge_value_bound(record, with_integer);
        });
    }
}

#[test]
#[trace("FR-753-AC-5", "FR-752-AC-12", "FSpec-FR-824-AC-7")]
fn generated_carried_quantity_uses_its_declared_integral_carrier() {
    // Both legal magnitudes lie outside the sibling Integer's one-bit domain.
    for carrier in ["Int[2, 3]", "Rational[2, 3; 1, 1]"] {
        let source = gauge_program(
            &format!("Quantity<metre, {carrier}>"),
            "convert<Quantity<metre>>(self.amount) >= 2 metre
             and convert<Quantity<metre>>(self.amount) <= 3 metre",
        );
        for with_integer in [false, true] {
            let documents = gauge_documents(with_integer);
            let package = checked(&source, &documents.packages);
            let mut inputs = gauge_inputs(&documents, Vec::new(), &package, &source);
            inputs.max_value_bits = with_integer.then_some(1);
            paired(&package, &mut inputs, with_integer, |record| {
                assert_gauge_value_bound(record, with_integer);
            });
        }
    }
}

fn gauge_snapshot(magnitude: Value) -> Vec<Value> {
    vec![
        json!({"population": WIDGETS, "complete": true,
            "objects": [{"key": "widget", "type": WIDGET, "fields": {"code": {"boolean": true}}}]}),
        json!({"population": "gauges", "complete": true,
        "objects": [{"key": "gauge", "type": "Gauge", "fields": {"amount": {
            "kind": "quantity", "unit": "metre",
            "magnitude": magnitude
        }}}]}),
    ]
}

#[test]
#[trace("FR-753-AC-5", "FR-752-AC-12", "FSpec-FR-824-AC-7")]
fn a_supplied_quantity_in_a_rational_interval_consumes_no_value_bound() {
    let source = gauge_program(
        "Quantity<metre>[1 metre, 2 metre]",
        "self.amount = rational(3, 2) metre",
    );
    let mut documents = gauge_documents(false);
    let rational_snapshot = |numerator: &str| {
        gauge_snapshot(json!({"kind": "rational", "numerator": numerator, "denominator": "2"}))
    };
    let initial = documents.write("supplied-gauge", MODEL_ID, rational_snapshot("3"));
    let out_of_range = documents.write("out-of-range-gauge", MODEL_ID, rational_snapshot("5"));
    let package = checked(&source, &documents.packages);
    let mut inputs = gauge_inputs(&documents, vec![initial], &package, &source);
    paired(&package, &mut inputs, false, |record| {
        assert_gauge_value_bound(record, false);
    });

    inputs.bindings.get_mut("tested").unwrap().initial = vec![out_of_range];
    let plans = emit_verification_plans(
        &package,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let cancel = Cancel::new();
    let plan = ResolvedPlan::admit(PlanPackage::Source(&package), &plans[0], &limits, &cancel)
        .expect("the plan's input identities are admitted");
    let failure = plan_consumers(&plan, &inputs, &limits, &cancel)
        .expect_err("the magnitude is outside the declared interval");
    use fsl_semantics::model::observation::AdmissionFailure;
    let StageFailure::Refused(PlanRefusal::Initial(AdmissionFailure::Refused(record))) = failure
    else {
        panic!("expected bounded quantity admission refusal: {failure:?}");
    };
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "invalid-value");
    assert_eq!(
        record.fields.get("member").map(String::as_str),
        Some("magnitude")
    );
}

#[test]
#[trace("FR-753-AC-5", "FR-752-AC-12", "FSpec-FR-824-AC-7")]
fn supplied_decimal_and_nonintegral_rational_carried_quantities_need_no_value_bound() {
    for (amount_type, guard, magnitude) in [
        (
            "Quantity<metre, Decimal[1, 3; 0, 1; exact]>",
            "convert<Quantity<metre>>(self.amount) = 0.3 metre",
            json!({"kind": "decimal", "coefficient": "3", "scale": "1"}),
        ),
        (
            "Quantity<metre, Rational[1, 3; 1, 2]>",
            "convert<Quantity<metre>>(self.amount) = rational(3, 2) metre",
            json!({"kind": "rational", "numerator": "3", "denominator": "2"}),
        ),
    ] {
        let source = gauge_program(amount_type, guard);
        let mut documents = gauge_documents(false);
        let initial = documents.write(
            "supplied-carried-gauge",
            MODEL_ID,
            gauge_snapshot(magnitude),
        );
        let package = checked(&source, &documents.packages);
        let mut inputs = gauge_inputs(&documents, vec![initial], &package, &source);
        paired(&package, &mut inputs, false, |record| {
            assert_gauge_value_bound(record, false);
        });
    }
}

#[test]
#[trace("FR-753-AC-11", "FR-752-AC-25", "FSpec-FR-824-AC-7")]
fn distinct_quantity_endpoints_preserve_the_unsupported_generation_root() {
    assert_unsupported_quantity_root("Quantity<metre>[1 metre, 2 metre]");
}

#[test]
#[trace("FR-753-AC-11", "FR-752-AC-25", "FSpec-FR-824-AC-7")]
fn finite_nonintegral_carriers_preserve_the_unsupported_generation_root() {
    for carrier in ["Decimal[1, 3; 0, 1; exact]", "Rational[1, 3; 1, 2]"] {
        assert_unsupported_quantity_root(&format!("Quantity<metre, {carrier}>"));
    }
}

fn assert_unsupported_quantity_root(amount_type: &str) {
    use fsl_analyze::analyze::document::PackageRunError;
    use fsl_semantics::model::domain_package::DomainPackageRecord;

    let source = gauge_program(amount_type, "true");
    let documents = gauge_documents(false);
    let package = checked(&source, &documents.packages);
    let gauge = package
        .checker_record()
        .source_packages()
        .iter()
        .flat_map(|source| &source.records)
        .find_map(|record| match record {
            DomainPackageRecord::ObjectType(gauge)
                if gauge.key.node.rsplit('/').next() == Some("Gauge") =>
            {
                Some(&gauge.key)
            }
            _ => None,
        })
        .expect("the authored Gauge type is retained");
    let gauge = fsl_semantics::model::key::model_node_key(
        &gauge.package,
        "model",
        "object_type",
        &gauge.node,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the source Gauge has a structural model identity");
    let plans = emit_verification_plans(
        &package,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the checked plan emits");
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let cancel = Cancel::new();
    let mut inputs = gauge_inputs(&documents, Vec::new(), &package, &source);
    let assert_root = |error: &ModelBasedTestError| {
        assert_eq!(
            error.catalog_code(),
            CatalogCode::new("unsupported_construct", "expression-form")
        );
        let ModelBasedTestError::UnsupportedValueBound { node, path } = error else {
            panic!("expected the original quantity generation refusal: {error:?}");
        };
        assert_eq!(node, &gauge);
        assert_eq!(path, &[0, 0]);
    };
    for bits in [None, Some(1)] {
        inputs.max_value_bits = bits;
        let direct = run_model_based_test(
            ModelBasedTestInput::Source(Box::new(ModelCheckInput::source(&package))),
            &direct_request(&package, &plans[0], &inputs, &limits),
            &NativeAdmission,
            &mut crate::route::TestRoot::with_limits(limits.value, &cancel).exec(),
        )
        .expect_err("a rational interval has no indexed native generator");
        assert_root(&direct);

        let mut negotiate = SingleCandidate::default();
        let outcome = execute_plan(
            &package,
            &plans[0],
            &inputs,
            &Engines::default(),
            &mut negotiate,
            &limits,
            &cancel,
        )
        .expect("the plan retains the tester's refusal on its step")
        .into_value();
        let [(name, step)] = outcome.dispositions.as_slice() else {
            panic!(
                "expected one tester disposition: {:?}",
                outcome.dispositions
            );
        };
        assert_eq!(name, "tested");
        assert_eq!(step.status, PlanStatus::Unsupported);
        let Some(PlanResult::PackageRefused {
            failure: Some(failure),
            ..
        }) = &step.result
        else {
            panic!("expected the original tester failure: {step:?}");
        };
        let PackageRunError::ModelTestPreparation(original) = failure.as_ref() else {
            panic!("expected the tester's preparation failure: {failure:?}");
        };
        assert_root(original);
        assert!(negotiate.calls.borrow().is_empty());
    }
}

#[test]
#[trace("FSpec-FR-824-AC-7")]
fn only_the_unbounded_string_consumes_a_value_bound() {
    use filament_exact::{
        BoundedQuantityType, CollectionKind, CollectionType, Quantity, StorageBox, UnitId,
        ValueType,
    };
    use filament_semantic_value::declaration::TypeEnvironment;
    use fsl_eval::simulation::model::model_based_test_types_need_value_bits;
    use fsl_replay_base::test_support::{fixture_bounds, fixture_rational, fixture_storage};

    let bounds = fixture_bounds();
    let storage = fixture_storage();
    let types = TypeEnvironment::bounded([], [], Default::default(), bounds, storage)
        .expect("an empty environment admits");
    let unit = || {
        UnitId::Compound(
            StorageBox::admitted(Vec::new(), bounds, storage).expect("dimensionless unit fits"),
        )
    };
    let quantity = || Quantity::new(fixture_rational(1, 1), unit());
    let finite_quantity = ValueType::bounded_quantity(
        BoundedQuantityType::construct(unit(), Some(quantity()), Some(quantity()), bounds, storage)
            .expect("singleton quantity bounds"),
        bounds,
        storage,
    )
    .expect("finite quantity fits");
    let clocks = ValueType::collection(
        CollectionType::new(CollectionKind::Set, ValueType::ClockReference, None),
        bounds,
        storage,
    )
    .expect("clock collection fits");
    assert!(!model_based_test_types_need_value_bits(
        vec![finite_quantity, clocks],
        &types,
        bounds,
        storage
    )
    .expect("finite quantity and clock classification"));
    assert!(model_based_test_types_need_value_bits(
        vec![ValueType::String],
        &types,
        bounds,
        storage
    )
    .expect("String is class S"));
}

#[test]
#[trace("FR-753-AC-5", "FSpec-FR-824-AC-7")]
fn a_foreign_model_cannot_supply_the_initial_snapshot_or_demand_its_value_bound() {
    const FOREIGN_ID: &str = "acme/foreign";
    let foreign_model = widget_model().to_string().replace(MODEL_ID, FOREIGN_ID);
    let mut model = widget_model();
    let selected = widget(&mut model);
    selected["fields"][0]["typeRef"] = json!("ix://filament/native/Boolean");
    selected["operations"] = json!([]);
    let mut documents = ModelDocuments::new(serde_json::to_vec(&model).unwrap());
    documents.packages = fsl_model_intake::package_input(
        [documents.document.as_slice(), foreign_model.as_bytes()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("both domain packages are admitted");
    let selected = documents.write(
        "selected",
        MODEL_ID,
        vec![json!({
            "population": WIDGETS, "complete": true,
            "objects": [{"key": "widget", "type": WIDGET, "fields": {"code": {"boolean": true}}}]
        })],
    );
    let foreign = documents.write(
        "foreign",
        FOREIGN_ID,
        vec![json!({
            "population": "ix://acme/foreign/widgets", "complete": true,
            "objects": [{"key": "widget", "type": "ix://acme/foreign/Widget",
                "fields": {"code": {"integer": "1"}}}]
        })],
    );
    let selected_provision =
        DocumentProvision::from([(selected.clone(), documents.snapshots[&selected].clone())]);
    let source = PROGRAM.replace(
        "model Config = \"acme/orders\";",
        &format!("model Config = \"{MODEL_ID}\";\nmodel Foreign = \"{FOREIGN_ID}\";"),
    );
    let package = checked(&source, &documents.packages);
    let plans = emit_verification_plans(
        &package,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the two-model plan emits");
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let cancel = Cancel::new();
    let plan = ResolvedPlan::admit(PlanPackage::Source(&package), &plans[0], &limits, &cancel)
        .expect("the plan names the selected Widget model");
    let mut inputs = plan_inputs(&documents, vec![foreign], &package, &source);
    let negotiate = std::cell::RefCell::new(SingleCandidate::default());
    let mut execute = |inputs: &PlanInputs<'_>| {
        execute_resolved_plan(
            &plan,
            inputs,
            &Engines::default(),
            &mut *negotiate.borrow_mut(),
            &limits,
            &cancel,
        )
    };
    let direct = |inputs: &PlanInputs<'_>| {
        run_model_based_test_in_model(
            ModelBasedTestInput::Source(Box::new(ModelCheckInput::source(&package))),
            &direct_request(&package, &plans[0], inputs, &limits),
            MODEL_ID,
            &NativeAdmission,
            &mut crate::route::TestRoot::with_limits(limits.value, &cancel).exec(),
        )
    };
    assert!(matches!(
        execute(&inputs),
        Err(StageFailure::Refused(PlanRefusal::Initial(_)))
    ));
    let failure = direct(&inputs).expect_err("the selected tester cannot use the foreign snapshot");
    assert!(
        matches!(failure, ModelBasedTestError::RequestRefused(refused)
            if (refused.code, refused.cause, refused.member)
                == ("invalid_model_binding", "wrong-model-selection", "subject"))
    );
    assert!(negotiate.borrow().calls.borrow().is_empty());

    // With no initial snapshot, only the selected universe is provisioned.
    // Both model packages are still available to the plan and the tester.
    for initial in [vec![selected], Vec::new()] {
        let binding = inputs.bindings.get_mut("tested").unwrap();
        binding.initial = initial;
        binding.snapshots = &selected_provision;
        let consumers =
            plan_consumers(&plan, &inputs, &limits, &cancel).expect("selected input is admitted");
        assert!(
            consumers.max_value_bits.is_empty(),
            "the foreign Integer roots cannot demand the bound"
        );
        let plan_record = plan_record(execute(&inputs).expect("selected model runs").into_value());
        let direct_record = direct(&inputs).expect("selected tester runs directly");
        assert!(plan_record.counts.passing > 0);
        assert_eq!(plan_record.counts, direct_record.counts);
        assert!(plan_record.provenance.size_bounded.is_empty());
        assert!(direct_record.provenance.size_bounded.is_empty());
    }
}
