// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::spine::call_fixtures::{fixture_unit, lookup_driver_context, lookup_driver_fixture};
use crate::spine::{
    run, Call, CallArgument, CallOutcome, CallSnapshot, CallValue, DependencyInput, RunRefusal,
    SpineLimits, WireArgument,
};
use crate::Operation;
use filament_exact::{Cancel, Value};
use filament_semantic_value::catalog::Category;
use ix_trace_rs::trace;

#[trace("FSpec-FR-650-AC-4", "FR-255-AC-1", "FR-255-AC-9")]
#[test]
fn snapshot_population_admission_keeps_typed_incomplete_distinct_from_empty_and_complete() {
    use fsl_semantics::model::population::PopulationAdmissionLimits;

    const MODEL: &str = include_str!("../../../../examples/config-version/model.semantic-ir.json");
    const PACKAGE: &str = "example/config-version";
    let program_source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {PACKAGE:?};\n\
         function accepted using v(p: Population<Config::ConfigVersion>[2]): Boolean pure {{ true }}\n"
    );
    let packages = fsl_model_intake::package_input(
        [MODEL.as_bytes()],
        crate::test_support::fixture_bounds(),
        crate::test_support::fixture_storage(),
    )
    .expect("the config-version model admits");
    let population = format!("ix://{PACKAGE}/config_history");
    let snapshot = |members: &[(&str, i64)]| {
        let objects: Vec<_> = members
            .iter()
            .map(|(key, version)| {
                serde_json::json!({
                    "key": key,
                    "type": format!("ix://{PACKAGE}/ConfigVersion"),
                    "fields": {
                        "versionNumber": {"integer": version.to_string()},
                        "parent": {"absent": {}}
                    }
                })
            })
            .collect();
        let bytes = serde_json::json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "t", "identity": "ix://t/call"},
            "observation": "current",
            "anchor": {"kind": "handler", "name": "validate"},
            "model": {"identity": PACKAGE},
            "populations": [{"population": population, "complete": true, "objects": objects}]
        })
        .to_string();
        crate::spine::SuppliedObservation::from_document("snapshot", bytes.into_bytes())
            .expect("the test snapshot parses")
    };
    let invoke = |members: &[(&str, i64)], admission_limits| {
        run(crate::RunRequest::new(
            fixture_unit("qsl-4096-population-call.native", &program_source),
            &packages,
            &DependencyInput::default(),
            SpineLimits::default(),
            &Call {
                clocks: Default::default(),
                wire_arguments: vec![WireArgument {
                    parameter: "p".to_owned(),
                    value: fsl_foundation::unique_json::Deep::new(
                        serde_json::json!({"population": population}),
                    ),
                    selected_object: None,
                }],
                canonical_values: false,
                snapshot: Some(CallSnapshot {
                    observation: snapshot(members),
                    limits: fsl_semantics::model::observation::ObservationLimits::default(),
                    admission_limits,
                    relationship_selection: None,
                    relationship_extents: None,
                    relationship_navigation: None,
                }),
                function: "accepted".to_owned(),
                arguments: Vec::new(),
                accounting: crate::limits::default_value_limits(),
                storage: filament_eval::StorageLimits::default(),
                supplied: Default::default(),
                backend: filament_eval::ExecutionBackendChoice::Interpreter,
                live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
            },
            &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
            &Cancel::new(),
        ))
        .map(|execution| execution.outcome)
    };

    let refusal = invoke(
        &[("root", 1)],
        PopulationAdmissionLimits::default().with_population_members(0),
    )
    .expect_err("the named required population is incomplete at the caller's limit");
    assert_eq!(refusal.category(), Category::Incomplete);
    let projected = crate::outcome::OutcomeDocument::from_run_refusal(
        crate::Operation::Execute,
        refusal.as_ref(),
    );
    assert_eq!(projected.category(), Category::Incomplete);
    let projected_result: serde_json::Value =
        serde_json::to_value(projected.result_data()).expect("typed result serializes");
    assert_eq!(projected_result["kind"], "incomplete");
    assert_eq!(projected_result["limit"], "admission.population_members");
    let [diagnostic] = projected.diagnostics() else {
        panic!("one population admission diagnostic");
    };
    let [refusal_code, expected_code] = [
        refusal.code(),
        fsl_foundation::diagnostic::Code::StageLimitExceeded,
    ];
    let RunRefusal::PopulationIncomplete {
        position: 0,
        incomplete,
    } = *refusal
    else {
        panic!("population admission must preserve its typed incomplete result");
    };
    assert_eq!(refusal_code, expected_code);
    assert_eq!(
        incomplete.cause,
        fsl_foundation::stop_record::StopCause::SearchLimit
    );
    assert_eq!(incomplete.setting, Some("admission.population_members"));
    assert_eq!(incomplete.bound, Some(0));
    let needed = incomplete.needed.expect("one member exceeds a zero bound");
    assert_eq!(needed.unit, fsl_foundation::stop_record::StopUnit::Count);
    assert_eq!(needed.amount, filament_exact::Needed::Exact(1));
    use filament_semantic_value::catalog::CatalogCoded as _;
    let denial = fsl_foundation::diagnostic::LimitExceeded::new(
        fsl_foundation::Setting::AdmissionPopulationMembers,
        0,
        1,
    );
    assert_eq!(denial.catalog_code().cause(), "node-count-exceeded");
    let mut fields = denial.catalog_fields().expect("a limit carries its fields");
    fields.insert("position", "0".to_owned());
    assert_eq!(
        diagnostic.details(),
        serde_json::to_value(fields).unwrap().as_object()
    );

    let empty = invoke(&[], PopulationAdmissionLimits::default())
        .expect("an empty complete population is admissible");
    assert!(matches!(
        empty,
        CallOutcome::Completed(CallValue::Boolean(true))
    ));

    let complete = invoke(
        &[("root", 1), ("next", 2)],
        PopulationAdmissionLimits::default(),
    )
    .expect("a population within the default caller limit is admissible");
    assert!(matches!(
        complete,
        CallOutcome::Completed(CallValue::Boolean(true))
    ));
}

/// FR-286-AC-7 (TC-792): the present lookup through the public run entry
/// serializes through `OutcomeDocument::from_run` as one `execute` document
/// whose `result` carries the returned Reference's universe, type and object
/// identity, and a function returning its second admitted Reference
/// serializes that one, not its first argument.
#[test]
#[trace("TC-792", "FR-286-AC-7")]
fn tc_792_reference_completions_serialize_the_returned_reference() {
    use crate::outcome::OutcomeDocument;

    let fixture = lookup_driver_fixture(
        "function query using v(p: Population<M::Gadget>[1], r: M::Gadget): M::Gadget pure { lookup<M::Gadget>(p, r) absent refused }\n\
         function second using v(a: M::Gadget, b: M::Gadget): M::Gadget pure { b }",
    );
    let (objects, population, present, other) = lookup_driver_context(&fixture);
    let invoke = |function: &str, arguments: Vec<CallArgument>| {
        run(crate::RunRequest::new(
            fixture_unit("tc-792-lookup.native", &fixture.source),
            &fixture.packages,
            &DependencyInput::default(),
            SpineLimits::default(),
            &Call::new(
                function.to_owned(),
                arguments,
                crate::limits::default_value_limits(),
                Default::default(),
            ),
            &objects,
            &Cancel::new(),
        ))
        .map(|execution| execution.outcome)
    };
    let argument = |parameter: &str, value| CallArgument {
        parameter: parameter.to_owned(),
        value,
    };
    let document_of = |result: &mut Result<CallOutcome, Box<RunRefusal>>,
                       expected: &filament_exact::ObjectReference| {
        let document =
            OutcomeDocument::from_run(result, None).expect("non-semantic run outcome serializes");
        assert_eq!(document.operation(), Operation::Execute);
        assert_eq!(document.category(), Category::Success);
        assert_eq!(
            serde_json::to_value(document.result_data()).expect("typed result serializes"),
            serde_json::json!({"kind": "completed", "value": crate::spine::CallValue::Reference(expected.clone()).form(
                crate::test_support::fixture_bounds(),
                crate::test_support::fixture_storage(),
            ).expect("fixture reference form")})
        );
    };

    let mut looked_up = invoke(
        "query",
        vec![
            argument("p", Value::Population(population)),
            argument("r", Value::Reference(present.clone())),
        ],
    );
    assert!(matches!(
        &looked_up,
        Ok(CallOutcome::Completed(CallValue::Reference(got))) if *got == present
    ));
    document_of(&mut looked_up, &present);

    assert_ne!(present, other);
    let mut returned = invoke(
        "second",
        vec![
            argument("a", Value::Reference(present)),
            argument("b", Value::Reference(other.clone())),
        ],
    );
    assert!(matches!(
        &returned,
        Ok(CallOutcome::Completed(CallValue::Reference(got))) if *got == other
    ));
    document_of(&mut returned, &other);
}

#[test]
#[trace("TC-781", "FR-296-AC-2")]
fn an_unsupplied_backend_refusal_reaches_the_outcome_document() {
    use crate::outcome::OutcomeDocument;
    use filament_eval::ExecutionBackendChoice;
    use fsl_foundation::{Code, SourceIdentity};
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    // No stage runs: empty bytes would refuse at the source stage.
    let mut call = Call::new(
        "seven".to_owned(),
        vec![],
        crate::limits::default_value_limits(),
        Default::default(),
    );
    call.backend = ExecutionBackendChoice::Jit;
    let refusal = run(crate::RunRequest::new(
        crate::CompileUnit {
            source: SourceIdentity::new("agent-ix", "execution-seam"),
            package_name: "fixture".to_owned(),
            path: "spine-run.native",
            bytes: b"",
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
        &call,
        &ObjectEnvironment::default(),
        &Cancel::new(),
    ))
    .expect_err("refuses");
    assert!(matches!(*refusal, RunRefusal::Unsupported(_)));
    assert_eq!(refusal.code(), Code::UnimplementedCapability);
    assert_eq!(refusal.category(), Category::Unsupported);
    let document =
        OutcomeDocument::from_run(&mut Err(refusal), None).expect("run refusal serializes");
    assert_eq!(document.category(), Category::Unsupported);
    assert_eq!(document.diagnostics()[0].code(), "unimplemented_capability");
    assert_eq!(
        document.diagnostics()[0].cause(),
        Some("backend-not-supplied")
    );
}
