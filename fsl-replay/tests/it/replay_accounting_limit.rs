// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay accounting and recompile-limit behavior for TC-921.

use std::collections::BTreeMap;

use filament_exact::ScalarLimits;
use filament_semantic_value::catalog::Category;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::diagnostic::Code;
use fsl_replay::settle::replay_result_function_json;
use fsl_replay::spine::SpineStage;
use fsl_replay::{
    call_site, CallSiteUnit, CanonicalAssignment, DependencyInput, DisagreementCause, Identifier,
    QualifiedName, ReplayLimits, ReplayPackage, ReplayRefusal, ReplayRequest, ReplayRequestWire,
    ReplayResultVerdict, ReplaySource, RequestClocks, RequestTargetWire, SourceIdentity,
    StateEnvironment, WitnessValue,
};
use ix_trace_rs::trace;
use serde_json::json;

mod function_observation;

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function p using v(x: Int[0, 9]): Boolean pure { x < 5 and x >= 0 and x != 8 }\n";

const S3_LIMIT_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function small using v(x: Int[0, 9]): Boolean pure { x < 5 }\n\
    function flag using v(b: Boolean): Boolean pure { b }\n\
    function id using v(x: Int[0, 9]): Int[0, 9] pure { x }\n\
    function lt using v(a: Int[0, 9], b: Int[0, 9]): Boolean pure { a < b }\n\
    function maybe using v(t: Option<Boolean>): Boolean pure { true }\n\
    function f using v(x: Int[0, 9]): Integer pure { x + 1 }\n\
    function p using v(x: Int[0, 9]): Boolean pure { f(x) > 3 }\n";

const RATIONAL_LIMIT_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    dimension Length;\n\
    unit m : Length = rational(1, 1);\n\
    function p using v(x: Int[0, 9]): Boolean pure { x < 5 and 255 m <= 3 m }\n";

const DECIMAL_SCALE_LIMIT_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    dimension Length;\n\
    unit m : Length = rational(1, 1);\n\
    unit cm : Length = decimal(1, 2) * m;\n\
    function p using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";

const DECIMAL_LITERAL_LIMIT_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function p using v(x: Decimal[0, 1000; 0, 3; exact]): Boolean pure {\
        x = decimal(123, 3) and x = decimal(1000, 3) }\n";

const UNLIMITED: ScalarLimits = ScalarLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
    work_units: u64::MAX,
    result_units: u64::MAX,
    projection_bytes: u64::MAX,
};

const OBSERVATION_IDENTITY: &str = "ix://test/observation/tc-921-replay-accounting-limit";

fn source_documents() -> Vec<Vec<u8>> {
    let invocation = fsl_replay::InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    };
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: OBSERVATION_IDENTITY.to_owned(),
    };
    fsl_replay_base::test_support::function_source_documents(&invocation, &observation)
}

fn request(source_text: &str, function: &str, argument: i64) -> ReplayRequestWire {
    request_with_value(
        source_text,
        function,
        WitnessValue::Integer(i128::from(argument)),
    )
}

fn request_with_value(source_text: &str, function: &str, value: WitnessValue) -> ReplayRequestWire {
    let source = SourceIdentity::new("agent-ix", "test:tc-921");
    let name = QualifiedName::new(vec![Identifier::new(function).expect("function identifier")])
        .expect("qualified function name");
    let site = call_site(
        &fsl_cst::ParserContext::new(),
        source.clone(),
        CallSiteUnit::new("fixture".to_owned(), "unit.native", source_text.as_bytes()),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        &RequestClocks::default(),
        &name,
    )
    .expect("the fixture compiles");
    ReplayRequestWire {
        certificate: None,
        profile_selections: vec![],
        package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes)
            .expect("the checked package reads"),
        dependencies: vec![],
        replay_target: RequestTargetWire::function(name, site.site.declaration.clone()),
        source: ReplaySource::Input(vec![CanonicalAssignment {
            parameter: site.site.parameters[0].1.clone(),
            value,
        }]),
        invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        observation: Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: OBSERVATION_IDENTITY.to_owned(),
        }),
        source_invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        obligation_identity: site.site.obligation_identity().clone(),
        backend: "kani-backend-1".to_owned(),
        state_environment: StateEnvironment::new(vec![]),
        accounting_limits: UNLIMITED,
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![(
            "agent-ix".to_owned(),
            "test:tc-921".to_owned(),
            source_text.as_bytes().to_vec(),
        )],
        documents: source_documents(),
    }
}

fn execute_as_source(
    request: ReplayRequest,
    limits: ReplayLimits,
) -> Result<fsl_replay::ReplayResult, ReplayRefusal> {
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: u64::MAX,
            output_bytes: u64::MAX,
        },
    );
    let result = fsl_replay::replay(fsl_replay::ReplayJob::new(
        Ok(request),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits,
        &mut owner,
    ));
    assert_eq!(
        owner.work_units(),
        0,
        "job mismatch must precede observation admission: {result:?}"
    );
    result
}

#[trace("FR-071-AC-7")]
#[test]
fn replay_rejects_an_admission_over_the_job_limit_without_an_s1_override() {
    let wire = request(SOURCE, "p", 3);
    assert!(wire.stage_limits.is_empty());
    let request =
        fsl_replay::decode_replay_request(wire, ReplayLimits::default()).expect("admitted");
    let other = request.clone();
    assert!(fsl_replay::replay(fsl_replay::ReplayJob::new(
        Ok(other),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        ReplayLimits::default(),
        &mut OutputAdmission::new(OutputAdmissionLimits {
            work_units: u64::MAX,
            output_bytes: u64::MAX
        }),
    ))
    .is_ok());
    let larger = ReplayLimits::default().with_input_bytes(u64::MAX);
    assert!(matches!(
        execute_as_source(request.clone(), larger),
        Err(ReplayRefusal::Request(
            fsl_replay::ReplayRequestRefusal::AdmissionMismatch
        ))
    ));
    let result = execute_as_source(request, ReplayLimits::default().with_input_bytes(1));
    assert!(
        matches!(
            result,
            Err(ReplayRefusal::Request(
                fsl_replay::ReplayRequestRefusal::BoundExceeded(_)
            ))
        ),
        "{result:?}"
    );
}

#[trace("FR-071-AC-5", "FR-850-AC-1")]
#[test]
fn replay_rejects_a_package_only_provision_on_the_source_route() {
    let mut wire = request(SOURCE, "p", 3);
    wire.byte_provision.clear();
    let limits = ReplayLimits::default();
    assert!(matches!(
        fsl_replay::decode_replay_request(wire.clone(), limits),
        Err(fsl_replay::ReplayRequestRefusal::IncompleteByteProvision { .. })
    ));
    let request =
        fsl_replay::decode_replay_request_package_route(wire, limits).expect("package admission");
    let result = execute_as_source(request, limits);
    assert!(
        matches!(
            result,
            Err(ReplayRefusal::Request(
                fsl_replay::ReplayRequestRefusal::AdmissionMismatch
            ))
        ),
        "{result:?}"
    );
}

/// TC-921 (FR-263-AC-5): accounting work exhaustion is an incomplete
/// no-value result, while an S3 work limit remains a located stage refusal.
#[trace("TC-921", "FR-263-AC-5")]
#[test]
fn accounting_work_limit_stops_execution_and_s3_limit_stays_a_stage_refusal() {
    let mut wire = request(SOURCE, "p", 3);
    wire.stage_limits
        .insert("accounting.work_units".to_owned(), 1);
    let result = crate::replay_with_model_input(wire, ReplayLimits::default())
        .expect("the request is admitted");
    assert!(result.pre_call_limit().is_none());
    assert_eq!(result.category(), Category::Incomplete);
    let Some(DisagreementCause::NoValue { proved, replayed }) = result.disagreement() else {
        panic!("accounting exhaustion preserves its no-value disagreement");
    };
    assert_eq!(
        *proved,
        ReplayResultVerdict::from_category(Category::Violation)
    );
    assert_eq!(
        *replayed,
        ReplayResultVerdict::from_category(Category::Incomplete)
    );
    let fsl_replay::ReplayResult::Input(input) = &result else {
        panic!("accounting exhaustion returns an input arm, got {result:?}");
    };
    assert_eq!(input.value(), None);
    let limit = result.limit().expect("execution names its denied charge");
    assert_eq!(limit.limit_kind, filament_exact::LimitKind::WorkUnits);
    assert_eq!(limit.limit, 1);
    assert_eq!(limit.consumed, 1);
    assert_eq!(limit.next_charge, filament_exact::Integer::from(1_i64));
    assert_eq!(
        limit.charge_point,
        filament_exact::ChargePoint::OrderingOperands
    );
    let mut output_owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 1_000,
        output_bytes: 16_384,
    });
    let json = replay_result_function_json(&result, Some(&mut output_owner))
        .expect("the incomplete result serializes under its output owner");
    assert!(output_owner.output_bytes() > 0);
    let written: serde_json::Value = serde_json::from_str(&json).expect("the result is JSON");
    assert_eq!(written["arm"], "input");
    assert_eq!(written["category"], "incomplete");
    assert_eq!(written["value"], serde_json::Value::Null);
    assert_eq!(
        written["limit"],
        serde_json::json!({
            "kind": "work_units",
            "bound": "1",
            "counter": "2",
            "field": "work_units",
            "setting": "accounting.work_units",
            "consumed": "1",
            "next_charge": "1",
            "charge_point": "ordering.operands"
        })
    );
    let mut wire = request(S3_LIMIT_SOURCE, "small", 7);
    wire.stage_limits.insert("s3.work_units".to_owned(), 0);
    let refused = crate::replay_with_model_input(wire, ReplayLimits::default())
        .expect_err("zero S3 work refuses");
    let ReplayRefusal::Recompile { refusal, .. } = &refused else {
        panic!("expected an S3 refusal, got {refused:?}");
    };
    assert_eq!(refusal.stage(), SpineStage::Check);
    assert_eq!(refusal.code(), Code::StageLimitExceeded);
    let limit = refusal
        .limit()
        .expect("the stage refusal carries its limit");
    assert_eq!(limit.setting().name(), "s3.work_units");
    assert_eq!(limit.configured_bound(), 0);
    assert_eq!(limit.actual(), 15);
}

/// TC-737's replay route maps each reached S1/S3 setting to its named
/// recompile limit. The `s1.diagnostics` row is intentionally exercised
/// separately below: raising it exposes the syntax error rather than
/// recompiling, so FR-263-AC-2 names `s1.diagnostics` as cutting the report.
#[trace("FR-263-AC-2", "FR-263-AC-4")]
#[test]
fn replay_recompile_applies_each_s1_s3_setting_and_omitted_defaults() {
    let make_request = |source: &str, function: &str| {
        if source == DECIMAL_LITERAL_LIMIT_SOURCE {
            request_with_value(
                source,
                function,
                WitnessValue::Decimal {
                    coefficient: filament_exact::Integer::from(123_i64),
                    scale: filament_exact::Integer::from(3_i64),
                },
            )
        } else {
            request(source, function, 3)
        }
    };
    let stage_cases = [
        (
            "s1.input_bytes",
            SOURCE,
            "p",
            1,
            512 * 1024,
            SpineStage::Source,
            161,
        ),
        ("s1.tokens", SOURCE, "p", 0, 100_000, SpineStage::Source, 1),
        ("s1.nodes", SOURCE, "p", 0, 50_000, SpineStage::Source, 1),
        (
            "s1.work_units",
            SOURCE,
            "p",
            0,
            1_000_000,
            SpineStage::Source,
            1,
        ),
        ("s3.nodes", SOURCE, "p", 0, 100_000, SpineStage::Check, 1),
        (
            "s3.input_bytes",
            SOURCE,
            "p",
            1,
            16_777_216,
            SpineStage::Check,
            385,
        ),
        (
            "s3.work_units",
            S3_LIMIT_SOURCE,
            "small",
            0,
            16_777_216,
            SpineStage::Check,
            15,
        ),
        (
            "s3.rational_bits",
            RATIONAL_LIMIT_SOURCE,
            "p",
            1,
            65_536,
            SpineStage::Check,
            8,
        ),
        (
            "s3.decimal_scale",
            DECIMAL_SCALE_LIMIT_SOURCE,
            "p",
            1,
            4_096,
            SpineStage::Assembly,
            2,
        ),
        (
            "s3.decimal_literal_scale",
            DECIMAL_LITERAL_LIMIT_SOURCE,
            "p",
            1,
            65_535,
            SpineStage::Check,
            3,
        ),
        (
            "s3.decimal_literal_scale_total",
            DECIMAL_LITERAL_LIMIT_SOURCE,
            "p",
            4,
            1_048_576,
            SpineStage::Check,
            6,
        ),
    ];

    for (setting, source, function, bound, raised, stage, actual) in stage_cases {
        let mut tight = make_request(source, function);
        tight.stage_limits.insert(setting.to_owned(), bound);
        let refused = crate::replay_with_model_input(tight, ReplayLimits::default())
            .expect_err("the request must refuse at its configured stage bound");
        let ReplayRefusal::Recompile { refusal, .. } = &refused else {
            panic!("{setting} must be a recompile refusal, got {refused:?}");
        };
        assert_eq!(refusal.stage(), stage, "{setting}");
        assert_eq!(refusal.code(), Code::StageLimitExceeded, "{setting}");
        let limit = refusal
            .limit()
            .unwrap_or_else(|| panic!("{setting} refusal carries a limit"));
        assert_eq!(limit.setting().name(), setting);
        assert_eq!(limit.configured_bound(), bound);
        assert_eq!(limit.actual(), actual, "{setting}");

        let mut fits = make_request(source, function);
        fits.stage_limits.insert(setting.to_owned(), raised);
        assert!(
            crate::replay_with_model_input(fits, ReplayLimits::default()).is_ok(),
            "raising {setting} to {raised} lets the same source recompile"
        );
    }

    let invalid = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function p using v(x: Int[0, 9]): Boolean pure { x < 5 } $\n";
    let mut diagnostic_limit = request(SOURCE, "p", 3);
    diagnostic_limit.byte_provision[0].2 = invalid.as_bytes().to_vec();
    diagnostic_limit
        .stage_limits
        .insert("s1.diagnostics".to_owned(), 0);
    let refused = crate::replay_with_model_input(diagnostic_limit.clone(), ReplayLimits::default())
        .expect_err("the diagnostic ceiling is reached");
    let ReplayRefusal::Recompile { refusal, .. } = &refused else {
        panic!("expected a parser refusal, got {refused:?}");
    };
    assert_eq!(refusal.stage(), SpineStage::Source);
    assert_eq!(refusal.code(), Code::InvalidSyntax);
    assert_eq!(refusal.cause(), Some("diagnostic-list-cut"));
    assert!(
        refusal.limit().is_none(),
        "the parser returns a syntax diagnostic without typed reached-limit data"
    );
    let diagnostic_message = refusal.to_string();
    assert!(
        diagnostic_message.contains("diagnostic list was cut after 0 syntax errors"),
        "{diagnostic_message}"
    );
    assert!(
        diagnostic_message.contains("raise s1.diagnostics"),
        "{diagnostic_message}"
    );

    diagnostic_limit
        .stage_limits
        .insert("s1.diagnostics".to_owned(), 100);
    let raised = crate::replay_with_model_input(diagnostic_limit, ReplayLimits::default())
        .expect_err("raising the diagnostic ceiling reveals the syntax error");
    let ReplayRefusal::Recompile { refusal, .. } = &raised else {
        panic!("expected the same source's syntax refusal, got {raised:?}");
    };
    assert_eq!(refusal.stage(), SpineStage::Source);
    assert_eq!(refusal.code(), Code::InvalidSyntax);
    assert_eq!(refusal.cause(), Some("invalid-token"));

    assert!(
        crate::replay_with_model_input(request(SOURCE, "p", 3), ReplayLimits::default()).is_ok(),
        "a request with no stage entries recompiles at the published defaults"
    );
}

/// TC-921: replay's accounting entries replace exactly the named counter.
#[trace("TC-921", "FR-263-AC-4")]
#[test]
fn replay_accounting_entries_replace_only_the_named_counter() {
    let base = ScalarLimits {
        integer_bits: 101,
        decimal_digits: 102,
        scale_expansion: 103,
        text_input_bytes: 104,
        text_scalars: 105,
        normalized_scalars: 106,
        unit_edges: 107,
        value_occurrences: 108,
        work_units: 109,
        result_units: 110,
        projection_bytes: 110,
    };
    let cases = [
        (
            "accounting.integer_bits",
            201,
            ScalarLimits {
                integer_bits: 201,
                ..base
            },
        ),
        (
            "accounting.decimal_digits",
            202,
            ScalarLimits {
                decimal_digits: 202,
                ..base
            },
        ),
        (
            "accounting.scale_expansion",
            203,
            ScalarLimits {
                scale_expansion: 203,
                ..base
            },
        ),
        (
            "accounting.text_input_bytes",
            204,
            ScalarLimits {
                text_input_bytes: 204,
                ..base
            },
        ),
        (
            "accounting.text_scalars",
            205,
            ScalarLimits {
                text_scalars: 205,
                ..base
            },
        ),
        (
            "accounting.normalized_scalars",
            206,
            ScalarLimits {
                normalized_scalars: 206,
                ..base
            },
        ),
        (
            "accounting.unit_edges",
            207,
            ScalarLimits {
                unit_edges: 207,
                ..base
            },
        ),
        (
            "accounting.value_occurrences",
            208,
            ScalarLimits {
                value_occurrences: 208,
                ..base
            },
        ),
        (
            "accounting.work_units",
            209,
            ScalarLimits {
                work_units: 209,
                ..base
            },
        ),
        (
            "accounting.result_units",
            210,
            ScalarLimits {
                result_units: 210,
                ..base
            },
        ),
        (
            "accounting.projection_bytes",
            211,
            ScalarLimits {
                projection_bytes: 211,
                ..base
            },
        ),
    ];

    for (setting, bound, expected) in cases {
        let mut wire = request(SOURCE, "p", 3);
        wire.accounting_limits = base;
        wire.stage_limits.insert(setting.to_owned(), bound);
        assert_eq!(wire.effective_accounting_limits(), expected, "{setting}");

        let decoded = fsl_replay::decode_replay_request(wire, ReplayLimits::default())
            .expect("the accounting setting decodes");
        assert_eq!(decoded.accounting_limits(), expected, "{setting}");
        assert_eq!(decoded.stage_limits().iter().count(), 0, "{setting}");
        let entries = decoded
            .stage_limits()
            .accounting_entries()
            .map(|(setting, bound)| (setting.name(), bound))
            .collect::<Vec<_>>();
        assert_eq!(entries, [(setting, bound)], "{setting}");
    }

    let published_defaults = ScalarLimits {
        integer_bits: u64::MAX,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
        work_units: 1_000_000,
        result_units: u64::MAX,
        projection_bytes: u64::MAX,
    };
    let mut omitted = request(SOURCE, "p", 3);
    omitted.accounting_limits = published_defaults;
    assert_eq!(omitted.effective_accounting_limits(), published_defaults);
    let decoded = fsl_replay::decode_replay_request(omitted, ReplayLimits::default())
        .expect("omitted accounting entries decode");
    assert_eq!(decoded.accounting_limits(), published_defaults);
    assert_eq!(decoded.stage_limits().accounting_entries().count(), 0);

    let mut stage_only = request(SOURCE, "p", 3);
    stage_only.accounting_limits = base;
    stage_only
        .stage_limits
        .insert("s3.work_units".to_owned(), 17);
    assert_eq!(stage_only.effective_accounting_limits(), base);
    let decoded = fsl_replay::decode_replay_request(stage_only, ReplayLimits::default())
        .expect("a stage setting decodes");
    assert_eq!(decoded.accounting_limits(), base);
    assert_eq!(
        decoded
            .stage_limits()
            .iter()
            .map(|(setting, bound)| (setting.name(), bound))
            .collect::<Vec<_>>(),
        [("s3.work_units", 17)]
    );
    assert_eq!(decoded.stage_limits().accounting_entries().count(), 0);
}
