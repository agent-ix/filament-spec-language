// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay value bounds and recompile-limit behavior for TC-921.

use crate::input_replay_fixture::request_with_value;
use filament_exact::ValueLimits;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::diagnostic::Code;
use fsl_replay::spine::SpineStage;
use fsl_replay::{ReplayLimits, ReplayRefusal, ReplayRequest, ReplayRequestWire, WitnessValue};
use ix_trace_rs::trace;

mod function_observation;

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function p using v(x: Int[0, 9]): Boolean pure { x < 5 and x >= 0 and x != 8 }\n";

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

fn request(source_text: &str, function: &str, argument: i64) -> ReplayRequestWire {
    request_with_value(
        source_text,
        function,
        WitnessValue::Integer(i128::from(argument)),
    )
}

fn execute_as_source(
    request: ReplayRequest,
    limits: ReplayLimits,
) -> Result<fsl_replay::ReplayResult, ReplayRefusal> {
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let fixture =
        fsl_replay_base::test_support::FixtureContext::new().with_limits(request.value_limits());
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let result = fsl_replay::replay(fsl_replay::ReplayJob::new(
        Ok(request),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits,
        &mut ctx,
        &mut owner,
        fixture.storage(),
    ));
    assert_eq!(
        owner.projected_nodes(),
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
    // `ReplayRequest` is not `Clone`: each run decodes its own admission.
    let admit = || {
        fsl_replay::decode_replay_request(crate::clone_wire(&wire), ReplayLimits::default())
            .expect("admitted")
    };
    let fixture = fsl_replay_base::test_support::FixtureContext::new()
        .with_limits(wire.effective_value_limits());
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    assert!(fsl_replay::replay(fsl_replay::ReplayJob::new(
        Ok(admit()),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        ReplayLimits::default(),
        &mut ctx,
        &mut OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        }),
        fixture.storage(),
    ))
    .is_ok());
    let larger = ReplayLimits::default().with_input_bytes(u64::MAX);
    assert!(matches!(
        execute_as_source(admit(), larger),
        Err(ReplayRefusal::Request(
            fsl_replay::ReplayRequestRefusal::AdmissionMismatch
        ))
    ));
    let result = execute_as_source(admit(), ReplayLimits::default().with_input_bytes(1));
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
        fsl_replay::decode_replay_request(crate::clone_wire(&wire), limits),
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

/// TC-921 (FR-263-AC-5): the work-unit accounting entries are no replay
/// setting (S1 removed the work counter), so decode refuses them by name.
#[trace("TC-921", "FR-263-AC-5")]
#[test]
fn accounting_work_entries_are_refused_by_name() {
    for name in [
        "accounting.work_units",
        "accounting.result_units",
        "accounting.projection_bytes",
    ] {
        let mut wire = request(SOURCE, "p", 3);
        wire.stage_limits.insert(name.to_owned(), 1);
        let refused = fsl_replay::decode_replay_request(wire, ReplayLimits::default());
        assert!(
            matches!(
                &refused,
                Err(fsl_replay::ReplayRequestRefusal::StageLimitEntry { name: found })
                    if found == name
            ),
            "{name}: {refused:?}"
        );
    }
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
    let refused = crate::replay_with_model_input(
        crate::clone_wire(&diagnostic_limit),
        ReplayLimits::default(),
    )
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

/// TC-921: replay's value limit entries replace exactly the named maximum.
#[trace("TC-921", "FR-263-AC-4")]
#[test]
fn replay_value_entries_replace_only_the_named_limit() {
    let base = ValueLimits {
        integer_bits: 101,
        decimal_digits: 102,
        scale_expansion: 103,
        text_input_bytes: 104,
        text_scalars: 105,
        normalized_scalars: 106,
        unit_edges: 107,
        value_occurrences: 108,
    };
    let cases = [
        (
            "value.integer_bits",
            201,
            ValueLimits {
                integer_bits: 201,
                ..base
            },
        ),
        (
            "value.decimal_digits",
            202,
            ValueLimits {
                decimal_digits: 202,
                ..base
            },
        ),
        (
            "value.scale_expansion",
            203,
            ValueLimits {
                scale_expansion: 203,
                ..base
            },
        ),
        (
            "value.text_input_bytes",
            204,
            ValueLimits {
                text_input_bytes: 204,
                ..base
            },
        ),
        (
            "value.text_scalars",
            205,
            ValueLimits {
                text_scalars: 205,
                ..base
            },
        ),
        (
            "value.normalized_scalars",
            206,
            ValueLimits {
                normalized_scalars: 206,
                ..base
            },
        ),
        (
            "value.unit_edges",
            207,
            ValueLimits {
                unit_edges: 207,
                ..base
            },
        ),
        (
            "value.value_occurrences",
            208,
            ValueLimits {
                value_occurrences: 208,
                ..base
            },
        ),
    ];

    for (setting, bound, expected) in cases {
        let mut wire = request(SOURCE, "p", 3);
        wire.value_limits = base;
        wire.stage_limits.insert(setting.to_owned(), bound);
        assert_eq!(wire.effective_value_limits(), expected, "{setting}");

        let decoded = fsl_replay::decode_replay_request(wire, ReplayLimits::default())
            .expect("the accounting setting decodes");
        assert_eq!(decoded.value_limits(), expected, "{setting}");
        assert_eq!(decoded.stage_limits().iter().count(), 0, "{setting}");
    }

    let published_defaults = fsl_replay_base::limits::default_value_limits();
    let mut omitted = request(SOURCE, "p", 3);
    omitted.value_limits = published_defaults;
    assert_eq!(omitted.effective_value_limits(), published_defaults);
    let decoded = fsl_replay::decode_replay_request(omitted, ReplayLimits::default())
        .expect("omitted accounting entries decode");
    assert_eq!(decoded.value_limits(), published_defaults);
    assert_eq!(decoded.stage_limits().iter().count(), 0);

    let mut stage_only = request(SOURCE, "p", 3);
    stage_only.value_limits = base;
    stage_only.stage_limits.insert("s3.nodes".to_owned(), 17);
    assert_eq!(stage_only.effective_value_limits(), base);
    let decoded = fsl_replay::decode_replay_request(stage_only, ReplayLimits::default())
        .expect("a stage setting decodes");
    assert_eq!(decoded.value_limits(), base);
    assert_eq!(
        decoded
            .stage_limits()
            .iter()
            .map(|(setting, bound)| (setting.name(), bound))
            .collect::<Vec<_>>(),
        [("s3.nodes", 17)]
    );
}
