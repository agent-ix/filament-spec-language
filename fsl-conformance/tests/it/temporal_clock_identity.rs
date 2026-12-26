// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-337's timestamped-event role readback and clock-selection boundaries.

use std::collections::BTreeMap;

use filament_contract_model::CheckedNativeTraversalBudget;
use filament_exact::Cancel;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_package::{
    read_import_view, AdmittedPackages, CheckedNodeId, ClockConfiguration, ClockExactNumber,
    ClockSelectionCause, EmitLimits, EmitRefusal, V2ReadLimits,
};
use fsl_replay::spine::{
    check, package_with_temporal_selections, parse, select, CompileRefusal, DependencyInput,
    PackageEmissionLimits, ParseRequest, RequestClocks, SpineLimits,
};
use fsl_replay::StateGraphIdentity;
use fsl_replay_base::test_support::FixtureContext;
use ix_trace_rs::trace;

const MODEL_SOURCE: &[u8] = br#"language "ix:native" edition "1-draft";
domain "acme/rpc";
dimension Time;
unit s : Time = rational(1, 1);
event Tick { timestamp: Timestamp; occurs timestamp; }
object Counter identity (id) { id: Int[0,3]; }
population counters: Counter;
"#;

const SOURCE: &[u8] = br#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile t = "filament.temporal.timestamped-event.finite-window/v1";
model M = "acme/rpc";
temporal Window using t over (e: M::Tick) clock "plant-ms" on origin {
  always[0,1] holds(true)
}
possible CounterClaim using v over (c: M::Counter) { true }
"#;

fn prepared_unit() -> (
    fsl_replay::spine::ParsedUnitSource,
    fsl_replay::spine::AdmittedModels,
    fsl_semantics::model::intake::ModelPackageInput,
) {
    let fixture = FixtureContext::new();
    let source = fsl_foundation::SourceIdentity::new("agent-ix", "test:qsl-2094-ac30");
    let parsed = parse(
        &ParseRequest {
            source: &source,
            path: "unit.native",
            bytes: SOURCE,
        },
        fsl_cst::SyntaxLimits::default(),
        fixture.bounds().cancel(),
    )
    .expect("S1 and S2 admit the fixture")
    .into_value();
    let model = model_bytes();
    let packages = fsl_model_intake::package_input(
        [model.as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the domain package admits");
    let models = select(
        &parsed,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the selected model admits")
    .into_value();
    (parsed, models, packages)
}

fn model_bytes() -> Vec<u8> {
    let fixture = FixtureContext::new();
    let input = fsl_model_intake::package_input([MODEL_SOURCE], fixture.bounds(), fixture.storage())
        .expect("the base domain package compiles");
    let mut document: serde_json::Value = serde_json::from_slice(
        &input
            .get("acme/rpc")
            .expect("the model package is present")
            .to_json_bytes(),
    )
    .expect("the model package is JSON");
    let mut millisecond = document["units"][0].clone();
    millisecond["identity"] = serde_json::json!("ix://acme/rpc/unit/ms");
    millisecond["name"] = serde_json::json!("ms");
    millisecond["target"] = serde_json::json!("ix://acme/rpc/unit/s");
    millisecond["scale"] = serde_json::json!("1/1000");
    document["units"]
        .as_array_mut()
        .expect("model units are an array")
        .push(millisecond);
    document.to_string().into_bytes()
}

fn checked_with_clocks(
    clocks: &RequestClocks,
) -> (
    fsl_replay::spine::ParsedUnitSource,
    fsl_replay::spine::AdmittedModels,
    fsl_semantics::model::intake::ModelPackageInput,
    fsl_replay::spine::CheckedUnit,
    Cancel,
) {
    let fixture = FixtureContext::new();
    let (parsed, models, packages) = prepared_unit();
    let selections = fsl_replay::spine::request_check_selections(clocks, &parsed);
    let checked = check(
        fsl_replay::spine::CheckSubject {
            parsed: &parsed,
            execution_points: Some(&BTreeMap::new()),
        },
        fsl_replay::spine::UnitCheckOptions {
            temporal_selections: &selections,
            clocks: Some(clocks),
            ..fsl_replay::spine::UnitCheckOptions::new(
                "acme/orders".to_owned(),
                &models,
                &DependencyInput::default(),
                SpineLimits::default(),
                fixture.bounds(),
                fixture.storage(),
            )
        },
    )
    .expect("S3 and S4 check the timestamped clause")
    .into_value();
    let cancel = fixture.bounds().cancel().clone();
    (parsed, models, packages, checked, cancel)
}

/// The one node of the emitted semantic graph whose `node_id` is `id`.
fn wire_node<'w>(wire: &'w serde_json::Value, id: &serde_json::Value) -> &'w serde_json::Value {
    wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("the emitted semantic graph has nodes")
        .iter()
        .find(|node| &node["node_id"] == id)
        .unwrap_or_else(|| panic!("the semantic graph holds node {id}"))
}

fn timestamped_clock() -> ClockConfiguration {
    ClockConfiguration::TimestampedEvent {
        timestamp_unit: "ix://acme/rpc/unit/ms".into(),
    }
}

/// TC-1326 / FR-337-AC-30: an explicitly selected timestamp role and unit
/// survive package readback and identify the same state-graph claim; an
/// unused role and a fixed-sample configuration are refused at their loci.
#[trace("TC-1326", "FR-337-AC-30")]
#[test]
fn timestamped_role_readback_identity_and_selection_refusals_are_exact() {
    let clocks = RequestClocks::new(BTreeMap::from([(
        "plant-ms".to_owned(),
        timestamped_clock(),
    )]))
    .expect("the explicit timestamp role is well formed");
    let (parsed, _models, packages, checked, cancel) = checked_with_clocks(&clocks);
    let selections = fsl_replay::spine::request_package_selections(&clocks, &checked, &[&parsed])
        .expect("the explicit role is used by the temporal clause");
    assert_eq!(selections.len(), 1);
    let emitted = package_with_temporal_selections(
        &checked,
        &selections,
        PackageEmissionLimits::default(),
        &cancel,
    )
    .expect("whole package emission admits the selected clock")
    .into_value();
    let bytes = emitted.package().bytes();
    let wire: serde_json::Value = serde_json::from_slice(bytes).expect("the package is JSON");
    let bindings = wire["temporal_bindings"]
        .as_array()
        .expect("the emitted package carries temporal bindings");
    assert_eq!(bindings.len(), 1);
    assert_eq!(bindings[0]["clock_name"], "plant-ms");
    assert_eq!(bindings[0]["clock"]["kind"], "timestamped_event");
    assert_eq!(
        bindings[0]["clock"]["timestamp_unit"],
        "ix://acme/rpc/unit/ms"
    );
    let library = fsl_semantics::library::LibraryName::new(emitted.package().name())
        .expect("the emitted package identity is a library name");
    let mut admitted = AdmittedPackages::default();
    let read_limits = V2ReadLimits::bounded(0);
    let (bounds, storage) = read_limits.execution_resources(&Cancel::new());
    let readback = read_import_view(
        checked.package(),
        emitted.emission(),
        library.clone(),
        &packages,
        &mut admitted,
        read_limits,
        EmitLimits::new(1 << 32),
        &bounds,
        &storage,
    );
    assert!(readback.is_ok(), "whole-package I2 readback: {readback:?}");
    let read = admitted
        .package(&library)
        .expect("the read closure retains the admitted package");
    let clause_id = serde_json::from_value::<CheckedNodeId>(
        wire["temporal_clause_names"][0]["declaration"].clone(),
    )
    .expect("the temporal name row identifies its clause");
    let fixture = FixtureContext::new();
    let subject = fsl_package::checked_views::temporal_subject(
        read,
        &clause_id,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the temporal formula read fits the fixture bounds")
    .expect("the temporal formula reader resolves the clause");
    let mut resolved = wire.clone();
    let traversal = CheckedNativeTraversalBudget::new(fixture.bounds(), fixture.storage());
    fsl_package::wire_id::resolve_operand_slots(
        &mut resolved,
        &traversal,
        IdentityLimits::default(),
        fixture.bounds().cancel(),
    )
    .expect("every operand slot names its emitted node");
    let clause = wire_node(
        &resolved,
        &resolved["temporal_clause_names"][0]["declaration"],
    );
    let over = wire_node(&resolved, &clause["body"]["arguments"][0]["target"]);
    assert_eq!(over["semantic_form"], "parameter");
    let over_id = serde_json::from_value::<CheckedNodeId>(over["node_id"].clone())
        .expect("the over parameter has a node id");
    assert_eq!(subject.over(), &over_id);
    let event = wire_node(&resolved, &over["semantic_type"]);
    assert_eq!(event["node_tag"], "model");
    assert_eq!(event["semantic_form"], "event_type");
    assert_eq!(event["owner"]["kind"], "model");
    assert_eq!(event["owner"]["identity"], "acme/rpc");
    assert_eq!(event["owner"]["node"], "ix://acme/rpc/Tick");
    let binding = subject
        .clock()
        .expect("the formula view has its binding row");
    assert_eq!(binding.clock_name.as_ref(), "plant-ms");
    assert_eq!(binding.clock, timestamped_clock());

    let [claim] = checked.package().checked().state_graph_claims() else {
        panic!("one state-graph claim is checked");
    };
    let source_occurrence = claim
        .occurrence()
        .expect("the checked claim has an occurrence");
    let identity = StateGraphIdentity::resolve(
        fsl_package::provide_package,
        checked.package(),
        &packages,
        claim,
        &selections,
        (fixture.bounds(), fixture.storage()),
        EmitLimits::new(1 << 32),
    )
    .expect("the selected package resolves the state-graph identity");
    assert_eq!(identity.occurrence(), source_occurrence);
    assert!(
        identity.over().is_some(),
        "the identity retains its over node"
    );

    let with_unused = RequestClocks::new(BTreeMap::from([
        ("plant-ms".to_owned(), timestamped_clock()),
        (
            "unwritten-role".to_owned(),
            ClockConfiguration::TimestampedEvent {
                timestamp_unit: "ix://acme/rpc/unit/ms".into(),
            },
        ),
    ]))
    .expect("both timestamp configurations are well formed");
    let unused_refusal =
        fsl_replay::spine::request_package_selections(&with_unused, &checked, &[&parsed])
            .expect_err("a role no declaration writes is refused");
    let CompileRefusal::Emit(EmitRefusal::ClockSelection(refusal), locus) = *unused_refusal else {
        panic!("typed unused-role clock refusal: {unused_refusal:?}");
    };
    assert_eq!(refusal.cause, ClockSelectionCause::UnusedClockSelection);
    assert_eq!(refusal.clock, "unwritten-role");
    assert_eq!(refusal.declaration, None);
    assert_eq!(refusal.supplied, None);
    assert_eq!(refusal.unit, None);
    assert_eq!(locus, None, "an unused request member has no source locus");

    let fixed = ClockConfiguration::FixedSample {
        epoch: ClockExactNumber::Integer {
            decimal: "0".into(),
        },
        period: ClockExactNumber::Integer {
            decimal: "1".into(),
        },
        unit: "ix://acme/rpc/unit/ms".into(),
    };
    let wrong_kind = RequestClocks::new(BTreeMap::from([("plant-ms".to_owned(), fixed)]))
        .expect("the fixed-sample member is itself well formed");
    let (wrong_parsed, wrong_models, _) = prepared_unit();
    let wrong_selection = fsl_replay::spine::request_check_selections(&wrong_kind, &wrong_parsed);
    assert!(
        wrong_selection.is_empty(),
        "fixed-sample is not a timestamp selection"
    );
    let fixture = FixtureContext::new();
    let wrong_checked = check(
        fsl_replay::spine::CheckSubject {
            parsed: &wrong_parsed,
            execution_points: Some(&BTreeMap::new()),
        },
        fsl_replay::spine::UnitCheckOptions {
            temporal_selections: &wrong_selection,
            clocks: Some(&wrong_kind),
            ..fsl_replay::spine::UnitCheckOptions::new(
                "acme/orders".to_owned(),
                &wrong_models,
                &DependencyInput::default(),
                SpineLimits::default(),
                fixture.bounds(),
                fixture.storage(),
            )
        },
    )
    .expect("the source unit checks before clock-selection emission")
    .into_value();
    let wrong_refusal = fsl_replay::spine::request_package_selections(
        &wrong_kind,
        &wrong_checked,
        &[&wrong_parsed],
    )
    .expect_err("fixed-sample cannot serve timestamped-event");
    let CompileRefusal::Emit(EmitRefusal::ClockSelection(refusal), Some(locus)) = *wrong_refusal
    else {
        panic!("typed wrong-kind refusal with declaration locus: {wrong_refusal:?}");
    };
    assert_eq!(refusal.cause, ClockSelectionCause::ClockKindMismatch);
    assert_eq!(refusal.clock, "plant-ms");
    assert_eq!(refusal.supplied, Some("fixed_sample"));
    assert_eq!(refusal.unit, None);
    assert_eq!(
        refusal.declaration.as_ref().map(|row| row.name.as_str()),
        Some("Window")
    );
    assert!(
        locus.start() < locus.end(),
        "the refusal points at the clock role"
    );
    assert!(locus.source().identity().contains("qsl-2094-ac30"));
}
