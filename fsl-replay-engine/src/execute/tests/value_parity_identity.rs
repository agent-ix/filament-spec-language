// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-484-AC-1 to FR-484-AC-10 (TC-1252): the obligation identity of a
//! function-value parity claim, minted by `call_site`, recomputed by
//! `replay_value_parity` and bound with every retained input.

use super::*;
use fsl_replay_spine::spine::call_site::value_identity::ValueParityArgument;
use fsl_replay_base::witness::{NoPayload, WitnessEnvelope, WitnessPacket};
use fsl_replay_base::identity::{ProfileSelection, TracePosition};
use filament_exact::NodeKey;
use filament_semantic_value::supplied_stop::{SuppliedLimitKind, SuppliedLimits};

fn replay_value_parity_with_input(
    wire: fsl_replay_certificate_check::request::decoder::ReplayRequestWire,
    claim: crate::scalar::ValueClaim,
    limits: fsl_replay_base::bounds::ReplayLimits,
) -> crate::execute::ValueParityReport {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let mut owner = super::test_output_owner(&wire);
    let fixture = FixtureContext::new();
    crate::execute::replay_value_parity(
        wire,
        &packages,
        claim,
        limits,
        fixture.bounds().cancel(),
        &mut owner,
    )
}

fn argument(parameter: NodeKey, position: usize, semantic_type: NodeKey) -> ValueParityArgument {
    ValueParityArgument {
        parameter,
        position,
        semantic_type,
    }
}

fn unit() -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
         function inc using v(x: Int[0, 9]): Integer pure {{ x + 1 }}\n\
         function add using v(x: Int[0, 9], y: Int[0, 9]): Integer pure {{ x + y }}\n\
         function small using v(x: Int[0, 9]): Boolean pure {{ x < 3 }}\n\
         function grow using v(n: Integer): Integer pure {{ n + 1 }}\n\
         function wide using v(m: Int[0, 2199023255552]): Integer pure {{ m + 1 }}\n"
    )
}

fn site(source: &str, function: &str) -> fsl_replay_spine::spine::call_site::CallSite<fsl_replay_spine::spine::call_site::FunctionSite> {
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = fsl_replay_spine::spine::DependencyInput::default();
    let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
    let fixture = FixtureContext::new();
    let exec = fixture.exec();
    fsl_replay_spine::spine::call_site::call_site::<fsl_package::UseEmissionBudget, _>(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new(AUTHORITY, IDENTITY),
        fsl_replay_spine::spine::call_site::CallSiteUnit::new("fixture".to_owned(), IDENTITY, source.as_bytes()),
        fsl_replay_spine::spine::call_site::CallSiteInputs {
            packages: &packages,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        &name(&[function]),
        &exec,
    )
    .expect("the function is located")
}

/// A request for `function` built only from `call_site`'s retained inputs
/// (FR-484 "Retained claim inputs"), binding `value` to its first parameter.
fn retained_request(source: &str, function: &str, value: i64) -> ReplayRequestWire {
    let located = site(source, function);
    let compiled = spine(
        source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let mut wire = request(
        source.as_bytes(),
        &compiled,
        name(&[function]),
        input(located.site.parameters[0].1.clone(), value),
    );
    wire.replay_target =
        fsl_replay_base::target::RequestTargetWire::function(name(&[function]), located.site.declaration.clone());
    if let Some(parity) = &located.site.value_parity {
        wire.obligation_identity = parity.obligation_identity.clone();
    }
    wire
}

fn function_node(source: &str, function: &str) -> NodeKey {
    let compiled = spine(
        source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    compiled
        .package
        .checked()
        .functions()
        .callable(function)
        .unwrap()
        .identity()
        .clone()
}

/// FR-484-AC-4: `call_site` mints the identity of a non-`Boolean` function
/// from the package's own node ids, and none for a predicate.
#[trace("TC-1252", "FR-484-AC-4")]
#[test]
fn tc_1252_call_site_mints_the_identity_of_a_value_function_only() {
    let source = unit();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let semantic = compiled.package.checker_record().semantic_graph();
    for function in ["inc", "add"] {
        let located = site(&source, function).site;
        let parity = located
            .value_parity
            .expect("a value function has an identity");
        assert_eq!(parity.preimage.node, located.function);
        assert_eq!(parity.preimage.arguments.len(), located.parameters.len());
        for (position, (_, parameter)) in located.parameters.iter().enumerate() {
            let declared = semantic
                .node(parameter.clone())
                .and_then(|node| node.semantic_type())
                .expect("a typed parameter")
                .clone();
            assert_eq!(
                parity.preimage.arguments[position],
                argument(parameter.clone(), position, declared.clone())
            );
        }
        assert_eq!(
            parity.obligation_identity,
            fsl_package_base::ObligationIdentity::new(located.function.clone(), None, 0),
            "{function}"
        );
    }
    let inc = site(&source, "inc").site.value_parity.unwrap();
    let add = site(&source, "add").site.value_parity.unwrap();
    assert_ne!(inc.obligation_identity, add.obligation_identity);
    assert_eq!(site(&source, "small").site.value_parity, None);
}

/// FR-484-AC-5: a request built only from the retained inputs agrees and
/// diverges, and each report's claim holds every retained input.
#[trace("TC-1252", "FR-484-AC-5")]
#[test]
fn tc_1252_a_request_from_the_retained_inputs_replays_and_carries_them() {
    let source = unit();
    let fixture = FixtureContext::new();
    let wire_limits = fsl_foundation::identity_text::WireLimits::new(
        fixture.bounds(),
        fixture.storage(),
    );
    let located = site(&source, "inc").site;
    let parameter = located.parameters[0].1.clone();
    for (generated, kind) in [(4, "agrees"), (5, "diverged")] {
        let report = replay_value_parity_with_input(
            retained_request(&source, "inc", 3),
            value_claim(integer(generated)),
            ReplayLimits::default(),
        );
        let wire = retained_request(&source, "inc", 3);
        let claim = value_claim(integer(generated));
        assert_eq!(value_kind(report.result()), kind);
        let held = report.claim();
        assert_eq!(
            held.obligation,
            located.value_parity.as_ref().unwrap().obligation_identity
        );
        assert_eq!(held.occurrence_key, Some(located.declaration.clone()));
        assert_eq!(held.function, Some(name(&["inc"])));
        assert_eq!(held.package, wire.package);
        assert_eq!(held.limits, wire.value_limits);
        assert_eq!(held.supplied, SuppliedLimits::default());
        assert!(held
            .generated
            .same_as(&integer(generated), &wire_limits)
            .expect("bounded comparison"));
        assert!(super::value_identity_matches(
            held,
            &crate::scalar::ValueIdentity::sent(&wire, claim)
        ));
    }
}

fn refusal_of(report: &ValueParityReport) -> &ReplayRefusal {
    let ValueParityResult::Refused(refusal) = report.result() else {
        panic!("expected a refusal: {:?}", report.result());
    };
    refusal
}

/// FR-484-AC-6: a wrong identity refuses `Obligation` after the occurrence
/// check and before the argument join.
#[trace("TC-1252", "FR-484-AC-6")]
#[test]
fn tc_1252_a_wrong_identity_refuses_obligation_before_the_argument_join() {
    let source = unit();
    let inc = site(&source, "inc").site;
    let parameter = inc.parameters[0].1.clone();
    let inc = inc.value_parity.unwrap();
    let add = site(&source, "add").site;
    let add_identity = add
        .value_parity
        .as_ref()
        .unwrap()
        .obligation_identity
        .clone();
    let stray = add.parameters[1].1.clone();
    for (claimed, extra) in [
        (add_identity.clone(), false),
        (
            fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(0), None, 0),
            false,
        ),
        (add_identity.clone(), true),
    ] {
        let mut wire = retained_request(&source, "inc", 3);
        wire.obligation_identity = claimed.clone();
        if extra {
            wire.source = std::sync::Arc::new(ReplaySource::Input(vec![
                fsl_replay_base::witness::CanonicalAssignment {
                    parameter: parameter.clone(),
                    value: WitnessValue::ExactInteger(fixture_integer_value(3_i128)),
                },
                fsl_replay_base::witness::CanonicalAssignment {
                    parameter: stray.clone(),
                    value: WitnessValue::ExactInteger(fixture_integer_value(1_i128)),
                },
            ]));
        }
        let report = replay_generated(wire, integer(4), ReplayLimits::default());
        let ReplayRefusal::ScalarIdentity(mismatch) = refusal_of(&report) else {
            panic!("expected ScalarIdentity: {:?}", report.result());
        };
        let ScalarIdentityMismatch::Obligation {
            claimed: named,
            recomputed,
        } = &**mismatch
        else {
            panic!("expected the Obligation cause: {mismatch:?}");
        };
        assert_eq!(named, &claimed);
        assert_eq!(recomputed, &inc.obligation_identity);
        assert_eq!(report.claim().obligation, claimed);
        assert!(matches!(
            report.into_terminal_value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency))
        ));
    }
}

/// FR-484-AC-7: an occurrence key other than the function's declaration
/// refuses `ClaimOccurrence` before the identity check, with no call.
#[trace("TC-1252", "FR-484-AC-7")]
#[test]
fn tc_1252_a_foreign_occurrence_refuses_before_any_call() {
    let source = unit();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let inc_node = (function_node(&source, "inc")).clone();
    // `inc`'s `x + 1` application: an `expression` occurrence found by its
    // region text (a record-less occurrence still counts).
    let graph = compiled.package.checker_record();
    let fixture = FixtureContext::new();
    let bounds = fixture.bounds();
    let exec = fixture.exec();
    let application = graph
        .occurrences(bounds, exec.storage().budget())
        .unwrap()
        .filter(|(_, origin, _)| origin.role().as_str() == "expression")
        .find(|(_, _, location)| {
            graph.region(location).is_some_and(|region| {
                let (start, end) = (region.start() as usize, region.end() as usize);
                source.get(start..end) == Some("x + 1")
                    && source[..start]
                        .ends_with("function inc using v(x: Int[0, 9]): Integer pure { ")
            })
        })
        .map(|(node, origin, _)| OccurrenceKey::new(node.clone(), origin))
        .expect("inc holds an `x + 1` expression occurrence");
    assert_ne!(application.node().clone(), inc_node);
    let keys = [
        site(&source, "add").site.declaration,
        application,
        OccurrenceKey::new(inc_node, super::test_origin("declaration", 1)),
    ];
    for key in keys {
        let mut wire = retained_request(&source, "inc", 3);
        // The identity is wrong too: the occurrence check comes first.
        wire.obligation_identity = fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(0), None, 0);
        wire.replay_target = fsl_replay_base::target::RequestTargetWire::function(name(&["inc"]), key.clone());
        let report = replay_generated(wire, integer(4), ReplayLimits::default());
        let ReplayRefusal::ClaimOccurrence {
            key: named,
            function,
        } = refusal_of(&report)
        else {
            panic!("expected ClaimOccurrence: {:?}", report.result());
        };
        assert_eq!(named, &key);
        assert_eq!(function, &name(&["inc"]));
        assert_eq!(refusal_of(&report).code(), Code::MissingDeclaration);
    }
    let foreign = site(&source, "add").site.declaration;
    let mut small = retained_request(&source, "small", 3);
    small.replay_target = fsl_replay_base::target::RequestTargetWire::function(name(&["small"]), foreign);
    let report = replay_generated(small, integer(4), ReplayLimits::default());
    assert!(
        matches!(refusal_of(&report), ReplayRefusal::NotAValueFunction { .. }),
        "{:?}",
        report.result()
    );
}

/// FR-484-AC-8: the occurrence key is retained and distinguishes claims.
#[trace("TC-1252", "FR-484-AC-8")]
#[test]
fn tc_1252_the_occurrence_key_binds_into_the_claim() {
    let source = unit();
    let base = retained_request(&source, "inc", 3);
    let base_key = base
        .replay_target
        .occurrence_key
        .clone()
        .expect("the declaration occurrence is retained");
    let mut moved = retained_request(&source, "inc", 3);
    let moved_key = site(&source, "add").site.declaration;
    moved.replay_target = fsl_replay_base::target::RequestTargetWire::function(name(&["inc"]), moved_key.clone());
    let one = replay_generated(base, integer(4), ReplayLimits::default());
    let other = replay_generated(moved, integer(4), ReplayLimits::default());
    assert_eq!(one.claim().occurrence_key, Some(base_key));
    assert_eq!(other.claim().occurrence_key, Some(moved_key));
    assert_ne!(one.claim().occurrence_key, other.claim().occurrence_key);
}

/// The lock of `call_site`'s package bytes selects no profile for this unit.
/// The request still carries an empty list: STD-443 fixes a value-parity
/// claim's `profile_selections` empty (FR-484), and lock rows bind through
/// the package name alone.
fn assert_lock_selects_no_profile(package: &[u8]) {
    let wire: serde_json::Value = serde_json::from_slice(package).expect("package JSON");
    assert_eq!(wire["lock"]["profile_selections"], serde_json::json!([]));
}

/// FR-484-AC-9: the input-arm packet filled from `call_site` reconstructs,
/// round-trips, and the request built from the admitted envelope replays.
#[trace("TC-1252", "FR-484-AC-9", "FR-484-AC-11")]
#[test]
fn tc_1252_the_input_arm_packet_round_trips_and_replays() {
    let source = unit();
    let fixture = FixtureContext::new();
    for (function, value, generated, kind) in
        [("grow", 41, 42, "agrees"), ("inc", 3, 5, "diverged")]
    {
        let located = site(&source, function);
        assert_lock_selects_no_profile(&located.package);
        let wire = retained_request(&source, function, value);
        assert!(wire.profile_selections.is_empty());
        let identity = located
            .site
            .value_parity
            .as_ref()
            .unwrap()
            .obligation_identity
            .clone();
        let envelope_source = fsl_replay_base::witness::EnvelopeSource::Input(vec![
            fsl_replay_base::witness::CanonicalAssignment {
                parameter: located.site.parameters[0].1.clone(),
                value: WitnessValue::ExactInteger(fixture_integer_value(i128::from(value))),
            },
        ]);
        let packet = WitnessPacket {
            obligation_identity: Some(identity),
            occurrence_key: Some(located.site.declaration.clone()),
            clause_node: Some(located.site.function.clone()),
            replay_target: fsl_replay_base::target::ReplayTargetMembers::function(name(&[function])),
            profile_selections: Some(Vec::<ProfileSelection>::new()),
            run_limits: Some(wire.value_limits),
            declared_domains: Some(Vec::new()),
            backend: Some("generator-under-test".to_owned()),
            trace_position: Some(None::<TracePosition>),
            source: Some(envelope_source),
            family_payload: Some(NoPayload),
        };
        let sent = WitnessPacket {
            obligation_identity: packet.obligation_identity.clone(),
            occurrence_key: packet.occurrence_key.clone(),
            clause_node: packet.clause_node.clone(),
            replay_target: packet.replay_target.clone(),
            profile_selections: packet.profile_selections.clone(),
            run_limits: packet.run_limits.clone(),
            declared_domains: Some(Vec::new()),
            backend: packet.backend.clone(),
            trace_position: packet.trace_position.clone(),
            source: packet.source.as_ref().map(|source| {
                source
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture copy is admissible")
            }),
            family_payload: Some(NoPayload),
        };
        let envelope =
            WitnessEnvelope::reconstruct(
                packet,
                ReplayLimits::default(),
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("admitted");
        assert!(envelope.declared_domains().is_empty());
        assert_eq!(envelope.trace_position(), None);
        // Every one of the twelve members round-trips exactly.
        let back = WitnessEnvelope::reconstruct(
            envelope
                .to_packet(fixture.bounds(), fixture.storage())
                .expect("external replay target encodes"),
            ReplayLimits::default(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the round trip is admitted")
        .to_packet(fixture.bounds(), fixture.storage())
        .expect("external replay target encodes");
        assert_eq!(back.obligation_identity, sent.obligation_identity);
        assert_eq!(back.occurrence_key, sent.occurrence_key);
        assert_eq!(back.clause_node, sent.clause_node);
        assert_eq!(back.replay_target.select(), sent.replay_target.select());
        assert_eq!(back.profile_selections, sent.profile_selections);
        assert_eq!(back.run_limits, sent.run_limits);
        assert_eq!(back.declared_domains, Some(Vec::new()));
        assert_eq!(back.backend, sent.backend);
        assert_eq!(back.trace_position, sent.trace_position);
        assert_eq!(back.source, sent.source);
        assert_eq!(back.family_payload, sent.family_payload);

        // The request is built from the admitted envelope's members alone.
        let mut built = wire;
        built.obligation_identity = envelope.obligation_identity();
        built.profile_selections = envelope.profile_selections().to_vec();
        built.value_limits = envelope.run_limits();
        built.backend = envelope.backend().as_str().to_owned();
        built.source = std::sync::Arc::new(
            envelope
                .source()
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("fixture copy is admissible")
                .into(),
        );
        built.replay_target = envelope
            .replay_target()
            .clone()
            .try_into()
            .expect("the replay envelope target is external");
        built.replay_target.occurrence_key = Some(envelope.occurrence_key().clone());
        let report = replay_generated(built, integer(generated), ReplayLimits::default());
        assert_eq!(value_kind(report.result()), kind, "{function}");
    }
}

/// FR-484-AC-10: A, H and B are bound into the claim; a B below a bounded
/// operand's bit length stops before the call as `PreCallIncomplete`, and an
/// unbounded `Integer` has no value-in-domain comparison for B to limit.
#[trace("TC-1252", "FR-484-AC-10")]
#[test]
fn tc_1252_the_supplied_ceilings_bind_into_the_claim() {
    let source = unit();
    let fixture = FixtureContext::new();
    let wire_limits = fsl_foundation::identity_text::WireLimits::new(
        fixture.bounds(),
        fixture.storage(),
    );
    let m = 1_099_511_627_776_i64;
    let with = |function: &str, value: i64, limits: Option<SuppliedLimits>| {
        let mut wire = retained_request(&source, function, value);
        wire.supplied_limits = limits;
        replay_generated(wire, integer(value + 1), ReplayLimits::default())
    };
    let b = |bits| Some(SuppliedLimits::default().with_numeric_magnitude_bits(bits));
    let wide = with("wide", m, b(4096));
    assert_eq!(value_kind(wide.result()), "agrees");
    let starved = with("wide", m, b(40));
    let ValueParityResult::PreCallIncomplete(stop) = starved.result() else {
        panic!("expected a pre-call stop: {:?}", starved.result());
    };
    let limit = stop.limit().expect("a limit cause");
    assert_eq!(limit.limit_kind, SuppliedLimitKind::NumericMagnitudeBits);
    assert_eq!(limit.limit, 40);
    assert!(matches!(starved.result(), ValueParityResult::PreCallIncomplete(_)));
    let starved_claim = starved.claim();
    let wide_claim = wide.claim();
    assert_eq!(starved_claim.obligation, wide_claim.obligation);
    assert_eq!(starved_claim.package, wide_claim.package);
    assert_eq!(starved_claim.function, wide_claim.function);
    assert_eq!(starved_claim.occurrence_key, wide_claim.occurrence_key);
    assert!(matches!(
        (starved_claim.source.as_ref(), wide_claim.source.as_ref()),
        (ReplaySource::Input(left), ReplaySource::Input(right)) if left == right
    ));
    assert_eq!(starved_claim.limits, wide_claim.limits);
    assert!(starved_claim
        .generated
        .same_as(&wide_claim.generated, &wire_limits)
        .expect("bounded comparison"));
    assert_ne!(starved_claim.supplied, wide_claim.supplied);
    assert_eq!(
        starved_claim.supplied.admission_work_units(),
        wide_claim.supplied.admission_work_units()
    );
    assert_eq!(
        starved_claim.supplied.conversion_work_units(),
        wide_claim.supplied.conversion_work_units()
    );
    assert_eq!(starved_claim.supplied.numeric_magnitude_bits(), 40);
    let omitted = with("wide", m, None);
    assert!(
        super::value_identity_matches(omitted.claim(), wide.claim()),
        "omitted B is the default 4096"
    );
    let grow = with("grow", m, b(40));
    assert_eq!(value_kind(grow.result()), "agrees");

    let a = Some(SuppliedLimits::default().with_admission_work_units(16_777_217));
    let h = Some(SuppliedLimits::default().with_conversion_work_units(16_777_217));
    let (a, h) = (with("wide", m, a), with("wide", m, h));
    assert_ne!(a.claim().supplied, omitted.claim().supplied);
    assert_ne!(h.claim().supplied, omitted.claim().supplied);
    assert_ne!(a.claim().supplied, h.claim().supplied);
}

/// Replace the request's one source with bytes no recompile admits, keeping
/// its byte provision consistent so the request still decodes.
fn make_unrecompilable(wire: &mut ReplayRequestWire) {
    let bytes = b"this is not a unit";
    wire.byte_provision = vec![(AUTHORITY.to_owned(), IDENTITY.to_owned(), bytes.to_vec())];
}

fn filament_selection() -> ProfileSelection {
    ProfileSelection::new("filament.profile.v1".to_owned(), "x".to_owned())
}

/// FR-484-AC-12: a value-parity request carrying a profile selection
/// refuses `UnusedProfileSelections` before the recompile, whatever the
/// generated outcome, identity or package name; selections the request decode
/// refuses never reach the entry.
#[trace("TC-1252", "FR-484-AC-12")]
#[test]
fn tc_1252_a_profile_selection_refuses_before_the_recompile() {
    let source = unit();
    let selection = filament_selection();
    // (generated outcome, replace the identity, replace the package name)
    let cases = [
        (4, false, false),
        (5, false, false),
        (4, true, false),
        (4, false, true),
    ];
    for (generated, zero_identity, stale) in cases {
        let mut wire = retained_request(&source, "inc", 3);
        wire.profile_selections = vec![selection.clone()];
        if zero_identity {
            wire.obligation_identity =
                fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(0), None, 0);
        }
        if stale {
            wire.package = crate::package_mutation_fixture::mutate_raw_package(&wire.package, |package| {
                package["name"] = serde_json::json!("other")
            });
        }
        // A recompile would refuse this source: the refusal comes before it.
        make_unrecompilable(&mut wire);
        let claim = value_claim(integer(generated));
        let sent = crate::scalar::ValueIdentity::sent(&wire, value_claim(integer(generated)));
        let report = replay_value_parity_with_input(wire, claim, ReplayLimits::default());
        let refusal = refusal_of(&report);
        let ReplayRefusal::UnusedProfileSelections { selections } = refusal else {
            panic!("expected UnusedProfileSelections: {:?}", report.result());
        };
        assert_eq!(selections, &vec![selection.clone()]);
        assert_eq!(
            refusal.to_string(),
            "invalid_runtime_input/unknown-member: `profile_selections` is supplied for a function-value parity claim, which has no proving run"
        );
        assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
        assert_eq!(refusal.cause(), Some("unknown-member"));
        assert!(super::value_identity_matches(report.claim(), &sent));
        assert!(matches!(
            report.into_terminal_value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(
                Code::InvalidRuntimeInput
            ))
        ));
    }

    // Selections outside FR-071's closed set refuse at decode, including a
    // lock row mapped to a selection; the entry is never reached.
    for (profile, value) in [
        ("filament.profile.unknown/v1", "x"),
        ("filament.temporal.infinite-trace/v1", "temporal_profile"),
        ("filament.protocol.finite-global/v1", "protocol_profile"),
    ] {
        let mut wire = retained_request(&source, "inc", 3);
        wire.profile_selections = vec![ProfileSelection::new(profile.to_owned(), value.to_owned())];
        let report = replay_generated(wire, integer(4), ReplayLimits::default());
        let refusal = refusal_of(&report);
        assert!(
            !matches!(refusal, ReplayRefusal::UnusedProfileSelections { .. }),
            "{profile}: {refusal:?}"
        );
        assert_eq!(refusal.code(), Code::UnknownProfile, "{profile}");
        assert!(
            refusal
                .to_string()
                .starts_with("unknown_profile/unsupported-selection:"),
            "{profile}: {refusal}"
        );
    }

    // The empty list is the form: it replays.
    let wire = retained_request(&source, "inc", 3);
    assert!(wire.profile_selections.is_empty());
    let report = replay_generated(wire, integer(4), ReplayLimits::default());
    assert_eq!(value_kind(report.result()), "agrees");
}

/// FR-484-AC-13: the replay-target refusal comes before the profile check.
#[trace("TC-1252", "FR-484-AC-13")]
#[test]
fn tc_1252_the_target_refusal_precedes_the_profile_refusal() {
    let source = unit();
    for (target, pointer) in non_function_targets() {
        let mut wire = retained_request(&source, "inc", 3);
        wire.profile_selections = vec![filament_selection()];
        make_unrecompilable(&mut wire);
        wire.replay_target = target
            .try_into()
            .expect("the refusal-control target is external");
        wire.invocation = None;
        wire.observation = None;
        wire.source_invocation = None;
        let report = replay_generated(wire, integer(4), ReplayLimits::default());
        assert_wrong_target(
            refusal_of(&report),
            fsl_replay_base::target::ReplayEntry::ReplayValueParity,
            pointer,
        );
    }
}
