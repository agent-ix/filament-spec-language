// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-098 (TC-444): the replay executor over real complete-V1 source,
//! recompiled through the spine.

use fsl_replay_certificate_check::execute::refusal::ReplayAllocation as _;
mod function_target;
use crate::execute::refusal::target_member_pointer;
use filament_semantic_value::catalog::Category;
use std::collections::BTreeMap;

use filament_exact::{Identifier, Integer, ValueLimits};
use filament_semantic_value::bound::DomainKey;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, ProofBound};
use fsl_foundation::{Code, Setting, SettingLimits, SourceIdentity};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::trace;
use crate::replay_execution::{
    declaration_key, input, name, parameter, proved, request, small, spine, typed_input,
    AUTHORITY, IDENTITY, MODEL_PROFILE, PROFILE,
};

use super::recompile::{
    check_recorded_modes, noop_parse_call_count,
    reset_noop_parse_calls,
};
use super::*;
use fsl_replay_base::limits::spine_limits::LimitAboveReader;
use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue};
use fsl_replay_base::request::StateEnvironment;
use fsl_replay_base::result::{InputSettlement, WitnessSettlement};
use crate::scalar::{ScalarOutcome, ValueIdentity};
use crate::composition_fixture::{compose, ComposedUnit};
use fsl_replay_spine::spine::{SpineLimits, SpineStage};
use fsl_replay_spine::spine::{CompileRefusal, DependencyInput, SuppliedLibrary};
use fsl_replay_base::witness::{
    CanonicalAssignment, DecodeRefusal, Witness, WitnessBinding, WitnessValue, WitnessValueType,
};
use fsl_replay_base::test_support::prelude::*;
use fsl_replay_certificate_check::execute::refusal::causes::DependencySelectionsCause;
use crate::scalar::ScalarAgreementView;

fn replay_operator_parity_with_input(
    wire: ReplayRequestWire,
    claim: crate::scalar::OperatorClaim,
    limits: ReplayLimits,
) -> crate::execute::operator_parity::OperatorParityReport {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    crate::execute::operator_parity::replay_operator_parity(
        wire,
        &packages,
        claim,
        limits,
        &Cancel::new(),
    )
}

fn replay_value_parity_with_input(
    wire: ReplayRequestWire,
    claim: crate::scalar::ValueClaim,
    limits: ReplayLimits,
) -> crate::execute::ValueParityReport {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    crate::execute::replay_value_parity(
        wire,
        &packages,
        claim,
        limits,
        &Cancel::new(),
    )
}

use crate::replay_jobs::{
    replay, replay_with_cancel, replay_with_cancel_and_temporal_selections,
    replay_with_temporal_selections,
};
mod application_claim;
mod child_composite;
mod composite;
mod composite_parity;
mod native_scalar;
pub(crate) mod object_environment;
mod supplied;
mod unavailable_occurrence;
mod union;
mod value_parity_identity;
mod variant_fields;

/// FR-259-AC-6/7: replay exposes each typed path-comparison leaf's catalog pair.
#[trace("FR-259-AC-6", "FR-259-AC-7")]
#[test]
fn runtime_value_path_comparison_preserves_leaf_diagnostics() {
    use fsl_foundation::budget::OutputAdmissionFailure;
    use fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure as CompareFailure;

    let cases = [
        (
            CompareFailure::Admission(OutputAdmissionFailure::ProjectedNodes {
                limit: 9,
                consumed: 8,
                requested: 2,
            }),
            Code::StageLimitExceeded,
            "node-count-exceeded",
        ),
        (
            CompareFailure::Stopped(Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit {
                class: filament_exact::StorageClass::Workspace,
                bound: 20,
                requested: filament_exact::Needed::Exact(21),
            })),
            Code::ResourceExhausted,
            "insufficient-next-charge",
        ),
        (
            CompareFailure::IncomparableMapKey,
            Code::InvalidRuntimeInput,
            "invalid-value",
        ),
        (
            CompareFailure::InvalidStepRank,
            Code::RuntimeInvariant,
            "established-invariant-broken",
        ),
    ];

    for (failure, expected_code, expected_cause) in cases {
        let refusal = ReplayRefusal::RuntimeValuePathComparison(failure);
        assert_eq!(refusal.code(), expected_code);
        assert_eq!(refusal.cause(), Some(expected_cause));
    }
}

/// A protocol witness codec refusal keeps its catalog pair and request-owner
/// counters on the replay refusal rather than being collapsed into a fault.
#[trace("FR-531-AC-69", "FR-286-AC-21", "FR-286-AC-43")]
#[test]
fn witness_codec_refusal_preserves_native_admission_diagnostic() {
    use fsl_foundation::budget::OutputAdmissionFailure;

    let refusal = ReplayRefusal::WitnessCodec(fsl_replay_base::result::CauseCodecError::OutputAdmission(
        OutputAdmissionFailure::ProjectedNodes {
            limit: 17,
            consumed: 16,
            requested: 2,
        },
    ));
    assert_eq!(refusal.code(), Code::StageLimitExceeded);
    assert_eq!(refusal.cause(), Some("node-count-exceeded"));
    assert!(matches!(
        refusal.output_admission_failure(),
        Some(OutputAdmissionFailure::ProjectedNodes {
            limit: 17,
            consumed: 16,
            requested: 2,
        })
    ));
    assert_eq!(refusal.native_allocation_requested(), None);

    let allocation = ReplayRefusal::WitnessCodec(fsl_replay_base::result::CauseCodecError::ProofBasisAllocation {
        requested: 4096,
    });
    assert_eq!(allocation.code(), Code::ResourceExhausted);
    assert_eq!(allocation.cause(), Some("allocation-failed"));
    assert_eq!(allocation.native_allocation_requested(), Some(4096));

}

/// Replay materialization keeps the allocator and reservation-size leaves
/// distinct while using their existing catalog pairs.
#[trace("FR-259-AC-6", "FR-259-AC-7")]
#[test]
fn replay_materialization_preserves_typed_resource_failures() {
    let allocation = ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested: 4096 };
    assert!(matches!(
        &allocation,
        ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested: 4096 }
    ));
    assert_eq!(allocation.code(), Code::ResourceExhausted);
    assert_eq!(allocation.cause(), Some("allocation-failed"));

    let overflow = ReplayRefusal::ReplayMaterializationReservationSizeOverflow;
    assert!(matches!(
        &overflow,
        ReplayRefusal::ReplayMaterializationReservationSizeOverflow
    ));
    assert_eq!(overflow.code(), Code::ResourceExhausted);
    assert_eq!(overflow.cause(), Some("reservation-size-overflow"));
}

/// A supplied-value run at the default ceilings over a handle nobody cancels.
fn default_run() -> filament_semantic_value::supplied_stop::SuppliedRun {
    let fixture = FixtureContext::new();
    filament_semantic_value::supplied_stop::SuppliedRun::new(
        filament_semantic_value::supplied_stop::SuppliedLimits::default(),
        fixture.bounds().clone(),
        fixture.storage().clone(),
    )
    .expect("a run")
}

/// Construct a test occurrence under the bounded fixture route.
fn test_origin(role: &str, ordinal: u64) -> filament_exact::Origin {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let role = filament_exact::Role::construct(
        role.to_owned(),
        &bounds,
        exec.storage().budget(),
    )
    .expect("fixture role is bounded");
    filament_exact::Origin::construct(role, ordinal, &bounds, exec.storage().budget())
        .expect("fixture occurrence is bounded")
}

/// Admit test package documents under a bounded fixture route.
fn bounded_package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> fsl_semantics::model::intake::ModelPackageInput {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    fsl_model_intake::package_input(documents, &bounds, exec.storage().budget())
        .expect("fixture package input is bounded")
}

/// Construct a qualified fixture name under bounded test identity limits.
fn test_name(name: &str) -> fsl_foundation::QualifiedName {
    fsl_foundation::QualifiedName::unqualified(
        name,
        &fsl_replay_base::test_support::fixture_bounds(),
        &fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("fixture name is bounded")
}

/// Encode a witness fixture with the route's bounded identity and storage owners.
fn bounded_witness_text(value: &WitnessValue) -> String {
    value
        .to_value_text(
            &fsl_replay_base::test_support::fixture_bounds(),
            &fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("fixture witness value encodes")
}

/// Decode a fixture witness using a bounded test route.
fn decode_test_witness(
    witness: &Witness,
    bindings: &[WitnessBinding],
) -> Result<Vec<WitnessValue>, DecodeRefusal> {
    witness.decode(
        bindings,
        &fsl_replay_base::test_support::fixture_bounds(),
        &fsl_replay_base::test_support::fixture_storage(),
    )
}

/// Read a witness value text under bounded fixture limits.
fn parse_test_witness_value(
    text: &str,
) -> Result<WitnessValue, fsl_replay_base::witness::EntryReadError> {
    WitnessValue::from_value_text(
        text,
        &fsl_replay_base::test_support::fixture_bounds(),
        &fsl_replay_base::test_support::fixture_storage(),
    )
}

/// The parameter an input refusal of a stopped conversion names, whether it
/// stopped as a plain refusal or inside the conversion phase.
fn refused_parameter(stopped: &argument::Stopped) -> Option<usize> {
    use filament_semantic_value::supplied_stop::{SuppliedCause, SuppliedFailure};
    let input = match stopped {
        argument::Stopped::Refusal(refusal) => refusal.input_refusal(),
        argument::Stopped::Supplied(SuppliedFailure::Stop(stop)) => match &stop.cause {
            SuppliedCause::Input { refusal, .. } => Some(refusal),
            _ => None,
        },
        argument::Stopped::Supplied(_) => None,
        argument::Stopped::Kernel(_) => None,
    }?;
    match input {
        InputRefusal::WrongValueKind { parameter } => Some(*parameter),
        _ => None,
    }
}

fn static_subject_after_recompile(wire: ReplayRequestWire) -> fsl_replay_spine::spine::StaticSubject {
    let limits = ReplayLimits::default();
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, limits).expect("request decodes");
    let caller = request_limits(request.stage_limits(), request.value_limits(), limits)
        .expect("request limits are valid");
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let recompiled = recompile::<fsl_package::UseEmissionBudget>(
        &request,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &caller,
        &exec,
    )
    .expect("request recompiles");
    let checked = recompiled
        .checked
        .static_subject()
        .expect("successful replay recompile has a static subject")
        .clone();
    assert_eq!(
        &checked,
        recompiled
            .emitted
            .static_subject()
            .expect("emitted replay unit retains a static subject")
    );
    checked
}

/// TC-737: every retained S1/S3 setting is copied to its own compile limit and
/// omitted settings retain their published defaults. This unit test is not
/// allowed-path FR coverage.
#[trace("TC-737")]
#[test]
fn tc_737_replay_limits_map_each_stage_setting_independently() {
    let stage_cases = [
        (Setting::S1InputBytes, "s1.input_bytes", 900_001, 1_048_576),
        (Setting::S1Tokens, "s1.tokens", 90_002, 100_000),
        (Setting::S1Nodes, "s1.nodes", 45_003, 50_000),
        (Setting::S1Diagnostics, "s1.diagnostics", 90_005, 100),
        (Setting::S3Nodes, "s3.nodes", 90_006, 100_000),
        (
            Setting::S3InputBytes,
            "s3.input_bytes",
            15_000_007,
            16_777_216,
        ),
        (Setting::S3RationalBits, "s3.rational_bits", 60_009, 65_536),
        (Setting::S3DecimalScale, "s3.decimal_scale", 3_900, 4_096),
        (
            Setting::S3DecimalLiteralScale,
            "s3.decimal_literal_scale",
            64_011,
            65_535,
        ),
        (
            Setting::S3DecimalLiteralScaleTotal,
            "s3.decimal_literal_scale_total",
            1_000_012,
            1_048_576,
        ),
    ];
    let mut stages = fsl_replay_base::limits::spine_limits::StageLimits::default();
    for (_, name, supplied, _) in stage_cases {
        stages = stages
            .with_named(name, supplied)
            .expect("known replay setting");
    }
    let value = ValueLimits {
        integer_bits: 101,
        decimal_digits: 102,
        scale_expansion: 103,
        text_input_bytes: 104,
        text_scalars: 105,
        normalized_scalars: 106,
        unit_edges: 107,
        value_occurrences: 108,
    };
    let limits = request_limits(&stages, value, ReplayLimits::default()).expect("limits map");
    let spine = limits
        .spine
        .bounds()
        .into_iter()
        .collect::<BTreeMap<_, _>>();
    for (setting, _, supplied, _) in stage_cases {
        assert_eq!(spine.get(&setting), Some(&supplied), "{}", setting.name());
    }
    assert_eq!(limits.value, value);

    let omitted = request_limits(
        &fsl_replay_base::limits::spine_limits::StageLimits::default(),
        value,
        ReplayLimits::default(),
    )
    .expect("default limits map");
    let defaults = omitted
        .spine
        .bounds()
        .into_iter()
        .collect::<BTreeMap<_, _>>();
    for (setting, name, _, default) in stage_cases {
        assert_eq!(defaults.get(&setting), Some(&default), "{name}");
    }
    assert_eq!(omitted.value, value);
}

/// FR-750-AC-12 (runtime-invariant rows): impossible checked-package faults
/// stay internal failures, with the invariant selected by their refusal row.
#[trace("TC-3037", "FR-750-AC-12")]
#[test]
fn hybrid_runtime_invariant_rows_map_to_exit_30() {
    use fsl_replay_certificate_check::hybrid_replay::{ExactGap, ExpansionGap, HybridReplayRefusal};
    use fsl_semantics::check::{CheckedFunctionRef, HybridModelIndex};

    let cases = [
        (
            HybridReplayRefusal::UnknownModel(HybridModelIndex::new(3)),
            "hybrid-claim-model",
        ),
        (
            HybridReplayRefusal::Expansion(ExpansionGap::UnreachableFunction(
                CheckedFunctionRef::new(2),
            )),
            "hybrid-call-expansion",
        ),
        (
            HybridReplayRefusal::Exact(ExactGap::IllKindedTerm),
            "hybrid-term-kind",
        ),
    ];
    let bounds = fsl_replay_spine::route::test_bounds();
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    for (hybrid, invariant) in cases {
        let replay: Result<fsl_replay_base::result::ReplayResult, ReplayRefusal> =
            Err(hybrid_runtime_refusal(hybrid, &ctx));
        let Err(error) = replay else {
            panic!("a checked-package fault returns no replay row");
        };
        assert_eq!(error.code(), Code::RuntimeInvariant);
        assert_eq!(error.code().category().exit_code(), 30);
        let ReplayRefusal::Fault(fault) = error else {
            panic!("a checked-package fault maps to an internal failure");
        };
        assert_eq!(fault.invariant(), invariant);
    }
}

#[trace("FR-510-AC-2", "TC-1305")]
#[test]
fn static_subject_is_stable_across_replay_runtime_variants() {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n{PROFILE}function seq using v(xs: Sequence<Boolean>[0, 64]): Boolean pure {{ false }}\n"
    );
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let sequence = parameter(&compiled, "seq", 0);
    let make_wire = |length: usize, population_maximum: u64, window_maximum: u64, backend: &str| {
        let trace_value = WitnessValue::Sequence(
            (0..length).map(|_| WitnessValue::Boolean(true)).collect(),
        );
        let transcript = format!(
            "<<<assertion|seq|c|{}={}>>>",
            fsl_replay_base::test_support::pn(&sequence),
            trace_value
                .to_value_text(&bounds, exec.storage().budget())
                .expect("sequence has value text")
        );
        let mut wire = request(
            source.as_bytes(),
            &compiled,
            name(&["seq"]),
            ReplaySource::Witness(Witness::parse(transcript).expect("witness trace parses")),
        );
        let collection = ProofBound::new(
            DomainKey::Node {
                node: sequence.clone(),
                path: vec![0],
            },
            Some(DomainKind::Collection),
            FiniteBound::cardinality(window_maximum),
        )
        .expect("a sequence window bound");
        let population = ProofBound::new(
            DomainKey::Population {
                member_type: fsl_replay_base::test_support::fixture_node(3),
                ordinal: 0,
            },
            Some(DomainKind::Population),
            FiniteBound::cardinality(population_maximum),
        )
        .expect("a population bound");
        wire.declared_domains = vec![
            fsl_replay_base::identity::DeclaredDomain::new(collection),
            fsl_replay_base::identity::DeclaredDomain::new(population),
        ];
        wire.backend = backend.to_owned();
        wire
    };
    let initial = static_subject_after_recompile(make_wire(1, 2, 2, "backend-a"));
    for (length, population, window, backend) in [(1, 2, 2, "backend-a"), (3, 5, 4, "backend-b")] {
        let before = static_subject_after_recompile(make_wire(length, population, window, backend));
        assert_eq!(initial, before);
        assert_public_replay_refuses_before_parse(
            |wire| replay(wire, ReplayLimits::default()),
            make_wire(length, population, window, backend),
        );
        let after = static_subject_after_recompile(make_wire(length, population, window, backend));
        assert_eq!(initial, after);
        assert!(initial.differences(&after).is_empty());
    }
}

fn value_identity_matches(left: &ValueIdentity, right: &ValueIdentity) -> bool {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    matches!((left.source.as_ref(), right.source.as_ref()), (ReplaySource::Input(left), ReplaySource::Input(right)) if left == right)
        && left.obligation == right.obligation
        && left.package == right.package
        && left.function == right.function
        && left.occurrence_key == right.occurrence_key
        && left.limits == right.limits
        && left.supplied == right.supplied
        && left
            .generated
            .same_as(&right.generated, &fsl_foundation::identity_text::WireLimits::new(&bounds, exec.storage().budget()))
            .unwrap_or(false)
}

fn function_replay_refuses_without_source_observation(wire: ReplayRequestWire) -> ReplayRefusal {
    let refusal = replay(
        without_source_observation_documents(wire),
        ReplayLimits::default(),
    )
    .expect_err("the source does not select an observation identity");
    assert!(
        matches!(
            &refusal,
            ReplayRefusal::Request(ReplayRequestRefusal::ObservationIdentity {
                pointer: "/replay/observation",
                cause: fsl_replay_base::request::InvocationIdentityCause::SourceUnavailable,
            })
        ),
        "{refusal:?}"
    );
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(refusal.cause(), Some("invalid-value"));
    assert_eq!(refusal.pointer().as_deref(), Some("/replay/observation"));
    refusal
}

fn without_source_observation_documents(mut wire: ReplayRequestWire) -> ReplayRequestWire {
    wire.documents.retain(|document| {
        let format = serde_json::from_slice::<serde_json::Value>(document)
            .ok()
            .and_then(|document| {
                document
                    .get("format")
                    .and_then(serde_json::Value::as_str)
                    .map(str::to_owned)
            });
        !matches!(
            format.as_deref(),
            Some("filament.state.invocation/v1" | "filament.state.snapshot/v1")
        )
    });
    wire
}

#[trace("FR-071-AC-7")]
#[test]
fn hidden_recompiles_refuse_another_route_or_allowance_before_parsing() {
    use fsl_replay_certificate_check::execute::recompile::{
        recompile_with_temporal_selections_and_counter, NoopParseCallCounter,
        reset_noop_parse_calls, noop_parse_call_count,
    };
    use fsl_replay_certificate_check::request::{decoder, ReplayRequestRefusal};
    let limits = ReplayLimits::default();
    let source = decoder::decode(p(3), limits).expect("source request");
    let package = decoder::decode_package_route(p(3), limits).expect("package route");
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let admitted = request_limits(source.stage_limits(), source.value_limits(), limits)
        .expect("admitted limits");
    let mut other = admitted;
    other.replay.input_bytes += 1;
    let mut changed = admitted;
    changed.spine.source.tokens = 1;
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    for (request, caller) in [(&source, other), (&source, changed), (&package, admitted)] {
        reset_noop_parse_calls();
        let first = super::recompile::<fsl_package::UseEmissionBudget>(request, &packages, &caller, &exec);
        let second = recompile_with_temporal_selections_and_counter::<fsl_package::UseEmissionBudget, _>(
            request, &packages, &caller, &[], &mut NoopParseCallCounter, &exec,
        );
        for result in [first, second] {
            assert!(matches!(result, Err(ReplayRefusal::Request(ReplayRequestRefusal::AdmissionMismatch))));
        }
        assert_eq!(noop_parse_call_count(), 0);
    }
    assert!(super::recompile::<fsl_package::UseEmissionBudget>(&source, &packages, &admitted, &exec).is_ok());
}

fn recompile_wire(wire: ReplayRequestWire) -> Result<(), ReplayRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let replay_limits = ReplayLimits::default();
    let request =
        fsl_replay_certificate_check::request::decoder::decode(wire, replay_limits).map_err(ReplayRefusal::Request)?;
    let caller = super::request_limits(
        request.stage_limits(),
        request.value_limits(),
        replay_limits,
    )?;
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    super::recompile::<fsl_package::UseEmissionBudget>(&request, &packages, &caller, &exec).map(|_| ())
}

/// Exercise function semantics below the public source-authentication gate.
/// The public refusal and zero-parse controls remain separate tests.
fn replay_function_control(
    wire: ReplayRequestWire,
    replay_limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, replay_limits)?;
    let (function, owner) = super::declared_function_target(&request, ReplayEntry::Replay)?;
    let caller = super::request_limits(
        request.stage_limits(),
        request.value_limits(),
        replay_limits,
    )?;
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let compiled = super::recompile::<fsl_package::UseEmissionBudget>(&request, &packages, &caller, &exec)?;
    let mut ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    super::replay_function(
        &request,
        &compiled,
        &caller,
        function,
        owner,
        &mut ctx,
    )
}

/// A lower-level control for function selection and argument joining. It
/// deliberately stops before evaluation: FR-197 supplies no source-selected
/// observation for the public replay boundary to authenticate.
struct FunctionControl {
    request: ReplayRequest,
    // Keep the recompiled checked closure through the control's original drop point.
    _compiled: super::Recompiled,
    claim: super::FunctionClaim,
    selected: super::Selected,
}

fn function_control(wire: ReplayRequestWire) -> Result<FunctionControl, ReplayRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let replay_limits = ReplayLimits::default();
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, replay_limits)?;
    let target = request
        .replay_target()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    let (name, owner) = super::declared_function_target(&request, ReplayEntry::Replay)?;
    let caller = super::request_limits(
        request.stage_limits(),
        request.value_limits(),
        replay_limits,
    )?;
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let compiled = super::recompile::<fsl_package::UseEmissionBudget>(&request, &packages, &caller, &exec)?;
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let declaring = compiled.declaring(owner)?;
    let claim = super::function_claim(declaring, name, target, &ctx)?;
    let selected = super::select(declaring, name, claim.kind(), &ctx)?;
    Ok(FunctionControl {
        request,
        _compiled: compiled,
        claim,
        selected,
    })
}

fn joined_arguments(control: &FunctionControl) -> Result<Vec<WitnessValue>, ReplayRefusal> {
    let bounds = fsl_replay_spine::route::test_bounds();
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    super::arguments(
        &control.selected,
        control.request.source(),
        control.request.obligation_identity().clone(),
        control.claim.unread_roots(),
        &ctx,
    )
}

fn assert_public_replay_refuses_before_parse(
    replay: impl FnOnce(ReplayRequestWire) -> Result<ReplayResult, ReplayRefusal>,
    wire: ReplayRequestWire,
) {
    reset_noop_parse_calls();
    let refusal = replay(without_source_observation_documents(wire))
        .expect_err("the public entry point must fail closed");
    assert!(matches!(
        &refusal,
        ReplayRefusal::Request(ReplayRequestRefusal::ObservationIdentity {
            pointer: "/replay/observation",
            cause: fsl_replay_base::request::InvocationIdentityCause::SourceUnavailable,
        })
    ));
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(refusal.pointer().as_deref(), Some("/replay/observation"));
    assert_eq!(noop_parse_call_count(), 0, "refusal precedes parsing");
}

#[trace("NFR-141-AC-22")]
#[test]
fn public_non_counter_replay_entries_use_the_zero_sized_noop_counter() {
    let limits = ReplayLimits::default();
    assert_public_replay_refuses_before_parse(|wire| replay(wire, limits), small(1));
    assert_public_replay_refuses_before_parse(
        |wire| replay_with_temporal_selections(wire, &[], limits),
        small(1),
    );
    assert_public_replay_refuses_before_parse(
        |wire| replay_with_cancel(wire, limits, &filament_exact::Cancel::new()),
        small(1),
    );
    assert_public_replay_refuses_before_parse(
        |wire| {
            replay_with_cancel_and_temporal_selections(
                wire,
                &[],
                limits,
                &filament_exact::Cancel::new(),
            )
        },
        small(1),
    );
}

/// A claim-free function target has no source-selected observation and is
/// refused before the plain call can run.
#[trace("FSpec-FR-323-AC-51", "FSpec-FR-207-AC-14")]
#[test]
fn a_claim_free_nullary_function_refuses_without_source_observation() {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
         function entry using v(): Boolean pure {{ true }}\n"
    );
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let wire = request(
        source.as_bytes(),
        &compiled,
        name(&["entry"]),
        ReplaySource::ClaimFree,
    );
    function_replay_refuses_without_source_observation(wire);
}

/// An empty Input remains a function replay source, so the missing
/// source-selected observation refuses before it can be treated as a call.
#[trace("FSpec-FR-323-AC-51", "FSpec-FR-207-AC-14")]
#[test]
fn an_empty_input_counterexample_refuses_without_source_observation() {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
         function entry using v(): Boolean pure {{ true }}\n"
    );
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let wire = request(
        source.as_bytes(),
        &compiled,
        name(&["entry"]),
        ReplaySource::Input(Vec::new()),
    );
    function_replay_refuses_without_source_observation(wire);
}

/// A request replaying `p(x)` against the proved unit: `p`'s own body calls
/// `f`, a distinct declared function.
fn p(x: i64) -> ReplayRequestWire {
    let source = proved();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    request(
        source.as_bytes(),
        &compiled,
        name(&["p"]),
        input(parameter(&compiled, "p", 0), x),
    )
}

/// An Input counterexample still refuses when its source supplies no
/// independently selected observation identity; no parameter join occurs.
#[trace("FSpec-FR-323-AC-51", "FSpec-FR-207-AC-14", "FR-071-AC-33")]
#[test]
fn tc_444_an_input_counterexample_refuses_without_source_observation() {
    function_replay_refuses_without_source_observation(small(7));
}

/// FR-098-AC-21 (TC-444 step 9): `small`'s request with its replay target
/// replaced by a `frame_operation` (or a `state_clause`) given to `replay`
/// refuses `invalid_runtime_input`/`unknown-member` at that member's
/// pointer naming the target, the entry `replay` and the member `function`,
/// before the recompile (the same request whose source does not compile
/// refuses the same way); with the source's byte-provision entry also
/// removed it refuses by the byte-provision rule instead.
#[trace("TC-444", "FR-098-AC-21")]
#[test]
fn tc_444_a_non_function_target_refuses_before_the_recompile() {
    use fsl_replay_base::witness::FrameOperation;
    use fsl_replay_base::target::{ReplayTarget, TargetMember};
    let frame = ReplayTarget::FrameOperation(FrameOperation {
        object: name(&["Config", "ConfigVersion"]),
        operation: fsl_replay_base::test_support::fixture_identifier("attemptUpdate"),
    });
    let clause = ReplayTarget::state_clause(name(&["VersionUnchanged"]));
    for (target, pointer) in [
        (frame, "/replay/frame_operation"),
        (clause, "/replay/state_clause"),
    ] {
        let mut wire = small(7);
        wire.replay_target = target.clone().try_into().expect("the fixture replay target is external");
        wire.invocation = None;
        wire.observation = None;
        wire.source_invocation = None;
        let refusal = replay(wire, ReplayLimits::default()).unwrap_err();
        let ReplayRefusal::WrongReplayTarget {
            target: named,
            entry,
            member,
        } = &refusal
        else {
            panic!("expected the wrong-target refusal: {refusal:?}");
        };
        assert_eq!(**named, target);
        assert_eq!(*entry, fsl_replay_base::target::ReplayEntry::Replay);
        assert_eq!(*member, TargetMember::Function);
        assert_eq!(target_member_pointer(named), pointer);
        assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
        assert_eq!(refusal.cause(), Some("unknown-member"));

        // The same request with a source that does not compile.
        let broken = b"this is not an FSL unit\n";
        let mut uncompilable = request(
            broken,
            &spine(
                &proved(),
                &fsl_semantics::model::intake::ModelPackageInput::new(),
            ),
            name(&["small"]),
            ReplaySource::Input(Vec::new()),
        );
        uncompilable.replay_target = target
            .clone()
            .try_into()
            .expect("the fixture replay target is external");
        uncompilable.invocation = None;
        uncompilable.observation = None;
        uncompilable.source_invocation = None;
        let refusal = replay(uncompilable, ReplayLimits::default()).unwrap_err();
        assert!(
            matches!(refusal, ReplayRefusal::WrongReplayTarget { .. }),
            "{refusal:?}"
        );

        // With the source's entry removed, decode's byte-provision rule
        // refuses first.
        let mut incomplete = small(7);
        incomplete.byte_provision.clear();
        let refusal = replay(incomplete, ReplayLimits::default()).unwrap_err();
        assert!(
            matches!(
                refusal,
                ReplayRefusal::Request(ReplayRequestRefusal::IncompleteByteProvision { .. })
            ),
            "{refusal:?}"
        );
        assert_eq!(refusal.code(), Code::MissingImport);
    }
}

#[trace("FSpec-FR-323-AC-51", "FSpec-FR-207-AC-14")]
#[test]
fn function_replay_refuses_when_source_has_no_selected_observation() {
    function_replay_refuses_without_source_observation(small(7));
}

/// FR-278-AC-3 (TC-759 step 3): the source provision of the `EmittedUnit`
/// names every source the package was compiled from, and the request's byte
/// provision recompiles to the same package.
#[trace("TC-759", "FR-278-AC-3")]
#[test]
fn tc_759_the_emitted_provision_recompiles_to_the_same_package() {
    let source = proved();
    let limits = SpineLimits::default();
    let cancel = filament_exact::Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_spine::route::test_limits(),
        &cancel,
    );
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let identity = SourceIdentity::new(AUTHORITY, IDENTITY);
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let parsed = fsl_replay_spine::spine::parse(
        &fsl_replay_spine::spine::ParseRequest {
            source: &identity,
            path: IDENTITY,
            bytes: source.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("the unit parses")
    .into_value();
    let models = fsl_replay_spine::spine::select(
        &parsed,
        &packages,
        limits.model,
        &bounds,
        exec.storage().budget(),
    )
        .expect("the unit selects")
        .into_value();
    let checked = fsl_replay_spine::spine::check::<fsl_package::UseEmissionBudget>(
        &parsed,
        fsl_replay_spine::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &fsl_replay_spine::spine::DependencyInput::default(),
            limits,
            &bounds,
            exec.storage().budget(),
        ),
    )
    .expect("the unit checks")
    .into_value();
    let emitted = fsl_replay_spine::spine::package::<fsl_package::UseEmissionBudget>(
        &checked,
        fsl_replay_spine::spine::PackageEmissionLimits::default(),
        &cancel,
    )
    .expect("the unit emits")
    .into_value();

    let provision: Vec<_> = emitted
        .sources()
        .iter()
        .map(|source| {
            (
                source.reference().authority().to_owned(),
                source.reference().identity().to_owned(),
                source.text().as_bytes().to_vec(),
            )
        })
        .collect();
    assert_eq!(
        provision
            .iter()
            .map(|entry| (&entry.0, &entry.1))
            .collect::<Vec<_>>(),
        vec![(&AUTHORITY.to_owned(), &IDENTITY.to_owned())],
        "the provision names the unit's one source"
    );

    let compiled = spine(&source, &packages);
    let refusal_provision = provision.clone();
    let mut wire = request(
        source.as_bytes(),
        &compiled,
        name(&["small"]),
        input(parameter(&compiled, "small", 0), 7),
    );
    wire.byte_provision = provision;
    recompile_wire(wire).expect("the provision recompiles the package the request names");
    let mut refusal_wire = request(
        source.as_bytes(),
        &compiled,
        name(&["small"]),
        input(parameter(&compiled, "small", 0), 7),
    );
    refusal_wire.byte_provision = refusal_provision;
    function_replay_refuses_without_source_observation(refusal_wire);
}

/// FR-098's witness decoder joins transcript entries by parameter node id.
/// The public function replay still refuses before decoding because the
/// source does not select an observation.
#[trace("TC-444", "FR-098-AC-2")]
#[test]
fn tc_444_a_witness_decodes_by_parameter_node_id() {
    let source = proved();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let x = parameter(&compiled, "small", 0);
    let witness = |values: String| Witness::parse(format!("<<<assertion|h|c|{values}>>>")).unwrap();
    let binding = [WitnessBinding {
        parameter: x.clone(),
        value_type: WitnessValueType::I128,
    }];
    let bounds = fsl_replay_spine::route::test_bounds();
    let storage = fsl_replay_base::test_support::fixture_storage();
    let well_formed = witness(format!("{}=8", fsl_replay_base::test_support::pn(&x)));
    assert_eq!(
        well_formed.decode(&binding, &bounds, &storage).unwrap(),
        vec![WitnessValue::Integer(8)]
    );

    let missing = witness(String::new());
    assert!(
        matches!(
            missing.decode(&binding, &bounds, &storage),
            Err(DecodeRefusal::Missing(ref missing)) if *missing == x
        ),
        "expected a missing entry"
    );
    let unbound = witness("x=8".to_owned());
    assert!(
        matches!(
            unbound.decode(&binding, &bounds, &storage),
            Err(DecodeRefusal::Unbound(name)) if name == "x"
        ),
        "expected an unbound entry"
    );

    let function_request = |witness| {
        request(
            source.as_bytes(),
            &compiled,
            name(&["small"]),
            ReplaySource::Witness(witness),
        )
    };
    function_replay_refuses_without_source_observation(function_request(well_formed));
    function_replay_refuses_without_source_observation(function_request(missing));
}

/// Different hypothetical outcomes and accounting limits cannot bypass the
/// missing source-observation refusal.
#[trace("FSpec-FR-323-AC-51", "FSpec-FR-207-AC-14", "FR-071-AC-33")]
#[test]
fn tc_444_disagreement_inputs_refuse_without_source_observation() {
    function_replay_refuses_without_source_observation(small(3));
    let mut starved = small(7);
    starved.value_limits = ValueLimits {
        integer_bits: 0,
        ..fsl_replay_base::limits::default_value_limits()
    };
    function_replay_refuses_without_source_observation(starved);
}

/// The nested-call request still joins its parameter by node id, but public
/// function replay refuses before evaluating it without source-observation
/// metadata.
#[trace("TC-444", "FR-098-AC-2")]
#[test]
fn tc_444_nested_function_request_joins_input_then_refuses() {
    let control = function_control(p(1)).expect("function source and target select");
    assert_eq!(
        joined_arguments(&control).expect("parameter node id joins"),
        vec![WitnessValue::Integer(1)]
    );
    assert_public_replay_refuses_before_parse(
        |wire| replay(wire, ReplayLimits::default()),
        p(1),
    );
}

/// The result-settlement helper retains disagreement semantics; public
/// function replay refuses before evaluating `p(5)`.
#[trace("TC-444", "FR-098-AC-5")]
#[test]
fn tc_444_disagreement_settlement_is_retained_below_the_replay_gate() {
    let request = fsl_replay_certificate_check::request::decoder::decode(p(5), ReplayLimits::default())
        .expect("well-formed request decodes before the execution gate");
    let result = super::settle(
        &request,
        Category::Success,
        Some(EvaluatedValue::Boolean(true)),
        Vec::new(),
    );
    let ReplayResult::Input(result) = result else {
        panic!("an Input source retains the Input result arm");
    };
    assert_eq!(result.settlement(), InputSettlement::Inconclusive);
    assert!(
        matches!(result.disagreement(), Some(fsl_replay_base::result::DisagreementCause::Verdicts { proved, replayed }) if *proved == fsl_replay_base::result::ReplayResultVerdict::from_category(Category::Violation) && *replayed == fsl_replay_base::result::ReplayResultVerdict::from_category(Category::Success))
    );
    assert_eq!(result.value(), Some(EvaluatedValue::Boolean(true)));
    function_replay_refuses_without_source_observation(p(5));
}

/// FR-098-AC-4: the recompile reads a domain package only from the byte
/// provision; this control stops before function evaluation.
#[trace("TC-444", "FR-098-AC-1", "FR-098-AC-4")]
#[test]
fn tc_444_a_domain_package_comes_from_the_byte_provision() {
    let document = std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .unwrap();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
         model M = \"acme/orders\";\n\
         function small using v(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n"
    );
    let compiled = spine(
        &source,
        &bounded_package_input([document.as_slice()]),
    );
    let wire = || {
        request(
            source.as_bytes(),
            &compiled,
            name(&["small"]),
            input(parameter(&compiled, "small", 0), 7),
        )
    };

    let mut with_package = wire();
    with_package.documents.push(document.clone());
    recompile_wire(with_package).expect("the supplied package reaches I1");
    let mut with_package = wire();
    with_package.documents.push(document);
    function_replay_refuses_without_source_observation(with_package);

    let refused = recompile_wire(wire()).unwrap_err();
    let ReplayRefusal::Recompile { refusal, .. } = &refused else {
        panic!("expected a recompile refusal, got {refused:?}");
    };
    assert_eq!(refusal.stage(), SpineStage::Compile);
    assert_eq!(refusal.code(), Code::MissingImport);
}

/// FR-098-AC-4, TC-166 step 3: a well-formed selection naming no function
/// node refuses `UnknownFunction`, naming the exact selection and the
/// recompiled package -- an undeclared name, a name equal to `small` but for
/// case, and a qualified name whose last segment is `small`. None of them
/// falls back to a display-name match against `small`.
#[trace("TC-444", "TC-166", "FR-098-AC-4", "FR-062-AC-10", "FR-065-AC-6")]
#[test]
fn tc_444_a_selection_naming_no_function_refuses() {
    let recompiled = LibraryName::new("fixture").unwrap();
    for selection in [
        name(&["large"]),
        name(&["Small"]),
        name(&["module", "small"]),
    ] {
        let mut wire = small(7);
        wire.replay_target =
            fsl_replay_base::target::RequestTargetWire::function(selection.clone(), fsl_replay_base::target::test_key());
        let refused = match function_control(wire) {
            Err(refused) => refused,
            Ok(_) => panic!(
                "expected an unknown function for {}",
                selection.render_double_colon()
            ),
        };
        let ReplayRefusal::UnknownFunction {
            selection: named,
            package,
        } = &refused
        else {
            panic!(
                "expected an unknown function for {}, got {refused:?}",
                selection.render_double_colon()
            );
        };
        assert_eq!(named, &selection);
        assert_eq!(package, &recompiled);
        assert_eq!(refused.code(), Code::MissingDeclaration);
        assert_eq!(
            refused.to_string(),
            format!(
                "missing_declaration/missing-name: package {package} declares no function {}",
                selection.render_dotted()
            )
        );
    }
}

/// TC-166 step 2: a package declaring `small` and `Small` selects each exact
/// declaration by its qualified name. This is a selection control only;
/// the public function replay refuses before evaluation.
#[trace("TC-166", "FR-062-AC-10", "FR-065-AC-6")]
#[test]
fn tc_166_case_variant_function_names_select_distinct_declarations() {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
         function small using v(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n\
         function Small using v(x: Int[0, 9]): Boolean pure {{ x > 5 }}\n"
    );
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    for function in ["small", "Small"] {
        let control_wire = request(
            source.as_bytes(),
            &compiled,
            name(&[function]),
            input(parameter(&compiled, function, 0), 7),
        );
        let control = function_control(control_wire).expect("exact function name selects");
        assert_eq!(
            control.selected.name,
            test_name(function)
        );
        function_replay_refuses_without_source_observation(request(
            source.as_bytes(),
            &compiled,
            name(&[function]),
            input(parameter(&compiled, function, 0), 7),
        ));
    }
}

/// FR-098-AC-4: arity mismatches refuse by parameter node id -- a parameter
/// with no argument, an argument naming no parameter of the selected
/// function (here `flag`'s parameter) and a parameter bound twice.
#[trace("TC-444", "FR-098-AC-4")]
#[test]
fn tc_444_an_arity_mismatch_refuses() {
    let source = proved();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let x = parameter(&compiled, "small", 0);
    let b = parameter(&compiled, "flag", 0);
    let with = |assignments: Vec<CanonicalAssignment>| {
        let wire = request(
            source.as_bytes(),
            &compiled,
            name(&["small"]),
            ReplaySource::Input(assignments),
        );
        function_replay_refuses_without_source_observation(request(
            source.as_bytes(),
            &compiled,
            name(&["small"]),
            ReplaySource::Input(Vec::new()),
        ));
        let control =
            function_control(wire).expect("function and claim resolve before argument joining");
        joined_arguments(&control).unwrap_err()
    };

    let unbound = with(vec![]);
    assert!(
        matches!(unbound, ReplayRefusal::UnboundParameter(ref id) if *id == x),
        "{unbound:?}"
    );
    let unknown = with(vec![
        CanonicalAssignment {
            parameter: x.clone(),
            value: WitnessValue::Integer(7),
        },
        CanonicalAssignment {
            parameter: b.clone(),
            value: WitnessValue::Integer(1),
        },
    ]);
    assert!(
        matches!(unknown, ReplayRefusal::UnknownParameter(ref id) if *id == b),
        "{unknown:?}"
    );
    let twice = with(vec![
        CanonicalAssignment {
            parameter: x.clone(),
            value: WitnessValue::Integer(7),
        },
        CanonicalAssignment {
            parameter: x.clone(),
            value: WitnessValue::Integer(8),
        },
    ]);
    assert!(
        matches!(twice, ReplayRefusal::DuplicateArgument(ref id) if *id == x),
        "{twice:?}"
    );
}

/// FR-098-AC-4: an argument not of its parameter's kind -- any integer
/// for an `Option<Boolean>` parameter, an integer for a Boolean one, a
/// Boolean for an integer one -- refuses before the call, and a value
/// outside the declared domain (`12` for `Int[0, 9]`) refuses at S6a
/// admission; each is `WrongValueKind` (`invalid_runtime_input`).
#[trace("TC-444", "FR-098-AC-4")]
#[test]
fn tc_444_a_type_or_domain_mismatch_refuses_as_wrong_value_kind() {
    let source = proved();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let with = |function: &str, value: WitnessValue| {
        let wire = request(
            source.as_bytes(),
            &compiled,
            name(&[function]),
            typed_input(parameter(&compiled, function, 0), value),
        );
        let refusal_wire = request(
            source.as_bytes(),
            &compiled,
            name(&[function]),
            ReplaySource::Input(Vec::new()),
        );
        function_replay_refuses_without_source_observation(refusal_wire);
        replay_function_control(wire, ReplayLimits::default())
            .expect_err("argument kind or S6a domain admission must refuse before evaluation")
    };
    for refused in [
        with("maybe", WitnessValue::Integer(1)),
        with("flag", WitnessValue::Integer(1)),
        with("small", WitnessValue::Boolean(true)),
        with("small", WitnessValue::Integer(12)),
    ] {
        let Some(refusal) = refused.input_refusal() else {
            panic!("expected an admission refusal, got {refused:?}");
        };
        assert_eq!(refusal, &InputRefusal::WrongValueKind { parameter: 0 });
        assert_eq!(refused.code(), Code::InvalidRuntimeInput);
    }
}

/// FR-098-AC-2: Boolean witness entries and typed Input assignments decode
/// to the same parameter value; public function replay refuses before call.
#[trace("TC-444", "FR-098-AC-2")]
#[test]
fn tc_444_a_boolean_parameter_decodes_from_witness_and_input() {
    let source = proved();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let b = parameter(&compiled, "flag", 0);
    let flag = |source_of: ReplaySource| {
        let control = function_control(request(
            source.as_bytes(),
            &compiled,
            name(&["flag"]),
            source_of,
        ))
        .expect("flag function selects");
        let values = joined_arguments(&control).expect("flag argument decodes");
        function_replay_refuses_without_source_observation(request(
            source.as_bytes(),
            &compiled,
            name(&["flag"]),
            ReplaySource::Input(Vec::new()),
        ));
        values
    };
    let witness = |bit: u8| {
        ReplaySource::Witness(
            Witness::parse(format!("<<<assertion|h|c|{}={bit}>>>", fsl_replay_base::test_support::pn(&b))).unwrap(),
        )
    };

    assert_eq!(flag(witness(0)), vec![WitnessValue::Boolean(false)]);
    assert_eq!(flag(witness(1)), vec![WitnessValue::Boolean(true)]);
    assert_eq!(
        flag(typed_input(b.clone(), WitnessValue::Boolean(false))),
        vec![WitnessValue::Boolean(false)]
    );
    assert_eq!(
        flag(typed_input(b, WitnessValue::Boolean(true))),
        vec![WitnessValue::Boolean(true)]
    );
}

/// FR-098-AC-2: argument values are ordered by the function's declared
/// parameter nodes, not the order in which Input assignments arrive.
#[trace("TC-444", "FR-098-AC-2")]
#[test]
fn tc_444_arguments_follow_declared_parameter_order() {
    let source = proved();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let wire = request(
        source.as_bytes(),
        &compiled,
        name(&["lt"]),
        ReplaySource::Input(vec![
            CanonicalAssignment {
                parameter: parameter(&compiled, "lt", 1),
                value: WitnessValue::Integer(3),
            },
            CanonicalAssignment {
                parameter: parameter(&compiled, "lt", 0),
                value: WitnessValue::Integer(5),
            },
        ]),
    );
    let control = function_control(wire).expect("function and parameters select");
    assert_eq!(
        joined_arguments(&control).expect("parameters join by node id"),
        vec![WitnessValue::Integer(5), WitnessValue::Integer(3)]
    );
    function_replay_refuses_without_source_observation(request(
        source.as_bytes(),
        &compiled,
        name(&["lt"]),
        ReplaySource::Input(vec![
            CanonicalAssignment {
                parameter: parameter(&compiled, "lt", 1),
                value: WitnessValue::Integer(3),
            },
            CanonicalAssignment {
                parameter: parameter(&compiled, "lt", 0),
                value: WitnessValue::Integer(5),
            },
        ]),
    ));
}

/// FR-098-AC-4: an `s1.input_bytes` entry above `replay.input_bytes`
/// refuses before the recompile; one below the source's size stops the
/// recompile at S1 with `stage_limit_exceeded`; so does an `s3.nodes` entry of
/// 0 at S3.
#[trace("TC-444", "FR-098-AC-4")]
#[test]
fn tc_444_stage_limits_bound_the_recompile() {
    let reader = fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES;
    let mut above = small(7);
    above
        .stage_limits
        .insert("s1.input_bytes".to_owned(), reader + 1);
    let refused = recompile_wire(above).unwrap_err();
    assert!(
        matches!(
            refused,
            ReplayRefusal::LimitAboveReader(LimitAboveReader { requested, reader: limit })
                if requested == reader + 1 && limit == reader
        ),
        "{refused:?}"
    );
    // The request itself is invalid: a refusal (exit 20), not incomplete.
    assert_eq!(refused.code(), Code::InvalidRequest);
    assert_eq!(
        refused.code().category(),
        filament_semantic_value::catalog::Category::Refusal
    );
    assert_eq!(refused.code().category().exit_code(), 20);

    let mut tight = small(7);
    tight.stage_limits.insert("s1.input_bytes".to_owned(), 16);
    let refused = recompile_wire(tight).unwrap_err();
    let ReplayRefusal::Recompile { refusal, .. } = &refused else {
        panic!("expected a recompile refusal, got {refused:?}");
    };
    assert_eq!(refusal.stage(), SpineStage::Source);
    assert_eq!(refusal.code(), Code::StageLimitExceeded);

    let mut no_nodes = small(7);
    no_nodes.stage_limits.insert("s3.nodes".to_owned(), 0);
    let refused = recompile_wire(no_nodes).unwrap_err();
    let ReplayRefusal::Recompile { refusal, .. } = &refused else {
        panic!("expected a recompile refusal, got {refused:?}");
    };
    assert_eq!(refusal.stage(), SpineStage::Check);
    assert_eq!(refusal.code(), Code::StageLimitExceeded);
    let limit = refusal
        .limit()
        .expect("the stage refusal retains its limit");
    assert_eq!(limit.setting().name(), "s3.nodes");
    assert_eq!(limit.configured_bound(), 0);
    assert_eq!(limit.actual(), 1);
    assert_eq!(refused.code(), Code::StageLimitExceeded);
}

/// FR-098-AC-1 (FR-001): the recompile runs under the package reference's
/// four labels, so a whitespace-only label refuses at S1 with
/// `invalid_source_identity`.
#[trace("TC-444", "FR-098-AC-1", "FR-001-AC-6")]
#[test]
fn tc_444_a_blank_label_refuses_at_the_source_stage() {
    let mut blank = small(7);
    blank.package = crate::package_mutation_fixture::mutate_raw_package(&blank.package, |package| {
        package["lock"]["sources"][0]["authority"] = serde_json::json!("   ")
    });
    blank.byte_provision[0].0 = "   ".to_owned();
    let refused = recompile_wire(blank).unwrap_err();
    let ReplayRefusal::Recompile { refusal, .. } = &refused else {
        panic!("expected a recompile refusal, got {refused:?}");
    };
    assert_eq!(refusal.stage(), SpineStage::Source);
    assert_eq!(refusal.code(), Code::InvalidSourceIdentity);
    // FR-001-AC-6: the cause is `blank-label` and names the whitespace-only
    // authority; the refusal names no region.
    let CompileRefusal::Source(diagnostic) = &**refusal else {
        panic!("expected an S1 refusal, got {refusal:?}");
    };
    assert_eq!(
        diagnostic.cause,
        fsl_cst::CompleteCause::Host(fsl_cst::HostCause::BlankLabel {
            label: fsl_foundation::SourceLabel::Authority
        })
    );
    assert_eq!(diagnostic.cause.as_str(), "blank-label");
    assert_eq!(diagnostic.region, None);
}

/// FR-098-AC-1: a package reference may name multiple source units for
/// recompile; evaluation remains behind the source-observation gate.
#[trace("TC-444", "FR-098-AC-1")]
#[test]
fn tc_444_the_package_reference_recompiles_multiple_sources() {
    let other = format!(
        "language \"ix:native\" edition \"1-draft\";\n{PROFILE}function other using v(): Boolean pure {{ true }}\n"
    );
    let other = other.into_bytes();
    let mut two = small(7);
    two.package = crate::package_mutation_fixture::mutate_raw_package(&two.package, |package| {
        package["lock"]["sources"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({"authority": AUTHORITY, "identity": "test:other"}))
    });
    two.byte_provision
        .push((AUTHORITY.to_owned(), "test:other".to_owned(), other.clone()));
    recompile_wire(two).expect("both referenced sources recompile together");
    let mut two = small(7);
    two.package = crate::package_mutation_fixture::mutate_raw_package(&two.package, |package| {
        package["lock"]["sources"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({"authority": AUTHORITY, "identity": "test:other"}))
    });
    two.byte_provision
        .push((AUTHORITY.to_owned(), "test:other".to_owned(), other));
    function_replay_refuses_without_source_observation(two);
}

/// FR-098-AC-4: selection still identifies a non-predicate function before
/// evaluation. Public replay separately refuses because no source-selected
/// observation is available.
#[trace("TC-444", "FR-098-AC-4")]
#[test]
fn tc_444_a_non_predicate_refuses() {
    let source = proved();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let mut starved = request(
        source.as_bytes(),
        &compiled,
        name(&["id"]),
        input(parameter(&compiled, "id", 0), 4),
    );
    starved.value_limits = ValueLimits {
        integer_bits: 0,
        ..fsl_replay_base::limits::default_value_limits()
    };
    let refused = match function_control(starved) {
        Err(refused) => refused,
        Ok(_) => panic!("an integer-returning function is not a predicate"),
    };
    assert!(
        matches!(
            &refused,
            ReplayRefusal::NotAPredicate { selection, package }
                if selection == &name(&["id"]) && package.as_str() == "fixture"
        ),
        "{refused:?}"
    );
    let mut public_request = request(
        source.as_bytes(),
        &compiled,
        name(&["id"]),
        input(parameter(&compiled, "id", 0), 4),
    );
    public_request.value_limits = ValueLimits {
        integer_bits: 0,
        ..fsl_replay_base::limits::default_value_limits()
    };
    function_replay_refuses_without_source_observation(public_request);
}

/// TC-444 step 7's library `test/units` version `2`.
const UNITS_IDENTITY: &str = "test:units";

fn units_source(body: &str) -> String {
    format!("language \"ix:native\" edition \"1-draft\";\n{PROFILE}{body}")
}

const BIG: &str = "function big using v(x: Int[0, 9]): Boolean pure { x > 5 }\n";

/// A source reference in wire shape under (`agent-ix`, `identity`).
fn source_ref(identity: &str) -> fsl_replay_base::identity::SourceRefWire {
    (AUTHORITY.to_owned(), identity.to_owned())
}

/// A `dependencies` entry naming `identity`, with `sources`.
fn entry(
    identity: &str,
    sources: Vec<fsl_replay_base::identity::SourceRefWire>,
) -> fsl_replay_base::request::DependencyEntryWire {
    fsl_replay_base::request::DependencyEntryWire {
        identity: identity.to_owned(),
        sources,
        refinement_internals: None,
    }
}

/// TC-444 step 7's proved unit, compiled against `test/units` supplied from
/// `units`: the unit's bytes, the compiled unit, `test/units`'s
/// own source and the request replaying `q(x)`.
struct Importing {
    unit: String,
    units: String,
    compiled: ComposedUnit,
}

impl Importing {
    fn new() -> Self {
        Self::with_library(BIG)
    }

    fn with_library(body: &str) -> Self {
        let units = units_source(body);
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
             import \"test/units\" as u;\n\
             function q using v(x: Int[0, 9]): Boolean pure {{ u::big(x) }}\n"
        );
        let dependencies =
            fsl_replay_spine::spine::DependencyInput::new(vec![fsl_replay_spine::spine::SuppliedLibrary {
                identity: "test/units".to_owned(),
                source: SourceIdentity::new(AUTHORITY, UNITS_IDENTITY),
                path: UNITS_IDENTITY.to_owned(),
                bytes: units.clone().into_bytes(),
            }])
            .unwrap();
        let compiled = compose(
            SourceIdentity::new(AUTHORITY, IDENTITY),
            IDENTITY,
            unit.as_bytes(),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &dependencies,
            SpineLimits::default(),
        )
        .expect("the importing unit compiles");
        Self {
            unit,
            units,
            compiled,
        }
    }

    /// The request replaying `q(3)`, whose package reference's
    /// `dependencies` are `entries`, with every source in `provision` in its
    /// byte provision beside the unit's.
    fn request(
        &self,
        entries: Vec<fsl_replay_base::request::DependencyEntryWire>,
        provision: &[&[u8]],
    ) -> ReplayRequestWire {
        let mut wire = request(
            self.unit.as_bytes(),
            &self.compiled,
            name(&["q"]),
            input(parameter(&self.compiled, "q", 0), 3),
        );
        // Each provided byte string is the next entry source's, in order.
        let named: Vec<_> = entries
            .iter()
            .flat_map(|entry| entry.sources.iter())
            .map(|source| (source.0.clone(), source.1.clone()))
            .collect();
        wire.dependencies = entries;
        for ((authority, identity), bytes) in named.into_iter().zip(provision) {
            if !wire
                .byte_provision
                .iter()
                .any(|(a, i, _)| *a == authority && *i == identity)
            {
                wire.byte_provision
                    .push((authority, identity, bytes.to_vec()));
            }
        }
        wire
    }

    /// The `test/units` entry, from the unit's own source.
    fn units_entry(&self) -> fsl_replay_base::request::DependencyEntryWire {
        entry("test/units", vec![source_ref(UNITS_IDENTITY)])
    }
}

/// FR-098-AC-6 (TC-444 step 7): a proved package importing `test/units`
/// recompiles from the byte provision and its ordered dependency entry.
#[trace("TC-444", "FR-098-AC-6")]
#[test]
fn tc_444_a_package_with_a_dependency_recompiles() {
    let importing = Importing::new();
    let wire = importing.request(vec![importing.units_entry()], &[importing.units.as_bytes()]);
    recompile_wire(wire).expect("dependency source reaches the recompiled package");
    function_replay_refuses_without_source_observation(
        importing.request(vec![importing.units_entry()], &[importing.units.as_bytes()]),
    );
}

/// The request must carry C's source even though A's lock selects only B.
#[trace("FSpec-FR-323-AC-7", "FSpec-TC-277")]
#[test]
fn transitive_only_library_source_reaches_replay() {
    let c = units_source(BIG);
    let b = units_source(
        "import \"test/c\" as c;\nfunction big using v(x: Int[0, 9]): Boolean pure { c::big(x) }\n",
    );
    let library = |identity: &str, source_identity: &str, bytes: &String| SuppliedLibrary {
        identity: identity.to_owned(),
        source: SourceIdentity::new(AUTHORITY, source_identity),
        path: source_identity.to_owned(),
        bytes: bytes.as_bytes().to_vec(),
    };
    let a = units_source(
        "import \"test/b\" as b;\nfunction q using v(x: Int[0, 9]): Boolean pure { b::big(x) }\n",
    );
    let supplied = DependencyInput::new(vec![
        library("test/b", "test:b", &b),
        library("test/c", "test:c", &c),
    ])
    .expect("B and C are supplied");
    let compiled = compose(
        SourceIdentity::new(AUTHORITY, IDENTITY),
        IDENTITY,
        a.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &supplied,
        SpineLimits::default(),
    )
    .expect("A compiles through B and C");
    let emitted: serde_json::Value =
        serde_json::from_slice(compiled.emitted.bytes()).expect("A emits JSON");
    assert_eq!(
        emitted["lock"]["dependency_selections"]
            .as_array()
            .expect("A's selections")
            .iter()
            .map(|selection| selection["identity"].as_str().expect("identity"))
            .collect::<Vec<_>>(),
        ["test/b"]
    );
    let mut wire = request(
        a.as_bytes(),
        &compiled,
        name(&["q"]),
        input(parameter(&compiled, "q", 0), 3),
    );
    wire.dependencies = vec![
        entry("test/b", vec![source_ref("test:b")]),
        entry("test/c", vec![source_ref("test:c")]),
    ];
    for (identity, bytes) in [("test:b", b.as_bytes()), ("test:c", c.as_bytes())] {
        wire.byte_provision
            .push((AUTHORITY.to_owned(), identity.to_owned(), bytes.to_vec()));
    }
    assert_eq!(wire.dependencies.len(), 2);
    assert!(wire
        .byte_provision
        .iter()
        .any(|(_, identity, _)| identity == "test:c"));
    recompile_wire(wire).expect("transitive C reaches the recompiled package");
    let mut wire = request(
        a.as_bytes(),
        &compiled,
        name(&["q"]),
        input(parameter(&compiled, "q", 0), 3),
    );
    wire.dependencies = vec![
        entry("test/b", vec![source_ref("test:b")]),
        entry("test/c", vec![source_ref("test:c")]),
    ];
    wire.byte_provision.extend([
        (AUTHORITY.to_owned(), "test:b".to_owned(), b.as_bytes().to_vec()),
        (AUTHORITY.to_owned(), "test:c".to_owned(), c.as_bytes().to_vec()),
    ]);
    function_replay_refuses_without_source_observation(wire);
}

/// FR-121-AC-4 (TC-516): `call_site` compiles TC-444 step 7's importing
/// unit against a dependency input supplying `test/units`, and a request
/// carrying that dependency, keyed only by `call_site`'s own parameter pair,
/// recompiles. Without the dependency input the same unit refuses `Import`.
#[trace("TC-516", "FR-121-AC-4")]
#[test]
fn call_site_with_a_dependency_input_keys_a_request_replay_accepts() {
    let importing = Importing::new();
    let locate = |dependencies: &fsl_replay_spine::spine::DependencyInput| {
        let packages = fsl_semantics::model::intake::ModelPackageInput::new();
        let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
        let fixture = FixtureContext::new();
        fsl_replay_spine::spine::call_site::call_site::<fsl_package::UseEmissionBudget, _>(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new(AUTHORITY, IDENTITY),
            fsl_replay_spine::spine::call_site::CallSiteUnit::new("fixture".to_owned(), IDENTITY, importing.unit.as_bytes()),
            fsl_replay_spine::spine::call_site::CallSiteInputs {
                packages: &packages,
                dependencies,
                clocks: &clocks,
            },
            &name(&["q"]),
            &fixture.exec(),
        )
    };
    let dependencies = fsl_replay_spine::spine::DependencyInput::new(vec![fsl_replay_spine::spine::SuppliedLibrary {
        identity: "test/units".to_owned(),
        source: SourceIdentity::new(AUTHORITY, UNITS_IDENTITY),
        path: UNITS_IDENTITY.to_owned(),
        bytes: importing.units.clone().into_bytes(),
    }])
    .unwrap();
    let site = locate(&dependencies).expect("the importing unit compiles against test/units");
    let [(parameter, node)] = &site.site.parameters[..] else {
        panic!("q declares one parameter: {site:?}");
    };
    assert_eq!(parameter.as_str(), "x");

    let mut wire = importing.request(vec![importing.units_entry()], &[importing.units.as_bytes()]);
    wire.source = std::sync::Arc::new(input(node.clone(), 3));
    recompile_wire(wire).expect("call_site parameter key reaches the recompiled request");
    let mut refusal_wire = importing.request(vec![importing.units_entry()], &[importing.units.as_bytes()]);
    refusal_wire.source = std::sync::Arc::new(input(node.clone(), 3));
    function_replay_refuses_without_source_observation(refusal_wire);

    let refusal = locate(&fsl_replay_spine::spine::DependencyInput::default())
        .expect_err("no library is supplied as test/units");
    assert!(
        matches!(*refusal, fsl_replay_base::outcome::call_site_refusal::CallSiteRefusal::Import { .. }),
        "an unsupplied import refuses Import, got {refusal:?}"
    );
}

/// `call_site` over TC-444 step 7's importing unit, selecting `q`, with
/// `test/units` supplied from `source` and `bytes`.
fn locate_q_with_units(
    importing: &Importing,
    source: SourceIdentity,
    bytes: &[u8],
) -> Result<fsl_replay_spine::spine::call_site::CallSite<fsl_replay_spine::spine::call_site::FunctionSite>, Box<fsl_replay_base::outcome::call_site_refusal::CallSiteRefusal>> {
    let dependencies = fsl_replay_spine::spine::DependencyInput::new(vec![fsl_replay_spine::spine::SuppliedLibrary {
        identity: "test/units".to_owned(),
        source,
        path: UNITS_IDENTITY.to_owned(),
        bytes: bytes.to_vec(),
    }])
    .expect("one library under one identity");
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
    let fixture = FixtureContext::new();
    let exec = fixture.exec();
    fsl_replay_spine::spine::call_site::call_site::<fsl_package::UseEmissionBudget, _>(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new(AUTHORITY, IDENTITY),
        fsl_replay_spine::spine::call_site::CallSiteUnit::new("fixture".to_owned(), IDENTITY, importing.unit.as_bytes()),
        fsl_replay_spine::spine::call_site::CallSiteInputs {
            packages: &packages,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        &name(&["q"]),
        &exec,
    )
}

/// FR-121-AC-10 (TC-516): a supplied library whose source has the unit's
/// own source owner refuses `DependencyInput`, carrying the
/// `DependencyInputRefusal` that names the unit and the library.
#[trace("TC-516", "FR-121-AC-10")]
#[test]
fn call_site_refuses_a_library_sharing_the_units_owner_as_dependency_input() {
    let importing = Importing::new();
    let refusal = locate_q_with_units(
        &importing,
        SourceIdentity::new(AUTHORITY, IDENTITY),
        importing.units.as_bytes(),
    )
    .expect_err("test/units has the unit's own owner");
    let fsl_replay_base::outcome::call_site_refusal::CallSiteRefusal::DependencyInput(fsl_replay_spine::spine::DependencyInputRefusal::SharedOwner {
        first,
        second,
        authority,
        identity,
    }) = *refusal
    else {
        panic!("expected DependencyInput(SharedOwner), got {refusal:?}");
    };
    assert_eq!(first, fsl_replay_spine::spine::SourceHolder::Unit);
    assert_eq!(second.as_str(), "test/units");
    assert_eq!(
        (authority.as_str(), identity.as_str()),
        (AUTHORITY, IDENTITY)
    );
}

/// FR-121-AC-11 (TC-516): a supplied library whose source does not compile
/// refuses `Dependency`, its path naming that library.
#[trace("TC-516", "FR-121-AC-11")]
#[test]
fn call_site_refuses_a_library_that_does_not_compile_as_dependency() {
    let importing = Importing::new();
    let refusal = locate_q_with_units(
        &importing,
        SourceIdentity::new(AUTHORITY, UNITS_IDENTITY),
        b"language \"ix:native\" edition \"1-draft\";\nfunction {\n",
    )
    .expect_err("test/units does not parse");
    let fsl_replay_base::outcome::call_site_refusal::CallSiteRefusal::Dependency { path, .. } = *refusal else {
        panic!("expected Dependency, got {refusal:?}");
    };
    let path: Vec<&str> = path.iter().map(|library| library.as_str()).collect();
    assert_eq!(path, ["test/units"]);
}

/// FR-121-AC-14 (TC-516 step 14): `CallSiteRefusal::code` gives each
/// function-selection, import and dependency refusal the code `replay`
/// gives the same unit, dependency input and selection.
#[trace("TC-516", "FR-121-AC-14")]
#[test]
fn call_site_refusal_codes_are_the_replay_refusal_codes() {
    let unit_source = SourceIdentity::new(AUTHORITY, IDENTITY);

    // AC-2's `UnknownFunction`: `missing_declaration`, as `replay` gives
    // a selection naming no function of the same package.
    let proved_source = proved();
    let compiled = spine(
        &proved_source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = fsl_replay_spine::spine::DependencyInput::default();
    let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let refusal = fsl_replay_spine::spine::call_site::call_site::<fsl_package::UseEmissionBudget, _>(
        &fsl_cst::ParserContext::new(),
        unit_source.clone(),
        fsl_replay_spine::spine::call_site::CallSiteUnit::new("fixture".to_owned(), IDENTITY, proved_source.as_bytes()),
        fsl_replay_spine::spine::call_site::CallSiteInputs {
            packages: &packages,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        &name(&["large"]),
        &exec,
    )
    .expect_err("large is not declared");
    assert!(
        matches!(*refusal, fsl_replay_base::outcome::call_site_refusal::CallSiteRefusal::UnknownFunction { .. }),
        "{refusal:?}"
    );
    let mut wire = small(7);
    wire.replay_target =
        fsl_replay_base::target::RequestTargetWire::function(name(&["large"]), fsl_replay_base::target::test_key());
    let replayed = match function_control(wire) {
        Err(refused) => refused,
        Ok(_) => panic!("large is not declared"),
    };
    assert_eq!(refusal.code(), Code::MissingDeclaration);
    assert_eq!(refusal.code(), replayed.code());

    // A unit with a syntax error: `Compile` carries the recompile's code.
    let broken = format!("language \"ix:native\" edition \"1-draft\";\n{PROFILE}function {{\n");
    let broken_bounds = fsl_replay_spine::route::test_bounds();
    let broken_exec = fsl_replay_spine::route::route_exec(&broken_bounds);
    let refusal = fsl_replay_spine::spine::call_site::call_site::<fsl_package::UseEmissionBudget, _>(
        &fsl_cst::ParserContext::new(),
        unit_source.clone(),
        fsl_replay_spine::spine::call_site::CallSiteUnit::new("fixture".to_owned(), IDENTITY, broken.as_bytes()),
        fsl_replay_spine::spine::call_site::CallSiteInputs {
            packages: &packages,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        &name(&["small"]),
        &broken_exec,
    )
    .expect_err("the unit does not parse");
    assert!(
        matches!(*refusal, fsl_replay_base::outcome::call_site_refusal::CallSiteRefusal::Compile { .. }),
        "{refusal:?}"
    );
    let replayed = recompile_wire(request(
        broken.as_bytes(),
        &compiled,
        name(&["small"]),
        input(parameter(&compiled, "small", 0), 7),
    ))
    .expect_err("the unit does not parse");
    assert!(
        matches!(
            replayed,
            ReplayRefusal::Recompile { .. } | ReplayRefusal::RecompileWithProtocolResults { .. }
        ),
        "{replayed:?}"
    );
    assert_eq!(refusal.code(), replayed.code());

    let importing = Importing::new();
    let units_bytes = importing.units.as_bytes();

    // AC-4's `Import`: no dependency input, and no `dependencies` entry.
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = fsl_replay_spine::spine::DependencyInput::default();
    let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
    let fixture = FixtureContext::new();
    let exec = fixture.exec();
    let refusal = fsl_replay_spine::spine::call_site::call_site::<fsl_package::UseEmissionBudget, _>(
        &fsl_cst::ParserContext::new(),
        unit_source,
        fsl_replay_spine::spine::call_site::CallSiteUnit::new("fixture".to_owned(), IDENTITY, importing.unit.as_bytes()),
        fsl_replay_spine::spine::call_site::CallSiteInputs {
            packages: &packages,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        &name(&["q"]),
        &exec,
    )
    .expect_err("no library is supplied as test/units");
    assert!(
        matches!(*refusal, fsl_replay_base::outcome::call_site_refusal::CallSiteRefusal::Import { .. }),
        "{refusal:?}"
    );
    let replayed =
        recompile_wire(importing.request(Vec::new(), &[])).expect_err("test/units is absent");
    assert_eq!(refusal.code(), Code::MissingImport);
    assert_eq!(refusal.code(), replayed.code());

    // AC-10's `DependencyInput`: the library's source has the unit's owner.
    let refusal = locate_q_with_units(
        &importing,
        SourceIdentity::new(AUTHORITY, IDENTITY),
        units_bytes,
    )
    .expect_err("test/units has the unit's own owner");
    assert!(
        matches!(*refusal, fsl_replay_base::outcome::call_site_refusal::CallSiteRefusal::DependencyInput(_)),
        "{refusal:?}"
    );
    let mut shared = importing.units_entry();
    shared.sources = vec![source_ref(IDENTITY)];
    let replayed = recompile_wire(importing.request(vec![shared], &[units_bytes]))
        .expect_err("a shared owner");
    assert!(
        matches!(replayed, ReplayRefusal::DependencyInput(_)),
        "{replayed:?}"
    );
    assert_eq!(refusal.code(), replayed.code());

    // AC-11's `Dependency`: the library's source does not parse.
    let unparsed: &[u8] = b"language \"ix:native\" edition \"1-draft\";\nfunction {\n";
    let refusal = locate_q_with_units(
        &importing,
        SourceIdentity::new(AUTHORITY, UNITS_IDENTITY),
        unparsed,
    )
    .expect_err("test/units does not parse");
    assert!(
        matches!(*refusal, fsl_replay_base::outcome::call_site_refusal::CallSiteRefusal::Dependency { .. }),
        "{refusal:?}"
    );
    let mut broken_units = importing.units_entry();
    broken_units.sources = vec![source_ref(UNITS_IDENTITY)];
    let replayed = recompile_wire(importing.request(vec![broken_units], &[unparsed]))
        .expect_err("test/units does not parse");
    assert!(
        matches!(replayed, ReplayRefusal::Recompile { .. }),
        "{replayed:?}"
    );
    assert_eq!(refusal.code(), replayed.code());
}

/// FR-098-AC-7 (TC-444 step 7): dependency-entry order and ownership refuse
/// by ADR-015 D-4.
#[trace("TC-444", "FR-098-AC-7")]
#[test]
fn tc_444_dependency_entries_refuse_by_the_d4_rules() {
    let importing = Importing::new();
    let units = importing.units_entry();
    let units_bytes = importing.units.as_bytes();
    let extra_bytes = units_source("function spare using v(): Boolean pure { true }\n");
    let extra = entry("test/zzz", vec![source_ref("test:zzz")]);
    let provision: &[&[u8]] = &[units_bytes, extra_bytes.as_bytes()];

    // An extra entry no import reaches: refused after the recompile.
    let refused = recompile_wire(importing.request(vec![units.clone(), extra.clone()], provision))
        .expect_err("test/zzz is not selected");
    assert_eq!(refused.code(), Code::InvalidPackage);
    assert_eq!(refused.pointer().as_deref(), Some("/dependencies"));
    assert!(
        matches!(
            &refused,
            ReplayRefusal::DependencySelections(DependencySelectionsCause::Unselected { identity })
                if identity.as_str() == "test/zzz"
        ),
        "{refused:?}"
    );
    assert_eq!(refused.pointer().as_deref(), Some("/dependencies"));

    // Swapped, and repeated: refused before any recompile, so even a
    // second entry that would not compile is never read.
    for (entries, index) in [
        (vec![extra.clone(), units.clone()], 1),
        (vec![units.clone(), units.clone()], 1),
    ] {
        let refused =
            recompile_wire(importing.request(entries, provision)).expect_err("out of order");
        assert!(
            matches!(
                &refused,
                ReplayRefusal::DependencySelections(DependencySelectionsCause::Unordered { index: at, .. })
                    if *at == index
            ),
            "{refused:?}"
        );
        assert_eq!(refused.code(), Code::InvalidPackage);
        assert_eq!(refused.pointer().as_deref(), Some("/dependencies"));
    }

    // An entry whose source has test/units's authority and identity.
    let mut same_owner = extra.clone();
    same_owner.sources = vec![source_ref(UNITS_IDENTITY)];
    let refused = recompile_wire(importing.request(vec![units.clone(), same_owner], provision))
        .expect_err("one owner per compile");
    assert_eq!(refused.code(), Code::InvalidPackage);
    assert!(
        matches!(
            &refused,
            ReplayRefusal::DependencyInput(
                fsl_replay_spine::spine::DependencyInputRefusal::SharedOwner { .. }
            )
        ),
        "{refused:?}"
    );

    // An entry whose source has the proved unit's authority and identity:
    // refused as the dependency input (rule 3), not as the recompile.
    let mut unit_owner = units.clone();
    unit_owner.sources = vec![source_ref(IDENTITY)];
    let refused = recompile_wire(importing.request(vec![unit_owner], provision))
        .expect_err("the unit's owner is not a library's");
    assert_eq!(refused.code(), Code::InvalidPackage);
    assert!(matches!(
        &refused,
        ReplayRefusal::DependencyInput(fsl_replay_spine::spine::DependencyInputRefusal::SharedOwner {
            first: fsl_replay_spine::spine::SourceHolder::Unit,
            ..
        })
    ));

    // The entry removed: the import has no supplied library.
    let refused =
        recompile_wire(importing.request(Vec::new(), &[])).expect_err("test/units is not supplied");
    let ReplayRefusal::Recompile { refusal, .. } = &refused else {
        panic!("expected a recompile refusal, got {refused:?}");
    };
    assert_eq!(refused.code(), Code::MissingImport);
    assert!(
        matches!(
            &**refusal,
            CompileRefusal::Import {
                refusal: fsl_replay_spine::spine::ImportRefusal::MissingSelection { identity },
                ..
            } if identity.as_str() == "test/units"
        ),
        "{refusal:?}"
    );
}

/// SR-746 FND-002 (FR-096-AC-15): `call_failure_to_replay_refusal`, the
/// mapping `replay`'s own `package.call` site applies, turns a
/// `CallFailure::Fault` -- which is what a kernel `Refusal::CheckedInvariant`
/// becomes at the S6a seam, never an `Ok` `Refused` outcome -- into
/// `ReplayRefusal::Fault`, never a settled `Category::Refusal` result.
#[test]
#[trace("TC-918", "FR-096-AC-19")]
fn a_call_fault_settles_as_a_replay_fault_not_a_refusal() {
    let fault = InternalFault::new("S6a", "checked-program-invariant");
    let fixture = FixtureContext::new();
    let context = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.session_bytes",
        },
    );
    let refusal = call_failure_to_replay_refusal(CallFailure::Fault(fault), &context);
    match refusal {
        ReplayRefusal::Fault(fault) => {
            assert_eq!(fault.stage(), "S6a");
            assert_eq!(fault.invariant(), "checked-program-invariant");
        }
        other => panic!("expected ReplayRefusal::Fault, got {other:?}"),
    }
}

#[test]
#[trace("TC-918", "FR-096-AC-19")]
fn every_received_kernel_cause_survives_both_replay_fault_adapters() {
    for cause in fsl_semantics::check::received_kernel_causes() {
        let fixture = FixtureContext::new();
        let context = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        for refusal in [
            ReplayRefusal::Fault(InternalFault::from_kernel(
                "S6a",
                "checked-program-invariant",
                cause,
            )),
            call_failure_to_replay_refusal(
                CallFailure::Fault(InternalFault::from_kernel(
                    "S6a",
                    "checked-program-invariant",
                    cause,
                )),
                &context,
            ),
        ] {
            let ReplayRefusal::Fault(carried) = &refusal else {
                panic!("fault became a refusal");
            };
            assert_eq!(carried.kernel_cause(), Some(cause));
            assert_eq!(refusal.code(), Code::RuntimeInvariant);
            assert_eq!(refusal.code().category(), Category::InternalFailure);
            let terminal = TerminalValue::from(&refusal);
            assert!(matches!(terminal, TerminalValue::Failed));
            assert_eq!(terminal.category(), Category::InternalFailure);
        }
    }
}

#[test]
#[trace("TC-136", "FR-049-AC-2")]
fn an_out_of_type_stored_value_refuses_where_the_equality_fault_once_reached_replay() {
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use filament_exact::{FieldValue, Integer, IntegerInterval, Value, ValueType};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use filament_semantic_value::declaration::{
        FieldDeclaration, ObjectTypeDeclaration, TypeEnvironment,
    };
    use filament_semantic_value::object_closure::ObjectClosure;
    use fsl_eval::value::CheckedPackageEvaluation;
    use fsl_forms::{BinaryOperator, BuiltinType, Expression, FunctionDeclaration, TypeForm};
    use fsl_foundation::QualifiedName;
    use fsl_semantics::check::{AdmittedModel, PackageDeclarations};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::domain_package::{
        DomainPackage, DomainPackageRecord, ObjectTypeRecord,
    };
    use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
    use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    let owner_key = DeclarationKey::fixture("model.A");
    let domain = DomainPackage::new(
        DomainPackageRef::fixture("equality-fault-replay"),
        vec![DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: owner_key.clone(),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        })],
    );
    let fixture = FixtureContext::new();
    let NormalizeOutcome::Completed(view) = normalize(
        &domain,
        ModelNormalizationLimits::UNLIMITED,
        fixture.bounds(),
        fixture.storage(),
    )
    else {
        panic!("real equality model admission");
    };
    let owner = view.type_identities().get(&owner_key).unwrap().clone();
    let model = AdmittedModel::new(&domain, &view, fixture.bounds(), fixture.storage()).unwrap();
    let reference = fsl_replay_base::test_support::fixture_object_reference(
        fsl_replay_base::test_support::fixture_universe(0),
        owner.clone(),
        "receiver",
    );
    let types = |value_type| {
        let fixture = FixtureContext::new();
        TypeEnvironment::bounded(
            [],
            [ObjectTypeDeclaration::new(
                owner.clone(),
                "Owner",
                vec![FieldDeclaration::new(
                    "number",
                    value_type,
                    filament_exact::Presence::Required,
                )],
            )],
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap()
    };
    let span = fsl_foundation::Span { start: 0, end: 0 };
    let operand = || Expression::field(Expression::deref(Expression::name("receiver")), "number");
    let source = Expression::binary(BinaryOperator::Equal, operand(), operand());
    let mut declarations = PackageDeclarations::new(
        fsl_semantics::check::fixture_source(),
        "fixture",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let fixture = FixtureContext::new();
    declarations.types = types(ValueType::Int(
        IntegerInterval::construct(
            fixture_integer_value(0),
            fixture_integer_value(9),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("fixture interval is bounded"),
    ));
    declarations.models = vec![model];
    declarations.functions = vec![FunctionDeclaration::new(
        "Compare",
        vec![(
            "receiver".to_owned(),
            TypeForm::builtin(BuiltinType::Reference, span)
                .with_arguments(vec![TypeForm::name("Owner", span)]),
        )],
        TypeForm::builtin(BuiltinType::Boolean, span),
        None,
        source.clone(),
    )];
    let package = fsl_package::CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    let expression = package
        .checker_record()
        .check_expression(
            vec![("receiver".to_owned(), ValueType::Reference(owner.clone()))],
            &source,
            None,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();
    let storage = types(ValueType::Integer);
    let closure = ObjectClosure::new(
        &storage,
        [(
            reference.clone(),
            vec![(
                "number",
                FieldValue::Present(Value::Integer(fixture_integer_value(-1))),
            )],
        )],
        &[],
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let objects = ObjectEnvironment::new(closure);
    for call in [false, true] {
        let bounds = fsl_replay_spine::route::test_bounds();
        let mut ctx = fsl_replay_spine::route::route_ctx(
            &bounds,
            filament_eval::StorageLimits::default(),
        );
        let arguments = vec![Value::Reference(reference.clone())];
        let result = if call {
            package.call(
                &test_name("Compare"),
                arguments,
                &objects,
                &mut ctx,
            )
        } else {
            package.evaluate(&expression, arguments, &objects, &mut ctx)
        };
        // QSL-1565 (FR-049-AC-2/AC-3): the stored -1 is caller input outside
        // the declared `Int[0, 9]`; object-environment admission refuses it,
        // so no equality-source fault reaches replay from caller input.
        let failure = result.expect_err("an out-of-type stored value refuses at entry");
        // Replay reports it as the typed object-environment refusal, not an
        // internal fault (FR-049-AC-2).
        let context = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let refusal = call_failure_to_replay_refusal(failure, &context);
        let ReplayRefusal::ObjectEnvironment(super::ObjectEnvironmentFailure::Admission(
            fsl_semantics::model::observation::AdmissionFailure::Refused(record),
        )) = &refusal
        else {
            panic!("a typed object-environment refusal, not {refusal:?}");
        };
        assert_eq!(
            (record.catalog.code(), record.catalog.cause()),
            ("invalid_runtime_input", "wrong-value-kind")
        );
        assert_eq!(
            record.fields.get("field").map(String::as_str),
            Some("number")
        );
        assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    }
}

#[test]
#[trace("TC-919", "FR-090-AC-13", "FR-096-AC-19")]
fn actual_empty_admitted_identity_fault_propagates_from_package_into_replay_failure() {
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use filament_exact::{Value, ValueType};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use filament_semantic_value::declaration::{ObjectTypeDeclaration, TypeEnvironment};
    use fsl_eval::value::CheckedPackageEvaluation;
    use fsl_forms::{BuiltinType, Expression, FunctionDeclaration, TypeForm, TypeFormHead};
    use fsl_foundation::QualifiedName;
    use fsl_semantics::check::{AdmittedModel, PackageDeclarations};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::dispatch::GeneralizationClosure;
    use fsl_semantics::model::domain_package::{
        DomainPackage, DomainPackageRecord, Extent, ObjectTypeRecord, PopulationRecord,
    };
    use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
    use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use fsl_semantics::model::population::{
        admit_binding, AdmissionSteps, AdmissionOutcome, PopulationAdmissionLimits,
        PopulationDocument, PopulationMember,
    };
    let object = DeclarationKey::fixture("model.A");
    let population = DeclarationKey::fixture("model.population");
    let domain = DomainPackage::new(
        DomainPackageRef::fixture("empty-identity-replay"),
        vec![
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: object.clone(),
                interface_features: None,
                abstract_type: false,
                supertypes: vec![],
            }),
            DomainPackageRecord::Population(PopulationRecord {
                key: population.clone(),
                member_types: vec![object.clone()],
                extent: Extent::Closed,
                symmetric: false,
            }),
        ],
    );
    let fixture = FixtureContext::new();
    let NormalizeOutcome::Completed(view) = normalize(
        &domain,
        ModelNormalizationLimits::UNLIMITED,
        fixture.bounds(),
        fixture.storage(),
    )
    else {
        panic!("real domain admission");
    };
    let owner = view.type_identities().get(&object).unwrap().clone();
    let mut admission = AdmissionSteps::new(PopulationAdmissionLimits::UNLIMITED);
    let document = PopulationDocument {
        model_identity: domain.model_selection.identity.clone(),
        members: vec![PopulationMember {
            object: String::new(),
            type_identity: object,
            field_values: vec![],
        }],
    };
    let AdmissionOutcome::Admitted(binding) = admit_binding(
        &view,
        &document,
        &population,
        GeneralizationClosure::Closed,
        Some(1),
        &mut admission,
        fixture.bounds(),
        fixture.storage(),
    ) else {
        panic!("real empty-member admission");
    };
    let argument = Value::Population(binding.population_id());
    let objects = ObjectEnvironment::default()
        .with_population(binding)
        .unwrap()
        .with_population_completeness(std::collections::BTreeMap::from([(
            fsl_semantics::model::key::PopulationKey::decode(population.node),
            true,
        )]));
    let span = fsl_foundation::Span { start: 0, end: 0 };
    let source = Expression::size(
        Expression::all_instances(
            TypeForm::builtin(BuiltinType::Reference, span)
                .with_arguments(vec![TypeForm::name("M::A", span)]),
            Expression::name("population"),
        ),
        None,
    );
    let mut declarations = PackageDeclarations::new(
        fsl_semantics::check::fixture_source(),
        "fixture",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let fixture = FixtureContext::new();
    declarations.types = TypeEnvironment::bounded(
        [],
        [ObjectTypeDeclaration::new(owner, "M::A", vec![])],
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    declarations.models = vec![
        AdmittedModel::new(&domain, &view, fixture.bounds(), fixture.storage()).unwrap(),
    ];
    declarations.functions = vec![FunctionDeclaration::new(
        "Count",
        vec![(
            "population".to_owned(),
            TypeForm::new(TypeFormHead::Population, span)
                .with_arguments(vec![TypeForm::name("M::A", span)])
                .with_bounds(vec!["1".to_owned()]),
        )],
        TypeForm::builtin(BuiltinType::Integer, span),
        None,
        source.clone(),
    )];
    let package = fsl_package::CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    let expression = package
        .checker_record()
        .check_expression(
            vec![("population".to_owned(), ValueType::Population(Some(1)))],
            &source,
            None,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();
    for call in [false, true] {
        let bounds = fsl_replay_spine::route::test_bounds();
        let mut ctx = fsl_replay_spine::route::route_ctx(
            &bounds,
            filament_eval::StorageLimits::default(),
        );
        let failure = if call {
            package.call(
                &test_name("Count"),
                vec![argument.checked_copy(fixture.bounds(), fixture.storage()).unwrap()],
                &objects,
                &mut ctx,
            )
        } else {
            package.evaluate(
                &expression,
                vec![argument.checked_copy(fixture.bounds(), fixture.storage()).unwrap()],
                &objects,
                &mut ctx,
            )
        }
        .expect_err("real empty identity bridge violation");
        let fixture = FixtureContext::new();
        let context = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let refusal = call_failure_to_replay_refusal(failure, &context);
        let ReplayRefusal::Fault(fault) = &refusal else {
            panic!("bridge fault became a replay refusal");
        };
        assert_eq!(fault.stage(), "S6a");
        assert_eq!(fault.invariant(), "model-query-object-identity-empty");
        assert_eq!(fault.kernel_cause(), None);
        assert_eq!(refusal.code(), Code::RuntimeInvariant);
        let terminal = TerminalValue::from(&refusal);
        assert!(matches!(terminal, TerminalValue::Failed));
        assert_eq!(terminal.category(), Category::InternalFailure);
    }
    // This is the actual package -> replay fault-adapter path. A full replay
    // witness request cannot admit Population input under the existing input
    // contract; that refusal is intentionally not loosened for this fixture.
}

#[test]
#[trace("TC-918", "FR-096-AC-19", "FR-090-AC-17")]
fn actual_public_package_comparator_fault_keeps_the_nested_cause_in_replay() {
    use filament_exact::{EnumMember, Value, ValueType};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_eval::value::CheckedPackageEvaluation;
    use fsl_forms::{BinaryOperator, BuiltinType, Expression, FunctionDeclaration, TypeForm};
    use fsl_foundation::QualifiedName;
    use fsl_semantics::check::{EnumBinding, PackageDeclarations};
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use fsl_semantics::value::enumeration::{
        AdmittedEnumDeclaration, EnumDeclarationPreimage, EnumMemberPreimage,
    };
    use fsl_semantics::value::{NodeOwner, OwnerSelection, OwnerSubject};
    let limits = filament_semantic_value::identity_limits::IdentityLimits::default();
    let owner = NodeOwner::Definition(OwnerSubject {
        authority: "test".to_owned(),
        identity: "nested-cause".to_owned(),
        package_name: "fixture".to_owned(),
    });
    let fixture = FixtureContext::new();
    let owners = OwnerSelection::new([owner.clone()]);
    let admit = |name: &str, case: &str| {
        let preimage = EnumDeclarationPreimage::new(
            owner.clone(),
            vec![name.to_owned()],
            false,
            vec!["DONE".to_owned(), "READY".to_owned()],
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap();
        let key = preimage.key(fixture.bounds(), fixture.storage()).unwrap();
        let declaration = AdmittedEnumDeclaration::admit(
            preimage,
            key.clone(),
            &owners,
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap();
        let preimage = EnumMemberPreimage::new(key, case, fixture.bounds(), fixture.storage()).unwrap();
        let key = preimage.key(fixture.bounds(), fixture.storage()).unwrap();
        let member = declaration
            .admit_member(&preimage, key, fixture.bounds(), fixture.storage())
            .unwrap();
        (declaration, member)
    };
    let (declaration, left) = admit("Left", "DONE");
    let (_, right) = admit("Right", "READY");
    // Violate only the checked binding's declaration/member-list prerequisite;
    // all retained members were actually admitted, and the comparator runs.
    let binding = EnumBinding::new(
        "State".to_owned(),
        declaration,
        vec![left.clone(), right.clone()],
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the enum binding is bounded");
    let shape = ValueType::Enum(binding.shape());
    let span = fsl_foundation::Span { start: 0, end: 0 };
    let source = Expression::binary(
        BinaryOperator::Equal,
        Expression::name("left"),
        Expression::name("right"),
    );
    let mut declarations =
        PackageDeclarations::new(fsl_semantics::check::fixture_source(), "fixture", limits);
    declarations.enums = vec![binding];
    declarations.functions = vec![FunctionDeclaration::new(
        "Compare",
        vec![
            ("left".to_owned(), TypeForm::name("State", span)),
            ("right".to_owned(), TypeForm::name("State", span)),
        ],
        TypeForm::builtin(BuiltinType::Boolean, span),
        None,
        source.clone(),
    )];
    let package = fsl_package::CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    let expression = package
        .checker_record()
        .check_expression(
            vec![
                (
                    "left".to_owned(),
                    shape.checked_copy(fixture.bounds(), fixture.storage()).unwrap(),
                ),
                ("right".to_owned(), shape),
            ],
            &source,
            None,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();
    let objects = ObjectEnvironment::default();
    for call in [false, true] {
        let bounds = fsl_replay_spine::route::test_bounds();
        let mut ctx = fsl_replay_spine::route::route_ctx(
            &bounds,
            filament_eval::StorageLimits::default(),
        );
        let arguments = vec![
            Value::Enum(EnumMember::construct(left.variant(), 0, &bounds, ctx.builder()).unwrap()),
            Value::Enum(EnumMember::construct(right.variant(), 1, &bounds, ctx.builder()).unwrap()),
        ];
        let failure = if call {
            package.call(
                &test_name("Compare"),
                arguments,
                &objects,
                &mut ctx,
            )
        } else {
            package.evaluate(&expression, arguments, &objects, &mut ctx)
        }
        .expect_err("real scheduled comparator rejects distinct declarations");
        let fixture = FixtureContext::new();
        let context = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let refusal = call_failure_to_replay_refusal(failure, &context);
        let ReplayRefusal::Fault(fault) = &refusal else {
            panic!("nested kernel fault became a refusal");
        };
        assert_eq!(fault.stage(), "S6a");
        assert_eq!(fault.invariant(), "checked-program-invariant");
        let Some(filament_exact::CheckedInvariantCause::ScheduledComparisonRefused { cause }) =
            fault.kernel_cause()
        else {
            panic!("nested comparator wrapper was lost");
        };
        assert_eq!(
            cause,
            filament_exact::IllTypedCause::DistinctEnumDeclarations
        );
        assert_eq!(refusal.code(), Code::RuntimeInvariant);
        let terminal = TerminalValue::from(&refusal);
        assert!(matches!(terminal, TerminalValue::Failed));
        assert_eq!(terminal.category(), Category::InternalFailure);
    }
}

/// The unit FR-357's tests replay: `inc`, `dec`, `dbl` and `neg` are
/// unbounded-integer functions over one `+`, `-`, `*` and unary `-`, `inv` is
/// `Rational`-valued, and `small` is a predicate.
fn parity_unit() -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
         {PARITY_DIVISION_HEADER}\
         function inc using v(x: Int[0, 9]): Integer pure {{ x + 1 }}\n\
         function inv using v(x: Int[1, 9]): Rational[0, 1; 1, 9] pure {{ 1 / x }}\n\
         function dec using v(x: Int[0, 9]): Integer pure {{ x - 1 }}\n\
         function dbl using v(x: Int[0, 9]): Integer pure {{ x * 2 }}\n\
         function neg using v(x: Int[0, 9]): Integer pure {{ -x }}\n\
         function quotient using v(x: Int[-9, 9], y: Int[-9, 9]): Integer pure {{ if y != 0 then x div y else 0 }}\n\
         function remainder using v(x: Int[-9, 9], y: Int[-9, 9]): Integer pure {{ if y != 0 then x rem y else 0 }}\n\
         function modulo using v(x: Int[-9, 9], y: Int[-9, 9]): Integer pure {{ if y != 0 then x mod y else 0 }}\n\
         function small using v(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n"
    )
}

const PARITY_DIVISION_HEADER: &str = "profile d = \"filament.value.integer-division.floor/v1\";\n";

/// A request replaying `function` of [`parity_unit`] with `source`, built
/// from its parameter 0's node id.
fn parity_request(function: &str, bind: impl FnOnce(NodeKey) -> ReplaySource) -> ReplayRequestWire {
    let source = parity_unit();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let mut wire = request(
        source.as_bytes(),
        &compiled,
        name(&[function]),
        bind(parameter(&compiled, function, 0)),
    );
    wire.obligation_identity = minted_identity(&source, function);
    wire
}

/// The obligation identity `call_site` mints for `function` of `source`
/// (FR-484); a predicate has none and keeps a placeholder, since its value
/// replay refuses before the identity is read.
fn minted_identity(source: &str, function: &str) -> fsl_package_base::ObligationIdentity {
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = fsl_replay_spine::spine::DependencyInput::default();
    let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
    let fixture = FixtureContext::new();
    let site = fsl_replay_spine::spine::call_site::call_site::<fsl_package::UseEmissionBudget, _>(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new(AUTHORITY, IDENTITY),
        fsl_replay_spine::spine::call_site::CallSiteUnit::new("fixture".to_owned(), IDENTITY, source.as_bytes()),
        fsl_replay_spine::spine::call_site::CallSiteInputs {
            packages: &packages,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        &name(&[function]),
        &fixture.exec(),
    )
    .expect("the function is located")
    .site;
    site.value_parity.map_or_else(
        || fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(2), None, 0),
        |parity| parity.obligation_identity.clone(),
    )
}

/// The driver's generated outcome.
fn value_claim(generated: ScalarOutcome) -> crate::scalar::ValueClaim {
    crate::scalar::ValueClaim { generated }
}

/// `replay_value_parity` over `generated`.
fn replay_generated(
    wire: ReplayRequestWire,
    generated: ScalarOutcome,
    limits: ReplayLimits,
) -> ValueParityReport {
    replay_value_parity_with_input(wire, value_claim(generated), limits)
}

fn parity(function: &str, x: i64) -> ReplayRequestWire {
    parity_request(function, |parameter| input(parameter, x))
}

fn integer(value: i64) -> ScalarOutcome {
    ScalarOutcome::Value(Value::Integer(fixture_integer_value(i128::from(value))).into())
}

fn one_over(denominator: i64) -> ScalarOutcome {
    ScalarOutcome::Value(
        Value::Rational(
            fixture_rational(1, i128::from(denominator)),
        )
        .into(),
    )
}

/// FR-357-AC-20, FR-358-AC-9: a refusal that names `entry` as the entry that
/// read the wrong replay target.
fn assert_wrong_target(refusal: &ReplayRefusal, entry: fsl_replay_base::target::ReplayEntry, pointer: &str) {
    let ReplayRefusal::WrongReplayTarget {
        entry: named,
        member,
        ..
    } = refusal
    else {
        panic!("expected the wrong-target refusal: {refusal:?}");
    };
    assert_eq!(*named, entry);
    assert_eq!(*member, fsl_replay_base::target::TargetMember::Function);
    assert_eq!(refusal.pointer().as_deref(), Some(pointer));
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(refusal.cause(), Some("unknown-member"));
}

/// The two non-function targets a parity entry must refuse, with their
/// pointers.
fn non_function_targets() -> [(fsl_replay_base::target::ReplayTarget, &'static str); 2] {
    [
        (
            fsl_replay_base::target::ReplayTarget::FrameOperation(fsl_replay_base::witness::FrameOperation {
                object: name(&["Config", "ConfigVersion"]),
                operation: fsl_replay_base::test_support::fixture_identifier("attemptUpdate"),
            }),
            "/replay/frame_operation",
        ),
        (
            fsl_replay_base::target::ReplayTarget::state_clause(name(&["VersionUnchanged"])),
            "/replay/state_clause",
        ),
    ]
}

/// FR-357-AC-20 (TC-904): `replay_value_parity` refuses a request whose
/// replay target is not `function` as `replay` does, naming itself, before
/// the recompile; the claim keeps no `function`.
#[trace("TC-904", "FR-357-AC-20")]
#[test]
fn tc_904_the_value_entry_refuses_a_non_function_target() {
    for (target, pointer) in non_function_targets() {
        let mut wire = parity("inc", 3);
        wire.replay_target = target
            .try_into()
            .expect("the fixture replay target is external");
        wire.invocation = None;
        wire.observation = None;
        wire.source_invocation = None;
        let report = replay_generated(wire, integer(4), ReplayLimits::default());
        let ValueParityResult::Refused(refusal) = report.result() else {
            panic!("expected a refusal: {:?}", report.result());
        };
        assert_wrong_target(refusal, fsl_replay_base::target::ReplayEntry::ReplayValueParity, pointer);
        assert_eq!(report.claim().function, None);
    }
}

/// `replay.input_bytes` is the caller's on the value entry: an S1 limit above
/// the default refuses `LimitAboveReader` under the default and settles once
/// the caller raises the bound.
#[trace("TC-904", "FR-357-AC-10")]
#[test]
fn tc_904_a_raised_replay_input_bound_admits_what_the_default_refuses_for_a_value() {
    let mut wire = parity("inc", 3);
    let above = fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES * 2;
    wire.stage_limits.insert("s1.input_bytes".to_owned(), above);
    let report = replay_generated(wire.fixture_copy(), integer(4), ReplayLimits::default());
    assert!(matches!(
        report.result(),
        ValueParityResult::Refused(refusal)
            if matches!(**refusal, ReplayRefusal::LimitAboveReader(_))
    ));
    let raised = ReplayLimits::default().with_input_bytes(above);
    let report = replay_generated(wire, integer(4), raised);
    assert!(matches!(report.result(), ValueParityResult::Agrees { .. }));
}

/// FR-357-AC-1: an integer function whose generated value differs from
/// FSL's `f(b)`, and one whose generated value stands where FSL's outcome is
/// out of range, each settle `Diverged` with both outcomes and the
/// evaluation's bounded result.
#[trace("TC-904", "FR-357-AC-1")]
#[test]
fn tc_904_an_integer_function_diverges_from_the_generated_outcome() {
    let fixture = FixtureContext::new();
    let wire_limits = fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage());
    let report = replay_generated(parity("inc", 3), integer(5), ReplayLimits::default());
    let ValueParityResult::Diverged {
        fsl,
        generated,
    } = report.result()
    else {
        panic!("inc(3) is 4, not 5");
    };
    assert!(fsl.same_as(&integer(4), &wire_limits).expect("bounded comparison"), "{fsl:?}");
    assert!(generated.same_as(&integer(5), &wire_limits).expect("bounded comparison"), "{generated:?}");

    let report = replay_generated(
        parity("inc", 3),
        ScalarOutcome::OutOfRange,
        ReplayLimits::default(),
    );
    let ValueParityResult::Diverged { fsl, .. } = report.result() else {
        panic!("inc(3) is a value, not out of range");
    };
    assert!(fsl.same_as(&integer(4), &wire_limits).expect("bounded comparison"), "{fsl:?}");
}

/// FR-357-AC-1: a `Rational`-valued function's generated value differs from
/// FSL's.
#[trace("TC-904", "FR-357-AC-1")]
#[test]
fn tc_904_a_rational_function_diverges_from_the_generated_outcome() {
    let fixture = FixtureContext::new();
    let wire_limits = fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage());
    let report = replay_generated(parity("inv", 2), one_over(3), ReplayLimits::default());
    let ValueParityResult::Diverged { fsl, generated, .. } = report.result() else {
        panic!("inv(2) is 1/2, not 1/3");
    };
    assert!(fsl.same_as(&one_over(2), &wire_limits).expect("bounded comparison"), "{fsl:?}");
    assert!(generated.same_as(&one_over(3), &wire_limits).expect("bounded comparison"), "{generated:?}");
}

/// FR-357-AC-2: a generated outcome equal to FSL's settles `Agrees`: the counterexample does not reproduce.
#[trace("TC-904", "FR-357-AC-2")]
#[test]
fn tc_904_an_integer_function_agrees_with_the_generated_outcome() {
    let fixture = FixtureContext::new();
    let wire_limits = fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage());
    let report = replay_generated(parity("inc", 3), integer(4), ReplayLimits::default());
    let ValueParityResult::Agrees { agreement, .. } = report.result() else {
        panic!("inc(3) is 4");
    };
    let outcome = agreement.outcome().expect("a retained outcome");
    assert!(outcome.same_as(&integer(4), &wire_limits).expect("bounded comparison"), "{outcome:?}");
}

/// FR-357-AC-2: the same for a `Rational`-valued function.
#[trace("TC-904", "FR-357-AC-2")]
#[test]
fn tc_904_a_rational_function_agrees_with_the_generated_outcome() {
    let fixture = FixtureContext::new();
    let wire_limits = fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage());
    let report = replay_generated(parity("inv", 2), one_over(2), ReplayLimits::default());
    let ValueParityResult::Agrees { agreement, .. } = report.result() else {
        panic!("inv(2) is 1/2");
    };
    let outcome = agreement.outcome().expect("a retained outcome");
    assert!(outcome.same_as(&one_over(2), &wire_limits).expect("bounded comparison"), "{outcome:?}");
}

/// FR-357-AC-3: bindings that fail S6a admission -- a value outside a
/// parameter's declared domain, or a Boolean for an integer parameter --
/// settle `RefusedInput` for each function, with no outcome compared.
#[trace("TC-904", "FR-357-AC-3")]
#[test]
fn tc_904_bindings_that_fail_admission_are_refused_input() {
    for (function, outcome) in [("inc", integer(13)), ("inv", one_over(12))] {
        let report = replay_generated(parity(function, 12), outcome, ReplayLimits::default());
        let result = report.result();
        assert!(
            matches!(
                result,
                ValueParityResult::RefusedInput(InputRefusal::WrongValueKind { parameter: 0 })
            ),
            "{function}: {result:?}"
        );
        let report = replay_generated(
            parity_request(function, |parameter| {
                typed_input(parameter, WitnessValue::Boolean(true))
            }),
            integer(0),
            ReplayLimits::default(),
        );
        let result = report.result();
        assert!(
            matches!(
                result,
                ValueParityResult::RefusedInput(InputRefusal::WrongValueKind { parameter: 0 })
            ),
            "{function}: {result:?}"
        );
    }
}

/// FR-357-AC-4: the bindings are the function's declared parameters and
/// nothing else: a binding naming a node that is no parameter, and a
/// parameter left unbound, each refuse, with no result.
#[trace("TC-904", "FR-357-AC-4")]
#[test]
fn tc_904_only_the_declared_parameters_are_bound() {
    let source = parity_unit();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let other = parameter(&compiled, "inv", 0);
    let stray = replay_generated(
        parity_request("inc", |_| input(other.clone(), 3)),
        integer(4),
        ReplayLimits::default(),
    );
    assert!(
        matches!(stray.result(), ValueParityResult::Refused(refusal) if matches!(**refusal, ReplayRefusal::UnknownParameter(ref node) if *node == other)),
        "{stray:?}"
    );
    let unbound = replay_generated(
        parity_request("inc", |_| ReplaySource::Input(Vec::new())),
        integer(4),
        ReplayLimits::default(),
    );
    assert!(
        matches!(unbound.result(), ValueParityResult::Refused(refusal) if matches!(**refusal, ReplayRefusal::UnboundParameter(_))),
        "{unbound:?}"
    );
}

/// FR-357-AC-5: a value-parity replay of a function declared `Boolean`
/// refuses before any call: its claim is a predicate's.
#[trace("TC-904", "FR-357-AC-5")]
#[test]
fn tc_904_a_boolean_function_has_no_value_parity_replay() {
    let refused = replay_generated(
        parity("small", 3),
        ScalarOutcome::Value(Value::Boolean(true).into()),
        ReplayLimits::default(),
    );
    assert!(
        matches!(refused.result(), ValueParityResult::Refused(refusal) if matches!(&**refusal, ReplayRefusal::NotAValueFunction { selection, .. } if selection == &name(&["small"]))),
        "{refused:?}"
    );
}

/// FR-357-AC-6: selection still rejects a non-`Boolean` predicate, while the
/// public function entry refuses both declarations at the observation gate.
#[trace("TC-904", "FR-357-AC-6")]
#[test]
fn tc_904_predicate_replay_still_refuses_a_non_boolean_function() {
    let refused = match function_control(parity("inc", 3)) {
        Err(refused) => refused,
        Ok(_) => panic!("inc is not a predicate"),
    };
    assert!(
        matches!(&refused, ReplayRefusal::NotAPredicate { selection, .. } if selection == &name(&["inc"])),
        "{refused:?}"
    );
    function_replay_refuses_without_source_observation(parity("small", 7));
}

/// Starved limits: the function arm's call stops at the request's value bound
/// and keeps the stop record.
#[trace("TC-904", "FR-357-AC-10")]
#[test]
fn tc_904_a_starved_function_evaluation_is_incomplete() {
    let mut starved = parity("inc", 3);
    starved.value_limits = ValueLimits {
        integer_bits: 0,
        ..fsl_replay_base::limits::default_value_limits()
    };
    let report = replay_generated(starved, integer(4), ReplayLimits::default());
    let ValueParityResult::Incomplete(record) = report.result() else {
        panic!("expected the call's stop, got {report:?}");
    };
    assert_eq!(record.cause, fsl_foundation::stop_record::StopCause::ValueLimit);
    assert_eq!(record.setting, Some("value.integer_bits"));
    assert_eq!(record.bound, Some(0));
    assert!(matches!(
        report.into_terminal_value(),
        TerminalValue::Incomplete(fsl_replay_base::result::terminal_data::IncompleteCause::ResourceExhausted)
    ));
}

/// The identity a function-level report must carry for `wire` and
/// `generated`, built as a consumer builds the claim it sent.
fn sent_value_claim(wire: &ReplayRequestWire, generated: ScalarOutcome) -> crate::scalar::ValueIdentity {
    crate::scalar::ValueIdentity::sent(wire, value_claim(generated))
}

/// The settlement a value-parity result names, for asserting each case of a
/// claim-identity test reached the outcome it is labelled with.
fn value_kind(result: &ValueParityResult) -> &'static str {
    match result {
        ValueParityResult::Diverged { .. } => "diverged",
        ValueParityResult::Agrees { .. } => "agrees",
        ValueParityResult::RefusedInput(_) => "refused input",
        ValueParityResult::Incomplete(_) | ValueParityResult::PreCallIncomplete(_) => "incomplete",
        ValueParityResult::Refused(_) => "refused",
    }
}

/// FR-357-AC-13: a function-level report carries the claim identity the
/// request and generated outcome fixed on every outcome: diverged, agrees,
/// refused input, incomplete and each kind of refusal. Two claims that differ
/// in any member are not equal.
#[trace("TC-904", "FR-357-AC-13")]
#[test]
fn tc_904_a_value_report_carries_the_sent_claim_on_every_outcome() {
    let mut starved = parity("inc", 3);
    starved.value_limits = ValueLimits {
        integer_bits: 0,
        ..fsl_replay_base::limits::default_value_limits()
    };
    let mut stale = parity("inc", 3);
    stale.package = crate::package_mutation_fixture::mutate_raw_package(&stale.package, |package| {
        package["name"] = serde_json::json!("")
    });
    let mut undecodable = parity("inc", 3);
    undecodable.backend = String::new();
    let cases = [
        (parity("inc", 3), integer(5), integer(5), "diverged"),
        (parity("inc", 3), integer(4), integer(4), "agrees"),
        (parity("inc", 12), integer(13), integer(13), "refused input"),
        (starved, integer(4), integer(4), "incomplete"),
        (
            parity("small", 3),
            ScalarOutcome::Value(Value::Boolean(true).into()),
            ScalarOutcome::Value(Value::Boolean(true).into()),
            "refused",
        ),
        (stale, integer(4), integer(4), "refused"),
        (undecodable, integer(4), integer(4), "refused"),
    ];
    for (wire, sent_generated, generated, kind) in cases {
        let sent = sent_value_claim(&wire, sent_generated);
        let report = replay_generated(wire, generated, ReplayLimits::default());
        assert_eq!(value_kind(report.result()), kind, "{:?}", report.result());
        assert!(
            value_identity_matches(report.claim(), &sent),
            "{kind}: {:?}",
            report.result()
        );
    }
    let sent = sent_value_claim(&parity("inc", 3), integer(4));
    for other in [
        sent_value_claim(&parity("inc", 3), integer(5)),
        sent_value_claim(&parity("inc", 4), integer(4)),
        sent_value_claim(&parity("dec", 3), integer(4)),
    ] {
        assert!(!value_identity_matches(&sent, &other));
    }
    let agrees = replay_generated(parity("inc", 3), integer(4), ReplayLimits::default());
    let ValueParityResult::Agrees { agreement, .. } = agrees.result() else {
        panic!("inc(3) is 4");
    };
    assert!(
        matches!(agreement.claim(), Some(crate::scalar::ScalarClaim::Function(identity)) if value_identity_matches(identity, agrees.claim()))
    );
}

mod operator_arm {
    use super::*;
    use crate::scalar::{GeneratedFault, NativeOutcome, OperandRefusal, OperatorClaim, OperatorIdentity, ScalarClaim, ScalarOperand, ScalarOperation};
    use crate::execute::operator_parity::OperatorParityResult;
    use fsl_semantics::check::{LeafTerm, LiteralValue, MemberTerm};

    fn int(value: i64) -> Integer {
        fixture_integer_value(i128::from(value))
    }

    fn range(lower: i64, upper: i64) -> filament_exact::IntegerInterval {
        let fixture = FixtureContext::new();
        filament_exact::IntegerInterval::construct(
            int(lower),
            int(upper),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the interval is bounded")
    }

    fn literal(value: i64) -> ScalarOperand {
        let fixture = FixtureContext::new();
        ScalarOperand::literal(value, fixture.bounds(), fixture.storage())
            .expect("the literal range is bounded")
    }

    /// An operand drawn from `[0, 100]`.
    fn operand(value: i64) -> ScalarOperand {
        ScalarOperand {
            value,
            range: range(0, 100),
            identity: crate::scalar::OperandIdentity::GraphChild(fsl_replay_base::test_support::fixture_node(0x11)),
        }
    }

    /// The node of `parity_unit` whose operation identity is `identity`.
    fn node_of(identity: &str) -> NodeKey {
        let compiled = spine(
            &parity_unit(),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
        );
        let node = compiled
            .package
            .checker_record()
            .semantic_graph()
            .nodes()
            .find(|node| {
                node.body()
                    .application_term()
                    .is_some_and(|term| term.operation.identity() == identity)
            })
            .expect("the unit has the application");
        node.key()
    }

    /// The identity and enclosing function of each operator's node.
    fn site(operation: &ScalarOperation) -> (&'static str, &'static str) {
        match operation {
            ScalarOperation::Add { .. } => ("filament.op.integer.add", "inc"),
            ScalarOperation::Subtract { .. } => ("filament.op.integer.sub", "dec"),
            ScalarOperation::Multiply { .. } => ("filament.op.integer.mul", "dbl"),
            ScalarOperation::Negate { .. } => ("filament.op.integer.negate", "neg"),
            ScalarOperation::Divide { .. } => ("filament.op.integer.div", "quotient"),
            ScalarOperation::Remainder { .. } => ("filament.op.integer.rem", "remainder"),
            ScalarOperation::Modulo { .. } => ("filament.op.integer.mod", "modulo"),
        }
    }

    /// The graph node each of `node`'s application arguments references, in
    /// order, `None` for an inline literal term.
    fn children_of(node: NodeKey) -> Vec<Option<NodeKey>> {
        let compiled = spine(
            &parity_unit(),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
        );
        let graph = compiled.package.checker_record().semantic_graph();
        graph
            .node(node)
            .expect("the node is in the unit")
            .body()
            .application_term()
            .expect("an application")
            .arguments
            .iter()
            .map(|argument| match argument {
                MemberTerm::Leaf(LeafTerm::Reference { target }) => target.admitted().cloned(),
                _ => None,
            })
            .collect()
    }

    /// `operation` with each operand still naming the placeholder node
    /// renamed to the application's real argument at its position: its child
    /// node, or an inline literal where the argument is a literal term.
    fn with_real_children(operation: ScalarOperation, node: NodeKey) -> ScalarOperation {
        let children = children_of(node);
        let placeholder = operand(0).identity;
        let fix = |operand: ScalarOperand, position: usize| {
            if operand.identity != placeholder {
                return operand;
            }
            match children[position] {
                Some(ref child) => ScalarOperand {
                    identity: crate::scalar::OperandIdentity::GraphChild(child.clone()),
                    ..operand
                },
                None => literal(operand.value),
            }
        };
        match operation {
            ScalarOperation::Add { left, right } => ScalarOperation::Add {
                left: fix(left, 0),
                right: fix(right, 1),
            },
            ScalarOperation::Subtract { left, right } => ScalarOperation::Subtract {
                left: fix(left, 0),
                right: fix(right, 1),
            },
            ScalarOperation::Multiply { left, right } => ScalarOperation::Multiply {
                left: fix(left, 0),
                right: fix(right, 1),
            },
            ScalarOperation::Negate { operand } => ScalarOperation::Negate {
                operand: fix(operand, 0),
            },
            ScalarOperation::Divide { left, right, profile } => ScalarOperation::Divide {
                left: fix(left, 0),
                right: fix(right, 1),
                profile,
            },
            ScalarOperation::Remainder { left, right, profile } => ScalarOperation::Remainder {
                left: fix(left, 0),
                right: fix(right, 1),
                profile,
            },
            ScalarOperation::Modulo { left, right } => ScalarOperation::Modulo {
                left: fix(left, 0),
                right: fix(right, 1),
            },
        }
    }

    /// A claim over `operation` at its own node, its placeholder operands
    /// naming the node's real arguments, result range `[-150, 150]`.
    fn claim(operation: ScalarOperation, generated: NativeOutcome) -> OperatorClaim {
        let (identity, _) = site(&operation);
        let node = node_of(identity);
        OperatorClaim {
            operation: with_real_children(operation, node.clone()),
            ..claim_raw(node, add(0, 0), generated)
        }
    }

    /// A claim over `operation` at `node`, exactly as given.
    fn claim_raw(
        node: NodeKey,
        operation: ScalarOperation,
        generated: NativeOutcome,
    ) -> OperatorClaim {
        OperatorClaim {
            node,
            operation,
            occurrence: test_origin("expression", 0),
            obligation_kind: "bounded_shadow".to_owned(),
            result_range: range(-150, 150),
            limits: fsl_replay_base::limits::default_value_limits(),
            generated,
        }
    }

    /// The obligation identity O-09's preimage gives `claim`.
    fn minted(claim: &OperatorClaim) -> fsl_package_base::ObligationIdentity {
        let fixture = FixtureContext::new();
        let identity = claim
            .identity(obligation(), fixture.bounds(), fixture.storage())
            .expect("the claim identity is bounded");
        let preimage = super::operator_parity::preimage_of(
            &identity,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the operator preimage is bounded");
        crate::execute::parity_identity::parity_obligation(&preimage)
            .expect("the preimage encodes")
    }

    /// A request for `function` carrying the identity minted for `claim`.
    fn wire_for(function: &str, claim: &OperatorClaim) -> ReplayRequestWire {
        let mut wire = parity(function, 3);
        wire.obligation_identity = minted(claim);
        wire
    }

    /// FR-357-AC-20 (TC-904): `replay_operator_parity` refuses a request whose
    /// replay target is not `function` as `replay` does, naming itself.
    #[trace("TC-904", "FR-357-AC-20")]
    #[test]
    fn tc_904_the_operator_entry_refuses_a_non_function_target() {
        for (target, pointer) in super::non_function_targets() {
            let claim = claim(add(41, 1), completed(42));
            let (_, function) = site(&claim.operation);
            let mut wire = wire_for(function, &claim);
            wire.replay_target = target
                .try_into()
                .expect("the fixture replay target is external");
            wire.invocation = None;
            wire.observation = None;
            wire.source_invocation = None;
            let report = replay_operator_parity_with_input(wire, claim, ReplayLimits::default());
            let OperatorParityResult::Refused(refusal) = report.result() else {
                panic!("expected a refusal: {:?}", report.result());
            };
            super::assert_wrong_target(refusal, fsl_replay_base::target::ReplayEntry::ReplayOperatorParity, pointer);
        }
    }

    /// Replay `claim` through the public entry, in its own function.
    fn replayed(claim: OperatorClaim) -> crate::execute::operator_parity::OperatorParityReport {
        let (_, function) = site(&claim.operation);
        let expected = minted(&claim);
        let report = replay_operator_parity_with_input(
            wire_for(function, &claim),
            claim,
            ReplayLimits::default(),
        );
        assert_eq!(report.obligation(), expected);
        report
    }

    fn add(left: i64, right: i64) -> ScalarOperation {
        ScalarOperation::Add {
            left: operand(left),
            right: operand(right),
        }
    }

    fn sub(left: i64, right: i64) -> ScalarOperation {
        ScalarOperation::Subtract {
            left: operand(left),
            right: operand(right),
        }
    }

    fn mul(left: i64, right: i64) -> ScalarOperation {
        ScalarOperation::Multiply {
            left: operand(left),
            right: operand(right),
        }
    }

    fn negate(value: i64) -> ScalarOperation {
        ScalarOperation::Negate {
            operand: operand(value),
        }
    }

    fn completed(value: i64) -> NativeOutcome {
        NativeOutcome::Completed(int(value))
    }

    fn signed_operand(value: i64) -> ScalarOperand {
        ScalarOperand {
            range: range(-9, 9),
            ..operand(value)
        }
    }

    #[trace("TC-904", "FR-357-AC-9", "FR-357-AC-21")]
    #[test]
    fn tc_904_division_parity_checks_the_law_and_exact_outcome() {
        use filament_exact::{
            DivisionMember::{Quotient, Remainder},
            DivisionProfile::{Floor, Truncating},
            StorageBox,
        };

        let quotient = |profile, divisor| ScalarOperation::Divide {
            left: signed_operand(-7),
            right: signed_operand(divisor),
            profile,
        };
        for (operation, expected) in [
            (quotient(Floor, 2), completed(-4)),
            (
                ScalarOperation::Remainder {
                    left: signed_operand(-7),
                    right: signed_operand(-2),
                    profile: Floor,
                },
                completed(-1),
            ),
            (
                ScalarOperation::Modulo {
                    left: signed_operand(-7),
                    right: signed_operand(-2),
                },
                completed(1),
            ),
            (quotient(Floor, 0), NativeOutcome::Undefined),
        ] {
            let report = replayed(claim(operation, expected));
            assert_eq!(kind(report.result()), "agrees", "{report:?}");
        }

        let fixture = FixtureContext::new();
        let retain = |lower, upper| {
            StorageBox::admitted(range(lower, upper), fixture.bounds(), fixture.storage()).unwrap()
        };
        let outside = |generated| {
            let mut claim = claim(quotient(Floor, 2), generated);
            claim.result_range = range(-3, 3);
            claim
        };
        let report = replayed(outside(NativeOutcome::DivisionOutOfDomain {
            member: Quotient,
            domain: retain(-3, 3),
        }));
        assert_eq!(kind(report.result()), "agrees", "{report:?}");

        let mut excluded_modulo = claim(
            ScalarOperation::Modulo {
                left: signed_operand(-7),
                right: signed_operand(-2),
            },
            NativeOutcome::ModuloOutOfDomain {
                domain: retain(0, 0),
            },
        );
        excluded_modulo.result_range = range(0, 0);
        let report = replayed(excluded_modulo);
        assert_eq!(kind(report.result()), "agrees", "{report:?}");

        for wrong in [
            NativeOutcome::RefusedOutOfRange,
            NativeOutcome::ModuloOutOfDomain {
                domain: retain(-3, 3),
            },
            NativeOutcome::DivisionOutOfDomain {
                member: Remainder,
                domain: retain(-3, 3),
            },
            NativeOutcome::DivisionOutOfDomain {
                member: Quotient,
                domain: retain(-4, 3),
            },
            NativeOutcome::DivisionOutOfDomain {
                member: Quotient,
                domain: retain(-3, 4),
            },
        ] {
            let report = replayed(outside(wrong));
            assert!(
                matches!(report.result(), OperatorParityResult::GeneratedFault(
                    crate::scalar::GeneratedFault::ExecutionFault)),
                "{report:?}"
            );
        }

        for (left, right, refused_index, observation) in [
            (-10, 2, 0, NativeOutcome::RefusedOutOfRange),
            (
                -7,
                10,
                1,
                NativeOutcome::DivisionOutOfDomain {
                    member: Remainder,
                    domain: retain(-3, 3),
                },
            ),
        ] {
            let operation = ScalarOperation::Divide {
                left: signed_operand(left),
                right: signed_operand(right),
                profile: Floor,
            };
            let mut invalid = claim(operation, observation);
            invalid.result_range = range(-3, 3);
            let report = replayed(invalid);
            assert!(
                matches!(report.result(), OperatorParityResult::RefusedInput(OperandRefusal { index })
                    if *index == refused_index),
                "{report:?}"
            );
            assert!(matches!(
                report.into_terminal_value(),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(
                    Code::InvalidRuntimeInput
                ))
            ));
        }

        let report = replayed(claim(quotient(Floor, 0), completed(0)));
        assert_eq!(kind(report.result()), "diverged", "{report:?}");

        let report = replayed(claim(quotient(Truncating, 2), completed(-3)));
        assert!(
            matches!(report.result(), OperatorParityResult::Refused(refusal)
                if matches!(refusal.as_ref(), ReplayRefusal::ScalarIdentity(mismatch)
                    if matches!(mismatch.as_ref(), crate::execute::ScalarIdentityMismatch::Operator { .. }))),
            "{report:?}"
        );
        let mut wrong_operator = claim(quotient(Floor, 2), completed(-4));
        let ScalarOperation::Divide {
            left,
            right,
            profile,
        } = wrong_operator.operation
        else {
            unreachable!()
        };
        wrong_operator.operation = ScalarOperation::Remainder { left, right, profile };
        let wire = wire_for("quotient", &wrong_operator);
        let report = replay_operator_parity_with_input(wire, wrong_operator, ReplayLimits::default());
        assert!(
            matches!(report.result(), OperatorParityResult::Refused(refusal)
                if matches!(refusal.as_ref(), ReplayRefusal::ScalarIdentity(mismatch)
                    if matches!(mismatch.as_ref(), crate::execute::ScalarIdentityMismatch::Operator { .. }))),
            "{report:?}"
        );
    }

    #[trace("TC-904", "FR-357-AC-21")]
    #[test]
    fn tc_904_division_parity_agrees_under_truncating_and_euclidean() {
        use filament_exact::DivisionProfile::{Euclidean, Truncating};

        for (profile, law, divisor, expected) in [
            (Truncating, "integer-division.truncating/v1", 2, -3),
            (Euclidean, "integer-division.euclidean/v1", -2, 4),
        ] {
            let source = parity_unit().replace("integer-division.floor/v1", law);
            let compiled = spine(&source, &fsl_semantics::model::intake::ModelPackageInput::new());
            let node = compiled
                .package
                .checker_record()
                .semantic_graph()
                .nodes()
                .find(|node| {
                    crate::execute::scalar_site::applies(
                        node,
                        crate::scalar::ScalarOperator::Divide(profile),
                    )
                })
                .expect("the checked graph contains the authored quotient");
            let operand_at = |value, index| ScalarOperand {
                identity: crate::scalar::OperandIdentity::GraphChild(parameter(
                    &compiled, "quotient", index,
                )),
                ..signed_operand(value)
            };
            let claim = claim_raw(
                node.key(),
                ScalarOperation::Divide {
                    left: operand_at(-7, 0),
                    right: operand_at(divisor, 1),
                    profile,
                },
                completed(expected),
            );
            let mut wire = request(
                source.as_bytes(),
                &compiled,
                name(&["quotient"]),
                input(parameter(&compiled, "quotient", 0), 3),
            );
            wire.obligation_identity = minted(&claim);
            let report = replay_operator_parity_with_input(wire, claim, ReplayLimits::default());
            assert_eq!(kind(report.result()), "agrees", "{profile:?}: {report:?}");
        }
    }

    #[trace("TC-904", "FR-357-AC-21")]
    #[test]
    fn tc_904_division_parity_reuses_the_original_external_law() {
        use fsl_replay_spine::spine::compile::{CompileRequest, CompileUnit};
        use fsl_semantics::{
            check::admit_integer_division, model::intake::ModelPackageInput, value::DefinitionRole,
        };

        let floor = DefinitionRole::IntegerDivisionFloor;
        let admitted = admit_integer_division(&[floor.reference()], None).unwrap();
        let source = parity_unit().replace(PARITY_DIVISION_HEADER, "");
        let fixture = FixtureContext::new();
        let compiled = crate::compile_entry::compile_package(
            CompileRequest {
                integer_division: Some(&admitted),
                ..CompileRequest::new(
                    CompileUnit {
                        source: SourceIdentity::new(AUTHORITY, IDENTITY),
                        package_name: "fixture".to_owned(),
                        path: IDENTITY,
                        bytes: source.as_bytes(),
                    },
                    &ModelPackageInput::new(),
                    &DependencyInput::default(),
                    Default::default(),
                    ReplayLimits::default(),
                )
            },
            &fixture.exec(),
        )
        .expect("the external law is admitted by the original compilation");
        let package = compiled.package().bytes();
        let claim = || {
            claim(
                ScalarOperation::Divide {
                    left: signed_operand(-7),
                    right: signed_operand(2),
                    profile: filament_exact::DivisionProfile::Floor,
                },
                completed(-4),
            )
        };
        let check = |document: &[u8], source: &str| {
            let claim = claim();
            let mut wire = wire_for("quotient", &claim);
            wire.package = fsl_replay_base::request::package::ReplayPackage::read(document, 1 << 30)
                .expect("a complete replay package document");
            wire.byte_provision[0].2 = source.as_bytes().to_vec();
            replay_operator_parity_with_input(wire, claim, ReplayLimits::default())
        };
        let report = check(package, &source);
        assert_eq!(kind(report.result()), "agrees", "{report:?}");

        let original: serde_json::Value = serde_json::from_slice(package).unwrap();
        fn selections(document: &mut serde_json::Value) -> &mut Vec<serde_json::Value> {
            document["lock"]["definition_selections"]
                .as_array_mut()
                .unwrap()
        }
        let division_index = original["lock"]["definition_selections"]
            .as_array()
            .unwrap()
            .iter()
            .position(|row| row["identity"] == floor.identity())
            .expect("the original lock retains the selected law");
        let truncating = serde_json::to_value(DefinitionRole::IntegerDivisionTruncating.reference())
            .unwrap();
        let mut conflict = original.clone();
        selections(&mut conflict).push(truncating.clone());
        let mut wrong_owner = original.clone();
        selections(&mut wrong_owner)[division_index]["authority"] = "foreign".into();
        for document in [conflict, wrong_owner] {
            let report = check(&serde_json::to_vec(&document).unwrap(), &source);
            assert!(
                matches!(report.result(), OperatorParityResult::Refused(refusal)
                    if matches!(refusal.as_ref(), ReplayRefusal::Request(
                        ReplayRequestRefusal::AdmissionMismatch))),
                "{report:?}"
            );
        }

        let mut missing = original.clone();
        let misplaced = selections(&mut missing).remove(division_index);
        let mut wrong_scope = missing.clone();
        wrong_scope["lock"]["profile_selections"] =
            serde_json::json!([{ "role": "integer_division", "definition": misplaced }]);
        for document in [missing, wrong_scope] {
            let report = check(&serde_json::to_vec(&document).unwrap(), &source);
            assert!(
                matches!(report.result(), OperatorParityResult::Refused(refusal)
                    if matches!(refusal.as_ref(), ReplayRefusal::Recompile { refusal, .. }
                        if refusal.cause() == Some("missing-selection"))),
                "{report:?}"
            );
        }

        let mut conflicted_header = original;
        selections(&mut conflicted_header)[division_index] = truncating;
        let report = check(&serde_json::to_vec(&conflicted_header).unwrap(), &parity_unit());
        assert!(
            matches!(report.result(), OperatorParityResult::Refused(refusal)
                if matches!(refusal.as_ref(), ReplayRefusal::Recompile { refusal, .. }
                    if refusal.cause() == Some("conflicting-definition"))),
            "{report:?}"
        );
    }

    /// The settlement an operator result names, for asserting each case of a
    /// claim-identity test reached the outcome it is labelled with.
    fn kind(result: &OperatorParityResult) -> &'static str {
        match result {
            OperatorParityResult::Diverged { .. } => "diverged",
            OperatorParityResult::Agrees { .. } => "agrees",
            OperatorParityResult::GeneratedFault(_) => "generated fault",
            OperatorParityResult::RefusedInput(_) => "refused input",
            OperatorParityResult::Incomplete(_) => "incomplete",
            OperatorParityResult::Refused(_) => "refused",
        }
    }

    fn obligation() -> fsl_package_base::ObligationIdentity {
        fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(2), None, 0)
    }

    fn exact_value(value: i64) -> ScalarOutcome {
        ScalarOutcome::Value(Value::Integer(int(value)).into())
    }

    fn agreed(report: &crate::execute::operator_parity::OperatorParityReport) -> &ScalarOutcome {
        match report.result() {
            OperatorParityResult::Agrees { agreement, .. } => {
                agreement.outcome().expect("a retained outcome")
            }
            other => panic!("expected an agreement, got {other:?}"),
        }
    }

    /// FR-357-AC-7: `Completed(v)` agrees when the exact result equals `v`,
    /// for add, subtract, multiply and negate through the public entry; the
    /// agreement names the claim, the node and the obligation.
    #[trace("TC-904", "FR-357-AC-7")]
    #[test]
    fn tc_904_a_completed_native_value_agrees_with_the_exact_result() {
        let fixture = FixtureContext::new();
        let wire_limits = fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage());
        for (operation, value) in [
            (add(41, 1), 42),
            (sub(39, 1), 38),
            (mul(21, 2), 42),
            (negate(7), -7),
        ] {
            let sent_claim = claim(
                operation
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture operation copy is admissible"),
                completed(value),
            );
            let sent_operation = sent_claim
                .operation
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("fixture operation copy is admissible");
            let expected = minted(&sent_claim);
            let report = replayed(sent_claim);
            assert!(agreed(&report).same_as(&exact_value(value), &wire_limits).expect("bounded comparison"));
            let OperatorParityResult::Agrees { agreement } = report.result() else {
                unreachable!()
            };
            let Some(ScalarClaim::Operator(found)) = agreement.claim() else {
                panic!("an operator claim");
            };
            let OperatorIdentity {
                obligation: carried,
                node,
                operation: named,
                ..
            } = &**found;
            assert_eq!(*carried, expected);
            assert_eq!(*node, node_of(site(&operation).0));
            assert_eq!(named, &sent_operation);
        }
    }

    /// FR-357-AC-7: `Completed(v)` with a `v` that differs, or where the exact
    /// result is out of range, diverges.
    #[trace("TC-904", "FR-357-AC-7")]
    #[test]
    fn tc_904_a_completed_native_value_that_differs_diverges() {
        let fixture = FixtureContext::new();
        let wire_limits = fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage());
        for (operation, generated, exact) in [
            (add(41, 1), completed(43), exact_value(42)),
            (mul(21, 2), completed(41), exact_value(42)),
            (mul(100, 2), completed(200), ScalarOutcome::OutOfRange),
        ] {
            let report = replayed(claim(operation, generated));
            let OperatorParityResult::Diverged { exact: found, .. } = report.result() else {
                panic!("expected a divergence: {:?}", report.result());
            };
            assert!(found.same_as(&exact, &wire_limits).expect("bounded comparison"), "{found:?}");
            assert!(matches!(report.into_terminal_value(), TerminalValue::Failed));
        }
    }

    /// FR-357-AC-7: `RefusedOutOfRange` agrees iff the exact result is outside
    /// the result range, and diverges when it is in range.
    #[trace("TC-904", "FR-357-AC-7")]
    #[test]
    fn tc_904_a_native_refusal_agrees_iff_the_exact_result_is_out_of_range() {
        let fixture = FixtureContext::new();
        let wire_limits = fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage());
        let report = replayed(claim(mul(100, 2), NativeOutcome::RefusedOutOfRange));
        assert!(agreed(&report).same_as(&ScalarOutcome::OutOfRange, &wire_limits).expect("bounded comparison"));
        let report = replayed(claim(add(2, 1), NativeOutcome::RefusedOutOfRange));
        assert!(matches!(
            report.result(),
            OperatorParityResult::Diverged { .. }
        ));
    }

    /// FR-357-AC-7: no operator FSL lowers is undefined, so a native
    /// `Undefined` diverges from the exact value.
    #[trace("TC-904", "FR-357-AC-7")]
    #[test]
    fn tc_904_a_native_undefined_diverges_from_a_defined_operator() {
        let report = replayed(claim(add(2, 1), NativeOutcome::Undefined));
        assert!(matches!(
            report.result(),
            OperatorParityResult::Diverged { .. }
        ));
    }

    /// FR-357-AC-8: a native run that stopped at a limit or failed is a
    /// generated-artifact fault, settled `Failed` with no comparison, even
    /// under starved exact limits.
    #[trace("TC-904", "FR-357-AC-8")]
    #[test]
    fn tc_904_an_incomplete_or_failed_native_run_is_a_generated_fault() {
        for (native, fault) in [
            (NativeOutcome::Incomplete, GeneratedFault::Incomplete),
            (
                NativeOutcome::ExecutionFault,
                GeneratedFault::ExecutionFault,
            ),
        ] {
            let mut starved = claim(add(2, 1), native);
            starved.limits = ValueLimits {
                integer_bits: 0,
                ..fsl_replay_base::limits::default_value_limits()
            };
            let report = replayed(starved);
            assert!(
                matches!(report.result(), OperatorParityResult::GeneratedFault(found) if *found == fault)
            );
            assert!(matches!(report.into_terminal_value(), TerminalValue::Failed));
        }
    }

    /// FR-357-AC-9: an operand outside its own range refuses
    /// `invalid_runtime_input` before any evaluation; a literal's range is the
    /// singleton `(value, value)`.
    #[trace("TC-904", "FR-357-AC-9")]
    #[test]
    fn tc_904_an_operand_outside_its_range_is_refused() {
        let report = replayed(claim(add(101, 1), completed(102)));
        assert!(
            matches!(
                report.result(),
                OperatorParityResult::RefusedInput(OperandRefusal { index: 0 })
            ),
            "{:?}",
            report.result()
        );
        assert!(matches!(
            report.into_terminal_value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(
                Code::InvalidRuntimeInput
            ))
        ));
        // The compiled `x + 1` holds the literal `1`, so a singleton-range
        // literal of that value agrees, and the constructor's range is the
        // singleton.
        assert_eq!(literal(7).range, range(7, 7));
        assert!(matches!(
            replayed(claim(add(2, 1), completed(3))).result(),
            OperatorParityResult::Agrees { .. }
        ));
    }

    /// FR-357-AC-9: a refusal names the second operand's index when only it
    /// is outside its range. A two-parameter `x + y` has two graph-child
    /// operands, so this reaches index 1.
    #[trace("TC-904", "FR-357-AC-9")]
    #[test]
    fn tc_904_a_second_operand_outside_its_range_is_refused_at_index_1() {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
             function two using v(x: Int[0, 9], y: Int[0, 9]): Integer pure {{ x + y }}\n"
        );
        let compiled = spine(
            &source,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
        );
        let graph = compiled.package.checker_record().semantic_graph();
        let application = graph
            .nodes()
            .find(|node| {
                node.body()
                    .application_term()
                    .is_some_and(|term| term.operation.identity() == "filament.op.integer.add")
            })
            .expect("the unit has the application");
        let node = application.key();
        let children = (0..2)
            .map(|index| parameter(&compiled, "two", index))
            .collect::<Vec<_>>();
        let claim = claim_raw(
            node,
            ScalarOperation::Add {
                left: ScalarOperand::graph_child(1, range(0, 100), children[0].clone()),
                right: ScalarOperand::graph_child(101, range(0, 100), children[1].clone()),
            },
            completed(102),
        );
        let mut wire = request(
            source.as_bytes(),
            &compiled,
            name(&["two"]),
            ReplaySource::Input(vec![
                CanonicalAssignment {
                    parameter: children[0].clone(),
                    value: WitnessValue::Integer(1),
                },
                CanonicalAssignment {
                    parameter: children[1].clone(),
                    value: WitnessValue::Integer(2),
                },
            ]),
        );
        wire.obligation_identity = minted(&claim);
        let report = replay_operator_parity_with_input(wire, claim, ReplayLimits::default());
        assert!(
            matches!(
                report.result(),
                OperatorParityResult::RefusedInput(OperandRefusal { index: 1 })
            ),
            "{:?}",
            report.result()
        );
    }

    /// FR-357-AC-10: an agreement settles `Inconclusive(ScalarAgrees)` and a
    /// divergence `Failed`; neither is `Refuted`.
    #[trace("TC-904", "FR-357-AC-10")]
    #[test]
    fn tc_904_an_agreement_is_inconclusive_and_nothing_is_refuted() {
        let fixture = FixtureContext::new();
        let wire_limits = fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage());
        let agrees = replayed(claim(add(41, 1), completed(42)));
        let TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(agreement)) =
            agrees.into_terminal_value()
        else {
            panic!("an agreement is inconclusive with ScalarAgrees");
        };
        assert!(matches!(agreement.claim(), Some(ScalarClaim::Operator(_))));
        let outcome = agreement.outcome().expect("a retained outcome");
        assert!(outcome.same_as(&exact_value(42), &wire_limits).expect("bounded comparison"));
        let diverged = replayed(claim(add(41, 1), completed(43)));
        assert!(matches!(diverged.into_terminal_value(), TerminalValue::Failed));
    }

    /// FR-357-AC-10: an exact evaluation starved of its limits has no outcome.
    #[trace("TC-904", "FR-357-AC-10")]
    #[test]
    fn tc_904_a_starved_exact_evaluation_is_incomplete() {
        let mut starved = claim(add(2, 1), completed(3));
        starved.limits = ValueLimits {
            integer_bits: 0,
            ..fsl_replay_base::limits::default_value_limits()
        };
        let report = replayed(starved);
        assert!(matches!(
            report.result(),
            OperatorParityResult::Incomplete(_)
        ));
        assert!(matches!(
            report.into_terminal_value(),
            TerminalValue::Incomplete(fsl_replay_base::result::terminal_data::IncompleteCause::ResourceExhausted)
        ));
    }

    /// `replay.input_bytes` is the caller's on the operator entry: an S1
    /// limit above the default refuses `LimitAboveReader` under the default
    /// and passes that stage once the caller raises the bound.
    #[trace("TC-904", "FR-357-AC-11")]
    #[test]
    fn tc_904_a_raised_replay_input_bound_admits_what_the_default_refuses() {
        let make_claim = || claim_raw(fsl_replay_base::test_support::fixture_node(7), add(2, 1), completed(3));
        let above = fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES * 2;
        let first_claim = make_claim();
        let (_, function) = site(&first_claim.operation);
        let mut first_wire = wire_for(function, &first_claim);
        first_wire.stage_limits.insert("s1.input_bytes".to_owned(), above);
        let report = replay_operator_parity_with_input(first_wire, first_claim, ReplayLimits::default());
        assert!(matches!(
            report.result(),
            OperatorParityResult::Refused(refusal)
                if matches!(**refusal, ReplayRefusal::LimitAboveReader(_))
        ));
        let raised = ReplayLimits::default().with_input_bytes(above);
        let second_claim = make_claim();
        let mut second_wire = wire_for(function, &second_claim);
        second_wire.stage_limits.insert("s1.input_bytes".to_owned(), above);
        let report = replay_operator_parity_with_input(second_wire, second_claim, raised);
        assert!(matches!(
            report.result(),
            OperatorParityResult::Refused(refusal)
                if !matches!(**refusal, ReplayRefusal::LimitAboveReader(_))
        ));
    }

    /// FR-357-AC-11: the request's obligation identity is carried unchanged
    /// into the agreement's claim identity (checked in the AC-7 test) and onto
    /// every settlement (`replayed` asserts it for each report above).
    ///
    /// FR-357-AC-11: a node the
    /// package does not hold, a node that is not in the selected function's
    /// body and an operator the node is not an application of each refuse
    /// `ScalarIdentity` (`stale_dependency/content-mismatch`) with their own
    /// cause; an enclosing function the package does not declare refuses
    /// `UnknownFunction` (`missing_declaration/missing-name`).
    #[trace("TC-904", "FR-357-AC-11")]
    #[test]
    fn tc_904_an_operator_claim_against_another_identity_is_refused() {
        use fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch as Mismatch;
        let add_claim = || claim(add(2, 1), completed(3));
        let refusal_of = |wire: ReplayRequestWire, claim: OperatorClaim| {
            let sent_id = wire.obligation_identity.clone();
            let report = replay_operator_parity_with_input(wire, claim, ReplayLimits::default());
            assert_eq!(report.obligation(), sent_id);
            let OperatorParityResult::Refused(refusal) = report.result() else {
                panic!("{:?}", report.result());
            };
            let code = refusal.code();
            let settled = TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(code));
            (refusal.to_string(), code, settled, report)
        };
        let stale_code =
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency));

        let mut missing_node = add_claim();
        missing_node.node = fsl_replay_base::test_support::fixture_node(1);
        let mut wrong_function = add_claim();
        wrong_function.node = node_of("filament.op.integer.mul");
        wrong_function.operation = mul(1, 2);
        let mut wrong_operator = add_claim();
        wrong_operator.operation = mul(1, 2);
        for (wire, claim, expected) in [
            (parity("inc", 3), missing_node, "Node"),
            (parity("inc", 3), wrong_function, "Function"),
            (parity("inc", 3), wrong_operator, "Operator"),
        ] {
            let (text, code, settled, report) = refusal_of(wire, claim);
            assert!(text.contains("content-mismatch"), "{text}");
            assert_eq!(code, Code::StaleDependency);
            assert!(
                matches!((&settled, &stale_code), (TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(left)), TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(right))) if left == right)
            );
            let OperatorParityResult::Refused(refusal) = report.result() else {
                unreachable!()
            };
            let ReplayRefusal::ScalarIdentity(cause) = &**refusal else {
                panic!("{refusal:?}");
            };
            let found = match &**cause {
                Mismatch::Node { .. } => "Node",
                Mismatch::Function { .. } => "Function",
                Mismatch::Operator { .. } => "Operator",
                Mismatch::Obligation { .. } => "Obligation",
                Mismatch::Encoding(_)
                | Mismatch::Occurrence { .. }
                | Mismatch::OperandCount { .. }
                | Mismatch::OperandChild { .. }
                | Mismatch::NotInlineLiteral { .. }
                | Mismatch::LiteralValue { .. } => "Other",
                Mismatch::Equality { .. } => "Other",
                Mismatch::Operand { .. } => "Other",
            };
            assert_eq!(found, expected);
        }

        let mut unknown = parity("inc", 3);
        unknown.replay_target =
            fsl_replay_base::target::RequestTargetWire::function(name(&["nope"]), fsl_replay_base::target::test_key());
        let (text, code, settled, report) = refusal_of(unknown, add_claim());
        assert!(text.contains("missing-name"), "{text}");
        assert_eq!(code, Code::MissingDeclaration);
        assert!(matches!(
            settled,
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::MissingDeclaration))
        ));
        assert!(matches!(
            report.result(),
            OperatorParityResult::Refused(refusal)
                if matches!(**refusal, ReplayRefusal::UnknownFunction { .. })
        ));
    }

    /// The identity an operator report must carry for `claim` sent under the
    /// request's obligation.
    fn sent(claim: &OperatorClaim) -> OperatorIdentity {
        let fixture = FixtureContext::new();
        claim
            .identity(minted(claim), fixture.bounds(), fixture.storage())
            .expect("claim identity is bounded")
    }

    /// FR-357-AC-13: an operator report carries the claim identity, with the
    /// obligation, node, operator, operands and ranges, result range and
    /// limits, on every outcome: agrees, diverged, generated
    /// fault, refused operand, incomplete and each kind of refusal.
    #[trace("TC-904", "FR-357-AC-13")]
    #[test]
    fn tc_904_an_operator_report_carries_the_sent_claim_on_every_outcome() {
        let mut starved = claim(add(2, 1), completed(3));
        starved.limits = ValueLimits {
            integer_bits: 0,
            ..fsl_replay_base::limits::default_value_limits()
        };
        let mut missing_node = claim(add(2, 1), completed(3));
        missing_node.node = fsl_replay_base::test_support::fixture_node(1);
        let mut stale = parity("inc", 3);
        stale.package = crate::package_mutation_fixture::mutate_raw_package(&stale.package, |package| {
            package["name"] = serde_json::json!("")
        });
        let mut undecodable = parity("inc", 3);
        undecodable.backend = String::new();
        let cases = [
            (parity("inc", 3), claim(add(41, 1), completed(42)), "agrees"),
            (
                parity("inc", 3),
                claim(add(41, 1), completed(43)),
                "diverged",
            ),
            (
                parity("inc", 3),
                claim(add(2, 1), NativeOutcome::Incomplete),
                "generated fault",
            ),
            (
                parity("inc", 3),
                claim(add(101, 1), completed(102)),
                "refused input",
            ),
            (parity("inc", 3), starved, "incomplete"),
            (parity("inc", 3), missing_node, "refused"),
            (stale, claim(add(2, 1), completed(3)), "refused"),
            (undecodable, claim(add(2, 1), completed(3)), "refused"),
        ];
        for (mut wire, claim, expected_kind) in cases {
            wire.obligation_identity = minted(&claim);
            let expected = sent(&claim);
            let report = replay_operator_parity_with_input(wire, claim, ReplayLimits::default());
            assert_eq!(
                kind(report.result()),
                expected_kind,
                "{:?}",
                report.result()
            );
            assert_eq!(report.claim(), &expected, "{expected_kind}");
        }
        let base = claim(add(41, 1), completed(42));
        let mut other_node = claim(add(41, 1), completed(42));
        other_node.node = node_of("filament.op.integer.mul");
        let mut other_range = claim(add(41, 1), completed(42));
        other_range.result_range = range(-100, 100);
        let mut other_limits = claim(add(41, 1), completed(42));
        other_limits.limits = ValueLimits {
            integer_bits: 7,
            ..fsl_replay_base::limits::default_value_limits()
        };
        let mut other_outcome = claim(add(41, 1), completed(42));
        other_outcome.generated = completed(43);
        for other in [
            claim(add(40, 1), completed(42)),
            claim(sub(39, 1), completed(42)),
            other_node,
            other_range,
            other_limits,
            other_outcome,
        ] {
            assert_ne!(sent(&base), sent(&other));
        }
    }

    /// FR-357-AC-16: a request whose obligation identity is not the
    /// recomputed one refuses `ScalarIdentity` (`content-mismatch`) with the
    /// cause `Obligation` naming both identities, after any member of the
    /// preimage changes.
    #[trace("TC-904", "FR-357-AC-16")]
    #[test]
    fn tc_904_a_tampered_obligation_identity_is_refused() {
        let base = claim(add(41, 1), completed(42));
        let fixture = FixtureContext::new();
        let mut other_key = OperatorClaim {
            node: base.node.clone(),
            operation: base
                .operation
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("fixture operation copy is admissible"),
            occurrence: base.occurrence.clone(),
            obligation_kind: base.obligation_kind.clone(),
            result_range: base
                .result_range
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("fixture result range copy is admissible"),
            limits: base.limits,
            generated: base
                .generated
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("fixture outcome copy is admissible"),
        };
        other_key.occurrence =
            test_origin("expression", 1);
        {
            let (label, minted_over) = ("occurrence key", other_key);
            let wire = wire_for("inc", &minted_over);
            let sent_id = wire.obligation_identity.clone();
            let report =
                replay_operator_parity_with_input(
                    wire,
                    OperatorClaim {
                        node: base.node.clone(),
                        operation: base
                            .operation
                            .checked_copy(fixture.bounds(), fixture.storage())
                            .expect("fixture operation copy is admissible"),
                        occurrence: base.occurrence.clone(),
                        obligation_kind: base.obligation_kind.clone(),
                        result_range: base
                            .result_range
                            .checked_copy(fixture.bounds(), fixture.storage())
                            .expect("fixture result range copy is admissible"),
                        limits: base.limits,
                        generated: base
                            .generated
                            .checked_copy(fixture.bounds(), fixture.storage())
                            .expect("fixture outcome copy is admissible"),
                    },
                    ReplayLimits::default(),
                );
            let OperatorParityResult::Refused(refusal) = report.result() else {
                panic!("{label}: {:?}", report.result());
            };
            assert!(
                matches!(&**refusal, ReplayRefusal::ScalarIdentity(cause)
                    if matches!(&**cause, fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Obligation { claimed, recomputed }
                        if *claimed == sent_id && *recomputed == minted(&base))),
                "{label}: {refusal:?}"
            );
            assert_eq!(refusal.code(), Code::StaleDependency, "{label}");
            assert_eq!(refusal.cause(), Some("content-mismatch"), "{label}");
            let text = refusal.to_string();
            assert!(
                text.contains(&sent_id.to_string()) && text.contains(&minted(&base).to_string()),
                "{text}"
            );
            assert_eq!(report.claim().obligation, sent_id);
        }
    }

    fn mismatch_of(report: &crate::execute::operator_parity::OperatorParityReport) -> &fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch {
        let OperatorParityResult::Refused(refusal) = report.result() else {
            panic!("expected a refusal: {:?}", report.result());
        };
        let ReplayRefusal::ScalarIdentity(cause) = &**refusal else {
            panic!("expected ScalarIdentity: {refusal:?}");
        };
        assert_eq!(refusal.code(), Code::StaleDependency);
        assert_eq!(refusal.cause(), Some("content-mismatch"));
        cause
    }

    /// A claim at `inc`'s `+` node: `x` (a graph child) and the literal `1`
    /// (also a graph node in this package), replayed with its minted
    /// identity.
    fn refused_claim(claim: OperatorClaim) -> crate::execute::operator_parity::OperatorParityReport {
        let wire = wire_for("inc", &claim);
        replay_operator_parity_with_input(wire, claim, ReplayLimits::default())
    }

    /// FR-357-AC-17: the application node and its operator must be the
    /// recompiled package's, even under a correctly minted identity.
    #[trace("TC-904", "FR-357-AC-17")]
    #[test]
    fn tc_904_a_claim_on_another_node_or_operator_is_refused_before_the_identity() {
        let mut missing = claim(add(2, 1), completed(3));
        missing.node = fsl_replay_base::test_support::fixture_node(1);
        assert!(matches!(
            mismatch_of(&refused_claim(missing)),
            fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Node { .. }
        ));
        let mut other_operator = claim(add(2, 1), completed(3));
        other_operator.operation = mul(1, 2);
        assert!(matches!(
            mismatch_of(&refused_claim(other_operator)),
            fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Operator { .. }
        ));
    }

    /// FR-357-AC-17: the occurrence key must be one of the node's.
    #[trace("TC-904", "FR-357-AC-17")]
    #[test]
    fn tc_904_an_occurrence_the_node_does_not_have_is_refused() {
        for occurrence in [
            test_origin("expression", 1),
            test_origin("claim", 0),
        ] {
            let mut claim = claim(add(2, 1), completed(3));
            claim.occurrence = occurrence.clone();
            let report = refused_claim(claim);
            assert!(
                matches!(mismatch_of(&report), fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Occurrence { occurrence: found, .. } if *found == occurrence),
                "{:?}",
                report.result()
            );
        }
    }

    /// FR-357-AC-17: a `GraphChild` operand must be the application's child
    /// at its position, and only where the argument is a reference.
    #[trace("TC-904", "FR-357-AC-17")]
    #[test]
    fn tc_904_a_graph_child_that_is_not_the_nodes_child_is_refused() {
        let node = node_of("filament.op.integer.add");
        let children = children_of(node);
        let parameter = children[0].clone().expect("`x` is a graph child");
        assert_eq!(children[1], None, "the literal `1` is inline");
        let invented = fsl_replay_base::test_support::fixture_node(7);
        let mut wrong_child = claim(add(2, 1), completed(3));
        if let ScalarOperation::Add { left, .. } = &mut wrong_child.operation {
            left.identity = crate::scalar::OperandIdentity::GraphChild(invented.clone());
        }
        let report = refused_claim(wrong_child);
        assert!(
            matches!(mismatch_of(&report), fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::OperandChild { position: 0, claimed, found: Some(found), .. } if **claimed == invented && **found == parameter),
            "{:?}",
            report.result()
        );
        // A graph child claimed where the argument is an inline literal.
        let mut child_for_literal = claim(add(2, 1), completed(3));
        if let ScalarOperation::Add { right, .. } = &mut child_for_literal.operation {
            right.identity = crate::scalar::OperandIdentity::GraphChild(parameter);
        }
        assert!(matches!(
            mismatch_of(&refused_claim(child_for_literal)),
            fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::OperandChild {
                position: 1,
                found: None,
                ..
            }
        ));
    }

    /// FR-357-AC-17, FR-358, ADR-013 O-09: the integer literal of `x + 1` is
    /// an inline literal term of the compiled node, so a claim of an
    /// `InlineLiteral` there is accepted and its identity agrees; an inline
    /// literal claimed at the graph-child position, or with another value or
    /// a non-singleton range, is refused with its own cause. The
    /// application's JSON is replaced by hand for the mixed cases below.
    #[trace("TC-904", "FR-357-AC-17")]
    #[test]
    fn tc_904_an_inline_literal_the_node_has_is_accepted_and_one_it_lacks_is_refused() {
        let fixture = FixtureContext::new();
        let wire_limits = fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage());
        let accepted = replayed(claim(add(2, 1), completed(3)));
        assert!(agreed(&accepted).same_as(&exact_value(3), &wire_limits).expect("bounded comparison"));
        let mut literal_for_child = claim(add(2, 1), completed(3));
        if let ScalarOperation::Add { left, .. } = &mut literal_for_child.operation {
            *left = literal(2);
        }
        assert!(matches!(
            mismatch_of(&refused_claim(literal_for_child)),
            fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::NotInlineLiteral { position: 0, .. }
        ));
        let report = refused_claim(claim_raw(
            node_of("filament.op.integer.add"),
            ScalarOperation::Add {
                left: ScalarOperand::graph_child(
                    2,
                    range(0, 100),
                    children_of(node_of("filament.op.integer.add"))[0]
                        .clone()
                        .unwrap(),
                ),
                right: literal(2),
            },
            completed(4),
        ));
        assert!(
            matches!(
                mismatch_of(&report),
                fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::LiteralValue { position: 1, found, .. } if found == "1"
            ),
            "{:?}",
            report.result()
        );

        let child = fsl_replay_base::test_support::fixture_node(0x22);
        let application = fsl_replay_base::test_support::fixture_node(0xaa);
        let compiled = spine(
            &parity_unit(),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
        );
        let graph = compiled.package.checker_record().semantic_graph();
        let mut term = graph
            .node(node_of("filament.op.integer.add"))
            .expect("the add node")
            .body()
            .application_term()
            .expect("an application")
            .clone();
        let MemberTerm::Leaf(LeafTerm::Literal { value, .. }) = &mut term.arguments[1] else {
            panic!("the second argument is a literal");
        };
        let fixture = FixtureContext::new();
        *value = LiteralValue::Integer(
            filament_exact::StorageBox::admitted(
                fixture_integer_value(7),
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("fixture integer literal is bounded"),
        );
        let MemberTerm::Leaf(LeafTerm::Reference { target }) = &mut term.arguments[0] else {
            panic!("the first argument is a reference");
        };
        *target = child.clone().into();
        let check = |operation: ScalarOperation| {
            let fixture = FixtureContext::new();
            super::super::scalar_site::check_operands(
                &term,
                &application,
                &operation,
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("bounded operand check completes")
        };
        let mixed = |value: i64| ScalarOperation::Add {
            left: ScalarOperand::graph_child(5, range(0, 100), child.clone()),
            right: literal(value),
        };
        // A graph child and an inline literal together pass.
        assert!(check(mixed(7)).is_ok());
        // A different value, and a literal whose range is not the singleton.
        assert!(matches!(
            check(mixed(8)),
            Err(fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::LiteralValue { position: 1, ref found, .. }) if found == "7"
        ));
        let mut wide = mixed(7);
        if let ScalarOperation::Add { right, .. } = &mut wide {
            right.range = range(0, 9);
        }
        assert!(matches!(
            check(wide),
            Err(fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::LiteralValue { position: 1, .. })
        ));
        // The same operands in the other order name a literal where the node
        // has a reference.
        let reversed = ScalarOperation::Add {
            left: literal(7),
            right: ScalarOperand::graph_child(5, range(0, 100), child.clone()),
        };
        assert!(matches!(
            check(reversed),
            Err(fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::NotInlineLiteral { position: 0, .. })
        ));
        // A claim of one operand on a node of two.
        assert!(matches!(
            check(negate(1)),
            Err(fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::OperandCount {
                claimed: 1,
                found: 2,
                ..
            })
        ));
    }

    /// FR-357-AC-18: a claimed identity and a preimage the encoder refuses
    /// (an occurrence ordinal beyond 2^53) refuse with the typed encoding
    /// cause, whatever identity was claimed, the all-zero one included; a
    /// zero identity over a preimage that encodes is a mismatch.
    #[trace("TC-904", "FR-357-AC-18")]
    #[test]
    fn tc_904_a_preimage_the_encoder_refuses_never_yields_an_identity() {
        let verify = super::super::operator_parity::verify_obligation;
        let zero = fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(0), None, 0);
        let fixture = FixtureContext::new();
        let context = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let mut huge = claim(add(2, 1), completed(3))
            .identity(zero.clone(), fixture.bounds(), fixture.storage())
            .expect("the claim identity is bounded");
        huge.occurrence =
            test_origin("expression", 1_u64 << 60);
        assert!(matches!(
            verify(&huge, zero.clone(), &context),
            Err(fsl_replay_certificate_check::execute::refusal::ReplayRefusal::ScalarIdentity(cause))
                if matches!(*cause,
                    fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Encoding(
                        fsl_replay_spine::spine::call_site::value_identity::IdentityEncodeError::IntegerBeyondEncoder { magnitude }
                    ) if magnitude == i128::from(1_u64 << 60))
        ));
        let sane = claim(add(2, 1), completed(3))
            .identity(zero.clone(), fixture.bounds(), fixture.storage())
            .expect("the claim identity is bounded");
        assert!(matches!(
            verify(&sane, zero, &context),
            Err(fsl_replay_certificate_check::execute::refusal::ReplayRefusal::ScalarIdentity(cause))
                if matches!(*cause,
                    fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Obligation { .. })
        ));
        // The same through the entry: a huge ordinal is no occurrence of the
        // node, so the membership check refuses first, and it still refuses.
        let mut claim = claim(add(2, 1), completed(3));
        claim.occurrence =
            test_origin("expression", 1_u64 << 60);
        let mut wire = parity("inc", 3);
        wire.obligation_identity = fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(0), None, 0);
        let report = replay_operator_parity_with_input(wire, claim, ReplayLimits::default());
        assert_eq!(kind(report.result()), "refused");
    }
}

/// `function wide using v(x: <parameter>): Boolean pure { <body> }`.
fn wide_source(parameter: &str, body: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
         function wide using v(x: {parameter}): Boolean pure {{ {body} }}\n"
    )
}

/// FR-098-AC-11 (TC-913 steps 1 to 4): wide `i128` input values remain
/// intact when joined to their parameter nodes; public replay refuses before
/// range admission or evaluation because the source has no observation.
#[trace("TC-913", "FR-098-AC-11")]
#[test]
fn tc_913_wide_integer_inputs_join_without_narrowing() {
    let cases: [(&str, &str, i128); 4] = [
        (
            "Int[0, 18446744073709551615]",
            "x <= 18446744073709551614",
            i128::from(u64::MAX),
        ),
        (
            "Int[0, 9223372036854775808]",
            "x <= 9223372036854775807",
            9_223_372_036_854_775_808,
        ),
        (
            "Int[0, 18446744073709551616]",
            "x <= 18446744073709551615",
            18_446_744_073_709_551_616,
        ),
        (
            "Int[-170141183460469231731687303715884105728, 170141183460469231731687303715884105727]",
            "x > -170141183460469231731687303715884105728",
            i128::MIN,
        ),
    ];
    for (declared, body, value) in cases {
        let fixture = FixtureContext::new();
        let witness = || {
            WitnessValue::Integer(value)
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("the wide integer witness is bounded")
        };
        let source = wide_source(declared, body);
        let compiled = spine(
            &source,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
        );
        let wire = request(
            source.as_bytes(),
            &compiled,
            name(&["wide"]),
            typed_input(
                parameter(&compiled, "wide", 0),
                witness(),
            ),
        );
        let control = function_control(wire)
            .unwrap_or_else(|refusal| panic!("{declared}: {refusal:?}"));
        assert_eq!(
            joined_arguments(&control).unwrap_or_else(|refusal| panic!("{declared}: {refusal:?}")),
            vec![witness()],
            "{declared}"
        );
        let wire = request(
            source.as_bytes(),
            &compiled,
            name(&["wide"]),
            typed_input(
                parameter(&compiled, "wide", 0),
                witness(),
            ),
        );
        function_replay_refuses_without_source_observation(wire);
    }
}

/// FR-098-AC-11 (TC-913 step 5): the u64-field model, FSL's stand-in for
/// CG's wide-range model, recompiles from its byte provision alone to the
/// request's package.
#[trace("TC-913", "FR-098-AC-11")]
#[test]
fn tc_913_a_u64_field_model_recompiles_to_its_package() {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
         record Meter {{ reading: Int[0, 18446744073709551615]; }}\n\
         function meter_over using v(m: Meter): Boolean pure {{ m.reading <= 18446744073709551614 }}\n"
    );
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let wire = request(
        source.as_bytes(),
        &compiled,
        name(&["meter_over"]),
        ReplaySource::Input(vec![]),
    );
    let request =
        fsl_replay_certificate_check::request::decoder::decode(wire, ReplayLimits::default()).expect("the request decodes");
    let limits = request_limits(
        request.stage_limits(),
        request.value_limits(),
        ReplayLimits::default(),
    )
    .expect("the request's limits");
    let packages = crate::replay_packages::package_input_for_request(&request);
    let fixture = FixtureContext::new();
    let exec = fixture.exec();
    let recompiled =
        recompile::<fsl_package::UseEmissionBudget>(&request, &packages, &limits, &exec)
            .expect("the byte provision recompiles");
    assert_eq!(recompiled.package.as_str(), "fixture");
}
include!("storage_failure_test.rs");
