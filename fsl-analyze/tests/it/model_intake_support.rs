// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only outer-adapter helpers for replay fixtures.

use std::borrow::Borrow;
use std::sync::{Arc, Mutex};

type ReplayReferenceBudget = Option<(
    Arc<Mutex<filament_contract_model::NativeJoinBudget>>,
    filament_semantic_value::identity_limits::IdentityLimits,
)>;

pub(crate) fn packages_for_wire(
    wire: &fsl_replay::ReplayRequestWire,
) -> fsl_semantics::model::intake::ModelPackageInput {
    fsl_model_intake::package_input_from_documents(wire.documents.iter().map(Vec::as_slice))
        .expect("fixture domain-package documents admit")
}

pub(crate) fn package_provision(
    package: &fsl_package::CheckedPackage,
    selections: &[fsl_package::TemporalClockSelection],
) -> fsl_package_base::PackageProvision {
    fsl_package::provide_package(
        package,
        selections,
        fsl_package::EmitLimits::fixture(),
        &filament_exact::Cancel::new(),
    )
    .expect("fixture package dependency closure emits")
}

pub(crate) fn with_model_certificate_provision<'a>(
    mut request: fsl_replay::CertificateRequest<'a>,
    package: &fsl_package::CheckedPackage,
    selections: &[fsl_package::TemporalClockSelection],
) -> fsl_replay::CertificateRequest<'a> {
    request.package_provision = Ok(Some(package_provision(package, selections)));
    request
}

pub(crate) fn with_protocol_certificate_provision<'a>(
    mut request: fsl_replay::ProtocolCertificateRequest<'a>,
    package: &fsl_package::CheckedPackage,
    selections: &[fsl_package::TemporalClockSelection],
) -> fsl_replay::ProtocolCertificateRequest<'a> {
    request.package_provision = Ok(Some(package_provision(package, selections)));
    request
}

pub(crate) fn replay_model_trace<P>(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<P>,
    reference_budget: ReplayReferenceBudget,
    limits: fsl_replay::ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>
where
    P: fsl_replay::FamilyPayload + Borrow<fsl_replay::TemporalCounterexample>,
{
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_trace(
        wire,
        &packages,
        subject,
        envelope,
        reference_budget,
        limits,
        cancel,
    )
}

pub(crate) fn replay_model_trace_with_temporal_selections<P>(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<P>,
    reference_budget: ReplayReferenceBudget,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>
where
    P: fsl_replay::FamilyPayload + Borrow<fsl_replay::TemporalCounterexample>,
{
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_trace_with_temporal_selections(
        wire,
        &packages,
        fsl_replay::ModelTraceEvidence { subject, envelope },
        reference_budget,
        selections,
        limits,
        cancel,
    )
}

pub(crate) fn replay_model_trace_from_package<P>(
    wire: fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<P>,
    reference_budget: ReplayReferenceBudget,
    limits: fsl_replay::ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>
where
    P: fsl_replay::FamilyPayload + Borrow<fsl_replay::TemporalCounterexample>,
{
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_trace_from_package(
        wire,
        &packages,
        supply,
        subject,
        envelope,
        reference_budget,
        limits,
        cancel,
    )
}

pub(crate) fn replay_model_graph(
    wire: fsl_replay::ReplayRequestWire,
    package: &fsl_package::CheckedPackage,
    subject: &fsl_replay::ModelTraceSubject,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    let provision = package_provision(package, &[]);
    fsl_replay::replay_model_graph(
        wire,
        &packages,
        subject,
        &provision,
        None,
        None,
        fsl_replay::ModelCheckLimits::default().identity,
        limits,
    )
}

pub(crate) fn replay_model_graph_with_temporal_selections(
    wire: fsl_replay::ReplayRequestWire,
    package: &fsl_package::CheckedPackage,
    subject: &fsl_replay::ModelTraceSubject,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    let provision = package_provision(package, selections);
    fsl_replay::replay_model_graph_with_temporal_selections(
        wire,
        &packages,
        subject,
        selections,
        &provision,
        None,
        None,
        fsl_replay::ModelCheckLimits::default().identity,
        limits,
    )
}

pub(crate) fn replay_model_graph_from_package(
    wire: fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    subject: &fsl_replay::ModelTraceSubject,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_graph_from_package(
        wire,
        &packages,
        supply,
        subject,
        None,
        None,
        fsl_replay::ModelCheckLimits::default().identity,
        limits,
        &filament_exact::Cancel::new(),
    )
}

pub(crate) fn replay_protocol_trace<P>(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ProtocolTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<P>,
    reference_budget: ReplayReferenceBudget,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>
where
    P: fsl_replay::FamilyPayload
        + Borrow<
            fsl_replay::TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
        >,
{
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_protocol_trace_with_temporal_selections(
        wire,
        &packages,
        subject,
        envelope,
        reference_budget,
        &[],
        limits,
        &filament_exact::Cancel::new(),
    )
}

pub(crate) fn replay_protocol_trace_with_temporal_selections<P>(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ProtocolTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<P>,
    reference_budget: ReplayReferenceBudget,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>
where
    P: fsl_replay::FamilyPayload
        + Borrow<
            fsl_replay::TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
        >,
{
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_protocol_trace_with_temporal_selections(
        wire,
        &packages,
        subject,
        envelope,
        reference_budget,
        selections,
        limits,
        &filament_exact::Cancel::new(),
    )
}

/// Measure this dependency-free handoff with the native owner independently
/// of the replay request. Both the package read and the following supply join
/// draw on this budget. A refusal before the join cannot satisfy the test.
pub(crate) fn assert_native_join_limits(
    wire: &fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    replay: impl Fn(fsl_replay::ReplayRequestWire) -> Result<(), fsl_replay::ReplayRefusal>,
) {
    use fsl_foundation::Setting;
    use fsl_package::{BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows, V2ReadLimits};

    assert!(supply.dependencies.is_empty());
    let packages = packages_for_wire(wire);
    let evidence = fsl_package::checked_package_evidence(&packages, &Default::default())
        .expect("domain documents");
    let limits = V2ReadLimits::fixture();
    let mut budget = limits.native_join_budget();
    let package = fsl_package::admit_checked_package_with_catalog(
        wire.package.bytes(),
        &evidence,
        supply.definition_catalog,
        limits,
        &mut budget,
    )
    .expect("package admission");
    let before = budget.consumed();
    let identities =
        ReadIdentityRows::read(supply.identities, &package, &mut budget).expect("identity rows");
    let equality = ReadEqualityRows::read(supply.equality.expect("equality bytes"), &package)
        .expect("equality rows");
    BarePackage::new(&package)
        .with_dependency_artifacts(&[], &mut budget)
        .expect("no dependencies")
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .expect("supply joins");
    let need = budget.consumed();
    assert!(
        need.work > before.work && need.storage > before.storage,
        "{before:?} -> {need:?}"
    );
    // FR-533 reads the population catalog *after* the final native charge,
    // using remaining allowances without adding those costs to consumed().
    // Fund it for reproduction, but bracket the native charge itself below.
    let catalog = package
        .selected_model_population_catalog(
            filament_contract_model::CheckedModelPopulationCatalogLimits {
                work: u64::MAX,
                entries: u64::MAX,
            },
        )
        .expect("the fixture's selected populations");
    for (setting, bound, tail) in [
        (Setting::I2WorkUnits, need.work, catalog.work()),
        (
            Setting::I2NativeJoinStorage,
            need.storage,
            catalog.entries(),
        ),
    ] {
        let under = |n| {
            let mut request = wire.clone();
            request.stage_limits.insert(setting.name().to_owned(), n);
            replay(request)
        };
        // At the exact native need the join has completed. Only the
        // subsequent catalog may run out of its zero remaining allowance.
        if let Err(refusal) = under(bound) {
            assert!(tail > 0);
            assert_replay_limit(&refusal, setting, 0);
        }
        under(bound + tail).expect("reproduces with the catalog funded");
        let refusal = under(bound - 1).expect_err("one short denies the native join");
        assert_eq!(
            assert_replay_limit(&refusal, setting, bound - 1),
            u128::from(bound)
        );
    }
}

fn assert_replay_limit(
    refusal: &fsl_replay::ReplayRefusal,
    setting: fsl_foundation::Setting,
    bound: u64,
) -> u128 {
    use fsl_replay::InconclusiveCause;
    let InconclusiveCause::ReplayRefusedAtLimit { code, limit } = InconclusiveCause::from(refusal)
    else {
        panic!("expected a typed replay limit: {refusal:?}");
    };
    assert_eq!(code, fsl_foundation::Code::StageLimitExceeded);
    assert_eq!(limit.setting(), setting);
    assert_eq!(limit.configured_bound(), bound);
    limit.actual()
}
