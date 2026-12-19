// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real Source/Bare key and restore component controls; no C1 entry activation.

use super::{
    ModelKeyBudget, ModelKeyError, ModelKeyPurpose, ModelKeyResultBudget, ModelRestoreBudget,
    ModelSimState, ModelSystem, PackageModelInput,
};
use filament_exact::{
    Cancel, Charge, ChargePoint, Incomplete, Integer, IntegerDecimalBudget, LimitKind, Meter,
    Reservation, ReservationDenied, ScalarLimits,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use ix_trace_rs::trace;

/// The existing checker caller's declared byte unit and charge point, not a
/// physical reservation tariff. The original meter is borrowed, never reset.
struct Caller<'a> {
    meter: &'a mut Meter,
    first: Option<Incomplete>,
    emitted: usize,
}
impl Caller<'_> {
    fn charge(&mut self, charge: Charge) -> Result<(), ReservationDenied> {
        self.meter.charge(charge).map_err(|original| {
            self.first.get_or_insert(original);
            ReservationDenied
        })
    }
}
impl Reservation for Caller<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        Reservation::reserve(
            &mut fsl_foundation::native_allocation::NoQuotaReservation,
            bytes,
        )
    }
}
impl IntegerDecimalBudget for Caller<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
    }
}
impl ModelKeyBudget for Caller<'_> {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.charge(
            Charge::new(ChargePoint::GraphResultRetain)
                .size(LimitKind::IntegerBits, value.magnitude_bits()),
        )
    }
}
impl ModelKeyResultBudget for Caller<'_> {
    fn emitted_key_bytes(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        let units = u64::try_from(bytes).expect("actual ready fixture bytes fit u64");
        self.charge(Charge::new(ChargePoint::GraphResultRetain).results(units))?;
        self.emitted += bytes;
        Ok(())
    }
}
impl ModelRestoreBudget for Caller<'_> {
    fn meter(&mut self) -> &mut Meter {
        self.meter
    }
}

fn fixture(run: impl FnOnce(ModelSystem<'_>, ModelSystem<'_>)) {
    fixture_with_source(
        b"language \"ix:native\" edition \"1-draft\"; profile v = \"filament.model.complete/v1\"; model M = \"example/config-version\"; function noop using v(): Boolean pure { true }",
        run,
    )
}

/// The same native source/package owners for sibling model API controls.
pub(super) fn fixture_with_source(
    source: &[u8],
    run: impl FnOnce(ModelSystem<'_>, ModelSystem<'_>),
) {
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    let packages = fsl_model_intake::package_input([include_bytes!(
        "../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("original config-version model document");
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "key-purpose"),
        "key-purpose.native",
        source,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("original native source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("original source forms");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("original model selection");
    let graph = fsl_semantics::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "key-purpose".to_owned(),
        unit,
        models,
        Vec::new(),
    )
    .expect("original checked declarations")
    .check(
        filament_semantic_value::checking::CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &crate::value::S6aRewardEvaluator,
    )
    .expect("original checker accepts the fixture");
    let package = fsl_package::CheckedPackage::link(graph);
    let identity = fsl_semantics::model::observation::DocumentRef {
        authority: "test".to_owned(),
        identity: "key-purpose".to_owned(),
    };
    let snapshots = std::collections::BTreeMap::from([(
        identity.clone(),
        serde_json::to_vec(&serde_json::json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "key-purpose"},
            "observation": "current", "model": {"identity": "example/config-version"},
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{
                "population": "ix://example/config-version/config_history", "complete": true,
                "objects": [{"key": "c1", "type": "ix://example/config-version/ConfigVersion",
                    "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}}]
            }]
        }))
        .expect("original snapshot encoding"),
    )]);
    let request = super::ModelSimulationRequest {
        input: super::ModelCheckInput::source(&package),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![identity],
        universes: vec![super::PopulationUniverse {
            population: filament_checked::key::DeclarationKey {
                package: "example/config-version".to_owned(),
                node: "ix://example/config-version/config_history".to_owned(),
            },
            keys: vec!["c1".to_owned()],
        }],
        limits: crate::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: super::ExpansionLimits {
                max_candidates: 1_000_000,
            },
            evaluation_live_occurrences: 1_048_576,
            accounting_work_units: 1_000_000,
            meter: fsl_semantics::check::SCALAR_LIMITS_UNLIMITED,
            emit: EmitLimits::fixture(),
        },
    };
    let source = ModelSystem::new(request.clone()).expect("original checked Source model");
    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).unwrap(),
        &packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("strict admission of the same checked emission");
    let identities = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("actual identity rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("actual equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("strict native supply");
    let input = PackageModelInput::of(
        &bare,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("original Bare model intake");
    let mut bare_request = request;
    bare_request.input = input.input();
    let bare_system = ModelSystem::new(bare_request).expect("strict Bare original model");
    run(source, bare_system);
}

fn first(system: &ModelSystem<'_>) -> ModelSimState {
    system
        .generated_initial()
        .next()
        .expect("actual native first state")
        .expect("original initial producer succeeds")
}

fn caller<'a>(meter: &'a mut Meter) -> Caller<'a> {
    meter
        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(5_u64)))
        .expect("preconsumed caller work");
    Caller {
        meter,
        first: None,
        emitted: 0,
    }
}

#[trace("FR-120-AC-42", "FR-120-AC-4")]
#[test]
fn source_and_strict_bare_share_original_key_bytes_and_explicit_emission_units() {
    fixture(|source, bare| {
        let mut keys = Vec::new();
        for system in [&source, &bare] {
            let state = first(system);
            let cancel = Cancel::new();
            let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED)
                .with_cancel(cancel.clone());
            let mut budget = caller(&mut meter);
            let temporary = system
                .state_key_bytes_with_purpose(
                    &state,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Temporary(&mut budget),
                    &cancel,
                )
                .expect("temporary native key");
            assert_eq!(budget.emitted, 0);
            assert_eq!(budget.meter.consumed(LimitKind::ResultUnits), 0);
            let original_entry = system
                .state_key_bytes_with_budget(
                    &state,
                    IdentityLimits::default(),
                    &mut budget,
                    &cancel,
                )
                .expect("existing physical-policy entry");
            assert_eq!(original_entry, temporary);
            assert_eq!(budget.emitted, 0);
            let prefix = budget.meter.consumed(LimitKind::WorkUnits);
            let emitted = system
                .state_key_bytes_with_purpose(
                    &state,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Emitted(&mut budget),
                    &cancel,
                )
                .expect("declared emitted native key");
            assert_eq!(emitted, temporary);
            assert_eq!(budget.emitted, emitted.len());
            assert_eq!(
                budget.meter.consumed(LimitKind::ResultUnits),
                emitted.len() as u64
            );
            assert!(budget.meter.consumed(LimitKind::WorkUnits) > prefix);
            let restored = system
                .restore_state_key_with_budget(
                    &emitted,
                    IdentityLimits::default(),
                    &mut budget,
                    &cancel,
                )
                .expect("same-meter original typed restoration");
            assert_eq!(
                budget.emitted,
                emitted.len(),
                "restore comparison is Temporary"
            );
            assert!(budget.first.is_none());
            let restored_key = system
                .state_key_bytes_with_purpose(
                    &restored,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Temporary(&mut budget),
                    &cancel,
                )
                .expect("original restored state key");
            assert_eq!(restored_key, emitted);
            assert_eq!(budget.emitted, emitted.len());
            keys.push(emitted);
        }
        assert_eq!(
            keys[0], keys[1],
            "same checked Source and strict Bare identity"
        );
    });
}

#[trace("FR-120-AC-42")]
#[test]
fn source_and_strict_bare_emission_bounds_preserve_the_original_meter_prefix() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let state = first(system);
            let cancel = Cancel::new();
            let mut oracle_meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
            let mut oracle = caller(&mut oracle_meter);
            let expected = system
                .state_key_bytes_with_purpose(
                    &state,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Temporary(&mut oracle),
                    &cancel,
                )
                .expect("native ordinary byte oracle outside bounded operation");
            assert!(!expected.is_empty());
            for limit in [0, expected.len() - 1, expected.len(), expected.len() + 1] {
                let limits = ScalarLimits {
                    result_units: u64::try_from(limit).unwrap(),
                    projection_bytes: u64::try_from(limit).unwrap(),
                    ..fsl_semantics::check::SCALAR_LIMITS_UNLIMITED
                };
                let mut meter = Meter::new(limits).with_cancel(cancel.clone());
                let mut budget = caller(&mut meter);
                let result = system.state_key_bytes_with_purpose(
                    &state,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Emitted(&mut budget),
                    &cancel,
                );
                if limit < expected.len() {
                    assert_eq!(result, Err(ModelKeyError::Denied));
                    let original = budget
                        .first
                        .as_ref()
                        .expect("actual caller denial is retained");
                    assert_eq!(original.limit_kind, LimitKind::ResultUnits);
                    assert_eq!(original.charge_point, ChargePoint::GraphResultRetain);
                    assert_eq!(
                        budget.meter.consumed(LimitKind::ResultUnits),
                        budget.emitted as u64
                    );
                    assert!(budget.emitted <= limit);
                } else {
                    assert_eq!(result.unwrap(), expected);
                    assert!(budget.first.is_none());
                    assert_eq!(budget.emitted, expected.len());
                }
                assert!(budget.meter.consumed(LimitKind::WorkUnits) >= 5);
            }
        }
    });
}

#[trace("FR-120-AC-42")]
#[test]
fn source_and_strict_bare_cancel_before_key_work_keep_the_existing_prefix() {
    fixture(|source, bare| {
        for system in [&source, &bare] {
            let state = first(system);
            let cancel = Cancel::new();
            let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED)
                .with_cancel(cancel.clone());
            let mut budget = caller(&mut meter);
            cancel.cancel(filament_exact::CancelCause::Requested);
            assert_eq!(
                system.state_key_bytes_with_purpose(
                    &state,
                    IdentityLimits::default(),
                    ModelKeyPurpose::Emitted(&mut budget),
                    &cancel,
                ),
                Err(ModelKeyError::Cancelled(
                    filament_exact::CancelCause::Requested
                ))
            );
            assert_eq!(budget.emitted, 0);
            assert!(budget.first.is_none());
            assert_eq!(budget.meter.consumed(LimitKind::WorkUnits), 5);
            assert_eq!(budget.meter.consumed(LimitKind::ResultUnits), 0);
        }
    });
}
