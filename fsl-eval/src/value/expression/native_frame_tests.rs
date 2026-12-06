// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native protocol-frame results before result adapters discard authority.

use std::collections::BTreeMap;

use filament_eval::{FamilyOutcome, SessionLimits};
use filament_exact::{LimitKind, Meter, NodeKey, Outcome, ScalarLimits, Value};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::diagnostic::{DiagnosticEvaluation, ProtocolFrame};
use fsl_package::{BarePackage, BareSupply, ProtocolSlotDescriptor, V2ReadLimits};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::object_environment::{
    ObjectEnvironment, ReferenceOccurrence, ReferenceOrigins,
};
use ix_trace_rs::trace;

use super::bare::evaluate_generated_package_protocol_slot_native_frame;
use super::evaluate::{DiagnosticRun, UnavailableRead};
use super::{
    evaluate_protocol_slot_native_frame, BinderCharges, ProtocolSlot, ProtocolSuppliedValue,
    ProtocolSupply, SuppliedValue,
};

const SESSION: SessionLimits = SessionLimits {
    live_occurrences: 4096,
    held: 0,
};
const LIMITS: ScalarLimits = ScalarLimits {
    integer_bits: 100_000,
    decimal_digits: 100_000,
    scale_expansion: 100_000,
    text_input_bytes: 100_000,
    text_scalars: 100_000,
    normalized_scalars: 100_000,
    unit_edges: 100_000,
    value_occurrences: 100_000,
    work_units: 100_000,
    result_units: 100_000,
};

type Raw = (Result<DiagnosticRun, UnavailableRead>, BinderCharges);

pub(super) fn with_fixture(
    run: impl FnOnce(
        &fsl_package::CheckedPackage,
        &BarePackage<'_>,
        &filament_exact::ObjectReference,
        &NodeKey,
        &NodeKey,
        &ProtocolSlot,
        &filament_semantic_value::admission::ObservationAdmission<
            fsl_package::AdmittedProtocolObservation<'_>,
        >,
    ),
) {
    let parser = fsl_cst::ParserContext::new();
    let models = fsl_semantics::model::intake::package_input([include_bytes!(
        "../../../../examples/config-version/model.semantic-ir.json"
    )
    .as_slice()])
    .expect("the actual model fixture reads");
    let text = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        profile p = \"filament.protocol.finite-global/v1\";\n\
        model M = \"example/config-version\";\n\
        function echo using v(item: Reference<M::ConfigVersion>): Reference<M::ConfigVersion> pure { item }\n\
        protocol Frames using p over (c: M::ConfigVersion) on origin {\n\
          capture saved: Reference<M::ConfigVersion> = echo(c);\n\
          role Observer on M::ConfigVersion;\n\
          run sequence Main { check Ready using v { true }; }\n\
          finish End as (finished: Boolean) { true };\n\
        }";
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "native-frame"),
        "native-frame.native",
        text.as_bytes(),
        fsl_cst::Limits::default(),
    )
    .expect("parse the authored fixture");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("the authored forms");
    let admitted = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &models,
        ModelNormalizationLimits::default(),
    )
    .expect("the actual model selection");
    let source = fsl_package::CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "native-frame".to_owned(),
            unit,
            admitted,
            Vec::new(),
        )
        .expect("the actual package assembly")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("the fixture checks"),
    );
    let state = fsl_semantics::model::state::StateModel::new(
        source.graph().model_inputs(),
        source.graph().evaluator_scope().types(),
        &models,
        ModelNormalizationLimits::default(),
    )
    .expect("the actual source model");
    let owner = state
        .object_reference(
            &filament_checked::key::DeclarationKey {
                package: "example/config-version".to_owned(),
                node: "ix://example/config-version/ConfigVersion".to_owned(),
            },
            "c1",
        )
        .expect("the actual declared object identity");
    let population = state
        .populations()
        .into_iter()
        .find(|population| population.key.node == "ix://example/config-version/config_history")
        .expect("the explicitly declared population");
    let population = fsl_semantics::model::key::population_node_key(&population.key)
        .expect("the declared population key");
    let keys = source
        .graph()
        .protocol_node_keys("Frames")
        .expect("native keys");
    let binder = &keys
        .binders
        .iter()
        .find(|binder| binder.name == "c")
        .expect("over binder")
        .node;
    let slot = ProtocolSlot {
        node: keys.clause.clone().expect("actual clause identity"),
        member: "captures".to_owned(),
        index: Some(0),
    };
    let read = fsl_package::read_evaluation_package(
        &source,
        fsl_semantics::library::LibraryName::new("native-frame").expect("library name"),
        &models,
        V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("strictly read this source package's actual emission");
    let identities = read
        .emission()
        .identity_rows(
            read.admitted(),
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("the actual joined identity rows");
    let equality = read
        .emission()
        .equality_witness(
            read.admitted(),
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("the actual emitted equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("the strict package's authentic native supply");
    read.admitted()
        .project_selected_type_declarations(
            bare.identities().expect("the joined native identities"),
            &[],
            equality.source_units(),
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("the actual model declaration projection");
    let identity = fsl_semantics::model::observation::DocumentRef {
        authority: "test".to_owned(),
        identity: "native-frame-state".to_owned(),
    };
    let snapshot = serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "native-frame-state"},
        "observation": "current", "model": {"identity": "example/config-version"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://example/config-version/config_history",
            "complete": true, "objects": [{"key": "c1", "type": "ix://example/config-version/ConfigVersion",
            "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}}]}]
    });
    let snapshots = BTreeMap::from([(
        identity.clone(),
        serde_json::to_vec(&snapshot).expect("snapshot bytes"),
    )]);
    let observation = bare.admit_protocol_observation(
        &filament_checked::model::domain_package::DomainPackageRef {
            identity: "example/config-version".to_owned(),
        },
        &models,
        ModelNormalizationLimits::default(),
        &snapshots,
        &identity,
        fsl_semantics::model::observation::ObservationLimits::default(),
    );
    assert!(
        observation.authority().is_ok(),
        "this actual BarePackage admits the observation: {observation:?}"
    );
    run(
        &source,
        &bare,
        &owner,
        binder,
        &population,
        &slot,
        &observation,
    );
}

fn source_frame(
    source: &fsl_package::CheckedPackage,
    value: Option<Value>,
    origins: ReferenceOrigins,
    unavailable: Option<CatalogCode>,
) -> ProtocolFrame<ReferenceOrigins> {
    let protocol = source.graph().protocol("Frames").expect("Frames");
    let names = &protocol.obligations.captures[0].slot_names;
    let keys = source.graph().protocol_node_keys("Frames").expect("keys");
    let mut frame = Vec::new();
    let mut reference_origins = Vec::new();
    let mut binder_slots = BTreeMap::new();
    let mut unavailable_slots = BTreeMap::new();
    for (index, name) in names.iter().enumerate() {
        assert_eq!(
            name, "c",
            "the actual capture reads only its declared over binder"
        );
        let binder = keys
            .binders
            .iter()
            .find(|binder| binder.name == *name)
            .expect("actual source binder");
        frame.push(value.clone());
        reference_origins.push(origins.clone());
        binder_slots.insert(index, binder.node.clone());
        if let Some(cause) = unavailable {
            unavailable_slots.insert(index, (binder.node.clone(), cause));
        }
    }
    ProtocolFrame {
        frame,
        reference_origins,
        unavailable: unavailable_slots,
        binder_slots,
    }
}

fn source_run(
    source: &fsl_package::CheckedPackage,
    frame: ProtocolFrame<ReferenceOrigins>,
    current: &ObjectEnvironment,
    meter: &mut Meter,
    session: SessionLimits,
) -> Raw {
    let body = &source
        .graph()
        .protocol("Frames")
        .expect("Frames")
        .obligations
        .captures[0]
        .initializer;
    evaluate_protocol_slot_native_frame(source, body, frame, current, meter, session)
        .expect("the native source frame runs")
}

fn assert_original_stop_points(
    source: &fsl_package::CheckedPackage,
    bare: &BarePackage<'_>,
    slot: &ProtocolSlot,
    source_run: &DiagnosticRun,
    package_run: &DiagnosticRun,
) {
    let source_point = source_run
        .2
        .as_ref()
        .expect("the source stop retains its genuine occurrence");
    assert_eq!(
        source
            .graph()
            .occurrence(source_point.node().clone(), source_point.origin()),
        source_run.0.location.as_ref()
    );
    let selected = bare
        .select_protocol_slot(&ProtocolSlotDescriptor::new(
            slot.node.clone(),
            slot.member.clone(),
            slot.index,
        ))
        .expect("actual selected slot");
    let projection = bare
        .project_protocol_slot(&selected)
        .expect("actual admitted projection");
    assert_eq!(
        projection.occurrence(projection.root()),
        package_run.2.as_ref(),
        "the admitted stop retains its own original occurrence"
    );
}

#[trace("FR-226-AC-9", "FR-226-AC-16")]
#[test]
fn native_frame_raw_values_keep_explicit_origins_and_binder_charges() {
    with_fixture(
        |source, bare, owner, binder, population, slot, observation| {
            for seeded in [false, true] {
                let references = if seeded {
                    vec![ReferenceOccurrence {
                        path: Vec::new(),
                        population: population.clone(),
                    }]
                } else {
                    Vec::new()
                };
                let roots = ReferenceOrigins::from_occurrences(references.clone());
                let supply = ProtocolSupply {
                    binders: vec![(
                        binder.clone(),
                        ProtocolSuppliedValue {
                            value: SuppliedValue::Value(Value::Reference(owner.clone())),
                            references,
                        },
                    )],
                    observation: Some(observation),
                };
                let mut source_meter = Meter::new(LIMITS);
                let (source_raw, source_charges) = source_run(
                    source,
                    source_frame(source, Some(Value::Reference(owner.clone())), roots, None),
                    observation
                        .authority()
                        .expect("current authority")
                        .environment(),
                    &mut source_meter,
                    SESSION,
                );
                let mut package_meter = Meter::new(LIMITS);
                let (package_raw, package_charges) =
                    evaluate_generated_package_protocol_slot_native_frame(
                        bare,
                        slot,
                        &supply,
                        &mut package_meter,
                        SESSION,
                    )
                    .expect("native package frame");
                let source_raw = source_raw.expect("source value");
                let package_raw = package_raw.expect("package value");
                for raw in [&source_raw, &package_raw] {
                    assert!(
                        matches!(&raw.0.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Reference(actual))) if actual == owner)
                    );
                    assert_eq!(
                        raw.1.population(),
                        seeded.then_some(population),
                        "equal values and population membership do not mint P"
                    );
                }
                assert!(source_charges.binder(binder).is_some());
                assert!(package_charges.binder(binder).is_some());
                assert_eq!(source_charges.total(), package_charges.total());
                for kind in LimitKind::ALL {
                    assert_eq!(
                        source_meter.consumed(kind),
                        package_meter.consumed(kind),
                        "{kind:?}"
                    );
                }
                let mut ordinary_meter = Meter::new(LIMITS);
                let ordinary = super::bare::evaluate_generated_package_protocol_slot(
                    bare,
                    slot,
                    &supply,
                    &mut ordinary_meter,
                )
                .expect("ordinary package frame");
                let super::ProtocolSlotEvaluation::Evaluated(ordinary, ordinary_charges) = ordinary
                else {
                    panic!("the ordinary slot evaluates");
                };
                assert!(
                    matches!(&ordinary.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Reference(actual))) if actual == owner)
                );
                assert_eq!(ordinary_charges, package_charges);
                for kind in LimitKind::ALL {
                    assert_eq!(ordinary_meter.consumed(kind), package_meter.consumed(kind));
                }
            }
        },
    );
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
#[test]
fn native_frame_raw_stops_retain_actual_cause_point_session_and_charges() {
    with_fixture(|source, bare, owner, binder, _, slot, observation| {
        let supply = ProtocolSupply {
            binders: vec![(
                binder.clone(),
                ProtocolSuppliedValue {
                    value: SuppliedValue::Value(Value::Reference(owner.clone())),
                    references: Vec::new(),
                },
            )],
            observation: Some(observation),
        };
        for (limits, session, expected) in [
            (
                ScalarLimits {
                    work_units: 0,
                    ..LIMITS
                },
                SESSION,
                LimitKind::WorkUnits,
            ),
            (
                LIMITS,
                SessionLimits {
                    live_occurrences: 0,
                    held: 0,
                },
                LimitKind::LiveOccurrences,
            ),
        ] {
            let mut source_meter = Meter::new(limits);
            let (source_raw, source_charges) = source_run(
                source,
                source_frame(
                    source,
                    Some(Value::Reference(owner.clone())),
                    ReferenceOrigins::default(),
                    None,
                ),
                observation
                    .authority()
                    .expect("current authority")
                    .environment(),
                &mut source_meter,
                session,
            );
            let mut package_meter = Meter::new(limits);
            let (package_raw, package_charges) =
                evaluate_generated_package_protocol_slot_native_frame(
                    bare,
                    slot,
                    &supply,
                    &mut package_meter,
                    session,
                )
                .expect("native package stop");
            let source_raw = source_raw.expect("a stop is original Evaluation data");
            let package_raw = package_raw.expect("a stop is original Evaluation data");
            assert_original_stop_points(source, bare, slot, &source_raw, &package_raw);
            let mut records = Vec::new();
            for raw in [&source_raw, &package_raw] {
                let FamilyOutcome::Evaluated(Outcome::Incomplete(record)) = &raw.0.outcome else {
                    panic!("the original native stop is preserved");
                };
                assert_eq!(record.limit_kind, expected);
                assert_eq!(record.limit, 0);
                records.push(record.clone());
            }
            assert_eq!(records[0], records[1]);
            assert_eq!(source_charges.total(), package_charges.total());
            let package_owner = fsl_foundation::budget::DiagnosticBudget::new(
                0,
                limits,
                &filament_exact::Cancel::new(),
            );
            let adapted = super::bare::evaluate_generated_package_protocol_slot_diagnostic(
                bare,
                slot,
                &supply,
                session,
                &package_owner,
            )
            .expect("the existing wrapper delegates");
            assert!(matches!(adapted, DiagnosticEvaluation::Stopped {
                cause: fsl_foundation::budget::DiagnosticStop::KernelAccounting { record, .. }, ..
            } if record == records[1]));
            let source_owner = fsl_foundation::budget::DiagnosticBudget::new(
                0,
                limits,
                &filament_exact::Cancel::new(),
            );
            let body = &source
                .graph()
                .protocol("Frames")
                .expect("Frames")
                .obligations
                .captures[0]
                .initializer;
            let source_adapted = super::evaluate_protocol_slot_diagnostic(
                source,
                body,
                source_frame(
                    source,
                    Some(Value::Reference(owner.clone())),
                    ReferenceOrigins::default(),
                    None,
                ),
                observation
                    .authority()
                    .expect("current authority")
                    .environment(),
                session,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &source_owner,
            )
            .expect("the source diagnostic wrapper delegates");
            assert!(matches!(source_adapted, DiagnosticEvaluation::Stopped {
                cause: fsl_foundation::budget::DiagnosticStop::KernelAccounting { record, .. }, ..
            } if record == records[0]));
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_frame_diagnostic_setup_denial_precedes_body_accounting() {
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticStop};
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable;

    with_fixture(|source, _, reference, _, _, _, observation| {
        let limits = ScalarLimits {
            work_units: 0,
            ..LIMITS
        };
        let cancel = filament_exact::Cancel::new();
        let owner = DiagnosticBudget::new(0, limits, &cancel);
        let body = &source
            .graph()
            .protocol("Frames")
            .expect("Frames")
            .obligations
            .captures[0]
            .initializer;
        let frame = source_frame(
            source,
            Some(Value::Reference(reference.clone())),
            ReferenceOrigins::default(),
            None,
        );
        let extra_slots = body
            .frame_slots(frame.frame.len())
            .saturating_sub(frame.frame.len());
        let setup_bytes = extra_slots * std::mem::size_of::<Option<Value>>()
            + std::mem::size_of::<ClockDeclarationTable>();
        let adapted = super::evaluate_protocol_slot_diagnostic(
            source,
            body,
            frame,
            observation
                .authority()
                .expect("current authority")
                .environment(),
            SESSION,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &owner,
        )
        .expect("setup denial is diagnostic data");
        assert!(matches!(adapted, DiagnosticEvaluation::Stopped {
            cause: DiagnosticStop::Budget(BudgetStop::Limit(stop)),
            location: None,
            locus: None,
        } if stop == LimitExceeded::new(Setting::AnalysisRetainedBytes, 0, setup_bytes as u128)));
        assert_eq!(owner.usage().retained_bytes, 0);
        assert_eq!(owner.usage().work_units, 0);
    });
}

#[trace("FR-226-AC-16", "FR-390-AC-64")]
#[test]
fn native_frame_raw_unavailable_reads_keep_the_exact_binder_cause_and_charge_prefix() {
    with_fixture(|source, bare, _, binder, _, slot, observation| {
        let cause = CatalogCode::new("unavailable_observation", "missing-required-artifact");
        let supply = ProtocolSupply {
            binders: vec![(
                binder.clone(),
                ProtocolSuppliedValue {
                    value: SuppliedValue::Unavailable(cause),
                    references: Vec::new(),
                },
            )],
            observation: Some(observation),
        };
        let mut source_meter = Meter::new(LIMITS);
        let (source_raw, source_charges) = source_run(
            source,
            source_frame(source, None, ReferenceOrigins::default(), Some(cause)),
            observation
                .authority()
                .expect("current authority")
                .environment(),
            &mut source_meter,
            SESSION,
        );
        let mut package_meter = Meter::new(LIMITS);
        let (package_raw, package_charges) = evaluate_generated_package_protocol_slot_native_frame(
            bare,
            slot,
            &supply,
            &mut package_meter,
            SESSION,
        )
        .expect("native unavailable read");
        let source_read = source_raw.expect_err("the checked unavailable binder was read");
        let package_read = package_raw.expect_err("the admitted unavailable binder was read");
        assert!(
            source_read.2.is_some(),
            "the checked read keeps its own location"
        );
        assert!(
            package_read.2.is_none(),
            "the admitted read does not invent a source leaf location"
        );
        for (actual_binder, actual_cause, _, actual_slot) in [source_read, package_read] {
            assert_eq!(actual_slot, 0);
            assert_eq!(&actual_binder, binder);
            assert_eq!(actual_cause, cause);
        }
        assert!(source_charges.binder(binder).is_some());
        assert!(package_charges.binder(binder).is_some());
        assert_eq!(source_charges.total(), package_charges.total());
        assert_eq!(
            source_charges.total(),
            super::protocol_slot::ChargeAmounts::from_meter(&source_meter),
            "the unavailable read retains exactly the native source charge prefix"
        );
        assert_eq!(
            package_charges.total(),
            super::protocol_slot::ChargeAmounts::from_meter(&package_meter),
            "the unavailable read retains exactly the native package charge prefix"
        );
    });
}
