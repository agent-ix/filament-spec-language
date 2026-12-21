// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native protocol-frame results before result adapters discard authority.

use std::collections::BTreeMap;

use crate::context::EvalContext;
use filament_eval::{FamilyOutcome, SessionLimits};
use filament_exact::{Bounds, Cancel, LimitKind, NodeKey, Outcome, Stop, Value, ValueLimits};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::budget::{BudgetStop, DiagnosticStop};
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
use super::native_allocation_tests::test_context;
use super::{
    evaluate_protocol_slot_native_frame, ProtocolSlot, ProtocolSuppliedValue, ProtocolSupply,
    SuppliedValue,
};

const SESSION: SessionLimits = SessionLimits {
    live_occurrences: 4096,
    held: 0,
    held_frames: 0,
};
const LIMITS: ValueLimits = ValueLimits {
    integer_bits: 100_000,
    decimal_digits: 100_000,
    scale_expansion: 100_000,
    text_input_bytes: 100_000,
    text_scalars: 100_000,
    normalized_scalars: 100_000,
    unit_edges: 100_000,
    value_occurrences: 100_000,
};

type Raw = Result<DiagnosticRun, UnavailableRead>;

fn bounds() -> Bounds {
    Bounds::new(LIMITS, Cancel::new())
}

/// The kernel stop an evaluation stopped with.
fn stop_of(raw: &DiagnosticRun) -> &Stop {
    let FamilyOutcome::Evaluated(Outcome::Stopped(stop)) = &raw.0.outcome else {
        panic!("the original native stop is preserved: {:?}", raw.0.outcome);
    };
    stop
}

/// Whether `diagnostic` is the diagnostic form of the kernel `stop`.
fn is_diagnostic_of(stop: &Stop, diagnostic: &DiagnosticStop) -> bool {
    match (stop, diagnostic) {
        (Stop::Cancelled { cause }, DiagnosticStop::Budget(BudgetStop::Cancelled(observed))) => {
            cause == observed
        }
        (stop, DiagnosticStop::Budget(BudgetStop::Kernel(observed))) => stop == observed,
        _ => false,
    }
}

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
    let (fixture_bounds, fixture_storage) = crate::test_support::context();
    let models = fsl_model_intake::package_input(
        [include_bytes!("../../../../examples/config-version/model.semantic-ir.json").as_slice()],
        &fixture_bounds,
        &fixture_storage,
    )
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
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("parse the authored fixture");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("the authored forms");
    let admitted = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &models,
        ModelNormalizationLimits::default(),
        &fixture_bounds,
        &fixture_storage,
    )
    .expect("the actual model selection");
    let source = fsl_package::CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "native-frame".to_owned(),
            unit,
            admitted,
            Vec::new(),
            &fixture_bounds,
            &fixture_storage,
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
        source.model_inputs(),
        crate::test_support::built(
            source
                .checked()
                .scope()
                .types()
                .checked_copy(&fixture_bounds, &fixture_storage),
        ),
        &models,
        ModelNormalizationLimits::default(),
        &fixture_bounds,
        &fixture_storage,
    )
    .expect("the actual source model");
    let owner = state
        .object_reference(
            &filament_checked::key::DeclarationKey {
                package: "example/config-version".to_owned(),
                node: "ix://example/config-version/ConfigVersion".to_owned(),
            },
            "c1",
            &fixture_bounds,
            &fixture_storage,
        )
        .expect("the actual declared object identity");
    let population = state
        .populations()
        .into_iter()
        .find(|population| population.key.node == "ix://example/config-version/config_history")
        .expect("the explicitly declared population");
    let population = fsl_semantics::model::key::population_node_key(
        &population.key,
        &fixture_bounds,
        &fixture_storage,
    )
    .expect("the declared population key");
    let keys = source
        .checked()
        .protocol_node_keys("Frames")
        .expect("native keys");
    let binder = &keys
        .binders()
        .iter()
        .find(|binder| binder.name() == "c")
        .expect("over binder")
        .node();
    let slot = ProtocolSlot {
        node: keys.clause().cloned().expect("actual clause identity"),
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
    let identities = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("the actual joined identity rows");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("the actual emitted equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
        )
        .expect("the strict package's authentic native supply");
    read.admitted()
        .project_selected_type_declarations(
            bare.identities().expect("the joined native identities"),
            &[],
            equality.source_units(),
            &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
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
    let observation = bare
        .admit_protocol_observation(
            &filament_checked::model::domain_package::DomainPackageRef {
                identity: "example/config-version".to_owned(),
            },
            fsl_package_read::ModelDocuments {
                packages: &models,
                limits: ModelNormalizationLimits::default(),
            },
            fsl_package_read::SnapshotProvision {
                snapshots: &snapshots,
                selected: &identity,
                limits: fsl_semantics::model::observation::ObservationLimits::default(),
            },
            &fixture_bounds,
            &fixture_storage,
        )
        .expect("the fixture observation admits under roomy bounds");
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
    let protocol = source.checked().protocol("Frames").expect("Frames");
    let names = &protocol.obligations().captures()[0].slot_names();
    let keys = source.checked().protocol_node_keys("Frames").expect("keys");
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
            .binders()
            .iter()
            .find(|binder| binder.name() == *name)
            .expect("actual source binder");
        frame.push(value.as_ref().map(crate::test_support::copy));
        reference_origins.push(origins.clone());
        binder_slots.insert(index, binder.node().clone());
        if let Some(cause) = unavailable {
            unavailable_slots.insert(index, (binder.node().clone(), cause));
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
    ctx: &mut EvalContext<'_>,
    session: SessionLimits,
) -> Raw {
    let body = &source
        .checked()
        .protocol("Frames")
        .expect("Frames")
        .obligations()
        .captures()[0]
        .initializer();
    evaluate_protocol_slot_native_frame(source, body, frame, current, ctx, session)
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
            .checked()
            .occurrences()
            .resolve(&source_point.node().clone(), source_point.origin()),
        source_run.0.location.as_ref()
    );
    let (fixture_bounds, fixture_storage) = crate::test_support::context();
    let selected = bare
        .select_protocol_slot(
            &ProtocolSlotDescriptor::new(slot.node.clone(), slot.member.clone(), slot.index),
            &fixture_bounds,
            &fixture_storage,
        )
        .expect("actual selected slot");
    let projection = bare
        .project_protocol_slot(&selected, &fixture_bounds, &fixture_storage)
        .expect("actual admitted projection");
    assert_eq!(
        projection.occurrence(projection.root()),
        package_run.2.as_ref(),
        "the admitted stop retains its own original occurrence"
    );
}

#[trace("FR-226-AC-9", "FR-226-AC-16")]
#[test]
fn native_frame_raw_values_keep_explicit_origins() {
    with_fixture(
        |source, bare, owner, binder, population, slot, observation| {
            let bounds = bounds();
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
                let mut source_ctx = test_context(&bounds);
                let source_raw = source_run(
                    source,
                    source_frame(source, Some(Value::Reference(owner.clone())), roots, None),
                    observation
                        .authority()
                        .expect("current authority")
                        .environment(),
                    &mut source_ctx,
                    SESSION,
                );
                let mut package_ctx = test_context(&bounds);
                let package_raw = evaluate_generated_package_protocol_slot_native_frame(
                    bare,
                    slot,
                    &supply,
                    &mut package_ctx,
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
                let mut ordinary_ctx = test_context(&bounds);
                let ordinary = super::bare::evaluate_generated_package_protocol_slot(
                    bare,
                    slot,
                    &supply,
                    &mut ordinary_ctx,
                )
                .expect("ordinary package frame");
                let super::ProtocolSlotEvaluation::Evaluated(ordinary) = ordinary else {
                    panic!("the ordinary slot evaluates");
                };
                assert!(
                    matches!(&ordinary.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Reference(actual))) if actual == owner)
                );
            }
        },
    );
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
#[test]
fn native_frame_raw_stops_retain_actual_cause_point_and_session() {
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
        let bounds = bounds();
        let session = SessionLimits {
            live_occurrences: 0,
            held: 0,
            held_frames: 0,
        };
        let mut source_ctx = test_context(&bounds);
        let source_raw = source_run(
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
            &mut source_ctx,
            session,
        );
        let mut package_ctx = test_context(&bounds);
        let package_raw = evaluate_generated_package_protocol_slot_native_frame(
            bare,
            slot,
            &supply,
            &mut package_ctx,
            session,
        )
        .expect("native package stop");
        let source_raw = source_raw.expect("a stop is original Evaluation data");
        let package_raw = package_raw.expect("a stop is original Evaluation data");
        assert_original_stop_points(source, bare, slot, &source_raw, &package_raw);
        let package_stop = stop_of(&package_raw);
        for stop in [stop_of(&source_raw), package_stop] {
            let Stop::ValueLimit { limit, bound, .. } = stop else {
                panic!("the live-occurrence limit stops the frame: {stop:?}");
            };
            assert_eq!(*limit, LimitKind::LiveOccurrences);
            assert_eq!(*bound, 0);
        }
        assert_eq!(stop_of(&source_raw), package_stop);

        let cancel = Cancel::new();
        // The owner's grant also holds the admitted arguments, so it is roomy:
        // the session's live-occurrence limit is what stops this frame.
        let package_owner = fsl_foundation::budget::DiagnosticBudget::new(100_000, LIMITS, &cancel);
        let adapted = super::bare::evaluate_generated_package_protocol_slot_diagnostic(
            bare,
            slot,
            &supply,
            session,
            &package_owner,
        )
        .expect("the existing wrapper delegates");
        assert!(
            matches!(adapted, DiagnosticEvaluation::Stopped { cause, .. }
            if is_diagnostic_of(package_stop, &cause))
        );
        let source_adapted = super::diagnostic::evaluation(Ok(source_raw), &source_ctx);
        assert!(
            matches!(source_adapted, DiagnosticEvaluation::Stopped { cause, .. }
            if is_diagnostic_of(package_stop, &cause))
        );
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_frame_diagnostic_setup_denial_precedes_body_accounting() {
    use fsl_foundation::budget::DiagnosticBudget;
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable;

    with_fixture(|source, _, reference, _, _, _, observation| {
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(0, LIMITS, &cancel);
        let body = &source
            .checked()
            .protocol("Frames")
            .expect("Frames")
            .obligations()
            .captures()[0]
            .initializer();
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
        let ctx_bounds = bounds();
        let mut ctx = test_context(&ctx_bounds);
        let adapted = super::evaluate_protocol_slot_diagnostic(
            source,
            body,
            frame,
            observation
                .authority()
                .expect("current authority")
                .environment(),
            (
                &mut ctx,
                SESSION,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            ),
            &owner,
        )
        .expect("setup denial is diagnostic data");
        assert!(matches!(adapted, DiagnosticEvaluation::Stopped {
            cause: DiagnosticStop::Budget(BudgetStop::Limit(stop)),
            location: None,
            locus: None,
        } if stop == LimitExceeded::new(Setting::AnalysisRetainedBytes, 0, setup_bytes as u128)));
        assert_eq!(owner.usage().retained_bytes, 0);
    });
}

#[trace("FR-226-AC-16", "FR-390-AC-64")]
#[test]
fn native_frame_raw_unavailable_reads_keep_the_exact_binder_cause() {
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
        let bounds = bounds();
        let mut source_ctx = test_context(&bounds);
        let source_raw = source_run(
            source,
            source_frame(source, None, ReferenceOrigins::default(), Some(cause)),
            observation
                .authority()
                .expect("current authority")
                .environment(),
            &mut source_ctx,
            SESSION,
        );
        let mut package_ctx = test_context(&bounds);
        let package_raw = evaluate_generated_package_protocol_slot_native_frame(
            bare,
            slot,
            &supply,
            &mut package_ctx,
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
    });
}
