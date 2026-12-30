// SPDX-License-Identifier: AGPL-3.0-or-later
//! Named timed clauses preserve source results from bytes.

use fsl_replay_base::test_support::{fixture_bounds, fixture_origin, fixture_storage, prelude::*};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, package_selection_named, request_over, Workspace, HANDOFF,
};

const DENSE: &str = "dimension Time;\nunit ms : Time = rational(1, 1);\ntime M dense unit ms;\n";

fn copied_occurrence(
    occurrence: &filament_semantic_value::provenance::OccurrenceKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> filament_semantic_value::provenance::OccurrenceKey {
    let role = filament_exact::Role::construct(
        occurrence.origin().role().as_str().to_owned(),
        bounds,
        storage,
    )
    .expect("fixture occurrence role copies within bounds");
    let origin =
        filament_exact::Origin::construct(role, occurrence.origin().ordinal(), bounds, storage)
            .expect("fixture occurrence origin copies within bounds");
    filament_semantic_value::provenance::OccurrenceKey::new(
        fsl_foundation::node_wire::node_key_from_view(occurrence.node().view(), bounds, storage)
            .expect("fixture occurrence node copies within bounds"),
        origin,
    )
}

#[trace("FR-1051-AC-43")]
#[test]
fn named_time_lock_certificate_is_equal_and_checked_under_each_owner() {
    use filament_exact::Cancel;
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_analyze::zone_check::{
        check_timed_model, ZoneCheckItem, ZoneCheckLimits, ZoneCheckOutcome, ZoneCheckRequest,
    };
    use fsl_eval::simulation::model::{
        ModelSimulationRequest, ModelSystem, PackageModelInput, PreparedTimedSource, TimedSystem,
        DEFAULT_MAX_CLOCKS,
    };
    use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
    use fsl_replay::{
        CertifiedItem, StoredZoneCertificate, ZoneCertificateRequest, ZoneCertificateVerdict,
    };
    use fsl_route::deadlock::{ItemObligation, ObligationKind};
    use fsl_route::reductions::{ObligationReductions, Reductions};
    use std::cell::Cell;
    use std::sync::Arc;

    let world = crate::timed_world::world(&crate::timed_world::document(&["x"], &[]), "", DENSE);
    let source = world.request();
    let emission = fsl_package::original_source_operation(&world.package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest::new(EmitLimits::fixture()))
        })
        .expect("emit");
    let bytes = emission.package().bytes();
    let admitted =
        fsl_package::admit_checked_package(bytes, source.packages, V2ReadLimits::fixture())
            .expect("strict package admission");
    let identities =
        fsl_package::identity_rows(&emission, &admitted, fixture_bounds(), fixture_storage())
            .expect("identities");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, fixture_bounds(), fixture_storage())
            .expect("equality");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = V2ReadLimits::fixture().execution_resources(witness_bounds.cancel());
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("original admitted witnesses");
    let cancel = Cancel::new();
    let prepared = PackageModelInput::of_item_inputs_cancellable(
        &bare,
        None,
        &[],
        source.packages,
        source.limits.normalization,
        witness_bounds,
        &witness_storage,
    )
    .expect("original dense package tables");
    let prepared = prepared.with_reference_budget(
        std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
            witness_bounds,
            &witness_storage,
        )),
        IdentityLimits::default(),
    );
    let PreparedTimedSource::Available(package_clock) = prepared
        .prepared_timed_source(
            crate::timed_world::PACKAGE,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("funded selection")
    else {
        panic!("the selected admitted model is timed");
    };
    let mut package = source.clone();
    package.input = prepared.input();
    let obligation = ItemObligation {
        subject: Value::Null,
        kind: ObligationKind::TimeLockFreedom,
        reductions: ObligationReductions::default(),
    };
    let prove = |simulation: &ModelSimulationRequest<'_>, alias: &str| {
        let system = ModelSystem::new(
            simulation.clone(),
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
        )
        .expect("model");
        let timed = TimedSystem::with_max_clocks(
            &system,
            alias,
            DEFAULT_MAX_CLOCKS,
            &crate::route::TestRoot::new().exec(),
        )
        .expect("timed model");
        let ZoneCheckOutcome::Holds { certificate, .. } = check_timed_model(
            ZoneCheckRequest {
                subject: &timed,
                item: ZoneCheckItem::TimeLockFreedom,
                obligation: obligation.clone(),
                limits: ZoneCheckLimits::default(),
                reductions: &Reductions::default(),
            },
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
        )
        .expect("EN-6 time-lock result") else {
            panic!("expected a time-lock-freedom certificate");
        };
        certificate
    };
    let check = |simulation: &ModelSimulationRequest<'_>,
                 alias: &str,
                 stored: &StoredZoneCertificate<ItemObligation<Value>>| {
        fsl_replay::check_zone_certificate(
            ZoneCertificateRequest {
                identity: IdentityLimits::default(),
                subject: fsl_replay::checked_subject(simulation, Vec::new())
                    .expect("original checked owner"),
                package_provision: Ok(None),
                model: alias,
                max_clocks: DEFAULT_MAX_CLOCKS,
                item: CertifiedItem::TimeLockFreedom,
            },
            &obligation,
            &fsl_replay::read_stored_certificate(stored, &crate::route::TestRoot::new().exec())
                .expect("certificate form"),
            fsl_replay::CertificateCheckLimits::default(),
            &mut crate::route::TestRoot::new().exec(),
        )
    };
    let source_certificate = prove(&source, "M");
    let package_certificate = prove(&package, package_clock.model());
    assert_eq!(
        source_certificate.obligation,
        package_certificate.obligation
    );
    assert_eq!(source_certificate.scale, package_certificate.scale);
    assert_eq!(source_certificate.lu_bounds, package_certificate.lu_bounds);
    assert_eq!(source_certificate.nodes, package_certificate.nodes);
    assert_eq!(
        source_certificate.edges.len(),
        package_certificate.edges.len()
    );
    for (left, right) in source_certificate
        .edges
        .iter()
        .zip(&package_certificate.edges)
    {
        assert_eq!(
            (
                left.from,
                left.to,
                &left.transition,
                &left.task_transition,
                left.part,
                &left.silent
            ),
            (
                right.from,
                right.to,
                &right.transition,
                &right.task_transition,
                right.part,
                &right.silent
            )
        );
        assert!(left.horizon.is_none() && right.horizon.is_none());
    }
    assert_eq!(source_certificate.initials, package_certificate.initials);
    assert_eq!(
        source_certificate.components,
        package_certificate.components
    );
    assert_eq!(source_certificate.non_zeno, package_certificate.non_zeno);
    assert_eq!(
        source_certificate.divergence,
        package_certificate.divergence
    );
    assert_eq!(source_certificate.admitted, package_certificate.admitted);
    assert_eq!(
        source_certificate.state_graph,
        package_certificate.state_graph
    );
    assert_eq!(
        source_certificate.refinement,
        package_certificate.refinement
    );
    assert_eq!(
        source_certificate.task_product,
        package_certificate.task_product
    );
    assert!(source_certificate.divergence.is_some());
    assert!(matches!(
        check(&source, "M", &source_certificate),
        Ok(ZoneCertificateVerdict::Accepted)
    ));
    assert!(matches!(
        check(&package, package_clock.model(), &package_certificate),
        Ok(ZoneCertificateVerdict::Accepted)
    ));
    let mut wrong = *package_certificate;
    wrong.obligation.kind = ObligationKind::DeadlockFreedom;
    assert!(!matches!(
        check(&package, package_clock.model(), &wrong),
        Ok(ZoneCertificateVerdict::Accepted)
    ));

    use fsl_analyze::analyze::document::{
        with_admitted_package_analyze, ItemKindSelection, ItemSelection, PackageRun,
        SubjectSelection, TemporalSelection,
    };
    use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply, Engines};
    use fsl_package::input_preparation::InputPreparationStop;
    let identity_bytes = identities
        .to_bytes(&admitted, fixture_bounds(), fixture_storage())
        .expect("identity bytes");
    let equality_bytes = equality
        .to_bytes(&admitted, fixture_bounds(), fixture_storage())
        .expect("equality bytes");
    let catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let engines = Engines::fsl().expect("native engines");
    let items = [ItemSelection {
        claim: Some(crate::timed_world::PACKAGE.to_owned()),
        temporal: Some(TemporalSelection {
            item_kind: Some(ItemKindSelection::TimeLockFreedom),
            ..TemporalSelection::default()
        }),
        ..ItemSelection::default()
    }];
    let visits = Cell::new(0);
    with_admitted_package_analyze(
        PackageRun {
            package: &bare,
            package_bytes: bytes,
            supply: fsl_replay::HandoffSupply {
                dependencies: &[],
                identities: &identity_bytes,
                equality: Some(&equality_bytes),
                definition_catalog: &catalog,
            },
            subject: SubjectSelection::default_over(source.snapshots),
            binding: fsl_analyze::analyze::subject_binding(&source),
            items: Some(&items),
            engines: &engines,
            limits: AnalyzeLimits::published(DeadlineSupply::Unbounded),
            certification: fsl_replay::CertificationPolicy::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: None,
            source_observation: None,
        },
        &mut crate::analyze_cli_support::Fr290,
        &cancel,
        |_| visits.set(visits.get() + 1),
    )
    .expect("funded package admission");
    assert_eq!(visits.get(), 1);
    let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 0);
    let Err(fsl_eval::simulation::model::PendingPackageForm::Preparation(stop)) =
        prepared.prepared_timed_source(crate::timed_world::PACKAGE, fixture_bounds(), &storage)
    else {
        panic!("the selected timed input must preserve its actual storage stop");
    };
    assert!(matches!(
        stop.stop(),
        Some(InputPreparationStop::Physical(
            filament_exact::PhysicalStop::WorkspaceLimit { bound: 0, .. }
        ))
    ));
}

fn unit(formula: &str) -> String {
    crate::timed_world::unit_text(
        crate::timed_world::PACKAGE,
        "profile tt = \"filament.temporal.timed/v1\";\n",
        &format!(
            "{DENSE}temporal Claim using tt over (c: M::Call) clock \"model-time\" on origin {{ {formula} }}\n"
        ),
    )
}

#[trace("FR-626-AC-3")]
#[test]
fn an_unread_timed_model_cannot_route_an_untimed_subject() {
    let ws = Workspace::new("package-time-lock-untimed-subject");
    let untimed = crate::counter::PACKAGE;
    let timed = crate::timed_world::PACKAGE;
    let unit =
        crate::timed_world::unit_text(timed, "", &format!("model N = \"{untimed}\";\n{DENSE}"));
    ws.write("untimed.json", &crate::counter::document(false));
    let mut models = crate::analyze_cli_support::request_members(None)["models"].clone();
    models.as_array_mut().expect("models").push(json!({
        "format": "semantic-ir/2.0.0",
        "source": {"file": "untimed.json", "authority": "test", "identity": "untimed-counter",
            "document": "UntimedCounter", "formal_revision": 1}
    }));
    let selection = |claim| json!({"claim": claim, "temporal": {"item_kind": "time-lock-freedom"}});
    let source_path = request_over(
        &ws,
        &unit,
        &crate::timed_world::document(&["x"], &[]),
        &[crate::analyze_cli_support::counter_snapshot(&[("c", 0)])],
        json!({"models": models, "items": [selection(untimed), selection(timed)]}),
    );
    let source = analyze(&source_path);
    let request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("source request JSON");
    let (mut members, _) = package_selection_named(&ws, &request["request"], "analyze-unit");
    std::fs::remove_file(ws.path("program.fsl")).expect("remove the authored unit");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove handoff sources");
    let package_run = |members: &Value| {
        analyze(
            &ws.write(
                "package-analyze.json",
                json!({"format": "native-analyze/1", "request": members})
                    .to_string()
                    .as_bytes(),
            ),
        )
    };
    let package = package_run(&members);
    assert_eq!(source.exit, 20, "{}", source.document());
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(package.document()["items"], source.document()["items"]);
    for index in 0..2 {
        let item = package.item(index);
        assert_eq!(
            item["record"]["diagnostic"]["cause"], "inapplicable-kind",
            "{item}"
        );
        assert!(item["request"].is_null(), "{item}");
    }

    members["items"] = json!([selection("N")]);
    let alias = package_run(&members).item(0);
    assert_eq!(
        alias["record"]["diagnostic"]["cause"], "model-alias",
        "{alias}"
    );
    assert!(alias["request"].is_null(), "{alias}");
}

#[trace("FR-234-AC-1", "FR-940-AC-6", "FR-245-AC-1", "FR-1051-AC-4")]
#[trace("FSpec-FR-322-AC-666")]
#[test]
fn package_model_clause_retains_timed_binding_and_classification() {
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_package::{AnalysisView, BarePackage, BareSupply, EmitLimits, V2ReadLimits};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    for formula in [
        "always holds(c.phase = 0)",
        "always holds(c.phase = 1)",
        "eventually[0 ms, 1 ms] holds(c.phase = 0)",
        "eventually[1 ms, 1 ms] holds(c.phase = 0)",
        "always eventually holds(c.phase = 0)",
    ] {
        let world = crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[]),
            "profile tt = \"filament.temporal.timed/v1\";\n",
            &format!("{DENSE}temporal Claim using tt over (c: M::Call) clock \"model-time\" on origin {{ {formula} }}\n"),
        );
        let request = world.request();
        let emission = fsl_package::original_source_operation(&world.package)
            .and_then(|mut operation| {
                operation.emit(&fsl_package::EmitRequest::new(EmitLimits::fixture()))
            })
            .expect("emit");
        let admitted = fsl_package::admit_checked_package(
            emission.package().bytes(),
            request.packages,
            V2ReadLimits::fixture(),
        )
        .expect("admit producer bytes");
        let identities =
            fsl_package::identity_rows(&emission, &admitted, fixture_bounds(), fixture_storage())
                .expect("identities");
        let equality = fsl_package::equality_witness(
            &emission,
            &admitted,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("equality");
        let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
        let (_, witness_storage) =
            V2ReadLimits::fixture().execution_resources(witness_bounds.cancel());
        let bare = BarePackage::new(&admitted)
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                witness_bounds,
                &witness_storage,
            )
            .expect("authentic supply");
        let input = PackageModelInput::of_bounded(
            &bare,
            request.packages,
            ModelNormalizationLimits::default(),
            witness_bounds,
            &witness_storage,
        )
        .expect("input")
        .with_reference_budget(
            std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
                witness_bounds,
                &witness_storage,
            )),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        let selected = bare.claim_name("Claim").expect("clause");
        let claim = filament_semantic_value::provenance::OccurrenceKey::new(
            bare.node_key(&selected.declaration, fixture_bounds(), fixture_storage())
                .expect("key fits")
                .expect("key"),
            fixture_origin("claim", selected.occurrence.ordinal),
        );
        let (package, package_facts) = input
            .temporal_clause_with_source(&claim, 1000, fixture_bounds(), fixture_storage())
            .expect("model clause");
        let unfunded = PackageModelInput::of_bounded(
            &bare,
            request.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the same genuine admitted payload");
        let timed_form =
            unfunded.temporal_clause_with_source(&claim, 1000, fixture_bounds(), fixture_storage());
        assert!(
            matches!(
                &timed_form,
                Err(fsl_eval::simulation::model::PendingClauseForm::ReferenceExecutionUnavailable)
            ),
            "timed model-class admission requires the original bounded reference execution before reading interval provenance: {timed_form:?}"
        );
        let run_form = unfunded.temporal_run_clause_with_source(
            &claim,
            1000,
            fixture_bounds(),
            fixture_storage(),
        );
        assert!(
            run_form.is_ok(),
            "the existing trace-run form keeps its distinct legacy contract: {run_form:?}"
        );
        let source = world.package.checked().temporal_clauses()[0].clause();
        let source_facts = &world.package.checker_record().temporal_clause_facts()[0];
        assert!(source_facts.time_binding().is_some());
        assert!(package_facts.timed());
        let source_binding = source_facts.time_binding().expect("source binding");
        let package_binding = package_facts.time_binding().expect("package binding");
        assert_eq!(
            package_binding.source(),
            source_binding.source(),
            "{formula}"
        );
        assert_eq!(package_binding.unit(), source_binding.unit(), "{formula}");
        let filament_exact::ValueType::Reference(object) = &package.over().1 else {
            panic!("the timed clause has a model subject");
        };
        let selected: Vec<_> = input
            .input()
            .time_sources
            .iter()
            .filter(|time| {
                input
                    .refinement_model()
                    .direct_dense_model_context(
                        time.model_node(),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .expect("the selected root key fits")
                    .as_ref()
                    == Some(object)
            })
            .collect();
        assert_eq!(selected.len(), 1, "one authenticated declaring model");
        assert_eq!(package_binding.model(), selected[0].model());
        assert_eq!(
            package_facts.binding_unit(),
            source_facts.binding_unit(),
            "{formula}"
        );
        assert_eq!(package.timed_form(), source.timed_form(), "{formula}");
        for operator in source_facts.operators() {
            assert_eq!(
                fsl_semantics::source::timed_interval_key(
                    &package,
                    &package_facts,
                    operator.node,
                    fixture_bounds(),
                    fixture_storage()
                ),
                fsl_semantics::source::timed_interval_key(
                    source,
                    source_facts,
                    operator.node,
                    fixture_bounds(),
                    fixture_storage()
                )
            );
        }
        assert_eq!(
            package_facts.unsupported_punctual(),
            source_facts.unsupported_punctual(),
            "{formula}"
        );
        if formula == "always holds(c.phase = 1)" {
            use fsl_analyze::analyze::{
                AnalyzeLimits, ClauseExplorationLimits, DeadlineSupply, PackageClauseSubject,
            };
            use fsl_analyze::zone_check::{
                check_timed_model, ZoneCheckItem, ZoneCheckLimits, ZoneCheckOutcome,
                ZoneCheckRequest,
            };
            use fsl_eval::simulation::model::{ModelSystem, TimedSystem};
            use fsl_route::deadlock::{ItemObligation, ObligationKind};
            use fsl_route::reductions::{ObligationReductions, Reductions};
            let mut simulation = request.clone();
            simulation.input = input.input();
            let system = ModelSystem::new(
                simulation.clone(),
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("package system");
            let timed = TimedSystem::new(
                &system,
                &package_binding.model(),
                &crate::route::TestRoot::new().exec(),
            )
            .expect("timed subject");
            let letters = system
                .package_clause_letters(
                    &package,
                    claim.node(),
                    &crate::route::TestRoot::new().exec(),
                )
                .expect("package letters");
            let cancel = filament_exact::Cancel::new();
            let outcome = check_timed_model(
                ZoneCheckRequest {
                    subject: &timed,
                    item: ZoneCheckItem::Clause {
                        clause: &package,
                        letters: &letters,
                    },
                    obligation: ItemObligation {
                        subject: (),
                        kind: ObligationKind::Authored(copied_occurrence(
                            &claim,
                            fixture_bounds(),
                            fixture_storage(),
                        )),
                        reductions: ObligationReductions::default(),
                    },
                    limits: ZoneCheckLimits::default(),
                    reductions: &Reductions::default(),
                },
                &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
            )
            .expect("zone search");
            let ZoneCheckOutcome::Violated { counterexample, .. } = outcome else {
                panic!("expected a genuine counterexample");
            };
            let identity_bytes = identities
                .to_bytes(&admitted, fixture_bounds(), fixture_storage())
                .expect("identity bytes");
            let equality_bytes = equality
                .to_bytes(&admitted, fixture_bounds(), fixture_storage())
                .expect("equality bytes");
            let catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
            let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
            limits.subject.emit = request.limits.emit;
            let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&limits);
            let subject = PackageClauseSubject::new(
                &input,
                emission.package().bytes(),
                fsl_replay::HandoffSupply {
                    dependencies: &[],
                    identities: &identity_bytes,
                    equality: Some(&equality_bytes),
                    definition_catalog: &catalog,
                },
                fsl_analyze::analyze::subject_binding(&simulation),
                limits,
                &claim,
                ClauseExplorationLimits::default(),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("package subject");
            assert!(matches!(
                subject
                    .replay_counterexample(&counterexample, &cancel, &mut output_owner)
                    .expect("native timed package replay")
                    .settlement(),
                fsl_replay::ModelTraceObservation::Reproduced {
                    value: fsl_replay::ModelTraceValue::Truth(false),
                    ..
                }
            ));
            let mut altered = *counterexample;
            altered.final_delay = Some(fsl_replay_base::test_support::fixture_rational(0, 1));
            let Err(fsl_replay::ReplayRefusal::ModelTrace(refusal)) =
                subject.replay_counterexample(&altered, &cancel, &mut output_owner)
            else {
                panic!("a formula witness cannot carry a final delay");
            };
            assert!(matches!(
                *refusal,
                fsl_replay::ModelTraceRefusal::StrayFinalDelay
            ));
        }
        if formula == "always holds(c.phase = 0)" {
            use filament_checked::model::temporal::TemporalProfile;
            use fsl_semantics::source::PackageClauseRefusal;
            let canonical_form = || {
                bare.temporal_clause_run_form(&claim, fixture_bounds(), fixture_storage())
                    .expect("canonical form")
            };
            let binding = || {
                let source = source_facts.time_binding().expect("binding");
                assert!(matches!(
                    source.source(),
                    filament_checked::model::temporal::TimeSourceKind::Dense
                ));
                fsl_semantics::source::model_time_binding(
                    source.model().to_owned(),
                    filament_checked::model::temporal::TimeSourceKind::Dense,
                    source.unit().to_owned(),
                )
            };
            let mut form = canonical_form();
            form.clock = "wrong-clock".to_owned();
            assert!(matches!(
                fsl_semantics::source::package_model_time_clause(
                    form,
                    input.input().types,
                    1000,
                    binding(),
                    fixture_bounds(),
                    fixture_storage(),
                ),
                Err(PackageClauseRefusal::ClockBinding)
            ));
            let mut form = canonical_form();
            form.clock = "model-steps".to_owned();
            form.profile = TemporalProfile::InfiniteTrace;
            assert!(matches!(
                fsl_semantics::source::package_model_time_clause(
                    form,
                    input.input().types,
                    1000,
                    binding(),
                    fixture_bounds(),
                    fixture_storage(),
                ),
                Err(PackageClauseRefusal::Profile(
                    TemporalProfile::InfiniteTrace
                ))
            ));
            let mut form = canonical_form();
            form.clock = "model-steps".to_owned();
            form.profile = TemporalProfile::InfiniteTrace;
            let (untimed, untimed_facts) = fsl_semantics::source::package_clause(
                form,
                input.input().types,
                1000,
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("ordinary untimed form");
            assert!(!untimed_facts.timed());
            assert!(untimed_facts.time_binding().is_none());
            assert!(untimed.timed_form().is_none());
            let (_, run_facts) = input
                .temporal_run_clause_with_source(&claim, 1000, fixture_bounds(), fixture_storage())
                .expect("existing trace form");
            assert!(!run_facts.timed());
            assert!(run_facts.time_binding().is_none());

            use fsl_analyze::zone_check::{
                check_timed_model, ZoneCheckItem, ZoneCheckLimits, ZoneCheckOutcome,
                ZoneCheckRequest,
            };
            use fsl_eval::simulation::model::{ModelSystem, TimedSystem, DEFAULT_MAX_CLOCKS};
            use fsl_route::deadlock::{ItemObligation, ObligationKind};
            use fsl_route::reductions::ObligationReductions;
            let mut simulation = request.clone();
            simulation.input = input.input();
            let system = ModelSystem::new(
                simulation.clone(),
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("package system");
            let timed = TimedSystem::new(
                &system,
                &package_binding.model(),
                &crate::route::TestRoot::new().exec(),
            )
            .expect("timed subject");
            let letters = system
                .package_clause_letters(
                    &package,
                    claim.node(),
                    &crate::route::TestRoot::new().exec(),
                )
                .expect("package letters");
            let obligation = ItemObligation {
                subject: (),
                kind: ObligationKind::Authored(copied_occurrence(
                    &claim,
                    fixture_bounds(),
                    fixture_storage(),
                )),
                reductions: ObligationReductions::default(),
            };
            let outcome = check_timed_model(
                ZoneCheckRequest {
                    subject: &timed,
                    item: ZoneCheckItem::Clause {
                        clause: &package,
                        letters: &letters,
                    },
                    obligation: obligation.clone(),
                    limits: ZoneCheckLimits::default(),
                    reductions: &fsl_route::reductions::Reductions::default(),
                },
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("zone search");
            let ZoneCheckOutcome::Holds { certificate, .. } = outcome else {
                panic!("expected a genuine proof");
            };
            let check_limits = fsl_replay::CertificateCheckLimits::default();
            let check =
                |claim, certificate: &fsl_replay::StoredZoneCertificate<ItemObligation<()>>| {
                    fsl_replay::check_zone_certificate(
                        fsl_replay::ZoneCertificateRequest {
                            subject: fsl_replay::checked_subject(&simulation, Vec::new())
                                .expect("checked package owner"),
                            package_provision: Ok(None),
                            identity: system.identity_limits(),
                            model: &package_binding.model(),
                            max_clocks: DEFAULT_MAX_CLOCKS,
                            item: fsl_replay::CertifiedItem::Clause { claim },
                        },
                        &certificate.obligation,
                        &fsl_replay::read_stored_certificate(
                            &certificate,
                            &crate::route::TestRoot::new().exec(),
                        )
                        .expect("a matrix"),
                        check_limits,
                        &mut crate::route::TestRoot::new().exec(),
                    )
                };
            assert!(matches!(
                check(
                    copied_occurrence(&claim, fixture_bounds(), fixture_storage()),
                    &certificate,
                ),
                Ok(fsl_replay::ZoneCertificateVerdict::Accepted)
            ));
            let foreign = filament_semantic_value::provenance::OccurrenceKey::new(
                fsl_foundation::node_wire::node_key_from_view(
                    claim.node().view(),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("foreign occurrence node copies within fixture bounds"),
                fixture_origin("claim", claim.origin().ordinal() + 1),
            );
            let mut forged = *certificate;
            forged.obligation.kind = ObligationKind::Authored(copied_occurrence(
                &foreign,
                fixture_bounds(),
                fixture_storage(),
            ));
            assert!(matches!(
                check(foreign, &forged),
                Err(fsl_replay::ZoneCertificateRefusal::IdentityMismatch { .. })
            ));
        }
    }
}

#[trace("FR-632-AC-1", "FR-940-AC-6", "FR-850-AC-2")]
#[test]
fn package_timed_clause_selects_en6_and_settles_complete_controls() {
    for formula in [
        "always holds(c.phase = 0)",
        "always holds(c.phase = 1)",
        "eventually[0 ms, 1 ms] holds(c.phase = 0)",
    ] {
        let ws = Workspace::new("package-timed-en6-controls");
        let world =
            crate::timed_world::world(&crate::timed_world::document(&["x"], &[]), "", DENSE);
        let path = request_over(
            &ws,
            &unit(formula),
            &world.documents.document,
            &world
                .documents
                .snapshots
                .values()
                .cloned()
                .collect::<Vec<_>>(),
            json!({"items": [{"claim": "Claim", "kind": "temporal-satisfaction"}]}),
        );
        let source = analyze(&path);
        let request: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
        let (members, _) = package_selection_named(&ws, &request["request"], "analyze-unit");
        std::fs::remove_file(ws.path("program.fsl")).expect("remove source");
        std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
            .expect("remove retained source");
        let package = analyze(
            &ws.write(
                "package-analyze.json",
                json!({"format": "native-analyze/1", "request": members})
                    .to_string()
                    .as_bytes(),
            ),
        );
        assert_eq!(
            package.item(0)["record"]["backend"],
            "en-6",
            "{formula}: {}",
            package.document()
        );
        assert_eq!(
            package.exit,
            source.exit,
            "{formula}: {}",
            package.document()
        );
        assert_eq!(package.stdout, source.stdout, "{formula}");
    }
}

/// Both timed forms run over one required direct Clock and a quiescent model.
#[trace("FR-234-AC-1", "FR-632-AC-1", "FR-940-AC-6", "FR-850-AC-2")]
#[trace("FR-621-AC-37", "FR-621-AC-38")]
#[test]
fn dense_timed_clauses_preserve_whole_result_and_exit_without_source() {
    let mut mismatches = Vec::new();
    for (case, formula, expected) in [
        ("invariant-true", "always holds(c.phase = 0)", "proved"),
        ("invariant-false", "always holds(c.phase = 1)", "refuted"),
        (
            "bounded-true",
            "eventually[0 ms, 1 ms] holds(c.phase = 0)",
            "proved",
        ),
        (
            "bounded-false",
            "eventually[0 ms, 1 ms] holds(c.phase = 1)",
            "refuted",
        ),
    ] {
        eprintln!("dense timed clause parity: {case}");
        let ws = Workspace::new(&format!("dense-timed-clause-{case}"));
        let world =
            crate::timed_world::world(&crate::timed_world::document(&["x"], &[]), "", DENSE);
        let path = request_over(
            &ws,
            &unit(formula),
            &world.documents.document,
            &world
                .documents
                .snapshots
                .values()
                .cloned()
                .collect::<Vec<_>>(),
            json!({"items": [{"claim": "Claim", "kind": "temporal-satisfaction"}]}),
        );
        let source = analyze(&path);
        let item = source.item(0);
        assert_eq!(label(&item), expected, "{case}: {}", source.document());
        assert_eq!(item["record"]["backend"], "en-6", "{case}: {item}");
        let accounting = &item["accounting"];
        assert_eq!(accounting["request_index"], 0);
        assert_eq!(accounting["settled_by"], "result");
        let zone = fsl_analyze::zone_check::ZoneCheckLimits::default();
        assert_eq!(
            accounting["limits"]["max_symbolic_states"],
            zone.max_symbolic_states
        );
        assert_eq!(accounting["limits"]["max_zone_bytes"], zone.max_zone_bytes);
        for absent in [
            "method",
            "seed",
            "witness_samples",
            "load_buffering_diagnostics",
        ] {
            assert!(
                accounting.get(absent).is_none(),
                "the dense zone route did not use {absent}: {item}"
            );
        }
        let source_read = fsl_replay::read_outcome_document(
            &serde_json::to_vec(&source.document()).expect("native source result bytes"),
        )
        .expect("strict reader admits actual zone accounting");
        assert_eq!(
            source_read
                .accounting(0)
                .expect("typed source accounting")
                .request_index(),
            0
        );
        if expected == "proved" {
            assert_eq!(item["record"]["basis"]["type"], "zone-certified", "{item}");
            assert_eq!(item["record"]["certification"], "certified", "{item}");
        } else {
            assert_eq!(item["replay"]["reproduced"], true, "{item}");
        }
        assert_eq!(source.exit, if expected == "proved" { 0 } else { 10 });
        let request: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("request JSON");
        let (members, _) = package_selection_named(&ws, &request["request"], "analyze-unit");
        std::fs::remove_file(ws.path("program.fsl")).expect("delete source program");
        std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
            .expect("delete retained source copies");
        assert!(!ws.path("program.fsl").exists());
        assert!(!ws.path(&format!("{HANDOFF}/sources")).exists());
        let package = analyze(
            &ws.write(
                "package-analyze.json",
                json!({"format": "native-analyze/1", "request": members})
                    .to_string()
                    .as_bytes(),
            ),
        );
        assert_eq!(package.exit, source.exit, "{case}: {}", package.document());
        assert_eq!(
            package.item(0)["record"]["result"],
            expected,
            "{case}: {}",
            package.document()
        );
        let package_read = fsl_replay::read_outcome_document(
            &serde_json::to_vec(&package.document()).expect("native package result bytes"),
        )
        .expect("strict reader admits the source-free package accounting");
        assert_eq!(
            package_read
                .accounting(0)
                .expect("typed package accounting")
                .request_index(),
            0
        );
        assert_eq!(
            package.item(0)["accounting"],
            item["accounting"],
            "same native owners without source: {case}"
        );
        if package.exit != source.exit || package.stdout != source.stdout {
            mismatches.push(format!(
                "{case}: source exit {}; package exit {}; source {}; package {}",
                source.exit,
                package.exit,
                source.document(),
                package.document()
            ));
        }
    }
    assert!(
        mismatches.is_empty(),
        "whole result/exit parity: {mismatches:#?}"
    );
}

/// Unsupported punctual clauses retain the complete public source locus.
#[trace("FR-234-AC-3", "FR-940-AC-6")]
#[test]
fn punctual_model_time_clause_preserves_public_locus_from_bytes() {
    let formula = "always (holds(c.phase = 0) implies eventually[2 ms, 2 ms] holds(c.phase = 1))";
    let ws = Workspace::new("dense-timed-punctual-source");
    let world = crate::timed_world::world(&crate::timed_world::document(&["x"], &[]), "", DENSE);
    let path = request_over(
        &ws,
        &unit(formula),
        &world.documents.document,
        &world
            .documents
            .snapshots
            .values()
            .cloned()
            .collect::<Vec<_>>(),
        json!({"items": [{"claim": "Claim", "kind": "temporal-satisfaction"}]}),
    );
    let source = analyze(&path);
    assert_eq!(
        label(&source.item(0)),
        "unsupported",
        "{}",
        source.document()
    );
    let request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let (members, _) = package_selection_named(&ws, &request["request"], "analyze-unit");
    std::fs::remove_file(ws.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    let package = analyze(
        &ws.write(
            "package-analyze.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(package.exit, source.exit);
    assert_eq!(
        package.stdout, source.stdout,
        "whole public unsupported locus and diagnostics"
    );
}
