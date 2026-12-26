// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same progress allowance reaches batch and settled-session monitoring.

use super::*;
use fsl_analyze::monitor::{MonitorRequest, MonitorTrace};
use fsl_foundation::Setting;

#[test]
#[trace("FSpec-FR-370-AC-23", "FR-643-AC-10")]
fn a_population_refusal_leaves_the_public_monitor_checkpoint_unchanged() {
    use crate::counter::{clause_text, document, package_from_text, unit_text};
    use fsl_replay::spine::OverObject;
    use fsl_semantics::model::observation::AdmissionFailure;

    let document = document(false);
    let text = unit_text(&format!(
        "bound Counters on M::counters [1]\n{}",
        clause_text("Bounded", "", "always holds(c.value <= 9)"),
    ));
    let package = package_from_text(&document, &text);
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "counter"),
        "counter.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    let mut documents = ModelDocuments::new(document);
    let admitted = documents.start("admitted", &[("c1", 0)]);
    let denied = documents.start("denied", &[("c1", 0), ("c2", 1)]);
    let next = documents.start("next", &[("c1", 2)]);
    let cancel = Cancel::new();
    let mut session = MonitorSession::open(
        &package,
        MonitorOpen {
            clauses: vec![MonitorClause {
                name: "Bounded".into(),
                over: Some(OverObject {
                    population: fsl_semantics::model::key::PopulationKey::decode(
                        "ix://test/counter/counters".into(),
                    ),
                    key: "c1".into(),
                }),
            }],
            kind: MonitorTraceKind::Finite,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: None,
            cover: None,
            ledger: None,
            packages: &documents.packages,
            sources: std::slice::from_ref(parsed.source()),
            temporal_selections: &[],
        },
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .unwrap();
    let observation = |reference| MonitorObservation {
        position: MonitorPosition::Snapshot(&documents.snapshots[reference]),
        stamp: None,
        order_key: None,
        missing: &[],
    };
    session.step(observation(&admitted), &cancel).unwrap();
    let committed = session.checkpoint().unwrap();
    let StageFailure::Refused(MonitorRefusal::Admission { position, failure }) = session
        .step(observation(&denied), &cancel)
        .expect_err("refused second position")
    else {
        panic!("expected the live population refusal")
    };
    assert_eq!(position, 1);
    let AdmissionFailure::Refused(record) = *failure else {
        panic!("a typed refusal")
    };
    assert_eq!(
        record.catalog,
        filament_semantic_value::catalog::CatalogCode::new(
            "cardinality_out_of_bound",
            "above-maximum",
        )
    );
    assert_eq!(record.fields["count"], "2");
    assert_eq!(session.checkpoint().unwrap(), committed);
    session.step(observation(&next), &cancel).unwrap();
    assert_eq!(session.observations_seen(), 2);
}

#[test]
#[trace("FSpec-FR-370-AC-23")]
fn generated_replay_valuation_checks_live_counts_before_value_evaluation() {
    use crate::counter::{clause_text, document, instance, package, subject};
    use filament_exact::{BoundViolation, CardinalityBound, Refusal, ValueLimits};
    use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
    use fsl_eval::temporal::TemporalRefusal;
    use fsl_package::{BarePackage, BareSupply, EmitLimits, EmitRequest, V2ReadLimits};
    use fsl_replay_base::test_support::prelude::FixtureContext;

    let document = document(false);
    let package = package(
        &document,
        &format!(
            "bound Counters on M::counters [1]\n{}",
            clause_text("Bounded", "", "always holds(c.value <= 3)"),
        ),
    );
    let mut documents = ModelDocuments::new(document);
    let admitted = documents.start("admitted", &[("c1", 0)]);
    let denied = documents.start("denied", &[("c1", 0), ("c2", 1)]);
    let [clause] = package.checked().temporal_clauses() else {
        panic!("one temporal clause")
    };
    let read_limits = V2ReadLimits::fixture();
    let emission = fsl_package::emit(&package, &EmitRequest::new(EmitLimits::fixture())).unwrap();
    let admitted_package = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &documents.packages,
        read_limits,
    )
    .unwrap();
    let fixture = FixtureContext::new();
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted_package,
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted_package,
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let bare = BarePackage::new(&admitted_package)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap();
    let owned = PackageModelInput::of_bounded(
        &bare,
        &documents.packages,
        ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        clause.identity().clone(),
        clause.claim().clone(),
    );
    let form = bare
        .temporal_clause_form(&claim, fixture.bounds(), fixture.storage())
        .unwrap();
    let bare_world = bare.world(fixture.bounds(), fixture.storage()).unwrap();
    let world_types = bare_world.types();
    let (package_clause, _) = fsl_semantics::source::package_clause(
        form,
        world_types,
        filament_semantic_value::checking::CheckingLimits::default().nodes(),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    // These are possible identities. The snapshots above hold only one or
    // two live objects, and both generated behaviours retain those counts.
    let keys = ["c1", "c2", "future"];
    let run = |initial, value_limits, strict| {
        let mut request = subject(&package, &documents, vec![initial], &keys).simulation;
        if strict {
            request.input = owned.input();
        }
        let setup_bounds = filament_exact::Bounds::new(UNLIMITED, Cancel::new());
        let mut setup = fsl_eval::context::EvalContext::route_root(
            &setup_bounds,
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "test.builder_bytes",
                pending: "test.pending_bytes",
            },
        );
        let system = ModelSystem::new(request, &mut setup).unwrap();
        let (formula, letters) = if strict {
            (
                &package_clause,
                system
                    .package_clause_letters(&package_clause, clause.identity(), &setup)
                    .unwrap(),
            )
        } else {
            (
                clause.clause(),
                system.clause_letters(clause, &setup).unwrap(),
            )
        };
        drop(setup);
        let bounds = filament_exact::Bounds::new(value_limits, Cancel::new());
        let mut context = fsl_eval::context::EvalContext::route_root(
            &bounds,
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "test.builder_bytes",
                pending: "test.pending_bytes",
            },
        );
        fsl_replay::behaviour_valuations(
            &system,
            formula,
            &letters,
            &[instance("c1")],
            1,
            &mut context,
        )
    };
    let bounded_value = ValueLimits {
        integer_bits: 0,
        ..UNLIMITED
    };
    for strict in [false, true] {
        let runs = run(admitted.clone(), UNLIMITED, strict).unwrap();
        assert!(
            !runs.traces.is_empty(),
            "a larger universe does not refuse a live count of one"
        );
        let bounded_expansion = run(admitted.clone(), bounded_value, strict).unwrap();
        assert!(
            matches!(
                bounded_expansion.end,
                fsl_replay::BehaviourValuationEnd::Halted(_)
            ),
            "the bounded integer value stops evaluation before the first atom"
        );
        let error = run(denied.clone(), bounded_value, strict)
            .expect_err("the live population bound refuses before value evaluation");
        assert!(
            matches!(&error, fsl_replay::ReplayRefusal::ObservedTemporalRefusal(
        TemporalRefusal::PopulationRefused { at, refusal: Refusal::CardinalityOutOfBound {
            violation: BoundViolation::AboveMaximum, bound, count: 2, ..
        } },
    ) if at.index() == 0 && *bound == CardinalityBound::new(0, 1).unwrap()),
            "{error:?}"
        );
    }
}

#[test]
#[trace("FR-255-AC-62", "FR-993-AC-3")]
fn the_shared_monitor_view_preserves_the_progress_position_bound() {
    let world = world();
    let cancel = Cancel::new();
    let mut limits = limits(DEFAULT_RETAINED_POSITIONS);
    limits.clause.covered_positions = 2;
    let snapshots = DocumentProvision::new();
    let trace = progressed_levels(&[1, 2, 3], 2);
    let batch = crate::monitor(
        world.unit.package(),
        &MonitorRequest {
            clauses: clauses(&["Past"]),
            trace: MonitorTrace::Typed(&trace),
            snapshots: &snapshots,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        },
        &limits,
        &cancel,
    )
    .expect("the batch returns the original typed evaluation stop")
    .into_value();
    let spine::ClauseDisposition::Temporal(spine::TemporalVerdict::ProgressLimitReached(reached)) =
        &batch.records[0].report().disposition
    else {
        panic!("the batch must enforce the caller's progress bound: {batch:?}");
    };
    assert_eq!(reached.value, 2);
    assert_eq!(reached.setting, "progress.covered_positions");

    let mut session = MonitorSession::open(
        world.unit.package(),
        MonitorOpen {
            clauses: clauses(&["Past"]),
            kind: MonitorTraceKind::Progressed,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: Some(events_binding()),
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        },
        &limits,
        &cancel,
    )
    .expect("opens with the shared clause limits");
    session
        .step(sample(&text(1)), &cancel)
        .expect("first sample");
    let covered = session
        .assert_progress(progress(0), &cancel)
        .expect("covers one");
    assert_eq!(
        covered.statuses[0].1.record().verdict,
        MonitorVerdict::Violated,
        "the settled-clause progress path must be exercised"
    );
    session
        .step(sample(&text(2)), &cancel)
        .expect("second sample");
    session
        .assert_progress(progress(1), &cancel)
        .expect("covers two");
    session
        .step(sample(&text(3)), &cancel)
        .expect("third sample");
    let before = session.checkpoint().expect("checkpoint before denial");
    let StageFailure::Limit(reached) = session
        .assert_progress(progress(2), &cancel)
        .expect_err("a settled clause still obeys the shared progress allowance")
    else {
        panic!("covering the third sample must stop through the existing stage-limit carrier");
    };
    assert_eq!(reached.setting(), Setting::ProgressCoveredPositions);
    assert_eq!(reached.configured_bound(), 2);
    assert_eq!(reached.actual(), 3);
    assert_eq!(
        session.checkpoint().unwrap(),
        before,
        "denial rolls back the session"
    );
    let ledger = session
        .finish(&cancel)
        .expect("finish")
        .ledger
        .expect("held ledger");
    assert_eq!(
        ledger
            .entries()
            .flat_map(|(_, entry)| entry.covered())
            .filter(|position| position.fingerprint.is_some())
            .count(),
        2,
        "the denied sample adds no fingerprint"
    );
}
