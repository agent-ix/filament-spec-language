// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native coverage beyond dense bounded integer sums.

use super::*;
use filament_semantic_value::value_path::{ValuePathStep, ValuePathSubject};
use fsl_eval::value::{evaluate_clause_with_prepared_named_population, prepare_named_population};

#[test]
#[trace("FR-1077-AC-1")]
fn population_preserves_complete_empty_sparse_and_partial_admission() {
    let clause = name(CLAUSE);
    let bounds = fixture_bounds();
    let storage = fixture_storage();
    let evaluate = |assessment: &Assessment, snapshot: &Snapshot| {
        let observations = assessment.admit_snapshot_under(
            CLAUSE,
            snapshot,
            ("widgets", "w1"),
            ObservationLimits::default(),
            bounds,
            storage,
        )?;
        let (observations, log) = attach_read_log(observations);
        let site = named_sum_site(assessment, &[0]);
        let native = with_ctx(bounds, None, |ctx| {
            assessment
                .package
                .evaluate_clause(&clause, &observations, ctx)
        });
        let native = capture_evidence(snapshot, &observations, &log, native);
        log.clear_for_test();
        let observer = FakeSumObserver::default();
        let observed = with_ctx(bounds, None, |ctx| {
            evaluate_clause_observing_named_sum(
                &assessment.package,
                &clause,
                &observations,
                ctx,
                site,
                &observer,
            )
        });
        let observed = capture_evidence(snapshot, &observations, &log, observed);
        assert_eq!(native, observed);
        assert_eq!(native.completed, Some(true));
        assert_eq!(observer.hits.get(), 1);
        Ok::<_, AdmissionFailure>(native)
    };

    let empty = Snapshot::with_widget_receiver(std::iter::empty(), true, 4096);
    let empty_claim =
        Assessment::with_population_bound("sum<Total>(o in M::counters : o.v) = 0", 4096, "Widget");
    let empty_result = evaluate(&empty_claim, &empty).unwrap();
    assert!(!empty_result
        .object_reads
        .iter()
        .any(|read| matches!(read, ObservedRead::Field { .. })));

    let sparse_claim =
        Assessment::with_population_bound("sum<Total>(o in M::counters : o.v) = 2", 4096, "Widget");
    let sparse = Snapshot::with_widget_receiver([0, 21, 4095].into_iter(), true, 4096);
    let sparse_result = evaluate(&sparse_claim, &sparse).unwrap();
    assert_eq!(
        sparse_result
            .object_reads
            .iter()
            .filter(|read| matches!(read, ObservedRead::Field { .. }))
            .count(),
        3
    );

    let partial = Snapshot::with_widget_receiver([0, 21, 4095].into_iter(), false, 4096);
    let Err(AdmissionFailure::Incomplete(partial_result)) = evaluate(&sparse_claim, &partial)
    else {
        panic!("the same sparse listing without completeness must stop at admission");
    };
    assert_eq!(partial_result.catalog.cause(), "incomplete-scope");
    let coverage = json!({
        "format": "fsl-population-coverage/1",
        "selected_route": "native",
        "qualification": "coverage_only",
        "empty_complete": {"rows": 0, "matches_native_bytes": true},
        "sparse_complete": {"rows": 3, "matches_native_bytes": true},
        "sparse_partial": {
            "listed_rows": 3,
            "reached_evaluation": false,
            "cause": partial_result.catalog.cause(),
            "path": format!("{:?}", partial_result.path),
        },
    });
    eprintln!("{coverage}");
}

#[test]
#[ignore = "one complete million-row document and two sequential native evaluations"]
#[trace("FR-1077-AC-1", "FR-1077-AC-2")]
fn complete_million_row_population_runs_native_under_caller_bounds() {
    const ROWS: usize = 1_000_000;
    const DOCUMENT_BYTES: usize = 160 * 1024 * 1024;
    const ADMISSION_STORAGE: u64 = 2 * 1024 * 1024 * 1024;
    const LIVE_OCCURRENCES: u64 = 8 * ROWS as u64;
    const OPTIONAL_WORKSPACE: u64 = 4096;
    let limits = ObservationLimits {
        document_bytes: DOCUMENT_BYTES as u64,
        objects_per_document: ROWS as u64 + 1,
        values_per_document: 4 * ROWS as u64,
        ..ObservationLimits::default()
    };
    let value_limits = ValueLimits {
        value_occurrences: LIVE_OCCURRENCES,
        ..ROOMY
    };
    let bounds = crate::common::bounds(value_limits);
    let storage = StorageBudget::new(StorageClass::Workspace, ADMISSION_STORAGE);
    let setup = Instant::now();
    let assessment = Assessment::with_population_bound(
        "sum<Total>(o in M::counters : o.v) = 1000000",
        ROWS,
        "Widget",
    );
    let snapshot = Snapshot::with_widget_receiver(0..ROWS, true, DOCUMENT_BYTES);
    let setup_ns = setup.elapsed().as_nanos();
    let intake = Instant::now();
    let admitted = assessment.admit_snapshot_under(
        CLAUSE,
        &snapshot,
        ("widgets", "w1"),
        limits,
        &bounds,
        &storage,
    );
    let admission_ns = intake.elapsed().as_nanos();
    let mut artifact = json!({
        "format": "fsl-population-million-row-control/1",
        "qualification": "coverage_only",
        "complete": true,
        "input_counter_rows": ROWS,
        "required_integer_fields": 1,
        "declared_optional_link_slots_per_row": 1,
        "present_relationships": 0,
        "snapshot_bytes": snapshot.documents[&snapshot.document].len(),
        "document_bytes_limit": DOCUMENT_BYTES,
        "objects_per_document_limit": ROWS + 1,
        "values_per_document_limit": 4 * ROWS,
        "value_occurrences_limit": value_limits.value_occurrences,
        "evaluation_live_occurrences_limit": LIVE_OCCURRENCES,
        "admission_workspace_bytes": ADMISSION_STORAGE,
        "optional_preparation_workspace_bytes": OPTIONAL_WORKSPACE,
        "setup_ns": setup_ns,
        "admission_ns": admission_ns,
    });
    let observations = match admitted {
        Ok(observations) => observations,
        Err(stop) => {
            artifact["admission_failure"] = json!(format!("{stop:?}"));
            eprintln!("{artifact}");
            panic!("the caller's complete million-row view did not reach native evaluation");
        }
    };
    let environment = &observations.current.as_ref().unwrap().environment;
    let population = fixture::ident("counters");
    let population_key = PopulationKey::decode(population.clone());
    let members = environment
        .population_members_by_declaration(&population)
        .unwrap();
    assert_eq!(members.len(), ROWS);
    assert_eq!(
        environment
            .population_completeness()
            .get(population.as_str()),
        Some(&true)
    );
    artifact["admitted_counter_rows"] = json!(members.len());
    let declaration = environment.population_node(&population_key).unwrap();
    artifact["admitted_population"] =
        fsl_foundation::node_wire::node_key_to_json(declaration, &bounds, &storage).unwrap();
    artifact["admitted_document"] = json!({
        "authority": snapshot.document.authority,
        "identity": snapshot.document.identity,
    });
    artifact["actual_admitted_values"] = json!(observations.usage.values);

    let clause = name(CLAUSE);
    let site = named_sum_site(&assessment, &[0]);
    let run = |attempt_preparation: bool| {
        let start = Instant::now();
        let prepared = attempt_preparation
            .then(|| {
                prepare_named_population(
                    &assessment.package,
                    &clause,
                    &observations,
                    site,
                    OPTIONAL_WORKSPACE,
                    &Cancel::new(),
                )
            })
            .flatten();
        let preparation_ns = attempt_preparation.then(|| start.elapsed().as_nanos());
        let mut ctx = fsl_eval::context::EvalContext::route_root_with_owner(
            &bounds,
            StorageBudget::new(StorageClass::Builder, ADMISSION_STORAGE),
        )
        .with_live_occurrences(LIVE_OCCURRENCES);
        let (run, hits) = match &prepared {
            Some(prepared) => evaluate_clause_with_prepared_named_population(
                &assessment.package,
                &clause,
                &observations,
                &mut ctx,
                prepared,
            ),
            None => (
                assessment
                    .package
                    .evaluate_clause(&clause, &observations, &mut ctx),
                0,
            ),
        };
        let run = run.unwrap();
        let completed = run.completed_boolean();
        let read_count = run.reads().len();
        let read_order_matches_admission = read_count == members.len()
            && run.reads().iter().zip(members).all(|(read, member)| {
                let Some(path) = &read.path else {
                    return false;
                };
                path.observation.authority == snapshot.document.authority
                    && path.observation.identity == snapshot.document.identity
                    && match path.steps.as_slice() {
                        [.., ValuePathStep::Reference(actual), ValuePathStep::Member(field)] => {
                            actual == member && field == "v"
                        }
                        [ValuePathStep::Member(field)] => {
                            matches!(&path.subject, ValuePathSubject::Object(actual) if actual == member)
                                && field == "v"
                        }
                        _ => false,
                    }
            });
        let rendered = rendered(Ok(run.evaluation));
        let evidence = json!({
            "completed_boolean": completed,
            "ordered_read_count": read_count,
            "ordered_read_identities_match_admitted_rows": read_order_matches_admission,
            "result": format!("{:?}", rendered.result),
            "stop": format!("{:?}", rendered.stop),
        });
        let bytes = fsl_foundation::canonical_json::encode_value(&evidence).unwrap();
        let metrics = json!({
            "route": if prepared.is_some() { "test_only_prepared_view" } else { "native" },
            "preparation_ns": preparation_ns,
            "prepared_slot_reads": hits,
            "wall_through_compact_output_ns": start.elapsed().as_nanos(),
            "evidence": evidence,
        });
        (metrics, bytes, rendered)
    };
    let (native, native_bytes, native_result) = run(false);
    let (fallback, fallback_bytes, fallback_result) = run(true);
    artifact["matched_compact_output"] = json!(native_bytes == fallback_bytes);
    artifact["native"] = native;
    artifact["fallback_after_workspace_decline"] = fallback;
    eprintln!("{artifact}");

    let fallback = &artifact["fallback_after_workspace_decline"];
    assert_eq!(fallback["route"], "native");
    assert_eq!(fallback["prepared_slot_reads"], 0);
    assert_eq!(native_result.result, fallback_result.result);
    assert_eq!(native_result.stop, fallback_result.stop);
    assert_eq!(native_bytes, fallback_bytes);
    for arm in [&artifact["native"], fallback] {
        let evidence = &arm["evidence"];
        assert_eq!(evidence["completed_boolean"], true);
        assert_eq!(evidence["ordered_read_count"], ROWS);
        assert_eq!(
            evidence["ordered_read_identities_match_admitted_rows"],
            true
        );
    }
}
