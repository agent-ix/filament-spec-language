// SPDX-License-Identifier: AGPL-3.0-or-later
//! Paired measurements of the actual prepared slot lookup route.

use super::{
    attach_read_log, capture_evidence, named_sum_site, wall_distribution, write_measurement,
    AdmittedObservations, Assessment, SampleEvidence, Snapshot, CLAUSE, MEASUREMENT_PAIRS, ROOMY,
};
use crate::common::{bounds, name, with_ctx};
use filament_exact::Cancel;
use fsl_eval::value::{
    evaluate_clause_with_prepared_named_population, prepare_named_population,
    CheckedPackageEvaluation, NamedSumSite, PreparedNamedPopulation,
};
use fsl_foundation::QualifiedName;
use fsl_semantics::model::object_environment::ReadLog;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::time::Instant;

const WORKSPACE_BYTES: u64 = 1 << 20;

struct RecordedView {
    observations: AdmittedObservations,
    log: ReadLog,
}

impl RecordedView {
    fn admit(assessment: &Assessment, snapshot: &Snapshot) -> Self {
        let (observations, log) =
            attach_read_log(assessment.admit_snapshot(CLAUSE, snapshot).unwrap());
        Self { observations, log }
    }
}

#[derive(Clone, Copy)]
enum Arm<'a> {
    Native,
    Prepare(NamedSumSite<'a>),
    Reuse(Option<&'a PreparedNamedPopulation<'a>>),
}

struct Sample {
    record: Value,
    evidence: SampleEvidence,
    wall: u128,
    prepared: bool,
    hits: Option<usize>,
}

fn measure(
    assessment: &Assessment,
    clause: &QualifiedName,
    snapshot: &Snapshot,
    reuse_view: Option<&RecordedView>,
    arm: Arm<'_>,
) -> Sample {
    if let Some(view) = reuse_view {
        view.log.clear_for_test();
    }
    let start = Instant::now();
    let fresh;
    let (view, admission_ns) = match reuse_view {
        Some(view) => (view, None),
        None => {
            fresh = RecordedView::admit(assessment, snapshot);
            (&fresh, Some(start.elapsed().as_nanos()))
        }
    };
    let owned_preparation;
    let (prepared, preparation_ns) = match arm {
        Arm::Native => (None, None),
        Arm::Prepare(site) => {
            let preparation = Instant::now();
            owned_preparation = prepare_named_population(
                &assessment.package,
                clause,
                &view.observations,
                site,
                WORKSPACE_BYTES,
                &Cancel::new(),
            );
            (
                owned_preparation.as_ref(),
                Some(preparation.elapsed().as_nanos()),
            )
        }
        Arm::Reuse(prepared) => (prepared, None),
    };
    let evaluation = Instant::now();
    let bounds = bounds(ROOMY);
    let (evaluated, hits) = with_ctx(&bounds, None, |ctx| match prepared {
        Some(prepared) => {
            let (result, hits) = evaluate_clause_with_prepared_named_population(
                &assessment.package,
                clause,
                &view.observations,
                ctx,
                prepared,
            );
            (result, Some(hits))
        }
        None => (
            assessment
                .package
                .evaluate_clause(clause, &view.observations, ctx),
            (!matches!(arm, Arm::Native)).then_some(0),
        ),
    });
    let evaluation_ns = evaluation.elapsed().as_nanos();
    let output = Instant::now();
    let evidence = capture_evidence(snapshot, &view.observations, &view.log, evaluated);
    let output_ns = output.elapsed().as_nanos();
    let wall = start.elapsed().as_nanos();
    let route = match (arm, hits) {
        (Arm::Native, _) => "native",
        (_, Some(0) | None) => "native_fallback",
        (_, Some(_)) => "test_only_prepared_slots_consumed",
    };
    let record = json!({
        "route": route,
        "wall_through_output_ns": wall,
        "admission_ns": admission_ns,
        "preparation_ns": preparation_ns,
        "evaluation_ns": evaluation_ns,
        "output_ns": output_ns,
        "output_bytes": evidence.output_bytes.len(),
        "prepared_slot_bytes": prepared.map(PreparedNamedPopulation::retained_slot_bytes),
        "prepared_slot_reads": hits,
    });
    Sample {
        record,
        evidence,
        wall,
        prepared: prepared.is_some(),
        hits,
    }
}

fn require_pair(
    case: Value,
    native: &Sample,
    candidate: &Sample,
    expected_value: Option<bool>,
    expected_hits: usize,
) {
    let equal = native.evidence == candidate.evidence;
    let correct_value = native.evidence.completed == expected_value;
    let correct_refusal =
        expected_value.is_some() || native.evidence.result.contains("CardinalityOutOfBound");
    let correct_hits =
        candidate.hits == Some(expected_hits) && candidate.prepared == (expected_hits > 0);
    if equal && correct_value && correct_refusal && correct_hits {
        return;
    }
    write_measurement(&json!({
        "format":"fsl-population-prepared-view-failure/1",
        "case":case,
        "same_typed_result_and_output_bytes":equal,
        "expected_native_value":expected_value,
        "expected_native_refusal":expected_value.is_none().then_some("CardinalityOutOfBound"),
        "expected_full_prepared_slot_reads":expected_hits,
        "native":native.record,
        "candidate":candidate.record,
        "native_evidence_json":std::str::from_utf8(&native.evidence.output_bytes).unwrap(),
        "candidate_evidence_json":std::str::from_utf8(&candidate.evidence.output_bytes).unwrap(),
    }));
    panic!("native/candidate parity or expected lookup coverage failed; both arms were retained");
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2", "FR-1077-AC-3")]
#[test]
#[ignore = "paired diagnostic of the deadline-unqualified prepared lookup experiment"]
fn named_population_prepared_view_paired_measurement() {
    let cold = Instant::now();
    let assessment = Assessment::new();
    let clause = name(CLAUSE);
    let native_setup = cold.elapsed().as_nanos();
    let descriptor = Instant::now();
    let site = named_sum_site(&assessment, &[0]);
    let descriptor_ns = descriptor.elapsed().as_nanos();
    let mut cases = Vec::new();

    for rows in [16, 4096] {
        let snapshot = Snapshot::new(rows, None, true);
        let mut scopes = Vec::new();
        for reuse in [false, true] {
            let admission = Instant::now();
            let view = reuse.then(|| RecordedView::admit(&assessment, &snapshot));
            let admission_ns = reuse.then(|| admission.elapsed().as_nanos());
            let preparation = Instant::now();
            let prepared = view.as_ref().and_then(|view| {
                prepare_named_population(
                    &assessment.package,
                    &clause,
                    &view.observations,
                    site,
                    WORKSPACE_BYTES,
                    &Cancel::new(),
                )
            });
            let preparation_ns = reuse.then(|| preparation.elapsed().as_nanos());
            let arm = if reuse {
                Arm::Reuse(prepared.as_ref())
            } else {
                Arm::Prepare(site)
            };
            let native_warmup =
                measure(&assessment, &clause, &snapshot, view.as_ref(), Arm::Native);
            let candidate_warmup = measure(&assessment, &clause, &snapshot, view.as_ref(), arm);
            require_pair(
                json!({"rows": rows, "reuse": reuse, "phase": "warmup"}),
                &native_warmup,
                &candidate_warmup,
                Some(rows == 4096),
                rows,
            );
            let mut pairs = Vec::with_capacity(MEASUREMENT_PAIRS);
            let mut native_wall = Vec::with_capacity(MEASUREMENT_PAIRS);
            let mut candidate_wall = Vec::with_capacity(MEASUREMENT_PAIRS);
            for pair in 0..MEASUREMENT_PAIRS {
                let run = |arm| measure(&assessment, &clause, &snapshot, view.as_ref(), arm);
                let (native, candidate) = if pair % 2 == 0 {
                    (run(Arm::Native), run(arm))
                } else {
                    let candidate = run(arm);
                    (run(Arm::Native), candidate)
                };
                require_pair(
                    json!({"rows":rows,"reuse":reuse,"pair":pair}),
                    &native,
                    &candidate,
                    Some(rows == 4096),
                    rows,
                );
                // Compare repeated samples with the original evidence too.
                require_pair(
                    json!({"rows":rows,"reuse":reuse,"pair":pair,"reference":"warmup"}),
                    &native_warmup,
                    &candidate,
                    Some(rows == 4096),
                    rows,
                );
                native_wall.push(native.wall);
                candidate_wall.push(candidate.wall);
                pairs.push(json!({
                    "ordinal":pair,
                    "first":if pair % 2 == 0 { "native" } else { "candidate" },
                    "native":native.record,
                    "prepared_view":candidate.record,
                    "same_typed_result_and_output_bytes":true,
                }));
            }
            scopes.push(json!({
                "reuse_admitted_view":reuse,
                "reusable_view_admission_ns":admission_ns,
                "reusable_slot_preparation_ns":preparation_ns,
                "retained_slot_bytes":prepared.as_ref().map(PreparedNamedPopulation::retained_slot_bytes),
                "native_warmup":native_warmup.record,
                "candidate_warmup":candidate_warmup.record,
                "native_evidence_json":std::str::from_utf8(&native_warmup.evidence.output_bytes).unwrap(),
                "native_wall":wall_distribution(native_wall),
                "prepared_view_wall":wall_distribution(candidate_wall),
                "pairs":pairs,
            }));
        }
        cases.push(json!({"rows":rows,"scopes":scopes}));
    }

    let mut boundaries = Vec::new();
    for (rows, result, hits) in [(4095, Some(true), 4095), (4097, None, 0)] {
        let snapshot = Snapshot::new(rows, None, true);
        let native = measure(&assessment, &clause, &snapshot, None, Arm::Native);
        let candidate = measure(&assessment, &clause, &snapshot, None, Arm::Prepare(site));
        require_pair(
            json!({"rows":rows,"phase":"boundary"}),
            &native,
            &candidate,
            result,
            hits,
        );
        boundaries.push(json!({
            "rows":rows,"native":native.record,"prepared_view":candidate.record,
            "native_evidence_json":std::str::from_utf8(&native.evidence.output_bytes).unwrap(),
            "same_typed_result_and_output_bytes":true,
        }));
    }
    write_measurement(&json!({
        "format":"fsl-population-prepared-view-paired/1",
        "scope":"bounded_scalar_named_integer_sum",
        "selected_production_route":"native",
        "qualification":"censored",
        "reason":"the test-only prepared slot cache lacks counted-deadline parity",
        "unqualified_workloads":["sparse_or_partial","related_workflow","million_row_complete"],
        "warm_wall_scope":"through_matched_benchmark_evidence_encoding",
        "native_model_intake_check_and_link_ns":native_setup,
        "checked_site_prepare_ns":descriptor_ns,
        "caller_workspace_ceiling_bytes":WORKSPACE_BYTES,
        "cases":cases,
        "boundary_controls":boundaries,
    }));
}
