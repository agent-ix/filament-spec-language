// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use filament_eval::{FamilyOutcome, StopAtStep, StopRecord};
use filament_exact::{Bounds, CancelCause, Outcome, Refusal, SemanticStop, Stop};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::value::{CheckedPackageEvaluation, ClauseEvaluation, IntegerColumn, IntegerSubtotal};
use fsl_foundation::QualifiedName;
use fsl_jit::evaluate_clause_with_population_columns;
use fsl_package::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::{ObservedRead, ReadLog};
use fsl_semantics::model::observation::{
    admit_observations, AdmissionFailure, AdmittedObservations, AnchorKind, ClauseFacts,
    ClauseSelection, ClauseSelectionInput, DocumentProvision, DocumentRef, ObservationLimits,
    Provisions, SelectedAnchor, SelectedObject,
};
use ix_trace_rs::trace;
use serde_json::json;

use crate::common::{fixture_bounds, fixture_storage, name, rendered, with_ctx, Rendered, ROOMY};

#[path = "../../../fsl-semantics/tests/support/named_population.rs"]
mod fixture;

struct Assessment {
    package: CheckedPackage,
    model: ModelPackageInput,
}

const CLAUSE: &str = "TotalIs4096";

struct Snapshot {
    document: DocumentRef,
    documents: DocumentProvision,
}

impl Assessment {
    fn new() -> Self {
        let checked = fixture::check_with_checker(
            false,
            "",
            "bound B on M::counters [4096]\n\
             type Total = Int[0, 8192];\n\
             invariant TotalIs4096 using v on M::Counter at current {\n\
                 sum<Total>(o in M::counters : o.v) = 4096 }",
            |declarations, evaluator| {
                declarations.check(CheckMode::Kernel, CheckingLimits::default(), evaluator)
            },
        )
        .expect("a real named population and its checked clauses");
        Self {
            package: CheckedPackage::link(checked.graph),
            model: checked.packages,
        }
    }

    fn admit(
        &self,
        clause_name: &str,
        rows: usize,
        missing: Option<usize>,
        complete: bool,
    ) -> Result<AdmittedObservations, AdmissionFailure> {
        self.admit_snapshot(clause_name, &Snapshot::new(rows, missing, complete))
    }

    fn admit_snapshot(
        &self,
        clause_name: &str,
        snapshot: &Snapshot,
    ) -> Result<AdmittedObservations, AdmissionFailure> {
        let graph = self.package.checker_record();
        let clause = graph.checked().state_clause(clause_name).unwrap();
        let bounds = fixture_bounds();
        let storage = fixture_storage();
        admit_observations(
            graph.checked().model_selections(),
            graph.scope().types(),
            &ClauseFacts {
                identity: clause.identity().clone(),
                kind: clause.kind(),
                context: clause.context().clone(),
                operation: None,
                operations: graph
                    .scope()
                    .operations()
                    .checked_copy(bounds, storage)
                    .unwrap(),
                named_populations: fsl_semantics::source::state_clause_named_reads(clause),
                read_members: None,
            },
            &self.model,
            ModelNormalizationLimits::default(),
            &Provisions {
                snapshots: &snapshot.documents,
                invocations: &BTreeMap::new(),
            },
            &ClauseSelection {
                name: clause_name.to_owned(),
                input: ClauseSelectionInput::Current {
                    snapshot: snapshot.document.clone(),
                    anchor: SelectedAnchor {
                        kind: AnchorKind::Handler,
                        name: "validate".to_owned(),
                    },
                    self_object: Some(SelectedObject {
                        population: PopulationKey::decode(fixture::ident("counters")),
                        key: "r000000".to_owned(),
                    }),
                },
            },
            ObservationLimits::default(),
            bounds,
            storage,
        )
    }
}

impl Snapshot {
    fn new(rows: usize, missing: Option<usize>, complete: bool) -> Self {
        let ident = fixture::ident;
        let objects = (0..rows)
            .map(|row| {
                let mut fields = json!({"link": {"absent": {}}});
                if missing != Some(row) {
                    fields["v"] = json!({"integer": if row % 2 == 0 { "2" } else { "0" }});
                }
                json!({"key": format!("r{row:06}"), "type": ident("Counter"), "fields": fields})
            })
            .collect::<Vec<_>>();
        let bytes = serde_json::to_vec(&json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "current"},
            "observation": "current",
            "anchor": {"kind": "handler", "name": "validate"},
            "model": {"identity": fixture::PACKAGE},
            "populations": [
                {"population": ident("counters"), "complete": complete, "objects": objects},
                {"population": ident("widgets"), "complete": true, "objects": []},
                {"population": ident("watchers"), "complete": true, "objects": []},
                {"population": ident("others"), "complete": true, "objects": []}
            ]
        }))
        .unwrap();
        let document = DocumentRef {
            authority: "test".to_owned(),
            identity: "current".to_owned(),
        };
        Self {
            documents: BTreeMap::from([(document.clone(), bytes)]),
            document,
        }
    }
}

fn attach_read_log(mut observations: AdmittedObservations) -> (AdmittedObservations, ReadLog) {
    let log = reset_read_log(&mut observations);
    (observations, log)
}

fn reset_read_log(observations: &mut AdmittedObservations) -> ReadLog {
    let log = ReadLog::new();
    let current = observations.current.as_mut().unwrap();
    current.environment = current.environment.clone().with_read_log(log.clone());
    log
}

fn ordered_reads(evaluation: &ClauseEvaluation) -> Vec<String> {
    evaluation
        .reads()
        .iter()
        .map(|read| format!("{read:?}"))
        .collect()
}

#[derive(Clone, Copy)]
struct SampleTimes {
    admission: Duration,
    evaluation: Duration,
    evidence: Duration,
    total: Duration,
}

#[derive(Debug, PartialEq)]
struct SampleEvidence {
    completed: Option<bool>,
    result: Rendered,
    stop: Option<Box<StopRecord>>,
    receiver: String,
    ordered_reads: Vec<String>,
    object_reads: Vec<ObservedRead>,
}

fn measure(
    assessment: &Assessment,
    clause: &QualifiedName,
    snapshot: &Snapshot,
    reused: Option<&mut AdmittedObservations>,
    parallel: bool,
) -> (SampleTimes, SampleEvidence) {
    let start = Instant::now();
    let mut fresh;
    let (observations, admission) = match reused {
        Some(observations) => (observations, Duration::ZERO),
        None => {
            fresh = assessment
                .admit_snapshot(CLAUSE, snapshot)
                .expect("the complete snapshot admits");
            (&mut fresh, start.elapsed())
        }
    };

    let evaluation_start = Instant::now();
    let log = reset_read_log(observations);
    let bounds = crate::common::bounds(ROOMY);
    let evaluated = with_ctx(&bounds, None, |ctx| {
        if parallel {
            evaluate_clause_with_population_columns(&assessment.package, clause, observations, ctx)
        } else {
            assessment
                .package
                .evaluate_clause(clause, observations, ctx)
        }
    })
    .expect("the admitted clause evaluates");
    let evaluation = evaluation_start.elapsed();

    let evidence_start = Instant::now();
    let completed = evaluated.completed_boolean();
    let receiver = format!("{:?}", evaluated.receiver_path());
    let ordered_reads = ordered_reads(&evaluated);
    let object_reads = log.reads();
    let rendered = rendered(Ok(evaluated.evaluation));
    let evidence = SampleEvidence {
        completed,
        result: rendered.result,
        stop: rendered.stop,
        receiver,
        ordered_reads,
        object_reads,
    };
    (
        SampleTimes {
            admission,
            evaluation,
            evidence: evidence_start.elapsed(),
            total: start.elapsed(),
        },
        evidence,
    )
}

fn report_medians(label: &str, samples: &[SampleTimes]) {
    let median = |phase: fn(&SampleTimes) -> Duration| {
        let mut times: Vec<_> = samples.iter().map(phase).collect();
        times.sort_unstable();
        times[times.len() / 2]
    };
    eprintln!(
        "{label}: admission {:?}, evaluation {:?}, evidence {:?}, total {:?}",
        median(|times| times.admission),
        median(|times| times.evaluation),
        median(|times| times.evidence),
        median(|times| times.total),
    );
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2", "FR-1077-AC-3")]
#[test]
#[ignore = "paired benchmark of checked named-object snapshot assessment"]
fn named_object_sum_paired_measurement() {
    let cold = Instant::now();
    let assessment = Assessment::new();
    let clause = name(CLAUSE);
    eprintln!(
        "model and clause check/link {:?}, host parallelism {:?}",
        cold.elapsed(),
        std::thread::available_parallelism(),
    );

    for rows in [16, 4096] {
        let snapshot = Snapshot::new(rows, None, true);
        let bytes = snapshot.documents[&snapshot.document].len();
        eprintln!("{rows} rows, {bytes} snapshot bytes, one required integer field");
        let (serial, expected) = measure(&assessment, &clause, &snapshot, None, false);
        let (parallel, actual) = measure(&assessment, &clause, &snapshot, None, true);
        assert_eq!(actual, expected);
        assert_eq!(expected.completed, Some(rows == 4096));
        assert_eq!(
            expected
                .object_reads
                .iter()
                .filter(|read| matches!(read, ObservedRead::Field { .. }))
                .count(),
            rows,
        );
        report_medians("first native serial sample", &[serial]);
        report_medians("first opt-in CPU columns sample", &[parallel]);

        for reuse in [false, true] {
            let mut live = reuse.then(|| assessment.admit_snapshot(CLAUSE, &snapshot).unwrap());
            let mut serial = Vec::new();
            let mut parallel = Vec::new();
            for pair in 0..11 {
                for enabled in [pair % 2 == 1, pair % 2 == 0] {
                    let (times, actual) =
                        measure(&assessment, &clause, &snapshot, live.as_mut(), enabled);
                    assert_eq!(actual, expected);
                    if enabled {
                        parallel.push(times);
                    } else {
                        serial.push(times);
                    }
                }
            }
            eprintln!("{rows} rows, reuse {reuse}, 11 pairs");
            report_medians("native serial", &serial);
            report_medians("opt-in CPU columns", &parallel);
        }
    }
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2", "FR-1077-AC-3")]
#[test]
fn named_object_sum_keeps_field_reads_and_native_result() {
    let assessment = Assessment::new();
    let clause = name("TotalIs4096");
    let observations = assessment.admit("TotalIs4096", 4096, None, true).unwrap();
    let (observations, reference_reads) = attach_read_log(observations);
    let bounds = crate::common::bounds(ROOMY);
    let reference = with_ctx(&bounds, None, |ctx| {
        assessment
            .package
            .evaluate_clause(&clause, &observations, ctx)
    })
    .unwrap();
    let (observations, column_reads) = attach_read_log(observations);
    let actual = with_ctx(&bounds, None, |ctx| {
        evaluate_clause_with_population_columns(&assessment.package, &clause, &observations, ctx)
    })
    .unwrap();
    assert_eq!(reference.completed_boolean(), Some(true));
    assert_eq!(actual.completed_boolean(), reference.completed_boolean());
    assert_eq!(ordered_reads(&actual), ordered_reads(&reference));
    assert_eq!(column_reads.reads(), reference_reads.reads());
    assert_counter_field_reads(&column_reads, 4096);

    // The normal CPU entry remains opt-in and may have a one-worker host.
    // Supply an exact certificate directly to exercise the same host seam
    // regardless of how many workers this test environment has.
    static PROJECTIONS: AtomicUsize = AtomicUsize::new(0);
    fn record_proof<'a>(column: IntegerColumn<'a>, _: &Bounds) -> Option<IntegerSubtotal<'a>> {
        PROJECTIONS.store(column.len(), Ordering::Relaxed);
        column.subtotal(0..column.len())
    }
    let at = Some(StopAtStep {
        step: std::num::NonZeroU64::new(150).unwrap(),
        cause: CancelCause::Requested,
    });
    let (mut observations, reference_reads) = attach_read_log(observations);
    let reference = with_ctx(&crate::common::bounds(ROOMY), at, |ctx| {
        assessment
            .package
            .evaluate_clause(&clause, &observations, ctx)
    })
    .unwrap();
    let column_reads = reset_read_log(&mut observations);
    let actual = with_ctx(&crate::common::bounds(ROOMY), at, |ctx| {
        fsl_eval::value::evaluate_clause_with_named_integer_sum(
            &assessment.package,
            &clause,
            &observations,
            ctx,
            record_proof,
        )
    })
    .unwrap();
    assert_eq!(PROJECTIONS.load(Ordering::Relaxed), 4096);
    assert!(reference.evaluation.stop.is_some());
    assert_eq!(actual.evaluation.stop, reference.evaluation.stop);
    assert_eq!(ordered_reads(&actual), ordered_reads(&reference));
    assert_eq!(column_reads.reads(), reference_reads.reads());
    let fields = column_reads
        .reads()
        .iter()
        .filter(|read| matches!(read, ObservedRead::Field { .. }))
        .count();
    assert!((1..4096).contains(&fields));
    assert_counter_field_reads(&column_reads, fields);
}

fn assert_counter_field_reads(log: &ReadLog, expected: usize) {
    let reads = log.reads();
    let fields = reads.iter().filter_map(|read| match read {
        ObservedRead::Field { object, name, .. } => Some((object.object().as_str(), name.as_str())),
        ObservedRead::Membership { .. } => None,
    });
    let mut count = 0;
    for (row, (key, field)) in fields.enumerate() {
        assert_eq!(key, format!("r{row:06}"));
        assert_eq!(field, "v");
        count += 1;
    }
    assert_eq!(count, expected);
}

#[trace("FR-1077-AC-1", "FR-1077-AC-2")]
#[test]
fn named_object_sum_preserves_admission_and_row_bounds() {
    let assessment = Assessment::new();
    let missing = assessment
        .admit("TotalIs4096", 4, Some(2), true)
        .unwrap_err();
    assert!(matches!(missing, AdmissionFailure::Refused(record)
        if record.catalog.cause() == "missing-member"));
    let incomplete = assessment.admit("TotalIs4096", 4, None, false).unwrap_err();
    assert!(matches!(incomplete, AdmissionFailure::Incomplete(record)
        if record.catalog.cause() == "incomplete-scope"));

    let bounds = crate::common::bounds(ROOMY);
    let observations = assessment.admit("TotalIs4096", 4097, None, true).unwrap();
    let clause = name("TotalIs4096");
    let reference = with_ctx(&bounds, None, |ctx| {
        assessment
            .package
            .evaluate_clause(&clause, &observations, ctx)
    })
    .unwrap();
    let actual = with_ctx(&bounds, None, |ctx| {
        evaluate_clause_with_population_columns(&assessment.package, &clause, &observations, ctx)
    })
    .unwrap();
    assert!(matches!(
        &reference.evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::CardinalityOutOfBound { count: 4097, .. }
        ))))
    ));
    assert_eq!(actual.evaluation.location, reference.evaluation.location);
    assert_eq!(actual.evaluation.stop, reference.evaluation.stop);
    assert_eq!(ordered_reads(&actual), ordered_reads(&reference));
    assert_eq!(
        crate::common::rendered(Ok(actual.evaluation)).result,
        crate::common::rendered(Ok(reference.evaluation)).result,
    );
}
