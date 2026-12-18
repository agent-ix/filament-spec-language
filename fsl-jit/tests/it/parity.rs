// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-563, FR-295: the JIT against the interpreter over generated units.

use filament_eval::{
    CallFailure, Evaluation, ExecutionBackendChoice, FamilyOutcome, UnsupportedCause,
    UnsupportedEntry, UntranslatableConstruct,
};
use filament_exact::{Cancel, Decimal, Integer, Meter, Outcome, Value};
use fsl_eval::execution::{
    CallLimits, EntryKind, EntrySelection, ExecutionBackend, PrepareFailure, PrepareLimits,
    PreparedCall, PreparedEntries,
};
use fsl_jit::{Jit, PreparedJit};
use fsl_qualification::{
    run_parity, run_parity_with_seeded_work_budgets, ParityInputs, ParityLimits,
};
use fsl_semantics::model::observation::AdmittedObservations;
use ix_trace_rs::trace;

/// Smoke test, deliberately untagged (TC-1386 verifies the runner itself, in
/// `fsl-conformance`): the first 200 admitted units at the default seed show no
/// finding. It stops before unit 555, so it is not the gate.
#[test]
fn parity_smoke_over_the_first_200_generated_units() {
    let report = gate(200);
    let backend = &report.backends[0];
    assert!(backend.compared > 0);
    assert_eq!(backend.total_findings, 0, "{:#?}", backend.findings.first());
}

/// The generated program exercises exact integers larger than the machine
/// register width through nested calls and arithmetic.
#[test]
fn the_jit_passes_the_parity_gate_over_300_generated_units() {
    let report = gate(300);
    assert_eq!(
        report.exit_code(),
        0,
        "{:#?}",
        report.backends[0].findings.first()
    );
}

#[trace(
    "FR-295-AC-1",
    "FR-295-AC-5",
    "FR-295-AC-6",
    "FR-560-AC-4",
    "FR-561-AC-3",
    "FR-568-AC-4",
    "TC-779",
    "TC-1400"
)]
#[test]
fn jit_matches_the_interpreter_over_the_default_seeded_ten_thousand_units() {
    fsl_jit::begin_relocation_run_for_test();
    let corpus = tempfile::tempdir().expect("a parity corpus directory");
    let (corpus_path, corpus_vectors) = write_corpus(corpus.path());
    let mut probe_coverage = fsl_jit::coverage().clone();
    probe_coverage.expression_forms.remove("if");
    let unsupported_only = ProbeBackend {
        refuse_if: true,
        round_decimal: false,
    };
    let unsupported_and_faulty = ProbeBackend {
        refuse_if: true,
        round_decimal: true,
    };
    let backends: [(
        ExecutionBackendChoice,
        &dyn fsl_eval::execution::SuppliedBackend,
        Option<&fsl_eval::execution::BackendCoverage>,
    ); 3] = [
        (ExecutionBackendChoice::Jit, &Jit, Some(fsl_jit::coverage())),
        (
            ExecutionBackendChoice::Jit,
            &unsupported_only,
            Some(&probe_coverage),
        ),
        (
            ExecutionBackendChoice::Jit,
            &unsupported_and_faulty,
            Some(&probe_coverage),
        ),
    ];
    let report = run_parity(
        &backends,
        &ParityInputs {
            corpus: corpus_path,
            count: 10_000,
            seed: fsl_qualification::DEFAULT_PARITY_SEED,
            clauses: Vec::new(),
        },
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("the default-seed gate runs");
    let relocations = fsl_jit::finish_relocation_run_for_test();
    let backend = &report.backends[0];
    assert_eq!(
        report.units + report.not_selected + report.unbuildable.len() as u64,
        10_000 + corpus_vectors as u64,
        "each published vector is selected, classified unbuildable, or compared"
    );
    assert_eq!(backend.generated_candidates, backend.generated_compared);
    assert!(backend.generated_completed > 0);
    assert!(backend.generated_undefined > 0);
    assert!(backend
        .unsupported
        .iter()
        .all(|entry| entry.unit.starts_with("V1-")));
    assert_eq!(
        backend.total_findings,
        0,
        "{} findings, first: {:#?}",
        backend.total_findings,
        backend.findings.first()
    );
    assert!(relocations.blocks > 0);
    assert!(relocations.kernel_shim_targets > 0);
    assert!(relocations.entry_signatures > 0);
    assert_eq!(relocations.bad_entry_signatures, 0);
    assert!(
        relocations.findings.is_empty(),
        "unexpected relocation targets: {:?}",
        relocations.findings.first()
    );

    let unsupported = &report.backends[1];
    assert_eq!(unsupported.total_findings, 0, "{:#?}", unsupported.findings);
    assert!(!unsupported.unsupported.is_empty());
    assert!(unsupported.generated_candidates > unsupported.generated_compared);
    assert!(unsupported.unsupported.iter().all(|entry| matches!(
        &entry.reason.cause,
        UnsupportedCause::Untranslatable {
            construct: UntranslatableConstruct::ExpressionForm(form),
            ..
        } if form == "if"
    )));
    let faulty = &report.backends[2];
    assert!(faulty.total_findings > 0);
    assert_ne!(
        report.exit_code(),
        0,
        "the combined injected fault fails the gate"
    );
    let rounding_finding = faulty
        .findings
        .iter()
        .find(|finding| finding.unit == "decimal-rounding")
        .expect("the corpus rounding fault is named");
    assert_eq!(
        rounding_finding.kind,
        fsl_qualification::FindingKind::Difference(fsl_qualification::ParityMember::CompletedValue)
    );
    assert_eq!(
        rounding_finding.seed,
        fsl_qualification::DEFAULT_PARITY_SEED
    );
    assert_eq!(rounding_finding.entry, "third");
    assert!(rounding_finding.arguments.is_empty());
    assert!(String::from_utf8_lossy(&rounding_finding.source).contains("decimal(3, 0)"));
    assert!(matches!(
        &rounding_finding.reference,
        Some(Ok(Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Completed(Value::Decimal(value))),
            ..
        })) if value.numerically_equal(&Decimal::new(Integer::from(33_i64), 2))
    ));
    assert!(matches!(
        &rounding_finding.result,
        Some(Ok(Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Completed(Value::Decimal(value))),
            ..
        })) if value.numerically_equal(&Decimal::new(Integer::from(34_i64), 2))
    ));
    let generated_fault = faulty
        .findings
        .iter()
        .find(|finding| finding.unit.parse::<u64>().is_ok())
        .expect("the generated rounding fault names its unit index");
    assert_eq!(generated_fault.seed, fsl_qualification::DEFAULT_PARITY_SEED);
    assert!(String::from_utf8_lossy(&generated_fault.source).contains("x / y"));
    assert_eq!(generated_fault.arguments.len(), 2);
    assert!(matches!(
        &generated_fault.reference,
        Some(Ok(Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Completed(Value::Decimal(_))),
            ..
        }))
    ));
    assert!(matches!(
        &generated_fault.result,
        Some(Ok(Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Completed(Value::Decimal(_))),
            ..
        }))
    ));
}

#[trace("FR-295-AC-2", "TC-780")]
#[test]
fn seeded_work_budget_draws_keep_jit_outcomes_and_charge_points_in_parity() {
    let corpus = tempfile::tempdir().expect("a parity corpus directory");
    let (corpus_path, corpus_vectors) = write_corpus(corpus.path());
    let mut inputs = ParityInputs::new(corpus_path);
    inputs.count = 1_000;
    let report = run_parity_with_seeded_work_budgets(
        &[(ExecutionBackendChoice::Jit, &Jit, Some(fsl_jit::coverage()))],
        &inputs,
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("the seeded budget run completes");
    let backend = &report.backends[0];
    assert_eq!(
        report.units + report.not_selected + report.unbuildable.len() as u64,
        1_000 + corpus_vectors as u64,
        "each published vector is selected, classified unbuildable, or compared"
    );
    assert!(backend
        .unsupported
        .iter()
        .all(|entry| entry.unit.starts_with("V1-")));
    assert_eq!(backend.generated_candidates, backend.generated_compared);
    assert_eq!(backend.generated_candidates, backend.seeded_budget_draws);
    assert!(backend.seeded_budget_incompletes > 0);
    assert_eq!(
        report.exit_code(),
        0,
        "{} findings, first: {:#?}",
        backend.total_findings,
        backend.findings.first()
    );
}

#[trace("FR-295-AC-1", "TC-779")]
#[test]
fn unimplemented_published_expression_reaches_the_jit_backend() {
    let corpus = tempfile::tempdir().expect("a parity corpus directory");
    let (corpus_path, _) = write_corpus(corpus.path());
    let corpus_file = corpus_path.join("complete-v1.json");
    let mut document: serde_json::Value = serde_json::from_slice(
        &std::fs::read(&corpus_file).expect("the published corpus is written"),
    )
    .expect("the published corpus is JSON");
    let vectors = document
        .get_mut("vectors")
        .and_then(serde_json::Value::as_array_mut)
        .expect("the published corpus has vectors");
    vectors.retain(|vector| {
        vector.get("id").and_then(serde_json::Value::as_str) == Some("V1-EXPR-016-positive")
    });
    assert_eq!(vectors.len(), 1, "the assigned published vector exists");
    std::fs::write(
        &corpus_file,
        serde_json::to_vec(&document).expect("the selected vector serializes"),
    )
    .expect("the selected published vector is written");
    let mut inputs = ParityInputs::new(corpus_path);
    inputs.count = 0;
    let report = run_parity(
        &[(ExecutionBackendChoice::Jit, &Jit, Some(fsl_jit::coverage()))],
        &inputs,
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("the published corpus reaches parity");

    assert_eq!(
        report.units + report.not_selected + report.unbuildable.len() as u64,
        1,
        "the selected published vector is compared or classified"
    );
    assert!(
        report
            .unbuildable
            .iter()
            .all(|case| { case.id != "V1-EXPR-016-positive" }),
        "the assigned vector reaches the backend seam"
    );
    assert!(report.backends[0].unsupported.iter().any(|entry| {
        entry.unit == "V1-EXPR-016-positive"
            && matches!(&entry.reason.cause, UnsupportedCause::Untranslatable { .. })
    }));
}

fn gate(count: u64) -> fsl_qualification::ParityReport {
    let corpus = tempfile::tempdir().expect("a parity corpus directory");
    std::fs::write(corpus.path().join("complete-v1.json"), "{\"vectors\":[]}")
        .expect("an empty fixture corpus");
    run_parity(
        &[(ExecutionBackendChoice::Jit, &Jit, Some(fsl_jit::coverage()))],
        &ParityInputs {
            corpus: corpus.path().to_path_buf(),
            count,
            seed: fsl_qualification::DEFAULT_PARITY_SEED,
            clauses: Vec::new(),
        },
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("the gate runs")
}

struct ProbeBackend {
    refuse_if: bool,
    round_decimal: bool,
}

struct ProbePrepared<'p> {
    inner: PreparedJit<'p>,
    unsupported: Vec<(EntrySelection, UnsupportedEntry)>,
    round_decimal: bool,
}

impl ExecutionBackend for ProbeBackend {
    fn backend_kind(&self) -> ExecutionBackendChoice {
        ExecutionBackendChoice::Jit
    }

    type Prepared<'p> = ProbePrepared<'p>;

    fn prepare<'p>(
        &self,
        package: &'p fsl_package::CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared<'p>, PrepareFailure> {
        let inner = Jit.prepare(package, entries, limits, cancel)?;
        let mut unsupported = inner.unsupported().to_vec();
        if self.refuse_if {
            let mut coverage = fsl_jit::coverage().clone();
            coverage.expression_forms.remove("if");
            for selection in entries {
                if selection.kind() != EntryKind::Function
                    || unsupported.iter().any(|(listed, _)| listed == selection)
                {
                    continue;
                }
                let Some(name) = selection.name() else {
                    continue;
                };
                let Some(outside) = fsl_eval::execution::coverage::first_outside(
                    package,
                    &name.render_double_colon(),
                    &coverage,
                )
                .map_err(PrepareFailure::Fault)?
                else {
                    continue;
                };
                if outside.construct != UntranslatableConstruct::ExpressionForm("if".to_owned()) {
                    continue;
                }
                unsupported.push((
                    selection.clone(),
                    UnsupportedEntry {
                        backend: ExecutionBackendChoice::Jit,
                        cause: UnsupportedCause::Untranslatable {
                            construct: outside.construct,
                            location: outside.location,
                        },
                    },
                ));
            }
        }
        Ok(ProbePrepared {
            inner,
            unsupported,
            round_decimal: self.round_decimal,
        })
    }
}

impl PreparedEntries for ProbePrepared<'_> {
    fn unsupported(&self) -> &[(EntrySelection, UnsupportedEntry)] {
        &self.unsupported
    }

    fn call(&self, request: PreparedCall<'_>) -> Result<Evaluation, CallFailure> {
        let mut evaluation = self.inner.call(request)?;
        if self.round_decimal {
            let is_one_third = matches!(
                &evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Decimal(value)))
                    if value.numerically_equal(&Decimal::new(Integer::from(33_i64), 2))
            );
            if is_one_third {
                evaluation.outcome = FamilyOutcome::Evaluated(Outcome::Completed(Value::Decimal(
                    Decimal::new(Integer::from(34_i64), 2),
                )));
            }
        }
        Ok(evaluation)
    }

    fn evaluate(
        &self,
        clause: &fsl_foundation::QualifiedName,
        input: &AdmittedObservations,
        meter: &mut Meter,
        cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        self.inner.evaluate(clause, input, meter, cancel)
    }

    fn evaluate_expression(
        &self,
        expression: &filament_checked::model::expression::ExpressionRecord,
        arguments: &[Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &CallLimits,
        meter: &mut Meter,
        cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        self.inner
            .evaluate_expression(expression, arguments, environment, limits, meter, cancel)
    }
}

fn write_corpus(root: &std::path::Path) -> (std::path::PathBuf, usize) {
    const PREFIX: &str = "proposals/conformance-corpus-v1/fixtures/";
    let corpus = root.join(PREFIX);
    let mut published = 0;
    for (path, bytes) in filament_specification::published_files(PREFIX) {
        let relative = path.strip_prefix(PREFIX).expect("the file has the prefix");
        let target = corpus.join(relative);
        std::fs::create_dir_all(target.parent().expect("published file has a parent"))
            .expect("the corpus parent is created");
        std::fs::write(target, bytes).expect("the pinned FSpec corpus file is copied to scratch");
        published += 1;
    }
    assert!(published > 0, "the pinned FSpec corpus is available");

    // Add three runtime cases in scratch so the gate exercises one decimal
    // rounding mismatch alongside passing decimal and integer cases. The
    // published corpus files remain the source for all other vectors.
    std::fs::write(
        corpus.join("round.native"),
        b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction third using v(): Decimal[-100, 100; 0, 2; nearest-even] pure { decimal(1, 0) / decimal(3, 0) }\nfunction negativeThird using v(): Decimal[-100, 100; 0, 2; nearest-even] pure { decimal(-1, 0) / decimal(3, 0) }\nfunction seven using v(): Integer pure { 7 }\n",
    )
    .expect("the runtime source is written in scratch");
    for (path, function) in [
        ("third.json", "third"),
        ("negative-third.json", "negativeThird"),
        ("seven.json", "seven"),
    ] {
        std::fs::write(
            corpus.join(path),
            serde_json::to_vec(&serde_json::json!({
                "function": function,
                "arguments": [],
                "accounting": {}
            }))
            .expect("the test call is JSON"),
        )
        .expect("the runtime call is written in scratch");
    }
    let mut document: serde_json::Value = serde_json::from_slice(
        &std::fs::read(corpus.join("complete-v1.json")).expect("published corpus is present"),
    )
    .expect("the pinned FSpec corpus is JSON");
    let published_vectors = document
        .get_mut("vectors")
        .and_then(serde_json::Value::as_array_mut)
        .expect("the published corpus has vectors");
    let vectors = published_vectors;
    for (id, call, value_type, value) in [
        ("decimal-rounding", "third.json", "decimal", "0.33"),
        (
            "jit-negative-decimal-rounding",
            "negative-third.json",
            "decimal",
            "-0.33",
        ),
        ("jit-integer-control", "seven.json", "integer", "7"),
    ] {
        vectors.push(serde_json::json!({
            "id": id,
            "subject": {"consumer_type": "runtime", "operation": "run"},
            "applicability": {"consumer_types": ["runtime"]},
            "input": {"files": [
                {"kind": "source", "path": "round.native"},
                {"kind": "call", "path": call}
            ]},
            "expected": {"disposition": "value", "value": {
                "kind": "completed", "value": {"type": value_type, "value": value}
            }}
        }));
    }
    let vector_count = vectors.len();
    std::fs::write(
        corpus.join("complete-v1.json"),
        serde_json::to_vec(&document).expect("the augmented corpus is JSON"),
    )
    .expect("the augmented corpus is written to scratch");
    (corpus, vector_count)
}
