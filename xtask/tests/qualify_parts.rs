// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1396: the `qualify` gate's verdict covers the corpus, the lifecycle
//! matrix and the parity of the linked backends (FR-567).

use std::path::Path;
use std::process::{Command, Stdio};
use tempfile::TempDir;

use fsl_qualification::qualify::{self, QualifyInputs};
#[cfg(feature = "test-support")]
use fsl_qualification::test_support::InterpreterBackedJit;
use ix_trace_rs::trace;
use serde_json::Value;

#[path = "common/qualification_corpus.rs"]
mod qualification_corpus;

fn fspec_dir() -> TempDir {
    xtask::published_fspec::directory("proposals/")
}

/// Generated parity units for a test that asserts nothing about them.
#[cfg(feature = "test-support")]
const FEW_UNITS: u64 = 8;

/// The command's inputs over the published fixtures. With `test-support` the
/// generated parity units are [`FEW_UNITS`].
fn inputs<'a>() -> (TempDir, QualifyInputs<'a>) {
    let fspec = fspec_dir();
    let fixtures = fspec
        .path()
        .join("proposals/conformance-corpus-v1/fixtures");
    qualification_corpus::retain_formatter_case(&fixtures);

    #[cfg_attr(not(feature = "test-support"), allow(unused_mut))]
    let mut inputs = QualifyInputs::new(
        fspec.path().to_path_buf(),
        vec!["--corpus".into(), fixtures.into_os_string()],
    );
    #[cfg(feature = "test-support")]
    {
        inputs.parity_count = Some(FEW_UNITS);
    }
    (fspec, inputs)
}

#[cfg(feature = "test-support")]
fn decimal_parity_fixture() -> TempDir {
    use std::fs;

    let directory = tempfile::tempdir().expect("decimal parity fixture");
    fs::write(
        directory.path().join("unit.native"),
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction half using v(): Decimal[-100, 100; 0, 2; nearest-even] pure { 1.5 }\n",
    )
    .expect("decimal source");
    fs::write(
        directory.path().join("call.json"),
        r#"{"function":"half","arguments":[],"value_limits":{}}"#,
    )
    .expect("decimal call");
    let corpus = serde_json::json!({
        "contract_version":"filament.conformance-corpus/v1",
        "vectors":[{
            "id":"rounding-run",
            "capability_id":"V1-TOOL-004",
            "class":"positive",
            "applicability":{"consumer_types":["runtime"]},
            "subject":{"consumer_type":"runtime","operation":"run"},
            "input":{"files":[
                {"kind":"source","path":"unit.native"},
                {"kind":"call","path":"call.json"}
            ]},
            "expected":{"disposition":"value","value":null}
        }, {
            "id":"rounding-refusal",
            "capability_id":"V1-TOOL-004",
            "class":"refusal",
            "applicability":{"consumer_types":["monitor"]},
            "subject":{"consumer_type":"runtime","operation":"run"},
            "input":{"files":[{"kind":"source","path":"unit.native"}]},
            "expected":{"disposition":"refusal","code":"invalid_syntax","cause":"unexpected-token"}
        }],
        "results":[],
        "coverage":{
            "primary":[{"capability_id":"V1-TOOL-004","applicability":{
                "consumer_types":["runtime"],
                "semantic_profiles":["filament.value.complete/v1"]
            }}],
            "criteria_rollups":[],
            "consumer_rollups":[]
        }
    });
    write_corpus(directory.path(), &corpus);
    directory
}

/// Writes `document` as the canonical corpus document in `directory`.
#[cfg(feature = "test-support")]
fn write_corpus(directory: &Path, document: &Value) {
    std::fs::write(
        directory.join("complete-v1.json"),
        serde_json_canonicalizer::to_vec(document).expect("canonical corpus"),
    )
    .expect("corpus document");
}

fn report(outcome: &fsl_qualification::Outcome) -> Value {
    serde_json::from_str(&outcome.stdout).expect("the report is JSON")
}

fn part<'a>(report: &'a Value, name: &str) -> &'a Value {
    report["parts"]
        .as_array()
        .and_then(|parts| parts.iter().find(|part| part["part"] == name))
        .unwrap_or_else(|| panic!("the report names the part {name}: {report}"))
}

#[cfg(feature = "test-support")]
#[derive(Clone, Copy)]
struct RoundingBackend;

#[cfg(feature = "test-support")]
struct RoundingPrepared<'p>(fsl_eval::execution::InterpreterPrepared<'p>);

#[cfg(feature = "test-support")]
impl fsl_eval::execution::ExecutionBackend for RoundingBackend {
    fn backend_kind(&self) -> filament_eval::ExecutionBackendChoice {
        filament_eval::ExecutionBackendChoice::Jit
    }

    type Prepared<'p> = RoundingPrepared<'p>;

    fn prepare<'p>(
        &self,
        package: &'p fsl_package::CheckedPackage,
        entries: &[fsl_eval::execution::EntrySelection],
        limits: &fsl_eval::execution::PrepareLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self::Prepared<'p>, fsl_eval::execution::PrepareFailure> {
        fsl_eval::execution::Interpreter
            .prepare(package, entries, limits, cancel)
            .map(RoundingPrepared)
    }
}

#[cfg(feature = "test-support")]
impl fsl_eval::execution::PreparedEntries for RoundingPrepared<'_> {
    fn evaluate_expression(
        &self,
        expression: &filament_checked::model::expression::ExpressionRecord,
        arguments: &[filament_exact::Value],
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
        limits: &fsl_eval::execution::CallLimits,
        ctx: &mut fsl_eval::context::EvalContext<'_>,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        fsl_eval::execution::PreparedEntries::evaluate_expression(
            &self.0,
            expression,
            arguments,
            environment,
            limits,
            ctx,
            cancel,
        )
    }

    fn unsupported(
        &self,
    ) -> &[(
        fsl_eval::execution::EntrySelection,
        filament_eval::UnsupportedEntry,
    )] {
        fsl_eval::execution::PreparedEntries::unsupported(&self.0)
    }

    fn call(
        &self,
        request: fsl_eval::execution::PreparedCall<'_, '_>,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        let mut result = fsl_eval::execution::PreparedEntries::call(
            &self.0,
            fsl_eval::execution::PreparedCall {
                ctx: &mut *request.ctx,
                ..request
            },
        )?;
        if let filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
            filament_exact::Value::Decimal(value),
        )) = &result.outcome
        {
            let rounded = match round_to_integer(value, request.ctx.bounds(), request.ctx.builder())
            {
                Ok(value) => {
                    filament_exact::Outcome::Completed(filament_exact::Value::Decimal(value))
                }
                Err(stop) => filament_exact::Outcome::Stopped(stop),
            };
            result.outcome = filament_eval::FamilyOutcome::Evaluated(rounded);
        }
        Ok(result)
    }

    fn evaluate(
        &self,
        clause: &fsl_foundation::QualifiedName,
        input: &fsl_semantics::model::observation::AdmittedObservations,
        limits: &fsl_eval::execution::CallLimits,
        ctx: &mut fsl_eval::context::EvalContext<'_>,
        cancel: &filament_exact::Cancel,
    ) -> Result<filament_eval::Evaluation, filament_eval::CallFailure> {
        fsl_eval::execution::PreparedEntries::evaluate(&self.0, clause, input, limits, ctx, cancel)
    }
}

#[cfg(feature = "test-support")]
fn round_to_integer(
    value: &filament_exact::Decimal,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::Decimal, filament_exact::Stop> {
    use filament_exact::{
        evaluate_decimal, DecimalOperation, DecimalType, Integer, Outcome, RoundingMode,
    };
    let target = DecimalType::from_bounds(
        Integer::from(-100_i64),
        Integer::from(100_i64),
        0,
        0,
        RoundingMode::NearestAway,
        bounds,
        storage,
    )?
    .expect("the fixture's integer-scale decimal type is valid");
    match evaluate_decimal(DecimalOperation::Round(value), &target, bounds, storage) {
        Outcome::Completed(rounded) => Ok(rounded.into_parts().0),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// FR-567-AC-1: all three parts pass with a linked backend that delegates to
/// the interpreter.
#[cfg(feature = "test-support")]
#[trace("TC-1396", "FR-567-AC-1")]
#[test]
fn a_parity_backed_run_names_the_three_parts_and_qualifies() {
    use filament_eval::ExecutionBackendChoice;
    use fsl_eval::execution::Interpreter;
    let (_fspec, mut inputs) = inputs();
    let interpreter = Interpreter;
    inputs.parity = Some(fsl_qualification::qualify::ParityTestOverride {
        reference: &interpreter,
        backends: vec![(ExecutionBackendChoice::Jit, &InterpreterBackedJit, None)],
    });
    let outcome = qualify::run(&inputs).expect("the gate runs");
    assert_eq!(outcome.code, 0, "{}", outcome.stdout);
    let report = report(&outcome);
    assert_eq!(report["verdict"], "qualified");
    assert_eq!(report["qualification"], "complete-v1");
    assert_eq!(part(&report, "corpus")["result"], "passed");
    assert_eq!(part(&report, "lifecycle-matrix")["result"], "passed");
    assert_eq!(part(&report, "parity")["result"], "passed");
}

/// FR-567-AC-2: with the matrix replaced by one whose `check`/`refusal` case
/// expects exit 21, the run is `not-qualified`, names
/// `lifecycle-matrix/check/refusal` and exits 1, although the corpus passes.
#[cfg(feature = "test-support")]
#[trace("TC-1396", "FR-567-AC-2")]
#[test]
fn a_failing_matrix_case_fails_the_gate_by_name() {
    use fsl_qualification::{lifecycle_matrix, MatrixCell, OutcomeKind, Verb};
    let cells: Vec<MatrixCell> = lifecycle_matrix()
        .iter()
        .map(|cell| match cell {
            MatrixCell::Case(case)
                if case.verb == Verb::Check && case.kind == OutcomeKind::Refusal =>
            {
                MatrixCell::Case(fsl_qualification::MatrixCase {
                    expected_exit: 21,
                    ..*case
                })
            }
            other => *other,
        })
        .collect();
    let (_fspec, mut gate) = inputs();
    gate.matrix = Some(cells);
    let interpreter = fsl_eval::execution::Interpreter;
    gate.parity = Some(fsl_qualification::qualify::ParityTestOverride {
        reference: &interpreter,
        backends: vec![(
            filament_eval::ExecutionBackendChoice::Jit,
            &InterpreterBackedJit,
            None,
        )],
    });
    let outcome = qualify::run(&gate).expect("the gate runs");
    assert_eq!(outcome.code, 1, "{}", outcome.stdout);
    let report = report(&outcome);
    assert_eq!(report["verdict"], "not-qualified");
    assert_eq!(part(&report, "corpus")["result"], "passed");
    assert_eq!(
        part(&report, "lifecycle-matrix")["failures"],
        serde_json::json!(["lifecycle-matrix/check/refusal"])
    );
}

/// FR-567-AC-3: the test-only substituted wrong backend names the parity
/// backend and the finding in the final qualification report.
#[cfg(feature = "test-support")]
#[trace("TC-1396", "FR-567-AC-3")]
#[test]
fn a_wrong_jit_backend_fails_qualification_with_finding_detail() {
    let (_fspec, mut inputs) = inputs();
    let interpreter = fsl_eval::execution::Interpreter;
    let backend = RoundingBackend;
    let corpus = decimal_parity_fixture();
    inputs.operands[1] = corpus.path().into();
    inputs.parity = Some(fsl_qualification::qualify::ParityTestOverride {
        reference: &interpreter,
        backends: vec![(filament_eval::ExecutionBackendChoice::Jit, &backend, None)],
    });
    let outcome = qualify::run(&inputs).expect("the gate runs");
    assert_eq!(outcome.code, 1, "{}", outcome.stdout);
    let report = report(&outcome);
    assert_eq!(report["verdict"], "not-qualified");
    let failures = part(&report, "parity")["failures"]
        .as_array()
        .expect("the parity finding is retained");
    assert!(
        failures.iter().any(|failure| {
            failure
                .as_str()
                .is_some_and(|text| text.contains("parity/jit") && text.contains("Difference"))
        }),
        "parity failures: {failures:#?}"
    );
}

/// FR-567-AC-4: no linked backend makes parity a passing `no-backend` part.
#[cfg(feature = "test-support")]
#[trace("TC-1396", "FR-567-AC-4")]
#[test]
fn no_linked_backend_is_a_passing_no_backend_part() {
    use fsl_eval::execution::Interpreter;
    let (_fspec, mut inputs) = inputs();
    let interpreter = Interpreter;
    inputs.parity = Some(fsl_qualification::qualify::ParityTestOverride {
        reference: &interpreter,
        backends: Vec::new(),
    });
    let outcome = qualify::run(&inputs).expect("the gate runs");
    assert_eq!(outcome.code, 0, "{}", outcome.stdout);
    let report = report(&outcome);
    assert_eq!(report["verdict"], "qualified");
    assert_eq!(part(&report, "parity")["result"], "no-backend");
}

/// FR-567-AC-4: a faulting substituted reference makes the parity part fail
/// with a typed `reference-fault` finding.
#[cfg(feature = "test-support")]
#[trace("TC-1396", "FR-567-AC-4")]
#[test]
fn reference_fault_fails_qualification_by_finding() {
    let (_fspec, mut inputs) = inputs();
    let fault = fsl_qualification::FaultInjectingBackend;
    inputs.parity = Some(fsl_qualification::qualify::ParityTestOverride {
        reference: &fault,
        backends: vec![(
            filament_eval::ExecutionBackendChoice::Jit,
            &InterpreterBackedJit,
            None,
        )],
    });
    let outcome = qualify::run(&inputs).expect("the gate runs");
    assert_eq!(outcome.code, 1, "{}", outcome.stdout);
    let report = report(&outcome);
    assert_eq!(report["verdict"], "not-qualified");
    let failures = part(&report, "parity")["failures"]
        .as_array()
        .expect("parity findings are reported");
    assert!(
        failures.iter().any(|failure| {
            failure
                .as_str()
                .is_some_and(|text| text.contains("parity/jit") && text.contains("ReferenceFault"))
        }),
        "parity failures: {failures:#?}"
    );
}

/// An interpreter that counts the units it was asked to prepare.
#[cfg(feature = "test-support")]
#[derive(Default)]
struct CountingBackend {
    prepares: std::sync::atomic::AtomicU64,
    /// When not zero, the prepare that reaches it panics, so a run that
    /// drops the configured count stops here instead of generating the
    /// default number of units.
    ceiling: u64,
}

#[cfg(feature = "test-support")]
impl fsl_eval::execution::ExecutionBackend for CountingBackend {
    fn backend_kind(&self) -> filament_eval::ExecutionBackendChoice {
        filament_eval::ExecutionBackendChoice::Jit
    }

    type Prepared<'p> = fsl_eval::execution::InterpreterPrepared<'p>;

    fn prepare<'p>(
        &self,
        package: &'p fsl_package::CheckedPackage,
        entries: &[fsl_eval::execution::EntrySelection],
        limits: &fsl_eval::execution::PrepareLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self::Prepared<'p>, fsl_eval::execution::PrepareFailure> {
        let prepared = self
            .prepares
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            + 1;
        assert!(
            self.ceiling == 0 || prepared < self.ceiling,
            "the configured generated-unit count was not used: {prepared} units prepared"
        );
        fsl_eval::execution::Interpreter.prepare(package, entries, limits, cancel)
    }
}

/// FR-567-AC-7: a replacement generated-unit count sets how many units the
/// parity part generates, and the command line offers no such setting.
#[cfg(feature = "test-support")]
#[trace("TC-1396", "FR-567-AC-7")]
#[test]
fn a_replacement_unit_count_sets_the_generated_units_and_has_no_option() {
    let (_fspec, mut inputs) = inputs();
    let corpus = std::path::PathBuf::from(&inputs.operands[1]);
    let interpreter = fsl_eval::execution::Interpreter;
    let mut corpus_only = fsl_qualification::ParityInputs::new(&corpus);
    corpus_only.count = 0;
    let corpus_cases = fsl_qualification::run_parity(
        &[(
            filament_eval::ExecutionBackendChoice::Jit,
            &InterpreterBackedJit,
            None,
        )],
        &corpus_only,
        &fsl_qualification::ParityLimits::default(),
        &filament_exact::Cancel::new(),
    )
    .expect("the fixture corpus is readable")
    .units;

    let counting = CountingBackend::default();
    inputs.parity_count = Some(3);
    inputs.parity = Some(fsl_qualification::qualify::ParityTestOverride {
        reference: &interpreter,
        backends: vec![(filament_eval::ExecutionBackendChoice::Jit, &counting, None)],
    });
    let outcome = qualify::run(&inputs).expect("the gate runs");
    assert_eq!(outcome.code, 0, "{}", outcome.stdout);
    assert_eq!(
        counting.prepares.load(std::sync::atomic::Ordering::Relaxed),
        corpus_cases + 3
    );

    // The supplied-backend route, with no reference override, uses the same count.
    let counting = CountingBackend {
        ceiling: corpus_cases + 4,
        ..CountingBackend::default()
    };
    inputs.parity = None;
    let execution = fsl_qualification::qualify::execute_with_backends(
        &inputs,
        &[(filament_eval::ExecutionBackendChoice::Jit, &counting, None)],
    )
    .expect("the gate runs");
    assert_eq!(execution.outcome.code, 0, "{}", execution.outcome.stdout);
    assert_eq!(
        counting.prepares.load(std::sync::atomic::Ordering::Relaxed),
        corpus_cases + 3
    );

    let refused = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .args(["qualify", "--corpus"])
        .arg(&corpus)
        .args(["--count", "3"])
        .output()
        .expect("xtask starts");
    assert_eq!(refused.status.code(), Some(2));
    assert!(refused.stdout.is_empty(), "no verdict is given");
}

/// FR-567-AC-8: one vector that cannot be built fails the `parity` part and
/// refuses nothing; a corpus with two vectors of one id, or with a
/// parent-traversing input path, refuses before any part runs.
#[cfg(feature = "test-support")]
#[trace("TC-1396", "FR-567-AC-8")]
#[test]
fn an_unbuildable_vector_fails_parity_and_a_duplicate_id_refuses() {
    let (fspec, mut inputs) = inputs();
    let fixtures = fspec
        .path()
        .join("proposals/conformance-corpus-v1/fixtures");
    let corpus = TempDir::new().expect("corpus directory");
    std::fs::create_dir_all(corpus.path().join("inputs")).expect("input directory");
    std::fs::copy(
        fixtures.join("inputs/native.native"),
        corpus.path().join("inputs/native.native"),
    )
    .expect("fixture source");
    let mut document: Value = serde_json::from_slice(
        &std::fs::read(fixtures.join("complete-v1.json")).expect("fixture corpus"),
    )
    .expect("fixture corpus JSON");
    let mut absent = document["vectors"][0].clone();
    absent["id"] = serde_json::json!("parity-absent-source");
    absent["class"] = serde_json::json!("positive");
    absent
        .as_object_mut()
        .expect("a vector object")
        .remove("mutation_of");
    absent["subject"] = serde_json::json!({"consumer_type":"runtime","operation":"run"});
    absent["applicability"] = serde_json::json!({"consumer_types":["runtime"]});
    absent["input"] =
        serde_json::json!({"files":[{"kind":"source","path":"inputs/absent.native"}]});
    absent["expected"] = serde_json::json!({"disposition":"value","value":null});
    let mut traversing = absent.clone();
    traversing["id"] = serde_json::json!("parity-traversing-source");
    traversing["input"]["files"][0]["path"] = serde_json::json!("../outside.native");
    let vectors = document["vectors"].as_array_mut().expect("vectors");
    vectors.push(absent);
    write_corpus(corpus.path(), &document);

    inputs.operands[1] = corpus.path().into();
    let interpreter = fsl_eval::execution::Interpreter;
    inputs.parity = Some(fsl_qualification::qualify::ParityTestOverride {
        reference: &interpreter,
        backends: vec![(
            filament_eval::ExecutionBackendChoice::Jit,
            &InterpreterBackedJit,
            None,
        )],
    });
    let outcome = qualify::run(&inputs).expect("one unbuildable vector refuses nothing");
    assert_eq!(outcome.code, 1, "{}", outcome.stdout);
    let report = report(&outcome);
    assert_eq!(report["verdict"], "not-qualified");
    let failures = part(&report, "parity")["failures"]
        .as_array()
        .expect("parity findings are reported");
    assert_eq!(failures.len(), 1, "{failures:#?}");
    let failure = failures[0].as_str().expect("a failure name");
    assert!(
        failure.starts_with("parity/jit: UnbuildableCase(")
            && failure.contains("unit=parity-absent-source"),
        "{failure}"
    );

    let mut duplicated = document.clone();
    let vectors = duplicated["vectors"].as_array_mut().expect("vectors");
    let duplicate = vectors[0].clone();
    vectors.push(duplicate);
    let mut traversed = document;
    traversed["vectors"]
        .as_array_mut()
        .expect("vectors")
        .push(traversing);
    let counting = CountingBackend::default();
    inputs.parity = Some(fsl_qualification::qualify::ParityTestOverride {
        reference: &interpreter,
        backends: vec![(filament_eval::ExecutionBackendChoice::Jit, &counting, None)],
    });
    for refused in [duplicated, traversed] {
        write_corpus(corpus.path(), &refused);
        let refusal = match qualify::run(&inputs) {
            Err(refusal) => refusal,
            Ok(outcome) => panic!("the preflight refuses: {}", outcome.stdout),
        };
        assert!(matches!(
            refusal,
            fsl_qualification::error::Error::QualificationRefusal(_)
        ));
        assert_eq!(refusal.exit_code(), 2);
    }
    assert_eq!(
        counting.prepares.load(std::sync::atomic::Ordering::Relaxed),
        0
    );
}

/// The criteria `text` names, in order. `family` carries the last `FR-m` named,
/// which completes a bare `AC-n`.
fn criteria_named<'a>(text: &'a str, family: &mut Option<&'a str>) -> Vec<String> {
    let mut named = Vec::new();
    for word in text.split(|c: char| !c.is_ascii_alphanumeric() && c != '-') {
        if let Some((explicit, _)) = word.split_once("-AC-") {
            if explicit.starts_with("FR-") {
                *family = Some(explicit);
                named.push(word.to_owned());
            }
        } else if let (true, Some(family)) = (word.starts_with("AC-"), *family) {
            named.push(format!("{family}-{word}"));
        }
    }
    named
}

/// The criteria a cell quotes for the location group that follows `prefix`:
/// those named since the previous parenthesis, except in a note marked
/// `untagged`.
fn criteria_for_location(prefix: &str) -> Vec<String> {
    let (earlier, quoted) = prefix.split_at(prefix.rfind(')').map_or(0, |close| close + 1));
    let mut family = None;
    criteria_named(earlier, &mut family);
    let mut criteria = Vec::new();
    for note in quoted.split([';', ',']) {
        let named = criteria_named(note, &mut family);
        if !note.contains("untagged") {
            criteria.extend(named);
        }
    }
    criteria
}

/// The `#[trace(...)]` attribute that opens on `line_number`, or `None` when
/// that line opens none.
fn trace_at(source: &str, line_number: usize) -> Option<String> {
    let mut lines = source.lines().skip(line_number.checked_sub(1)?);
    let mut attribute = lines.next()?.trim_start().to_owned();
    if !attribute.starts_with("#[trace(") {
        return None;
    }
    while !attribute.contains(")]") {
        attribute.push_str(lines.next()?);
    }
    Some(attribute)
}

/// Resolves one pinned item: a line number, or the name of a test function
/// whose `#[trace]` attribute opens the lines above it. A name survives edits
/// that shift lines.
fn locate(source: &str, item: &str) -> Result<usize, String> {
    if let Ok(line) = item.parse::<usize>() {
        return Ok(line);
    }
    let declarations = [format!("fn {item}("), format!("fn {item}<")];
    let mut found = source.lines().enumerate().filter(|(_, text)| {
        let text = text.trim_start();
        !text.starts_with("//") && declarations.iter().any(|d| text.contains(d.as_str()))
    });
    let (index, _) = found.next().ok_or("no such function")?;
    if found.next().is_some() {
        return Err("more than one such function".to_owned());
    }
    let lines: Vec<&str> = source.lines().collect();
    (0..index)
        .rev()
        .take_while(|&at| {
            let text = lines[at].trim_start();
            !text.is_empty()
                && (text.starts_with("#[")
                    || text.starts_with("///")
                    || !text.ends_with([';', '}', '{']))
        })
        .find(|&at| lines[at].trim_start().starts_with("#[trace("))
        .map(|at| at + 1)
        .ok_or_else(|| "no #[trace] attribute above the function".to_owned())
}

/// Whether `attribute` lists one of `criteria` as a whole tag.
fn lists_any(attribute: &str, criteria: &[String]) -> bool {
    criteria
        .iter()
        .any(|criterion| attribute.contains(&format!("\"{criterion}\"")))
}

/// FR-500-AC-2 (TC-1294): a line that opens no attribute, a longer criterion
/// number and a criterion noted `untagged` do not satisfy a location.
#[trace("TC-1294", "FR-500-AC-2")]
#[test]
fn a_drifted_line_or_a_longer_criterion_is_not_a_location() {
    // Assembled so that no scanner reads these fixtures as tags of this file.
    let source = [
        concat!("#[", "trace(\"FR-900-AC-10\")]"),
        "fn ten() {}",
        concat!("#[", "trace("),
        "    \"FR-900-AC-1\",",
        ")]",
        "fn one() {}",
    ]
    .join("\n");
    let first = ["FR-900-AC-1".to_owned()];
    assert!(trace_at(&source, 2).is_none(), "a line below an attribute");
    assert!(trace_at(&source, 4).is_none(), "a line inside an attribute");
    assert!(trace_at(&source, 7).is_none(), "a line past the end");
    let ten = trace_at(&source, 1).expect("an attribute line");
    assert!(!lists_any(&ten, &first), "AC-1 is not AC-10");
    let one = trace_at(&source, 3).expect("a split attribute's first line");
    assert!(lists_any(&one, &first));
    assert_eq!(
        criteria_for_location("FR-901-AC-8 (x), AC-16 untagged; FR-900-AC-1 "),
        first
    );
    assert_eq!(criteria_for_location("FR-900-AC-19 (x) and AC-1 "), first);
}

/// FR-500-AC-2 (TC-1294): every tabled successor source location is the first
/// line of a `#[trace]` attribute that carries the stated criterion.
#[trace("TC-1294", "FR-500-AC-2")]
#[test]
fn every_staged_successor_location_names_its_traced_test() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let spec = root.join(
        "spec/functional/FR-500-map-each-fr-042-criterion-to-its-checked-package-successor.md",
    );
    let text = std::fs::read_to_string(&spec).expect("FR-500 staging table");
    let source_root = root.canonicalize().expect("workspace root");
    let mut locations = 0usize;

    for row in text
        .lines()
        .filter(|line| line.starts_with("| AC-") && line.contains(".rs:"))
    {
        let successor_cell = row.split('|').nth(2).expect("successor cell");
        let mut cursor = 0;
        while let Some(open_offset) = successor_cell[cursor..].find('(') {
            let open = cursor + open_offset;
            let Some(close_offset) = successor_cell[open + 1..].find(')') else {
                break;
            };
            let close = open + 1 + close_offset;
            let group = &successor_cell[open + 1..close];
            if group.contains(".rs:") {
                let criteria = criteria_for_location(&successor_cell[..open]);
                assert!(!criteria.is_empty(), "criteria before {group:?}");
                let mut inherited_directory = Path::new("").to_path_buf();
                for word in group.split_whitespace() {
                    let token = word.trim_matches(['`', '(', ')', ',', ';', ':']);
                    let Some((path, line_numbers)) = token.split_once(':') else {
                        continue;
                    };
                    if !path.ends_with(".rs") {
                        continue;
                    }
                    let relative = if let Some(path) = path.strip_prefix("QP/") {
                        inherited_directory =
                            Path::new("fsl-package-write/src/emit/tests").to_path_buf();
                        inherited_directory.join(path)
                    } else if let Some(path) = path.strip_prefix("EV/") {
                        inherited_directory = if path == "protocol_slots.rs" {
                            Path::new("fsl-eval/tests/it").to_path_buf()
                        } else {
                            Path::new("fsl-eval/tests/it/protocol_slots").to_path_buf()
                        };
                        inherited_directory.join(path)
                    } else {
                        let path = Path::new(path);
                        if path.components().count() > 1 {
                            inherited_directory = path
                                .parent()
                                .expect("a referenced source path has a parent")
                                .to_path_buf();
                            path.to_path_buf()
                        } else {
                            inherited_directory.join(path)
                        }
                    };
                    let source_path = source_root.join(relative);
                    let source = std::fs::read_to_string(&source_path)
                        .unwrap_or_else(|error| panic!("{}: {error}", source_path.display()));
                    for line in line_numbers.split(',') {
                        let line = locate(&source, line).unwrap_or_else(|why| {
                            panic!("{}: bad location {token:?}: {why}", source_path.display())
                        });
                        let attribute = trace_at(&source, line).unwrap_or_else(|| {
                            panic!("{}:{line} opens no trace attribute", source_path.display())
                        });
                        assert!(
                            lists_any(&attribute, &criteria),
                            "{}:{line}: expected one of {criteria:?} in {attribute}",
                            source_path.display()
                        );
                        locations += 1;
                    }
                }
            }
            cursor = close + 1;
        }
    }
    assert!(
        locations > 0,
        "the table contains checked successor locations"
    );
}

/// FR-500-AC-3 (TC-1294): every deletion-stage row has a named owner and an
/// explicit condition for deletion.
#[trace("TC-1294", "FR-500-AC-3")]
#[test]
fn every_staging_row_names_its_owner_and_deletion_condition() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let spec = root.join(
        "spec/functional/FR-500-map-each-fr-042-criterion-to-its-checked-package-successor.md",
    );
    let text = std::fs::read_to_string(&spec).expect("FR-500 staging table");
    let table = text
        .split_once("## Deletion staging per legacy file")
        .map(|(_, rest)| rest)
        .expect("the deletion staging section")
        .split_once("## Acceptance Criteria")
        .map(|(table, _)| table)
        .expect("the acceptance criteria follow the staging table");
    let rows = table
        .lines()
        .filter_map(|line| {
            let line = line.trim();
            line.contains('|').then_some(())?;
            let mut fields = line.split('|').map(str::trim).collect::<Vec<_>>();
            if fields.first() == Some(&"") {
                fields.remove(0);
            }
            if fields.last() == Some(&"") {
                fields.pop();
            }
            let separator = fields == ["---", "---", "---"];
            let header = fields == ["Legacy file or group", "Deleted when", "Owner"];
            (!header && !separator).then_some(fields)
        })
        .collect::<Vec<_>>();
    assert_eq!(rows.len(), 7, "the table's seven legacy groups are covered");
    for fields in rows {
        assert_eq!(fields.len(), 3, "each staging row has three cells");
        assert!(!fields[0].is_empty(), "the legacy file is named");
        assert!(!fields[1].is_empty(), "the deletion condition is named");
        assert!(!fields[2].is_empty(), "the owner is named");
    }
}

/// The no-backend half of FR-567-AC-4: this harness supplies no native backend,
/// so parity reports `no-backend`, which is accepted. The corpus and lifecycle
/// matrix pass, the run is `complete-v1: qualified`, and its exit code is 0.
#[trace("TC-1396", "FR-567-AC-4")]
#[test]
fn a_passing_run_names_the_three_parts_and_qualifies() {
    #[allow(unused_mut)]
    let (_fspec, mut inputs) = inputs();
    // The default run keeps the command's generated-unit count.
    #[cfg(feature = "test-support")]
    {
        inputs.parity_count = None;
    }
    let outcome = qualify::run(&inputs).expect("the gate runs");
    assert_eq!(outcome.code, 0, "{}", outcome.stdout);
    let report = report(&outcome);
    assert_eq!(report["verdict"], "qualified");
    assert_eq!(report["qualification"], "complete-v1");
    assert_eq!(part(&report, "corpus")["result"], "passed");
    assert_eq!(part(&report, "lifecycle-matrix")["result"], "passed");
    assert_eq!(part(&report, "parity")["result"], "no-backend");
}

/// FR-567-AC-5's source-tree half (so this test carries no AC tag): the
/// report's FSL version is the root package's `CARGO_PKG_VERSION`, not xtask's,
/// and it is the version the root manifest declares. The criterion's
/// scratch-copy half is asserted by the filtered subprocess test below.
#[trace("TC-1396")]
#[test]
fn the_report_names_the_root_package_version() {
    let (_fspec, inputs) = inputs();
    let outcome = qualify::run(&inputs).expect("the gate runs");
    let version = report(&outcome)["fsl_version"].clone();
    assert_eq!(version, fsl_qualification::VERSION);
    assert_ne!(
        version,
        env!("CARGO_PKG_VERSION"),
        "xtask's own version is not the FSL version"
    );
    let manifest =
        std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../Cargo.toml"))
            .expect("the root manifest");
    assert!(
        manifest.contains(&format!("version = \"{}\"", fsl_qualification::VERSION)),
        "the root manifest declares the reported version"
    );
}

/// FR-567-AC-5: a scratch source tree rebuilt with a different root package
/// version reports that build's version, not the version compiled into xtask.
#[trace("TC-1396", "FR-567-AC-5")]
#[test]
fn a_scratch_build_reports_its_changed_root_package_version() {
    const CHILD: &str = "QSL_2095_FR567_VERSION_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let (_fspec, inputs) = inputs();
        let outcome = qualify::run(&inputs).expect("the scratch gate runs");
        assert_eq!(outcome.code, 0, "{}", outcome.stdout);
        assert_eq!(report(&outcome)["fsl_version"], "9.9.9");
        return;
    }

    let scratch = TempDir::new().expect("scratch checkout");
    let repository = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask is a workspace member");
    let mut archive = Command::new("git")
        .current_dir(repository)
        .args(["archive", "--format=tar", "HEAD"])
        .stdout(Stdio::piped())
        .spawn()
        .expect("git creates a source archive");
    let unpack = Command::new("tar")
        .args(["-xf", "-", "-C"])
        .arg(scratch.path())
        .stdin(archive.stdout.take().expect("archive stdout"))
        .status()
        .expect("tar unpacks the source archive");
    let archived = archive.wait_with_output().expect("git archive completes");
    assert!(archived.status.success(), "git archive succeeds");
    assert!(unpack.success(), "source archive extraction succeeds");

    let initialized = Command::new("git")
        .current_dir(scratch.path())
        .args(["init", "--quiet"])
        .status()
        .expect("scratch tree initializes for patch application");
    assert!(initialized.success(), "scratch repository initializes");

    // Apply this checkout's uncommitted edits to tracked and staged files on top
    // of its committed tree, so the child exercises the code under test. A clean
    // checkout has an empty diff, which `git apply` rejects.
    let changes = Command::new("git")
        .current_dir(repository)
        .args(["diff", "--binary", "HEAD"])
        .output()
        .expect("git reads the working diff");
    assert!(
        changes.status.success(),
        "git diff succeeds:\n{}",
        String::from_utf8_lossy(&changes.stderr)
    );
    if !changes.stdout.is_empty() {
        let applied = Command::new("git")
            .current_dir(scratch.path())
            .arg("apply")
            .stdin(Stdio::piped())
            .spawn()
            .and_then(|mut child| {
                use std::io::Write;
                child
                    .stdin
                    .as_mut()
                    .expect("git apply stdin")
                    .write_all(&changes.stdout)?;
                child.wait()
            })
            .expect("working changes apply to the scratch tree");
        assert!(
            applied.success(),
            "the scratch tree includes working changes"
        );
    }

    let manifest_path = scratch.path().join("Cargo.toml");
    let manifest = std::fs::read_to_string(&manifest_path).expect("root manifest");
    let (before_package, package_and_after) = manifest
        .split_once("[package]")
        .expect("root package section");
    let (package, after_package) = package_and_after
        .split_once("\n[features]")
        .expect("features follow the root package section");
    let parsed_manifest: toml::Value = toml::from_str(&manifest).expect("root manifest is TOML");
    let root_version = parsed_manifest
        .get("package")
        .and_then(toml::Value::as_table)
        .and_then(|package| package.get("version"))
        .and_then(toml::Value::as_str)
        .expect("root package version")
        .to_owned();
    let old_version = format!("version = \"{root_version}\"");
    assert_eq!(
        package.matches(&old_version).count(),
        1,
        "the root package version assignment is unique"
    );
    let changed_package = package.replace(&old_version, "version = \"9.9.9\"");
    assert_ne!(
        changed_package, package,
        "the root version is replaced once"
    );
    std::fs::write(
        &manifest_path,
        format!("{before_package}[package]{changed_package}\n[features]{after_package}"),
    )
    .expect("scratch manifest is written");

    let lock_path = scratch.path().join("Cargo.lock");
    let lock = std::fs::read_to_string(&lock_path).expect("workspace lockfile");
    let old_lock_package =
        format!("name = \"filament-spec-language\"\nversion = \"{root_version}\"");
    assert_eq!(
        lock.matches(&old_lock_package).count(),
        1,
        "the root package lock entry is unique"
    );
    let changed_lock = lock.replace(
        &old_lock_package,
        "name = \"filament-spec-language\"\nversion = \"9.9.9\"",
    );
    std::fs::write(&lock_path, changed_lock).expect("scratch lockfile is written");

    // The scratch build has this build's features, so its run is as small.
    let features: &[&str] = if cfg!(feature = "test-support") {
        &["--features", "test-support"]
    } else {
        &[]
    };
    let output = Command::new("cargo")
        .current_dir(scratch.path())
        .args(["test", "--locked", "-j", "4", "-p", "xtask"])
        .args(features)
        .args([
            "--test",
            "qualify_parts",
            "a_scratch_build_reports_its_changed_root_package_version",
            "--",
            "--exact",
            "--test-threads=4",
        ])
        .env(CHILD, "1")
        .env("CARGO_PROFILE_DEV_DEBUG", "0")
        .env("CARGO_BUILD_JOBS", "4")
        .env("RUST_TEST_THREADS", "4")
        .env("CARGO_TARGET_DIR", scratch.path().join("target"))
        .output()
        .expect("filtered scratch-version test runs");
    let stdout = String::from_utf8_lossy(&output.stdout);
    // A filter that selects no test also exits zero.
    assert!(
        output.status.success() && stdout.contains(" 1 passed;"),
        "the scratch-version test runs and passes:\n{stdout}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// FR-500-AC-2 (TC-1294): a location named by test function still resolves
/// after lines are added above the test, and a name that is absent, repeated
/// or untraced is refused.
#[trace("TC-1294", "FR-500-AC-2")]
#[test]
fn a_location_named_by_function_survives_a_line_shift() {
    // Assembled so that no scanner reads these fixtures as tags of this file.
    let attribute = concat!("#[", "trace(\"FR-900-AC-1\")]");
    let before = format!("{attribute}\n#[test]\nfn named() {{}}\n");
    let after =
        format!("// a new line\n// another\n\n/// doc\n{attribute}\n#[test]\nfn named() {{}}\n");
    assert_eq!(locate(&before, "named"), Ok(1));
    assert_eq!(locate(&after, "named"), Ok(5));
    assert!(lists_any(
        &trace_at(&after, locate(&after, "named").unwrap()).unwrap(),
        &["FR-900-AC-1".to_owned()]
    ));
    assert_eq!(locate(&after, "7"), Ok(7), "a line number still works");
    assert!(locate(&after, "missing").is_err());
    let commented =
        format!("// fn named(x) mentioned here\n{attribute}\n#[test]\nfn named() {{}}\n");
    assert_eq!(
        locate(&commented, "named"),
        Ok(2),
        "a comment is not a declaration"
    );
    let generic = format!("{attribute}\n#[test]\nfn named<T>() {{}}\n");
    assert_eq!(
        locate(&generic, "named"),
        Ok(1),
        "a generic function resolves"
    );
    let twice = format!("{before}{before}");
    assert!(locate(&twice, "named").is_err());
    let untraced = "fn bare() {}\n";
    assert!(locate(untraced, "bare").is_err());
    let neighbour = format!("{attribute}\n#[test]\nfn other() {{}}\n\nfn bare() {{}}\n");
    assert!(
        locate(&neighbour, "bare").is_err(),
        "a blank line ends the search"
    );
}

#[cfg(feature = "test-support")]
#[trace("FR-560-AC-3", "FR-563-AC-17", "FR-563-AC-19", "FR-563-AC-20")]
#[test]
fn focused_parity_admits_native_values_and_defines_unsupported_callee_stubs() {
    use std::collections::BTreeSet;
    use std::fs;

    use filament_eval::ExecutionBackendChoice;
    use filament_exact::Cancel;
    use fsl_qualification::{run_parity, ParityInputs, ParityLimits};

    let fspec = fspec_dir();
    let fixtures = fspec
        .path()
        .join("proposals/conformance-corpus-v1/fixtures");
    let corpus_path = fixtures.join("complete-v1.json");
    let mut corpus: Value =
        serde_json::from_slice(&fs::read(&corpus_path).expect("pinned corpus is readable"))
            .expect("pinned corpus is JSON");
    let selected = BTreeSet::from([
        "V1-RUN-008-positive",
        "V1-RUN-008-refusal",
        "V1-RUN-009-positive",
        "V1-RUN-009-refusal",
        "V1-EXPR-027-positive",
        "V1-EXPR-027-lower-boundary",
    ]);
    let vectors = corpus["vectors"]
        .as_array_mut()
        .expect("corpus vectors are an array");
    vectors.retain(|vector| {
        vector
            .get("id")
            .and_then(Value::as_str)
            .is_some_and(|id| selected.contains(id))
    });
    assert_eq!(vectors.len(), selected.len());
    fs::write(
        &corpus_path,
        serde_json::to_vec(&corpus).expect("filtered corpus encodes"),
    )
    .expect("filtered corpus is writable in the temporary FSpec view");

    let mut inputs = ParityInputs::new(&fixtures);
    inputs.count = 0;
    let report = run_parity(
        &[(
            ExecutionBackendChoice::Jit,
            &fsl_jit::Jit,
            Some(fsl_jit::coverage()),
        )],
        &inputs,
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("the selected native vectors are readable");
    assert!(report.unbuildable.is_empty(), "{:#?}", report.unbuildable);
    assert_eq!(report.units, 6, "{report:#?}");
    assert_eq!(report.native_outcomes.len(), 2, "{report:#?}");
    assert!(
        report.native_outcomes.iter().all(|outcome| outcome.matched),
        "{report:#?}"
    );
    assert!(
        report.backends[0].unsupported.iter().any(|record| {
            matches!(
                record.unit.as_str(),
                "V1-RUN-008-positive" | "V1-RUN-009-positive"
            )
        }),
        "{:#?}",
        report.backends[0]
    );
    assert_eq!(report.backends[0].compared, 0, "{report:#?}");
    assert_eq!(report.backends[0].total_findings, 1, "{report:#?}");
    assert_eq!(report.backends[0].findings.len(), 1, "{report:#?}");
    let empty_comparison = &report.backends[0].findings[0];
    assert!(
        matches!(
            empty_comparison.kind,
            fsl_qualification::FindingKind::EmptyComparison
        ) && empty_comparison.unit.is_empty()
            && empty_comparison.entry.is_empty()
            && empty_comparison.arguments.is_empty()
            && empty_comparison.reference.is_none()
            && empty_comparison.result.is_none(),
        "expected only the bounded empty-comparison finding: {empty_comparison:#?}"
    );
    for id in ["V1-EXPR-027-positive", "V1-EXPR-027-lower-boundary"] {
        assert!(
            report.backends[0]
                .unsupported
                .iter()
                .any(|record| record.unit == id),
            "expected an explicit Unsupported record for {id}: {:#?}",
            report.backends[0]
        );
        assert!(
            !report.backends[0].findings.iter().any(|finding| {
                finding.unit == id
                    && matches!(finding.kind, fsl_qualification::FindingKind::PrepareFailed)
            }),
            "{id} must not remain a PrepareFailed finding: {:#?}",
            report.backends[0]
        );
    }
}

#[cfg(feature = "test-support")]
#[trace("FR-563-AC-11", "FR-563-AC-15", "FR-563-AC-17")]
#[test]
fn native_request_parity_orders_arguments_excludes_clauses_and_reports_bad_inputs() {
    use filament_eval::ExecutionBackendChoice;
    use filament_exact::{Cancel, Value};
    use fsl_qualification::{
        run_parity, BackendEntry, FindingKind, ParityInputs, ParityLimits, ParityMember,
        UnbuildableCause,
    };
    use serde_json::{json, Value as Json};
    use std::fs;
    let corpus = decimal_parity_fixture();
    fs::write(corpus.path().join("unit.native"), "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction digits using v(x: Int[0,9], y: Int[0,9]): Decimal[-100, 100; 0, 2; nearest-even] pure { if x * 10 + y = 12 then 1.5 else 2.5 }\n").unwrap();
    let function = json!({"format":"native-run/1", "request":{
        "models":[], "program":{"source":{"file":"unit.native", "authority":"agent-ix", "identity":"parity/native", "document":"unit", "formal_revision":1}},
        "call":{"function":"digits", "arguments":[{"parameter":"y", "value":{"type":"integer", "value":"2"}}, {"parameter":"x", "value":{"type":"integer", "value":"1"}}]}
    }});
    let mut clause = function.clone();
    clause["request"].as_object_mut().unwrap().remove("call");
    clause["request"]["clause"] = json!({"selection":{"clause":{"name":"Cycle", "observation":"current", "self":{"population":"ix://parity/items", "key":"a"}, "anchor":{"kind":"handler","name":"validate"}}}, "observations":{"current":"current.json"}});
    fs::write(corpus.path().join("current.json"), b"{}").unwrap();
    let path = corpus.path().join("complete-v1.json");
    let mut document: Json = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    document["vectors"][0]["input"]["files"][1] = json!({"kind":"input", "path":"run.json"});
    fs::write(
        corpus.path().join("definition.json"),
        br#"{"definition":"auxiliary"}"#,
    )
    .unwrap();
    document["vectors"][0]["input"]["files"]
        .as_array_mut()
        .unwrap()
        .push(json!({"kind":"input", "path":"definition.json"}));
    let mut vector = document["vectors"][0].clone();
    vector["id"] = json!("native-clause");
    vector["input"]["files"] = json!([{"kind":"input", "path":"clause.json"}, {"kind":"source", "path":"unit.native"}, {"kind":"object-context", "path":"current.json"}]);
    document["vectors"].as_array_mut().unwrap().push(vector);
    for operation in ["compile", "format"] {
        let mut vector = document["vectors"][0].clone();
        vector["id"] = json!(operation);
        vector["subject"]["operation"] = json!(operation);
        document["vectors"].as_array_mut().unwrap().push(vector);
    }
    let mut legacy = document["vectors"][0].clone();
    legacy["id"] = json!("legacy-clause");
    legacy["input"]["files"] = json!([{"kind":"call", "path":"legacy-clause.json"}, {"kind":"source"}, {"kind":"input", "path":"excluded-missing.json"}]);
    fs::write(
        corpus.path().join("legacy-clause.json"),
        br#"{"kind":"clause"}"#,
    )
    .unwrap();
    document["vectors"].as_array_mut().unwrap().push(legacy);

    fs::write(path, serde_json::to_vec(&document).unwrap()).unwrap();
    let write = |name: &str, value: &Json| {
        fs::write(corpus.path().join(name), serde_json::to_vec(value).unwrap()).unwrap()
    };
    write("run.json", &function);
    write("clause.json", &clause);
    let wrong = RoundingBackend;
    let backends: [BackendEntry<'_>; 1] = [(ExecutionBackendChoice::Jit, &wrong, None)];
    let mut inputs = ParityInputs::new(corpus.path());
    inputs.count = 0;
    let run = || run_parity(&backends, &inputs, &ParityLimits::default(), &Cancel::new()).unwrap();
    let report = run();
    // One more vector is not selected: the authored refusal vector the
    // capability requires (FSpec-FR-311-AC-5).
    assert_eq!(report.not_selected, 5);
    assert!(report.unbuildable.is_empty(), "{report:?}");
    assert_eq!(report.backends[0].findings.len(), 1);
    let finding = &report.backends[0].findings[0];
    assert_eq!(
        finding.kind,
        FindingKind::Difference(ParityMember::CompletedValue)
    );
    assert_eq!(finding.unit, "rounding-run");
    assert_eq!(finding.entry, "digits");
    let arguments = finding
        .arguments
        .iter()
        .map(|value| match value {
            Value::Integer(integer) => integer,
            other => panic!("expected admitted Integer argument, got {other:?}"),
        })
        .collect::<Vec<_>>();
    assert_eq!(
        arguments,
        [
            &filament_exact::Integer::from(1_i64),
            &filament_exact::Integer::from(2_i64)
        ],
    );
    for native in [true, false] {
        let mut prefix = function.clone();
        prefix["request"]["call"]["arguments"] =
            json!([{"parameter":"x", "value":{"type":"integer", "value":"1"}}]);
        write("run.json", &prefix);
        let mut selected = document.clone();
        if !native {
            write(
                "prefix.json",
                &json!({"function":"digits", "arguments":[{"kind":"integer","decimal":"1"}], "value_limits":{}}),
            );
            selected["vectors"][0]["input"]["files"] = json!([{"kind":"source", "path":"unit.native"}, {"kind":"call", "path":"prefix.json"}]);
        }
        fs::write(
            corpus.path().join("complete-v1.json"),
            serde_json::to_vec(&selected).unwrap(),
        )
        .unwrap();
        let report = run();
        assert!(report.unbuildable.is_empty(), "{report:?}");
        assert_eq!(report.backends[0].compared, 1, "{report:?}");
        assert!(report.backends[0].findings.is_empty(), "{report:?}");
    }
    fs::write(
        corpus.path().join("malformed-native.json"),
        br#"{"format":"native-run/1","request":{},"request":{}}"#,
    )
    .unwrap();
    for native in [true, false] {
        let mut mixed = document.clone();
        if !native {
            mixed["vectors"][0]["input"]["files"] = json!([{"kind":"source", "path":"unit.native"}, {"kind":"call", "path":"prefix.json"}]);
        }
        mixed["vectors"][0]["input"]["files"]
            .as_array_mut()
            .unwrap()
            .push(json!({"kind":"input", "path":"malformed-native.json"}));
        fs::write(
            corpus.path().join("complete-v1.json"),
            serde_json::to_vec(&mixed).unwrap(),
        )
        .unwrap();
        let report = run();
        assert_eq!(report.unbuildable.len(), 1, "{report:?}");
        assert_eq!(
            report.unbuildable[0].cause,
            UnbuildableCause::InvalidCall("malformed-native.json".to_owned())
        );
    }
    let mut ordered = document.clone();
    ordered["vectors"][0]["input"]["files"] = json!([
        {"kind":"source", "path":"missing-first.native"},
        {"kind":"input", "path":"missing-second.json"},
        {"kind":"call", "path":"prefix.json"}
    ]);
    fs::write(
        corpus.path().join("complete-v1.json"),
        serde_json::to_vec(&ordered).unwrap(),
    )
    .unwrap();
    let report = run();
    assert_eq!(report.unbuildable.len(), 1, "{report:?}");
    assert_eq!(
        report.unbuildable[0].cause,
        UnbuildableCause::UnreadableFile("missing-first.native".to_owned())
    );
    write("run.json", &function);
    fs::write(
        corpus.path().join("complete-v1.json"),
        serde_json::to_vec(&document).unwrap(),
    )
    .unwrap();
    for (member, value) in [
        ("/request/clause", Json::Null),
        ("/request/program/source/file", json!("unlisted.native")),
        (
            "/request/clause/observations/current",
            json!("unlisted.json"),
        ),
    ] {
        let mut changed = clause.clone();
        *changed.pointer_mut(member).unwrap() = value;
        write("clause.json", &changed);
        let report = run();
        assert_eq!(report.not_selected, 4, "{report:?}");
        assert_eq!(report.unbuildable.len(), 1, "{report:?}");
        assert_eq!(report.unbuildable[0].id, "native-clause");
    }
    write("clause.json", &clause);
    for changed in [
        {
            let mut request = function.clone();
            request["request"]["models"] =
                json!([{"format":"native-model-unit/1", "source":{"file":"unit.native"}}]);
            request
        },
        {
            let mut request = function.clone();
            request["request"]["program"]["extraction"] = json!({});
            request
        },
        {
            let mut request = function.clone();
            request["request"]["integer_division"] = json!("floor");
            request
        },
        {
            let mut request = function.clone();
            request["request"]["libraries"] =
                json!([{"identity":"lib", "source":{"file":"unlisted.native"}}]);
            request
        },
        {
            let mut request = function.clone();
            request["request"]["extensions"] = json!([{"file":"unlisted.json"}]);
            request
        },
        {
            let mut request = function.clone();
            request["request"]["call"]["arguments"][0]["value"] =
                json!({"type":"rational", "numerator":"1", "denominator":"2"});
            request
        },
    ] {
        write("run.json", &changed);
        let report = run();
        assert_eq!(report.not_selected, 5, "{report:?}");
        assert_eq!(report.unbuildable.len(), 1, "{report:?}");
        assert_eq!(report.unbuildable[0].id, "rounding-run");
    }
    let written = serde_json::to_string(&function).unwrap();
    let deep = format!("{}false{}", "[".repeat(4096), "]".repeat(4096));
    let malformed = written.replace("\"value\":\"1\"", &format!("\"value\":{deep}"));
    assert_ne!(malformed, written);
    fs::write(corpus.path().join("run.json"), malformed).unwrap();
    let report = run();
    assert_eq!(
        report.unbuildable[0].cause,
        UnbuildableCause::UndecodableArgument(0)
    );
    #[cfg(unix)]
    {
        write("run.json", &function);
        let outside = tempfile::tempdir().unwrap();
        fs::write(
            outside.path().join("outside.native"),
            fs::read(corpus.path().join("unit.native")).unwrap(),
        )
        .unwrap();
        fs::remove_file(corpus.path().join("unit.native")).unwrap();
        std::os::unix::fs::symlink(
            outside.path().join("outside.native"),
            corpus.path().join("unit.native"),
        )
        .unwrap();
        let report = run();
        assert_eq!(report.unbuildable.len(), 2, "{report:?}");
        assert!(
            report
                .unbuildable
                .iter()
                .all(|case| case.cause == UnbuildableCause::UnsafePath("unit.native".to_owned())),
            "{report:?}"
        );
    }
}

mod backend_reports {
    use filament_eval::ExecutionBackendChoice;
    use fsl_command::command::{self, RunExecution, RunRequest};
    use fsl_eval::execution::SuppliedBackends;
    use ix_trace_rs::trace;
    use serde_json::json;

    struct NoWitnessNegotiation;
    impl fsl_analyze::analyze::document::Negotiate for NoWitnessNegotiation {
        fn negotiate(
            &mut self,
            _item: &fsl_analyze::analyze::ClaimItem,
            _candidates: &fsl_route::CandidateOutcome,
            _bounds: &filament_exact::Bounds,
            _storage: &filament_exact::StorageBudget,
            _cancel: &filament_exact::Cancel,
        ) -> Result<
            (
                fsl_route::routing::RouteDisposition,
                Option<fsl_analyze::analyze::DispositionDiagnostic>,
            ),
            filament_exact::Stop,
        > {
            panic!("plain function calls do not negotiate witness items")
        }
    }

    #[trace("FR-100-AC-27", "FR-279-AC-7", "FR-295-AC-4", "FR-296-AC-4")]
    #[test]
    fn linked_jit_identity_survives_plain_and_requirement_calls() {
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join("unit.native"),
        "language \"ix:native\" edition \"1-draft\"; profile v = \"filament.value.complete/v1\"; function seven using v(): Integer pure { 7 }").unwrap();
        let path = directory.path().join("run.json");
        let backends = SuppliedBackends {
            jit: Some(&fsl_jit::Jit),
            aot: None,
        };
        for requirements in [None, Some(json!({}))] {
            let mut call = json!({"function":"seven", "arguments":[]});
            if let Some(requirements) = requirements {
                call["requirements"] = requirements;
            }
            std::fs::write(&path, serde_json::to_vec(&json!({"format":"native-run/1", "request": {
            "models":[], "program":{"source":{"file":"unit.native", "authority":"backend-contract", "identity":"unit", "document":"Contract", "formal_revision":1}}, "call":call,
        }})).unwrap()).unwrap();
            let run = |backend| {
                command::run(&mut RunRequest {
                    execution: Some(RunExecution::supplied(backend, &backends)),
                    ..RunRequest::new(&path, &mut NoWitnessNegotiation)
                })
                .expect("the supplied backend runs")
            };
            let interpreted = run(ExecutionBackendChoice::Interpreter);
            let supplied = run(ExecutionBackendChoice::Jit);
            assert_eq!(interpreted.value.as_value()["backend"], "interpreter");
            assert_eq!(supplied.value.as_value()["backend"], "jit");
            assert_eq!(
                fsl_command::outcome_format::outcome_document_bytes(
                    interpreted.outcome.as_ref().unwrap()
                )
                .unwrap(),
                fsl_command::outcome_format::outcome_document_bytes(
                    supplied.outcome.as_ref().unwrap()
                )
                .unwrap()
            );
            assert_eq!(
                interpreted.value.as_value()["outcome"],
                supplied.value.as_value()["outcome"]
            );
        }
    }
}
