// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked source, package and offline authored induction contracts.

use super::*;
use fsl_analyze::provider::{
    InductionEncodingRefusal, InductionInvocation, InductionInvocationEvidence, InductionQueryPart,
};
use fsl_eval::context::EvalContext;
use fsl_replay::{SmtEncodingLimits, SolverStatus};
use std::io::Write;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const POSITIVE: &str = "
predicate P using values(n: Integer): Boolean { n <= 0 or 1 <= n }
predicate B using values(b: Integer): Boolean { b <= 0 }
predicate S using values(x: Integer, y: Integer): Boolean { 0 <= x and y = x + 1 }
function O using values(x: Integer): Integer pure { if 0 <= x then x else 0 }
induction Nontrivial of P { base B; step S; order O; }
";

struct ProofRun<'s, 'r> {
    invocation: InductionInvocation<'s, 'r>,
    response: Vec<u8>,
}

impl InductionInvocationEvidence for ProofRun<'_, '_> {
    fn invocation(&self) -> &InductionInvocation<'_, '_> {
        &self.invocation
    }

    fn status(&self) -> SolverStatus {
        assert!(self.response.starts_with(b"unsat\n"));
        SolverStatus::Unsat
    }

    fn stdout(&self) -> Option<&[u8]> {
        Some(&self.response)
    }

    fn model(&self) -> Option<&[u8]> {
        None
    }

    fn proof(&self) -> Option<&[u8]> {
        self.response
            .strip_prefix(b"unsat\n(")?
            .strip_suffix(b")\n")
    }
}

fn proof(path: &Path, query: &[u8]) -> Vec<u8> {
    let mut child = Command::new(path)
        .args([
            "--lang=smt2",
            "--tlimit=1000",
            "--dump-proofs",
            "--proof-format-mode=alethe",
            "--proof-granularity=dsl-rewrite-strict",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start the qualification cvc5");
    child.stdin.take().unwrap().write_all(query).unwrap();
    let captured = child.wait_with_output().unwrap();
    assert!(
        captured.status.success() && captured.stdout.starts_with(b"unsat\n"),
        "query:\n{}\nresponse:\n{}\n{}",
        String::from_utf8_lossy(query),
        String::from_utf8_lossy(&captured.stdout),
        String::from_utf8_lossy(&captured.stderr),
    );
    captured.stdout
}

#[derive(Debug)]
struct Certified(PathBuf);

impl ExternalProvider for Certified {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        output: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        let bounds = filament_exact::Bounds::new(
            fsl_replay_base::limits::default_value_limits(),
            cancel.clone(),
        );
        let mut exec = EvalContext::route_root_with_owner(
            &bounds,
            StorageBudget::new(StorageClass::Workspace, 67_108_864),
        );
        let mut answers = Vec::new();
        for item in request.items() {
            let selected = request.induction_selection(item.index()).unwrap();
            let limits = SmtEncodingLimits::default();
            let queries = selected.encode(&limits, output, &exec).unwrap();
            let run = |part, attempt| {
                let invocation = selected
                    .invocation(&queries, part, NonZeroU64::new(attempt).unwrap())
                    .unwrap();
                let response = proof(&self.0, invocation.query_bytes());
                ProofRun {
                    invocation,
                    response,
                }
            };
            let base = run(InductionQueryPart::Base, 1);
            let step = run(InductionQueryPart::Step, 2);
            assert!(selected
                .certified_answer(&queries, &step, &base, output, &mut exec)
                .is_err());
            answers.push(
                selected
                    .certified_answer(&queries, &base, &step, output, &mut exec)
                    .unwrap_or_else(|error| {
                        panic!(
                            "{error:?}\nBase:\n{}\nStep:\n{}",
                            String::from_utf8_lossy(base.invocation.query_bytes()),
                            String::from_utf8_lossy(step.invocation.query_bytes()),
                        )
                    }),
            );
        }
        Ok(answers)
    }
}

#[derive(Debug)]
struct CheckProjection(Option<InductionEncodingRefusal>);

impl ExternalProvider for CheckProjection {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        output: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        let bounds = filament_exact::Bounds::new(
            fsl_replay_base::limits::default_value_limits(),
            cancel.clone(),
        );
        let exec = EvalContext::route_root_with_owner(
            &bounds,
            StorageBudget::new(StorageClass::Workspace, 8_388_608),
        );
        Ok(request
            .items()
            .iter()
            .map(|item| {
                let selected = request.induction_selection(item.index()).unwrap();
                match (
                    selected.encode(&SmtEncodingLimits::default(), output, &exec),
                    &self.0,
                ) {
                    (Err(refused), Some(expected)) => {
                        assert_eq!(&refused, expected);
                        selected.unsupported_answer(&refused).unwrap()
                    }
                    (Ok(queries), None) => {
                        let step =
                            std::str::from_utf8(queries.bytes(InductionQueryPart::Step)).unwrap();
                        assert!(step.contains("(= p1 (+ p0 (- 1)))"), "{step}");
                        selected.inconclusive_answer().unwrap()
                    }
                    (Err(refused), None) => panic!("negative predecessor refused: {refused}"),
                    (Ok(_), Some(expected)) => panic!("expected projection refusal: {expected}"),
                }
            })
            .collect())
    }
}

#[test]
#[trace("FR-1064-AC-12")]
fn induction_refusals_name_the_domain_or_predecessor() {
    let sequence = "
predicate P using values(n: Sequence<Integer>): Boolean { true }
predicate B using values(b: Sequence<Integer>): Boolean { true }
predicate S using values(x: Sequence<Integer>, y: Sequence<Integer>): Boolean { false }
function O using values(x: Sequence<Integer>): Integer pure { 0 }
induction SequenceRank of P { base B; step S; order O; }
";
    let cases = [
        (
            sequence.to_owned(),
            InductionEncodingRefusal::Domain,
            "induction-domain",
        ),
        (
            POSITIVE.replace("y = x + 1", "x < y"),
            InductionEncodingRefusal::Predecessor,
            "induction-predecessor",
        ),
        (
            POSITIVE.replace("n <= 0 or 1 <= n", "0 <= n * n"),
            InductionEncodingRefusal::Expression("property"),
            "induction-expression",
        ),
    ];
    for (source, refusal, name) in cases {
        let (case, inputs) = paths_for_source(
            &source,
            json!([{"claim":"P","kind":"value-validity","backend":BACKEND}]),
        );
        for input in inputs {
            let engine = induction_engine(Box::new(CheckProjection(Some(refusal.clone()))));
            let document = prove(&case, &input, vec![engine]);
            let item = &document["items"][0];
            assert_eq!(item["record"]["result"], "unsupported", "{item}");
            assert_eq!(item["record"]["diagnostic"]["detail"]["form"], name);
        }
    }
}

#[test]
#[trace("FR-1064-AC-12")]
fn checked_negative_predecessor_literal_has_the_same_role_in_both_paths() {
    let (case, inputs) = paths_for_source(
        &POSITIVE.replace("y = x + 1", "y = x + -1"),
        json!([{"claim":"P","kind":"value-validity","backend":BACKEND}]),
    );
    for input in inputs {
        let engine = induction_engine(Box::new(CheckProjection(None)));
        let document = prove(&case, &input, vec![engine]);
        assert_eq!(document["items"][0]["record"]["result"], "inconclusive");
    }
}

fn check_certificate(item: &Value) {
    assert_eq!(item["record"]["result"], "proved", "{item}");
    assert_eq!(item["record"]["certification"], "certified", "{item}");
    assert_eq!(
        item["record"]["basis"],
        json!({"type":"inductive","depth":0}),
    );
    assert_eq!(
        item["certificate"]["document"]["format"],
        "authored-induction-smt/1",
    );
}

#[test]
#[ignore = "requires the qualification cvc5 in QSL_4480_CVC5"]
#[trace("FR-1064-AC-12", "FR-621-AC-48")]
fn checked_induction_round_trips_from_source_and_package() {
    let solver = PathBuf::from(std::env::var_os("QSL_4480_CVC5").unwrap());
    let engine = || induction_engine(Box::new(Certified(solver.clone())));
    let (case, inputs) = paths_for_source(
        POSITIVE,
        json!([{"claim":"P","kind":"value-validity","backend":BACKEND}]),
    );
    let mut exact_queries = None;
    for input in inputs {
        let document = prove(&case, &input, vec![engine()]);
        check_certificate(&document["items"][0]);
        command::with_analyze_execution(
            &case.json("analyze.json", &input),
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            vec![engine()],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let result = compute.execute().unwrap();
                let bytes = reader.encode(&result, LIMITS).unwrap();
                reader.read(&bytes, LIMITS).unwrap();
                let stored: Value = serde_json::from_slice(&bytes).unwrap();
                let item = &stored["outcome"]["items"][0];
                check_certificate(item);
                let certificate = &item["certificate"]["document"];
                let queries = [
                    certificate["base"]["query"].clone(),
                    certificate["step"]["query"].clone(),
                ];
                if let Some(previous) = exact_queries.replace(queries.clone()) {
                    assert_eq!(previous, queries);
                }

                let reject = |change: &dyn Fn(&mut Value)| {
                    let mut altered = stored.clone();
                    change(&mut altered["outcome"]["items"][0]["certificate"]);
                    assert!(reader
                        .read(&serde_json::to_vec(&altered).unwrap(), LIMITS)
                        .is_err());
                };
                reject(&|certificate| *certificate = Value::Null);
                reject(&|certificate| {
                    certificate["document"]
                        .as_object_mut()
                        .unwrap()
                        .remove("step");
                });
                reject(&|certificate| certificate["document"]["scope"]["request_index"] = 1.into());
                reject(&|certificate| certificate["document"]["unchecked"] = true.into());
                reject(&|certificate| {
                    certificate["document"]["base"]["query"] = queries[1].clone()
                });
                reject(&|certificate| certificate["document"]["step"]["proof"] = "aG9sZQ".into());
            },
        )
        .unwrap();
    }
}
