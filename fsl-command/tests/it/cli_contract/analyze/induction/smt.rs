// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked source, package and offline authored induction contracts.

use super::*;
use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine as _};
#[cfg(feature = "test-support")]
use fsl_analyze::provider::InductionQueries;
use fsl_analyze::provider::{
    InductionEncodingRefusal, InductionEvidenceRefusal, InductionInvocation,
    InductionInvocationEvidence, InductionQueryPart,
};
use fsl_eval::context::EvalContext;
use fsl_foundation::Setting;
use fsl_package::{AnalysisView, BarePackage};
use fsl_replay::{
    check_authored_induction_smt_proof, AuthoredInductionSmtCertificate, CertificateRule,
    CrossCheck, CrossCheckRun, CrossCheckVerdict, IncompleteCause, RefutedQuery, SmtEncodingLimits,
    SmtProofCheck, SolverStatus,
};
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

const NEGATIVE_STEP: &str = "
predicate Q using values(n: Integer): Boolean { n <= 0 or 1 <= n }
predicate QB using values(b: Integer): Boolean { 0 <= b }
predicate QS using values(x: Integer, y: Integer): Boolean { x <= 0 and y = x + -1 }
function QR using values(x: Integer): Integer pure { if x <= 0 then 0 - x else 0 }
induction Reversed of Q { base QB; step QS; order QR; }
predicate FalseProperty using values(n: Integer): Boolean { 0 < n }
induction FalseBase of FalseProperty { base B; step S; order O; }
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
        if self.response == b"sat\n" {
            return SolverStatus::Sat;
        }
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
            "--produce-proofs",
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
struct ExactCertificateRefusal {
    solver: PathBuf,
    adverse_document: Option<Arc<OnceLock<Value>>>,
}

impl ExternalProvider for ExactCertificateRefusal {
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
        let [item] = request.items() else {
            panic!("one exact induction was selected");
        };
        let selected = request.induction_selection(item.index()).unwrap();
        let queries = selected
            .encode(&SmtEncodingLimits::default(), output, &exec)
            .unwrap();
        assert!(queries.has_exact_coordinates());
        for part in [InductionQueryPart::Base, InductionQueryPart::Step] {
            assert!(queries.bytes(part).starts_with(b"(set-logic QF_LIA)\n"));
        }
        let run = |part, attempt| {
            let invocation = selected
                .invocation(&queries, part, NonZeroU64::new(attempt).unwrap())
                .unwrap();
            let response = proof(&self.solver, invocation.query_bytes());
            ProofRun {
                invocation,
                response,
            }
        };
        let base = run(InductionQueryPart::Base, 1);
        let step = run(InductionQueryPart::Step, 2);
        let refusal = selected
            .certified_answer(&queries, &base, &step, output, &mut exec)
            .expect_err("the real cvc5 proof contains an unchecked rule");
        assert!(
            matches!(
                &refusal,
                InductionEvidenceRefusal::Unverified(SmtProofCheck::Unverifiable {
                    part: fsl_replay::QueryPart::Base,
                    ..
                })
            ),
            "expected the independent checker's unchecked Base command, got {refusal:?}",
        );
        if let Some(adverse) = &self.adverse_document {
            let package = request.package();
            let graph = fsl_replay::WireGraph::read_package_bytes_bounded(
                package.bytes(),
                exec.bounds(),
                exec.builder(),
            )
            .unwrap();
            let scope = fsl_analyze::provider::AuthoredInductionScope::from_input(
                selected.target(),
                selected.original_index(),
                package.name(),
                package.bytes(),
                request.dependencies().iter().map(|dependency| {
                    (dependency.identity.as_str(), dependency.package.as_slice())
                }),
                &graph,
                &exec,
            )
            .unwrap();
            let part = |run: &ProofRun<'_, '_>| {
                json!({
                    "query": URL_SAFE_NO_PAD.encode(run.invocation.query_bytes()),
                    "proof": URL_SAFE_NO_PAD.encode(run.proof().unwrap()),
                })
            };
            // Negative fixture only: the production checker refused this real
            // proof. Test what happens if stored evidence claims acceptance anyway.
            adverse
                .set(json!({
                    "identity": scope.certificate_identity(selected.target()).unwrap(),
                    "checker": "smt-proof",
                    "accepted": true,
                    "document": {
                        "format": "authored-induction-smt/2",
                        "encoding": "alethe",
                        "scope": scope,
                        "base": part(&base),
                        "step": part(&step),
                    }
                }))
                .unwrap();
        }
        Ok(vec![selected
            .evidence_refusal_answer(refusal, &exec)
            .unwrap()])
    }
}

#[test]
#[ignore = "requires the qualification cvc5 in QSL_4480_CVC5"]
#[trace("FR-621-AC-51")]
fn exact_induction_keeps_unchecked_proof_refused_in_source_and_package() {
    let solver = PathBuf::from(std::env::var_os("QSL_4480_CVC5").unwrap());
    for (domain, zero, middle) in [
        ("Rational[0, 1; 1, 2]", "rational(0, 1)", "rational(1, 2)"),
        (
            "Decimal[0, 2; 1, 1; exact]",
            "decimal(0, 1)",
            "decimal(1, 1)",
        ),
    ] {
        let source = format!(
            r#"
language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
predicate P using v(x: {domain}): Boolean {{ x = x }}
predicate B using v(x: {domain}): Boolean {{ true }}
predicate S using v(x: {domain}, y: {domain}): Boolean {{
    y = x + {zero} and x = {zero} and x = {middle}
}}
function O using v(x: {domain}): Integer pure {{
    if x = {zero} then 0 else if x = {middle} then 1 else 2
}}
induction I of P {{ base B; step S; order O; }}
"#
        );
        let mut input = request(json!([{"claim":"P","kind":"value-validity","backend":BACKEND}]));
        let provision = input["request"].as_object_mut().unwrap();
        provision.insert("models".to_owned(), json!([]));
        provision.remove("documents");
        let (case, inputs) = checked_source_and_package(&source, input);
        for input in &inputs {
            let engine = exact_induction_engine(Box::new(ExactCertificateRefusal {
                solver: solver.clone(),
                adverse_document: None,
            }));
            let document = prove(&case, input, vec![engine]);
            let item = &document["items"][0];
            assert_eq!(item["record"]["result"], "incomplete", "{domain}: {item}");
            assert_eq!(
                item["record"]["cause"],
                json!({"kind":"bounded-search-incomplete","reason":"certificate-unchecked"}),
                "{domain}: {item}"
            );
            assert!(item.get("certificate").is_none(), "{domain}: {item}");
        }
        check_exact_cold_package_refusals(&case, &inputs[1], solver.clone());
    }
}

fn exact_induction_engine(provider: Box<dyn ExternalProvider>) -> Engine {
    use filament_checked::model::capability::Capability;

    let descriptor = BackendDescriptor::new(
        Candidate::new(fsl_foundation::BackendId::new(BACKEND)),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [
            (Capability::ValueValidity, Mode::Unbounded),
            (Capability::ValueValidity, Mode::Bounded),
        ],
        Some([fsl_foundation::bound::DomainKind::Integer].into()),
        None,
    )
    .unwrap()
    .with_obligation_forms([ObligationForm::Induction])
    .with_induction();
    Engine::external(
        descriptor,
        BackendTool::new(BACKEND, "1").unwrap(),
        provider,
    )
    .unwrap()
}

fn check_exact_cold_package_refusals(case: &Case, input: &Value, solver: PathBuf) {
    use sha2::{Digest, Sha256};

    let path = case.json("analyze.json", input);
    let adverse = Arc::new(OnceLock::new());
    let emitted = command::with_analyze_execution(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        vec![exact_induction_engine(Box::new(ExactCertificateRefusal {
            solver,
            adverse_document: Some(Arc::clone(&adverse)),
        }))],
        &ProviderOptions::default(),
        &Cancel::new(),
        |execution| {
            let (reader, compute) = execution.into_parts();
            let result = compute.execute().unwrap();
            serde_json::from_slice::<Value>(&reader.encode(&result, LIMITS).unwrap()).unwrap()
        },
    )
    .unwrap();

    let mut forged = emitted;
    let item = &mut forged["outcome"]["items"][0];
    assert_eq!(item["record"]["result"], "incomplete");
    let record = item["record"].as_object_mut().unwrap();
    record.insert("cause".to_owned(), Value::Null);
    record.insert("result".to_owned(), json!("proved"));
    record.insert("basis".to_owned(), json!({"type":"inductive","depth":0}));
    record.insert("certification".to_owned(), json!("certified"));
    item["category"] = json!("success");
    let mut certificate = adverse.get().unwrap().clone();
    for field in ["identities", "equality"] {
        let file = format!("{field}.json");
        let bytes = std::fs::read(case.path(&format!("handoff/{file}"))).unwrap();
        certificate["document"]["scope"][field] =
            json!({"name":file,"sha256":format!("{:x}", Sha256::digest(bytes))});
    }
    item["certificate"] = certificate;
    command::with_analyze_execution(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        vec![exact_induction_engine(Box::new(ColdOnly))],
        &ProviderOptions::default(),
        &Cancel::new(),
        |execution| {
            let (reader, _) = execution.into_parts();
            let bytes = serde_json::to_vec(&forged).unwrap();
            let refusal = reader.read(&bytes, LIMITS).err().expect("unchecked proof");
            assert!(
                matches!(
                    &refusal,
                    command::AnalyzeReadError::InductionCertificate(refusal)
                        if matches!(**refusal, InductionEvidenceRefusal::Unverified(
                            SmtProofCheck::Unverifiable { .. }
                        ))
                ),
                "expected unchecked proof, got {refusal:?}"
            );
            for field in ["identities", "equality"] {
                for missing in [true, false] {
                    let mut altered = forged.clone();
                    let scope =
                        &mut altered["outcome"]["items"][0]["certificate"]["document"]["scope"];
                    if missing {
                        scope.as_object_mut().unwrap().remove(field).unwrap();
                    } else {
                        let digest = scope[field]["sha256"].as_str().unwrap();
                        let first = if digest.starts_with('0') { "1" } else { "0" };
                        scope[field]["sha256"] = json!(format!("{first}{}", &digest[1..]));
                    }
                    let bytes = serde_json::to_vec(&altered).unwrap();
                    let refusal = reader.read(&bytes, LIMITS).err().expect("invalid sidecar");
                    assert!(
                        matches!(
                            &refusal,
                            command::AnalyzeReadError::InductionCertificate(refusal)
                                if matches!(**refusal, InductionEvidenceRefusal::ScopeMismatch(member)
                                    if member == field)
                        ),
                        "expected scope mismatch for {field} with missing={missing}, got {refusal:?}"
                    );
                }
            }
        },
    )
    .unwrap();
}

#[derive(Debug)]
struct Certified {
    solver: PathBuf,
    limit: Option<(Setting, u64)>,
}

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
        let mut proof_parts = Vec::new();
        #[cfg(feature = "test-support")]
        let mut encodings = Vec::new();
        for item in request.items() {
            let selected = request.induction_selection(item.index()).unwrap();
            let limits = SmtEncodingLimits::default();
            let queries = selected.encode(&limits, output, &exec).unwrap();
            let run = |part, attempt| {
                let invocation = selected
                    .invocation(&queries, part, NonZeroU64::new(attempt).unwrap())
                    .unwrap();
                let response = proof(&self.solver, invocation.query_bytes());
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
            let checked = selected.certified_answer(&queries, &base, &step, output, &mut exec);
            let mut answer = if let Some((setting, bound)) = self.limit {
                let refusal = checked.expect_err("the caller bound must deny proof credit");
                let InductionEvidenceRefusal::Unverified(SmtProofCheck::Stopped(
                    IncompleteCause::Stopped { stop },
                )) = &refusal
                else {
                    panic!("expected the original checker bound, got {refusal:?}");
                };
                assert_eq!(stop.setting, Some(setting.name()));
                assert_eq!(stop.bound, Some(bound));
                selected.evidence_refusal_answer(refusal, &exec).unwrap()
            } else {
                checked.unwrap_or_else(|error| {
                    panic!(
                        "{error:?}\nBase:\n{}\nStep:\n{}",
                        String::from_utf8_lossy(base.invocation.query_bytes()),
                        String::from_utf8_lossy(step.invocation.query_bytes()),
                    )
                })
            };
            if self.limit.is_none() && request.evidence_mode().is_checked() {
                let part = |run: &ProofRun<'_, '_>| RefutedQuery {
                    query: run.invocation.query_bytes().to_vec(),
                    proof: run.proof().unwrap().to_vec(),
                };
                proof_parts.push(AuthoredInductionSmtCertificate {
                    base: part(&base),
                    step: part(&step),
                });
                #[cfg(feature = "test-support")]
                encodings.push((
                    queries.clone(),
                    [base.response.clone(), step.response.clone()],
                ));
                let second = |part, attempt| ProofRun {
                    invocation: selected
                        .invocation(&queries, part, NonZeroU64::new(attempt).unwrap())
                        .unwrap(),
                    response: b"unsat\n".to_vec(),
                };
                let z3_base = second(InductionQueryPart::Base, 3);
                let mut z3_step = second(InductionQueryPart::Step, 4);
                let primary = [base.invocation.attempt(), step.invocation.attempt()];
                let run = CrossCheckRun::Ran(CrossCheck {
                    tool: "z3".into(),
                    verdict: CrossCheckVerdict::Proved,
                });
                for invalid in [
                    [&z3_step as &dyn InductionInvocationEvidence, &z3_base],
                    [&base as &dyn InductionInvocationEvidence, &z3_step],
                ] {
                    assert!(selected
                        .attach_cross_check(&queries, &mut answer, &primary, &invalid, run.clone(),)
                        .is_err());
                }
                z3_step.response = b"sat\n".to_vec();
                let refuted = CrossCheckRun::Ran(CrossCheck {
                    tool: "z3".into(),
                    verdict: CrossCheckVerdict::Refuted,
                });
                assert!(selected
                    .attach_cross_check(
                        &queries,
                        &mut answer,
                        &primary,
                        &[&z3_base, &z3_step],
                        refuted
                    )
                    .is_err());
                selected
                    .attach_cross_check(
                        &queries,
                        &mut answer,
                        &primary,
                        &[&z3_base, &z3_step],
                        CrossCheckRun::Ran(CrossCheck {
                            tool: "z3".into(),
                            verdict: CrossCheckVerdict::Inconclusive,
                        }),
                    )
                    .unwrap();
                request
                    .attach_smt_cross_check_tool(
                        item.index(),
                        &mut answer,
                        BackendTool::new("z3", "4.16.0").unwrap(),
                    )
                    .unwrap();
            }
            answers.push(answer);
        }
        #[cfg(feature = "test-support")]
        if let [(first, _), (sibling, responses)] = encodings.as_slice() {
            check_foreign_live_handoff(request, first, sibling, responses, output, &mut exec);
        }
        if let [_, sibling] = proof_parts.as_slice() {
            check_false_obligation(request, sibling, &mut exec);
        }
        Ok(answers)
    }
}

#[cfg(feature = "test-support")]
fn check_foreign_live_handoff(
    request: &ProviderRequest<'_>,
    first: &InductionQueries,
    sibling: &InductionQueries,
    responses: &[Vec<u8>; 2],
    output: &mut OutputAdmission,
    exec: &mut EvalContext<'_>,
) {
    let selected = request
        .induction_selection(request.items()[0].index())
        .unwrap();
    let candidate = first.with_sibling_proof_parts_for_test(sibling);
    let evidence = |part, attempt, response: &Vec<u8>| ProofRun {
        invocation: selected
            .invocation(&candidate, part, NonZeroU64::new(attempt).unwrap())
            .unwrap(),
        response: response.clone(),
    };
    let base = evidence(InductionQueryPart::Base, 5, &responses[0]);
    let step = evidence(InductionQueryPart::Step, 6, &responses[1]);
    assert!(
        matches!(selected.certified_answer(&candidate, &base, &step, output, exec),
        Err(InductionEvidenceRefusal::Rejected(rejection))
            if rejection.rule == CertificateRule::QueryMismatch)
    );
}

fn check_false_obligation(
    request: &ProviderRequest<'_>,
    sibling: &AuthoredInductionSmtCertificate,
    exec: &mut EvalContext<'_>,
) {
    let evidence = fsl_package::checked_package_evidence(&Default::default(), &Default::default())
        .expect("model-free package evidence");
    let checked = fsl_package::admit_checked_package_with_catalog(
        request.package().bytes(),
        &evidence,
        &Default::default(),
        fsl_package::V2ReadLimits::fixture(),
        exec.bounds(),
        exec.builder(),
    )
    .unwrap();
    // R-65 corpus control. At n = 0, B is true and FalseProperty is
    // false, so the checked Base violation formula is satisfiable.
    let view = BarePackage::new(&checked);
    let declaration = view.value_function("FalseProperty").unwrap();
    let clause = view
        .value_function_clause(&declaration, exec.bounds(), exec.builder())
        .unwrap()
        .unwrap();
    let occurrence = clause
        .occurrences
        .iter()
        .find(|key| matches!(key.origin().role().as_str(), "claim" | "declaration"))
        .unwrap();
    let limits = fsl_replay::CertificateCheckLimits::default();
    let refused = check_authored_induction_smt_proof(&checked, occurrence, sibling, &limits, exec)
        .expect_err("a valid sibling refutation must fail for the false claim");
    assert_eq!(refused.rule, CertificateRule::QueryMismatch);
}

#[derive(Debug)]
struct ColdOnly;

impl ExternalProvider for ColdOnly {
    fn settle(
        &self,
        _: &ProviderRequest<'_>,
        _: &Cancel,
        _: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        panic!("cold readback must not run the provider")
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
predicate P using values(n: Sequence<Integer>): Boolean { 1 = 1 }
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
        let (case, inputs) =
            paths_for_source(&source, json!([{"claim":"P","kind":"value-validity"}]));
        for input in inputs {
            let engine = induction_engine(Box::new(CheckProjection(Some(refusal.clone()))));
            let document = prove(&case, &input, vec![engine]);
            let item = &document["items"][0];
            assert_eq!(item["record"]["result"], "unsupported", "{name}: {item}");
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
        item["record"]["cross_check"],
        json!({"tool":"z3","verdict":"inconclusive"}),
    );
    assert_eq!(
        item["accounting"]["cross_check_tool"],
        json!({"name":"z3","version":"4.16.0"}),
    );
    assert_eq!(
        item["certificate"]["document"]["format"],
        "authored-induction-smt/1",
    );
    let certificate = &item["certificate"];
    let held = certificate["document"]["scope"]["claim"]["path"]
        .as_array()
        .unwrap();
    let structural = certificate["identity"]["node_id"]["path"]
        .as_array()
        .unwrap();
    assert_eq!(held.len(), structural.len());
    assert!(held
        .iter()
        .zip(structural)
        .any(|(held, structural)| { held["node"].is_u64() && structural["path"].is_array() }));
}

fn check_caller_limits(case: &Case, input: &Value, stored: &Value, solver: &Path) {
    for setting in [
        Setting::CertificateCheckMaxCertificateBytes,
        Setting::CertificateCheckMaxCertificateEdges,
    ] {
        let bound = 1;
        let mut limits = CommandLimits::analyze();
        limits.set(setting, bound).unwrap();
        command::with_analyze_execution(
            &case.json("analyze.json", input),
            RunLimits::default(),
            &limits,
            &mut crate::negotiation::Fr290,
            vec![induction_engine(Box::new(Certified {
                solver: solver.to_owned(),
                limit: Some((setting, bound)),
            }))],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let meaning = execution.canonical_request(LIMITS.bytes).unwrap();
                let (reader, compute) = execution.into_parts();
                let live = compute.execute().unwrap();
                let item = &live.value.as_value()["items"][0];
                assert_eq!(item["record"]["result"], "incomplete", "{item}");
                assert!(item.get("certificate").is_none());

                // Bind this read to its actual request and substitute only
                // the result previously proved under a larger check budget.
                let mut altered = stored.clone();
                altered["meaning"] = json!(meaning);
                let checked = reader.read(&serde_json::to_vec(&altered).unwrap(), LIMITS);
                let Err(command::AnalyzeReadError::ReplayStopped(
                    fsl_replay_base::outcome::Stop::Stopped(stop),
                )) = checked
                else {
                    panic!("persisted proof did not preserve the checker bound");
                };
                assert_eq!(stop.setting, Some(setting.name()));
                assert_eq!(stop.bound, Some(bound));
            },
        )
        .unwrap();
    }
}

#[test]
#[ignore = "requires the qualification cvc5 in QSL_4480_CVC5"]
#[trace(
    "FR-1051-AC-16",
    "FR-1051-AC-20",
    "FR-1064-AC-12",
    "FR-621-AC-48",
    "FR-621-AC-49",
    "FR-621-AC-50",
    "FR-621-AC-51"
)]
fn checked_induction_round_trips_from_source_and_package() {
    let solver = PathBuf::from(std::env::var_os("QSL_4480_CVC5").unwrap());
    let engine = || {
        induction_engine(Box::new(Certified {
            solver: solver.clone(),
            limit: None,
        }))
    };
    let source = format!("language \"ix:native\" edition \"1-draft\";\nprofile values = \"filament.value.complete/v1\";\n{POSITIVE}\n{NEGATIVE_STEP}");
    let mut input = request(json!([
        {"claim":"P","kind":"value-validity","backend":BACKEND},
        {"claim":"Q","kind":"value-validity","backend":BACKEND},
    ]));
    let provision = input["request"].as_object_mut().unwrap();
    provision.insert("models".to_owned(), json!([]));
    provision.remove("documents");
    let (case, inputs) = checked_source_and_package(&source, input);
    let mut exact_queries = None;
    for mut input in inputs {
        let ordinary = prove(&case, &input, vec![engine()]);
        let ordinary_items = ordinary["items"].as_array().unwrap();
        assert_eq!(ordinary_items.len(), 2);
        for (position, (item, claim)) in ordinary_items.iter().zip(["P", "Q"]).enumerate() {
            assert_eq!(item["request_index"], position);
            assert_eq!(item["claim_name"], claim);
            assert_eq!(item["record"]["result"], "proved", "{item}");
            assert_eq!(item["record"]["certification"], "uncertified", "{item}");
            assert_eq!(item["checking"], "not-checked", "{item}");
            assert!(item.get("certificate").is_none(), "{item}");
        }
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
                assert_eq!(result.exit_code, 0);
                assert!(reader.encode(&result, LIMITS).is_err());
            },
        )
        .unwrap();

        input["request"]["evidence"] = json!("checked");
        let document = prove(&case, &input, vec![engine()]);
        let checked_items = document["items"].as_array().unwrap();
        assert_eq!(checked_items.len(), ordinary_items.len());
        for (checked, ordinary) in checked_items.iter().zip(ordinary_items) {
            assert_eq!(checked["request_index"], ordinary["request_index"]);
            assert_eq!(checked["request"], ordinary["request"]);
        }
        check_certificate(&document["items"][0]);
        check_certificate(&document["items"][1]);
        let stored = command::with_analyze_execution(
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
                let replayed = reader.read(&bytes, LIMITS).unwrap();
                let tool = replayed
                    .document()
                    .accounting(0)
                    .unwrap()
                    .cross_check_tool()
                    .unwrap();
                assert_eq!((tool.name(), tool.version()), ("z3", "4.16.0"));
                let record = &replayed.facts().records[0];
                assert_eq!(
                    record.value().certification(),
                    Some(fsl_replay::Certification::Certified),
                );
                assert_eq!(
                    record.cross_check(),
                    Some(&CrossCheck {
                        tool: "z3".to_owned(),
                        verdict: CrossCheckVerdict::Inconclusive,
                    }),
                );
                let stored: Value = serde_json::from_slice(&bytes).unwrap();
                let item = &stored["outcome"]["items"][0];
                check_certificate(item);
                let mut positional = stored.clone();
                positional["outcome"]["items"][0]["record"]["cross_check"] =
                    json!(["z3", "inconclusive"]);
                assert!(reader
                    .read(&serde_json::to_vec(&positional).unwrap(), LIMITS)
                    .is_err());
                let mut older = stored.clone();
                older["outcome"]["items"][0]["accounting"]
                    .as_object_mut()
                    .unwrap()
                    .remove("cross_check_tool");
                assert!(reader
                    .read(&serde_json::to_vec(&older).unwrap(), LIMITS)
                    .unwrap()
                    .document()
                    .accounting(0)
                    .unwrap()
                    .cross_check_tool()
                    .is_none());
                older["outcome"]["items"][0]["accounting"]["cross_check_tool"] =
                    json!(["z3", "4.16.0"]);
                assert!(reader
                    .read(&serde_json::to_vec(&older).unwrap(), LIMITS)
                    .is_err());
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
                reject(&|certificate| {
                    certificate["document"]["scope"]
                        .as_object_mut()
                        .unwrap()
                        .remove("claim");
                });
                reject(&|certificate| certificate["document"]["unchecked"] = true.into());
                reject(&|certificate| {
                    certificate["identity"]["node_id"] =
                        certificate["document"]["scope"]["claim"].clone();
                });
                reject(&|certificate| {
                    certificate["document"]["base"]["query"] = queries[1].clone()
                });
                reject(&|certificate| certificate["document"]["step"]["proof"] = "aG9sZQ".into());

                let mut wrong_request = stored.clone();
                wrong_request["outcome"]["items"][0]["request"]["claim"]["occurrence"]["ordinal"] =
                    1.into();
                assert!(reader
                    .read(&serde_json::to_vec(&wrong_request).unwrap(), LIMITS)
                    .is_err());

                let mut altered = stored.clone();
                let proof =
                    &mut altered["outcome"]["items"][0]["certificate"]["document"]["step"]["proof"];
                let mut commands =
                    String::from_utf8(URL_SAFE_NO_PAD.decode(proof.as_str().unwrap()).unwrap())
                        .unwrap();
                let rule = commands.find(":rule ").unwrap() + ":rule ".len();
                let end = commands[rule..]
                    .find(|character: char| character.is_ascii_whitespace() || character == ')')
                    .unwrap();
                commands.replace_range(rule..rule + end, "authored_unapproved_rule");
                *proof = URL_SAFE_NO_PAD.encode(commands).into();
                assert!(matches!(
                    reader.read(&serde_json::to_vec(&altered).unwrap(), LIMITS),
                    Err(command::AnalyzeReadError::InductionCertificate(refusal))
                        if matches!(*refusal, InductionEvidenceRefusal::Unverified(
                            SmtProofCheck::Unverifiable { .. }
                        ))
                ));
                stored
            },
        )
        .unwrap();
        check_cold_readback(&case, &input, &stored);
        check_caller_limits(&case, &input, &stored, &solver);
    }
}

fn check_cold_readback(case: &Case, input: &Value, original: &Value) {
    command::with_analyze_execution(
        &case.json("analyze.json", input),
        RunLimits::default(),
        &CommandLimits::analyze(),
        &mut crate::negotiation::Fr290,
        vec![induction_engine(Box::new(ColdOnly))],
        &ProviderOptions::default(),
        &Cancel::new(),
        |execution| {
            let (reader, _) = execution.into_parts();
            let bytes = serde_json::to_vec(original).unwrap();
            let accepted = reader.read(&bytes, LIMITS).unwrap();
            for record in &accepted.facts().records {
                assert_eq!(
                    record.value().certification(),
                    Some(fsl_replay::Certification::Certified)
                );
            }

            let integer = &original["outcome"]["items"][0]["certificate"]["document"];
            assert_eq!(integer["format"], "authored-induction-smt/1");
            assert!(integer["scope"].get("identities").is_none());
            assert!(integer["scope"].get("equality").is_none());

            for field in ["identities", "equality"] {
                let mut altered = original.clone();
                let document = &mut altered["outcome"]["items"][0]["certificate"]["document"];
                document["scope"][field] = json!({
                    "name": format!("{field}.json"),
                    "sha256": "0".repeat(64),
                });
                let bytes = serde_json::to_vec(&altered).unwrap();
                assert!(matches!(
                    reader.read(&bytes, LIMITS),
                    Err(command::AnalyzeReadError::InductionCertificate(refusal))
                        if matches!(*refusal, InductionEvidenceRefusal::ScopeMismatch(member)
                            if member == field)
                ));

                altered["outcome"]["items"][0]["certificate"]["document"]["scope"][field] =
                    Value::Null;
                let bytes = serde_json::to_vec(&altered).unwrap();
                assert!(matches!(
                    reader.read(&bytes, LIMITS),
                    Err(command::AnalyzeReadError::Json(_))
                ));
            }

            for format in ["authored-induction-smt/unknown", "authored-induction-smt/2"] {
                let mut altered = original.clone();
                let document = &mut altered["outcome"]["items"][0]["certificate"]["document"];
                document["format"] = format.into();
                if format == "authored-induction-smt/2" {
                    for file in ["identities", "equality"] {
                        document["scope"][file] = json!({
                            "name": format!("{file}.json"),
                            "sha256": "0".repeat(64),
                        });
                    }
                }
                let bytes = serde_json::to_vec(&altered).unwrap();
                assert!(matches!(reader.read(&bytes, LIMITS),
                        Err(command::AnalyzeReadError::InductionCertificate(refusal))
                            if matches!(*refusal, InductionEvidenceRefusal::Response)));
            }

            let mut foreign = original.clone();
            let sibling = &original["outcome"]["items"][1]["certificate"]["document"];
            let selected = &mut foreign["outcome"]["items"][0]["certificate"]["document"];
            for role in ["base", "step"] {
                assert_ne!(selected[role]["query"], sibling[role]["query"]);
                selected[role] = sibling[role].clone();
            }
            let bytes = serde_json::to_vec(&foreign).unwrap();
            assert!(matches!(reader.read(&bytes, LIMITS),
                Err(command::AnalyzeReadError::InductionCertificate(refusal))
                    if matches!(refusal.as_ref(), InductionEvidenceRefusal::Rejected(rejection)
                        if rejection.rule == CertificateRule::QueryMismatch)));
        },
    )
    .unwrap();
}
