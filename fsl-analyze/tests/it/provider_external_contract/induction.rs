// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bound induction evidence across repeated occurrences and provider invocations.

use super::*;
use filament_exact::ValueType;
use fsl_route::ProviderParty;

const EXTENT: ExtentClassification = ExtentClassification::Unbounded {
    finite_bound_available: false,
};

fn induction_fixture(property: bool, base: bool) -> Fixture {
    let property = if property { "x = x" } else { "x != x" };
    induction_fixture_from_source(&format!(
        "predicate P using v(x: Integer): Boolean {{ {property} }}
         predicate B using v(x: Integer): Boolean {{ {base} }}
         predicate S using v(x: Integer, y: Integer): Boolean {{ false }}
         function O using v(x: Integer): Integer pure {{ 0 }}
         induction I of P {{ base B; step S; order O; }}"
    ))
}

fn induction_fixture_from_source(declaration: &str) -> Fixture {
    let (package, source) = crate::value_validity_support::package_with_source(declaration);
    let property = package.checked().functions().callable("P").unwrap();
    let body = package
        .checker_record()
        .semantic_graph()
        .node(property.identity().clone())
        .and_then(|node| node.function_body())
        .unwrap();
    let (_, origin, _) = package
        .checker_record()
        .occurrences(fixture_bounds(), fixture_storage())
        .expect("the fixture occurrences fit")
        .find(|(node, origin, _)| *node == body && origin.role().as_str() == "declaration")
        .expect("the selected property has a declaration occurrence");
    let claim = OccurrenceKey::new(body, origin);
    Fixture {
        package,
        source,
        claim,
    }
}

#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug)]
enum RankConditionalControl {
    Arithmetic,
    Guard,
    PartialGuard,
    PartialBranch,
}

#[cfg(feature = "test-support")]
impl RankConditionalControl {
    fn tests_partial_rank(self) -> bool {
        matches!(self, Self::PartialGuard | Self::PartialBranch)
    }
}

#[cfg(feature = "test-support")]
#[derive(Debug)]
struct ExactInductionCandidate {
    holding: bool,
    unrelated_coverage_stop: bool,
    rank_control: Option<RankConditionalControl>,
    original_bytes: Vec<u8>,
    identities: fsl_package::ReadIdentityRows,
    equality: fsl_package::ReadEqualityRows,
}

#[cfg(feature = "test-support")]
impl ExternalProvider for ExactInductionCandidate {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        use fsl_replay::{InductionEncodingRefusal, InductionQueryPart, SmtEncodingLimits};

        let root = crate::route::TestRoot::with_cancel(cancel);
        let mut exec = root.exec();
        request
            .items()
            .iter()
            .map(|item| {
                let selection = request
                    .induction_selection(item.index())
                    .expect("bounded induction");
                let encoding_limits = SmtEncodingLimits::default();
                let production = selection.encode(&encoding_limits, output, &exec);
                let candidate = fsl_replay::encode_exact_induction_candidate(
                    selection.target(),
                    &encoding_limits,
                    output,
                    &exec,
                );
                let evidence =
                    fsl_package::checked_package_evidence(&Default::default(), &Default::default())
                        .expect("model-free package evidence");
                assert_eq!(request.package().bytes(), self.original_bytes.as_slice());
                let checked = fsl_package::admit_checked_package_with_catalog(
                    request.package().bytes(),
                    &evidence,
                    &Default::default(),
                    fsl_package::V2ReadLimits::fixture(),
                    exec.bounds(),
                    exec.builder(),
                )
                .expect("the authored package was independently admitted");
                let matching = fsl_package::BarePackage::new(&checked)
                    .with_supply(
                        fsl_package::BareSupply {
                            identities: &self.identities,
                            equality: Some(&self.equality),
                        },
                        exec.bounds(),
                        exec.builder(),
                    )
                    .expect("the checker joins the original emitted identity and equality rows");
                let limits = fsl_replay::CertificateCheckLimits::default();
                let occurrence = selection.target().claim();
                if matches!(
                    self.rank_control,
                    Some(RankConditionalControl::Arithmetic | RankConditionalControl::Guard)
                ) {
                    assert!(matches!(candidate, Err(InductionEncodingRefusal::Expression("order"))));
                    assert!(matches!(production, Err(InductionEncodingRefusal::Expression("order"))));
                    let empty = || fsl_replay::RefutedQuery {
                        query: Vec::new(),
                        proof: Vec::new(),
                    };
                    let certificate = fsl_replay::AuthoredInductionSmtCertificate {
                        base: empty(),
                        step: empty(),
                    };
                    assert!(matches!(
                        fsl_replay_certificate_check::certificate::smt::check_exact_authored_induction_candidate_proof(
                            &matching, occurrence, &certificate, &limits, &mut exec,
                        ),
                        Ok(fsl_replay::SmtProofCheck::Unencodable { part: fsl_replay::QueryPart::Base }),
                    ));
                    return Ok(selection.inconclusive_answer().expect("unadmitted rank proposes no verdict"));
                }
                let candidate = candidate.expect("finite exact induction candidate encodes");
                let production = production.expect("production exact induction query encodes");
                for part in [InductionQueryPart::Base, InductionQueryPart::Step] {
                    assert_eq!(production.bytes(part), candidate.bytes(part));
                }
                let step = std::str::from_utf8(candidate.bytes(InductionQueryPart::Step)).unwrap();
                assert!(step.starts_with("(set-logic QF_NIA)\n"));
                assert!(step.contains("(div "));
                assert!(step.contains("(* "));
                assert!(!step.contains("(<= (ite") && !step.contains("(>= (ite"));
                let base_query = std::str::from_utf8(candidate.bytes(InductionQueryPart::Base)).unwrap();
                assert!(!base_query.contains("(< (ite") && !base_query.contains("(<= (ite"));
                let partial_rank = self.rank_control.is_some_and(RankConditionalControl::tests_partial_rank);
                if self.holding || matches!(self.rank_control, Some(RankConditionalControl::PartialGuard)) {
                    assert!(!base_query.contains("(ite ") && !step.contains("(ite "));
                }
                if partial_rank {
                    assert!(base_query.contains("(+ p0 p0)"));
                    assert!(step.contains("(+ p1 p1)"));
                }
                if matches!(self.rank_control, Some(RankConditionalControl::PartialBranch)) {
                    assert!(base_query.contains("(ite (= p0 0) true (or "));
                    assert!(step.contains("(ite (= p1 0) true (or "));
                }
                let offset_spelling = step
                    .split_once("(= p1 (+ p0 ")
                    .expect("affine edge")
                    .1
                    .split_once(')')
                    .expect("encoded affine offset")
                    .0;
                let offset =
                    filament_exact::Integer::parse_canonical(offset_spelling, exec.bounds(), exec.builder())
                        .expect("canonical positive offset");
                let coordinate = candidate
                    .decode_exact_coordinate(&offset, &exec)
                    .expect("a checked coordinate lookup");
                match (selection.obligation().domain(), coordinate) {
                    (ValueType::Rational(_), Some(Value::Rational(value))) => {
                        assert_eq!(value.numerator(), &filament_exact::Integer::one());
                        assert_eq!(value.denominator(), &filament_exact::Integer::from(2_u64));
                    }
                    (ValueType::Decimal(_), Some(Value::Decimal(value))) => {
                        assert_eq!(value.normalized().scale(), 1);
                    }
                    (domain, value) => panic!("incorrect inverse for {domain:?}: {value:?}"),
                }
                assert!(candidate
                    .decode_exact_coordinate(&filament_exact::Integer::from(999_u64), &exec)
                    .expect("coordinate lookup finishes")
                    .is_none());
                use fsl_replay::value_check::{
                    NativeInductionCheck, NativeInductionQualificationRefusal,
                };
                assert!(matches!(
                    selection.target().qualify_native_exact_induction(&mut exec, 4, 9, 1),
                    Err(NativeInductionQualificationRefusal::Cases),
                ));
                assert!(matches!(
                    selection
                        .target()
                        .qualify_native_exact_induction(&mut exec, 4, 8, 100),
                    Err(NativeInductionQualificationRefusal::Cases),
                ));
                let native = selection
                    .target()
                    .qualify_native_exact_induction(&mut exec, 4, 9, 100)
                    .expect("native evaluated the complete exact domain and its Cartesian square");
                assert_eq!((native.members, native.edges), (3, 9));
                if self.unrelated_coverage_stop {
                    let coverage: Vec<_> = native.failures.iter().filter(|finding|
                        finding.check == NativeInductionCheck::BaseCoverage).collect();
                    assert_eq!(coverage.len(), 1);
                    assert!(coverage[0].predecessor.is_none() && coverage[0].stop.is_none());
                    assert!(native.failures.iter().any(|finding| {
                        finding.check == NativeInductionCheck::StepProperty
                            && finding.predecessor.is_some() && finding.stop.is_some()
                    }));
                } else if partial_rank {
                    assert_eq!(native.failures.len(), 2, "{:?}", native.failures);
                    assert!(native.failures.iter().any(|finding| {
                        finding.check == NativeInductionCheck::RankFloor
                            && finding.predecessor.is_none() && finding.stop.is_some()
                    }));
                    assert!(native.failures.iter().any(|finding| {
                        finding.check == NativeInductionCheck::RankDescent
                            && finding.predecessor.is_some() && finding.stop.is_some()
                    }));
                } else if self.holding {
                    assert!(native.failures.is_empty(), "{:?}", native.failures);
                } else {
                    assert_eq!(native.failures.len(), 1);
                    let finding = &native.failures[0];
                    assert_eq!(finding.check, NativeInductionCheck::RankDescent);
                    assert!(finding.predecessor.is_some() && finding.stop.is_none());
                }
                let missing = fsl_package::BarePackage::new(&checked);
                let proof_part = |part| fsl_replay::RefutedQuery {
                    query: candidate.bytes(part).to_vec(),
                    proof: Vec::new(),
                };
                let mut certificate = fsl_replay::AuthoredInductionSmtCertificate {
                    base: proof_part(InductionQueryPart::Base),
                    step: proof_part(InductionQueryPart::Step),
                };
                assert!(matches!(
                    fsl_replay_certificate_check::certificate::smt::check_exact_authored_induction_candidate_proof(
                        &missing, occurrence, &certificate, &limits, &mut exec,
                    ),
                    Ok(fsl_replay::SmtProofCheck::Unencodable { .. }),
                ));
                let replaced = fsl_package::ReadEqualityRows::of_rows(
                    &checked, Vec::new(), Vec::new(), Vec::new(),
                );
                let package = fsl_package::BarePackage::new(&checked).with_supply(
                    fsl_package::BareSupply {
                        identities: &self.identities,
                        equality: Some(&replaced),
                    },
                    exec.bounds(),
                    exec.builder(),
                ).expect("a row-free equality witness joins while deferring missing decisions");
                assert!(matches!(
                    fsl_replay_certificate_check::certificate::smt::check_exact_authored_induction_candidate_proof(
                        &package, occurrence, &certificate, &limits, &mut exec,
                    ),
                    Ok(fsl_replay::SmtProofCheck::Unencodable { .. }),
                ));
                let empty_proof = fsl_replay_certificate_check::certificate::smt::check_exact_authored_induction_candidate_proof(
                    &matching,
                    occurrence,
                    &certificate,
                    &limits,
                    &mut exec,
                ).expect_err("the empty proof must be rejected after matching both queries");
                assert_eq!(empty_proof.rule, fsl_replay::CertificateRule::NotRefutation);
                if let Some(solver) = std::env::var_os("FILAMENT_CVC5_BIN") {
                    if partial_rank {
                        for query in [base_query, step] {
                            assert!(run_exact_candidate_solver(&solver, query.as_bytes(), false).starts_with(b"sat\n"));
                        }
                        let witness = candidate.bytes(InductionQueryPart::StepWitness);
                        assert!(run_exact_candidate_solver(&solver, witness, false).starts_with(b"unsat\n"));
                    } else if self.holding {
                        for part in [&mut certificate.base, &mut certificate.step] {
                            let response = run_exact_candidate_solver(&solver, &part.query, true);
                            part.proof = response
                                .strip_prefix(b"unsat\n(")
                                .and_then(|framed| framed.strip_suffix(b")\n"))
                                .expect("cvc5 returned an unsat status and framed Alethe proof")
                                .to_vec();
                        }
                        let checked_proof = fsl_replay_certificate_check::certificate::smt::check_exact_authored_induction_candidate_proof(
                            &matching, occurrence, &certificate, &limits, &mut exec,
                        );
                        check_live_candidate_proof(&certificate, checked_proof, selection.obligation().domain());
                    } else if !self.unrelated_coverage_stop {
                        assert!(run_exact_candidate_solver(&solver, step.as_bytes(), false).starts_with(b"sat\n"));
                        let prefix = step.strip_suffix("(check-sat)\n").expect("canonical closing command");
                        let narrowed = format!(
                            "{prefix}(assert (not (and (= p0 0) (= p1 {offset_spelling}))))\n(check-sat)\n",
                        );
                        assert!(run_exact_candidate_solver(&solver, narrowed.as_bytes(), false)
                            .starts_with(b"unsat\n"));
                        // This differing status leaves the original, fully enumerated rank failure intact.
                        assert_eq!(native.failures[0].check, NativeInductionCheck::RankDescent);
                    }
                }
                certificate.step.query.push(b' ');
                let mismatch = fsl_replay_certificate_check::certificate::smt::check_exact_authored_induction_candidate_proof(
                    &matching,
                    occurrence,
                    &certificate,
                    &limits,
                    &mut exec,
                )
                .expect_err("the independent checker rejects stale exact Step bytes");
                assert_eq!(mismatch.rule, fsl_replay::CertificateRule::QueryMismatch);
                Ok(selection
                    .inconclusive_answer()
                    .expect("the candidate test proposes no verdict"))
            })
            .collect()
    }
}

#[cfg(feature = "test-support")]
fn check_live_candidate_proof(
    certificate: &fsl_replay::AuthoredInductionSmtCertificate,
    result: Result<fsl_replay::SmtProofCheck, fsl_replay::CertificateRejection>,
    domain: &ValueType,
) {
    use fsl_replay::{CertificateLocus, CertificateRule, SmtProofCheck};

    match result {
        Ok(SmtProofCheck::Verified) => {
            eprintln!("exact authored-induction candidate proof group verified for {domain:?}");
        }
        Err(rejection) if rejection.rule == CertificateRule::ProofStepInvalid => {
            let CertificateLocus::ProofStep { part, index } = rejection.at else {
                panic!(
                    "a rejected proof rule must identify its original proof command: {rejection:?}"
                );
            };
            let command = proof_command(certificate, part, index);
            eprintln!("exact authored-induction qualification rejected {domain:?} {part:?} command {index}: {command}");
        }
        Ok(SmtProofCheck::Unverifiable { part, step }) => {
            let command = proof_command(certificate, part, step);
            eprintln!("exact authored-induction qualification has unchecked {domain:?} {part:?} command {step}: {command}");
        }
        other => {
            panic!("unexpected exact authored-induction proof result for {domain:?}: {other:?}")
        }
    }
}

#[cfg(feature = "test-support")]
fn proof_command(
    certificate: &fsl_replay::AuthoredInductionSmtCertificate,
    part: fsl_replay::QueryPart,
    index: u64,
) -> String {
    let proof = match part {
        fsl_replay::QueryPart::Base => &certificate.base.proof,
        fsl_replay::QueryPart::Step { row: None } => &certificate.step.proof,
        _ => panic!("authored induction owns only Base and Step"),
    };
    std::str::from_utf8(proof)
        .expect("cvc5 Alethe commands are UTF-8")
        .lines()
        .filter(|line| !line.trim().is_empty())
        .nth(usize::try_from(index).expect("a proof command index fits usize"))
        .expect("the reported original cvc5 command exists")
        .chars()
        .take(4_096)
        .collect()
}

#[cfg(feature = "test-support")]
fn run_exact_candidate_solver(solver: &std::ffi::OsStr, query: &[u8], proof: bool) -> Vec<u8> {
    use std::io::Write as _;
    use std::process::{Command, Stdio};

    let mut command = Command::new(solver);
    command.arg("--lang=smt2");
    if proof {
        command.args([
            "--produce-proofs",
            "--dump-proofs",
            "--proof-format-mode=alethe",
            "--proof-granularity=dsl-rewrite-strict",
        ]);
    }
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("launch configured cvc5");
    child
        .stdin
        .take()
        .expect("solver stdin")
        .write_all(query)
        .expect("send exact query");
    let result = child.wait_with_output().expect("read cvc5 response");
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    result.stdout
}

#[cfg(feature = "test-support")]
#[test]
#[trace("FR-1064-AC-14", "FSpec-FR-837-AC-1", "FSpec-FR-837-AC-5")]
fn exact_induction_production_path_matches_qualification_and_decodes_original_types() {
    for holding in [false, true] {
        exact_induction_fixture_controls(holding, false, None);
    }
    exact_induction_fixture_controls(false, true, None);
    for nesting in [
        RankConditionalControl::Arithmetic,
        RankConditionalControl::Guard,
        RankConditionalControl::PartialGuard,
        RankConditionalControl::PartialBranch,
    ] {
        exact_induction_fixture_controls(false, false, Some(nesting));
    }
}

#[trace("FR-1064-AC-13", "FSpec-FR-837-AC-1", "FSpec-FR-837-AC-5")]
#[test]
fn structural_induction_decodes_exact_record_witnesses_and_native_replay_controls_them() {
    for (property, should_refute) in [("x = x", false), ("false", true)] {
        let fixture = induction_fixture_from_source(&format!(
            "record Rec {{ bit: Boolean; amount: Rational[0, 1; 1, 2]; }}
             predicate P using v(x: Rec): Boolean {{ {property} }}
             predicate B using v(x: Rec): Boolean {{ true }}
             predicate S using v(x: Rec, y: Rec): Boolean {{ false }}
             function O using v(x: Rec): Integer pure {{ 0 }}
             induction I of P {{ base B; step S; order O; }}"
        ));
        let descriptor = fsl_route::BackendDescriptor::new(
            Candidate::new(BackendId::new(EXTERNAL)),
            ProviderOrigin::Linked,
            ProviderParty::FirstParty,
            [
                (Capability::ValueValidity, Mode::Unbounded),
                (Capability::ValueValidity, Mode::Bounded),
            ],
            None,
            None,
        )
        .unwrap()
        .with_induction();
        let mut engines = Engines::fsl().unwrap();
        engines
            .with(
                Engine::external(
                    descriptor,
                    fsl_analyze::analyze::BackendTool::new("structural-induction-test", "1")
                        .unwrap(),
                    Box::new(StructuralWitnessProvider),
                )
                .unwrap(),
            )
            .unwrap();
        let extent = ExtentClassification::Bounded;
        let (outcome, _) = both_entries_with_items(
            &fixture,
            &engines,
            extent,
            false,
            vec![fixture.item(&engines, extent)],
        );
        if should_refute {
            assert!(matches!(outcome.records[0].value(), TerminalValue::Refuted));
        } else {
            // A deliberately mutated SAT response for the tautological model
            // must not survive the ordinary native replay route.
            assert!(matches!(
                outcome.records[0].value(),
                TerminalValue::Inconclusive(_)
            ));
        }
    }
}

#[derive(Debug)]
struct StructuralWitnessProvider;

impl ExternalProvider for StructuralWitnessProvider {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        use fsl_replay::{InductionQueryPart, SmtEncodingLimits, SolverStatus};
        use std::num::NonZeroU64;

        request
            .items()
            .iter()
            .map(|item| {
                let selection = request
                    .induction_selection(item.index())
                    .expect("the selected item has induction roles");
                let root = crate::route::TestRoot::with_cancel(cancel);
                let mut exec = root.exec();
                let queries = selection
                    .encode(&SmtEncodingLimits::default(), output, &exec)
                    .expect("the bounded record shape has an exact induction layout");
                assert!(queries.has_structural_bindings());
                let base = std::str::from_utf8(queries.bytes(InductionQueryPart::Base))
                    .expect("canonical query is UTF-8");
                assert!(base.contains("(forall ((p1.f0 Bool) (p1.f1 Real))"));
                assert!(base.contains("p0.f0"));
                assert!(base.contains("p0.f1"));
                let witness = selection
                    .invocation(
                        &queries,
                        InductionQueryPart::BaseWitness,
                        NonZeroU64::new(1).expect("nonzero attempt"),
                    )
                    .expect("the selected query is bound to this target");
                let wrong_sort = StructuralModelRun {
                    invocation: selection
                        .invocation(
                            &queries,
                            InductionQueryPart::BaseWitness,
                            NonZeroU64::new(2).expect("nonzero attempt"),
                        )
                        .expect("the second model attempt is bound to this target"),
                    model: b"(model (define-fun p0.f0 () Bool false) (define-fun p0.f1 () Int 1))",
                };
                assert!(matches!(
                    selection.witness_answer(&queries, &wrong_sort, &mut exec),
                    Err(fsl_analyze::provider::InductionEvidenceRefusal::Model(
                        provider::ScalarSmtModelFailure::WrongSort
                    ))
                ));
                let run = StructuralModelRun {
                    invocation: witness,
                    model: b"(model (define-fun p0.f0 () Bool false) (define-fun p0.f1 () Real (/ 1 2)))",
                };
                Ok(selection
                    .witness_answer(&queries, &run, &mut exec)
                    .expect("the shared layout decodes the checked record model"))
            })
            .collect()
    }
}

struct StructuralModelRun<'s, 'r> {
    invocation: fsl_analyze::provider::InductionInvocation<'s, 'r>,
    model: &'static [u8],
}

impl fsl_analyze::provider::InductionInvocationEvidence for StructuralModelRun<'_, '_> {
    fn invocation(&self) -> &fsl_analyze::provider::InductionInvocation<'_, '_> {
        &self.invocation
    }

    fn status(&self) -> fsl_replay::SolverStatus {
        fsl_replay::SolverStatus::Sat
    }

    fn stdout(&self) -> Option<&[u8]> {
        None
    }

    fn model(&self) -> Option<&[u8]> {
        Some(self.model)
    }

    fn proof(&self) -> Option<&[u8]> {
        None
    }
}

#[cfg(feature = "test-support")]
fn exact_induction_fixture_controls(
    holding: bool,
    unrelated_coverage_stop: bool,
    rank_control: Option<RankConditionalControl>,
) {
    let descriptor = fsl_route::BackendDescriptor::new(
        Candidate::new(BackendId::new(EXTERNAL)),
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
    .with_induction();
    for (domain, zero, offset, maximum) in [
        (
            "Rational[0, 1; 1, 2]",
            "rational(0, 1)",
            "rational(1, 2)",
            "rational(1, 1)",
        ),
        (
            "Decimal[0, 2; 1, 1; exact]",
            "decimal(0, 1)",
            "decimal(1, 1)",
            "decimal(2, 1)",
        ),
    ] {
        let partial_rank = rank_control.is_some_and(RankConditionalControl::tests_partial_rank);
        if (unrelated_coverage_stop || partial_rank) && !domain.starts_with("Decimal") {
            continue;
        }
        let (base, guard, rank) = if partial_rank {
            let rank = match rank_control {
                Some(RankConditionalControl::PartialBranch) => {
                    format!("if x = {zero} then 0 else if x + x = x then 1 else 2")
                }
                _ => format!("if x + x = x then 0 else if x = {offset} then 1 else 2"),
            };
            (format!("x = {zero}"), format!("x < {maximum}"), rank)
        } else if let Some(nesting) = rank_control {
            let conditional = format!("1 + (if x = {zero} then 0 else 1)");
            let rank = match nesting {
                RankConditionalControl::Arithmetic => conditional,
                RankConditionalControl::Guard => format!("if {conditional} >= 1 then 0 else 1"),
                RankConditionalControl::PartialGuard | RankConditionalControl::PartialBranch => {
                    unreachable!("handled the partial rank")
                }
            };
            ("true".to_owned(), format!("x = {zero}"), rank)
        } else if unrelated_coverage_stop {
            (
                format!("x != {zero}"),
                "x + x = x".to_owned(),
                "0".to_owned(),
            )
        } else if holding {
            (
                format!("x = {zero}"),
                format!("x < {maximum}"),
                format!("if x = {zero} then 0 else if x = {offset} then 1 else 2"),
            )
        } else {
            ("true".to_owned(), format!("x = {zero}"), "0".to_owned())
        };
        let fixture = induction_fixture_from_source(&format!(
            "predicate P using v(x: {domain}): Boolean {{ x = x }}
             predicate B using v(x: {domain}): Boolean {{ {base} }}
             predicate S using v(x: {domain}, y: {domain}): Boolean {{ {guard} and y = x + {offset} and x * x = x * x and x / {maximum} = x / {maximum} }}
             function O using v(x: {domain}): Integer pure {{ {rank} }}
             induction I of P {{ base B; step S; order O; }}"
        ));
        let emission = fsl_package::emit(
            &fixture.package,
            &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
        )
        .expect("source owner emits the exact authored induction");
        let original_bytes = emission.package().bytes().to_vec();
        let evidence =
            fsl_package::checked_package_evidence(&Default::default(), &Default::default())
                .expect("original model-free evidence");
        let original = fsl_package::admit_checked_package_with_catalog(
            &original_bytes,
            &evidence,
            &Default::default(),
            fsl_package::V2ReadLimits::fixture(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("admit the original source-owned package before producing its sidecars");
        let identities =
            fsl_package::identity_rows(&emission, &original, fixture_bounds(), fixture_storage())
                .expect("the source owner writes the original identities");
        let equality = fsl_package::equality_witness(
            &emission,
            &original,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the source owner writes the original equality witness");
        let mut engines = Engines::fsl().unwrap();
        engines
            .with(
                Engine::external(
                    descriptor.clone(),
                    fsl_analyze::analyze::BackendTool::new("exact-induction-test", "1").unwrap(),
                    Box::new(ExactInductionCandidate {
                        holding,
                        unrelated_coverage_stop,
                        rank_control,
                        original_bytes,
                        identities,
                        equality,
                    }),
                )
                .unwrap(),
            )
            .unwrap();
        let extent = ExtentClassification::Bounded;
        let (outcome, _) = both_entries_with_items(
            &fixture,
            &engines,
            extent,
            false,
            vec![fixture.item(&engines, extent)],
        );
        assert!(matches!(
            outcome.records[0].value(),
            TerminalValue::Inconclusive(_)
        ));
    }
}

#[derive(Debug, Default)]
struct InductionProvider {
    previous: Mutex<Vec<ProviderAnswer>>,
}

impl ExternalProvider for InductionProvider {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        let mut previous = self.previous.lock().unwrap();
        let mut answers = Vec::new();
        for item in request.items() {
            let index = item.index();
            let selection = request.induction_selection(index).unwrap();
            assert_eq!(selection.request_index(), index);
            assert_eq!(
                selection.original_index(),
                RequestIndex::new(index.get() + 7)
            );
            assert_eq!(selection.target().claim(), selection.item().occurrence());
            let obligation = selection.obligation();
            assert_eq!(obligation.domain(), &ValueType::Integer);
            assert_eq!(
                [
                    obligation.identity(),
                    obligation.property(),
                    obligation.base(),
                    obligation.step(),
                    obligation.order()
                ]
                .into_iter()
                .collect::<std::collections::HashSet<_>>()
                .len(),
                5
            );
            answers.push(match index.get() {
                0 => selection.proof_answer().unwrap(),
                // Return the proof selected for a different request index.
                1 => request
                    .induction_selection(RequestIndex::new(0))
                    .unwrap()
                    .proof_answer()
                    .unwrap(),
                2 => ProviderAnswer::new(index, item.kind(), ProviderVerdict::Proved).unwrap(),
                3 => ProviderAnswer::new(
                    index,
                    item.kind(),
                    ProviderVerdict::Refuted {
                        counterexample: vec![Value::Integer(fixture_integer_value(0))],
                    },
                )
                .unwrap(),
                4 if previous.len() < 2 => {
                    previous.push(selection.proof_answer().unwrap());
                    selection.proof_answer().unwrap()
                }
                4 => {
                    previous.push(selection.proof_answer().unwrap());
                    previous.remove(0)
                }
                5..=8 => {
                    use fsl_replay::SolverStatus;
                    let status = match index.get() {
                        5 => SolverStatus::Unknown,
                        6 => SolverStatus::MissingTool,
                        7 => SolverStatus::StoppedAtOutputLimit,
                        _ => SolverStatus::Cancelled,
                    };
                    ProviderAnswer::new(index, item.kind(), ProviderVerdict::Unknown)
                        .unwrap()
                        .with_plugin_input(ProviderPluginInput::ScalarSmtInconclusive(
                            provider::ScalarQueryInconclusiveCause::Solver(status),
                        ))
                }
                9 => {
                    let scalar = request.scalar_query_selection(index).unwrap();
                    let root = crate::route::TestRoot::with_cancel(cancel);
                    let context = root.exec();
                    let Err(refusal) = provider::encode_scalar_smt_query(
                        &scalar,
                        &fsl_replay::SmtEncodingLimits::default(),
                        output,
                        &context,
                    ) else {
                        panic!("an induction cannot be encoded as a division query")
                    };
                    provider::scalar_smt_encoding_refusal_answer(
                        &scalar,
                        refusal,
                        &crate::route::TestRoot::with_cancel(cancel).exec(),
                    )
                    .expect("a fixture-bounded refusal answer fits")
                }
                _ => unreachable!(),
            });
        }
        Ok(answers)
    }
}

fn induction_engines() -> Engines {
    let descriptor = fsl_route::descriptor_from_manifest(
        Candidate::new(BackendId::new(EXTERNAL)),
        ProviderOrigin::Linked,
        ProviderParty::ThirdParty,
        vec![(
            Some(capability_wire(Capability::ValueValidity)),
            Some(Mode::Unbounded.to_wire()),
        )],
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .unwrap()
    .with_induction();
    let mut engines = Engines::fsl().unwrap();
    engines
        .with(
            Engine::external(
                descriptor,
                fsl_analyze::analyze::BackendTool::new("induction-provider", "1").unwrap(),
                Box::new(InductionProvider::default()),
            )
            .unwrap(),
        )
        .unwrap();
    engines
}

#[test]
#[trace(
    "FSpec-FR-347-AC-2",
    "FSpec-FR-347-AC-3",
    "FR-968-AC-6",
    "FR-1065-AC-9"
)]
fn induction_evidence_cannot_move_between_repeated_items_or_invocations() {
    let engines = induction_engines();
    let fixture = induction_fixture(true, true);
    let run = || {
        both_entries_with_items(
            &fixture,
            &engines,
            EXTENT,
            false,
            (7..17)
                .map(|index| fixture.item_at(&engines, EXTENT, RequestIndex::new(index)))
                .collect(),
        )
        .0
    };
    let result = run();
    assert!(matches!(
        result.records[0].value(),
        TerminalValue::Proved {
            certification: Certification::Trusted,
            ..
        }
    ));
    assert!(matches!(
        result.records[1].value(),
        TerminalValue::ToolFailed(ToolFailure::UnroutedItem)
    ));
    assert!(matches!(
        result.records[2].value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
    ));
    assert!(matches!(
        result.records[3].value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
    ));
    assert!(matches!(
        result.records[4].value(),
        TerminalValue::Proved { .. }
    ));
    assert!(matches!(
        result.records[5].value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
    ));
    assert!(matches!(
        result.records[6].value(),
        TerminalValue::Unsupported(fsl_replay::UnavailabilityCause::SolverAbsent)
    ));
    assert!(matches!(
        result.records[7].value(),
        TerminalValue::Incomplete(IncompleteCause::ResourceExhausted)
    ));
    assert!(matches!(
        result.records[8].value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
    assert!(matches!(
        result.records[9].value(),
        TerminalValue::Unsupported(fsl_replay::UnavailabilityCause::ValueCheck { .. })
    ));
    assert!(matches!(
        run().records[4].value(),
        TerminalValue::ToolFailed(ToolFailure::UnroutedItem)
    ));
}

#[test]
#[trace("FSpec-FR-347-AC-3")]
fn an_empty_base_and_step_do_not_prove_a_false_induction() {
    let result = both_entries(
        &induction_fixture(false, false),
        &induction_engines(),
        EXTENT,
        false,
    )
    .0;
    assert!(matches!(
        result.records[0].value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
    ));
}
