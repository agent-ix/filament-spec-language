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
#[derive(Debug)]
struct ExactInductionCandidate;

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
                let limits = SmtEncodingLimits::default();
                assert!(matches!(
                    selection.encode(&limits, output, &exec),
                    Err(InductionEncodingRefusal::Domain),
                ));
                let candidate = fsl_replay::encode_exact_induction_candidate(
                    selection.target(),
                    &limits,
                    output,
                    &exec,
                )
                .expect("finite exact induction candidate encodes");
                let step = std::str::from_utf8(candidate.bytes(InductionQueryPart::Step)).unwrap();
                assert!(step.starts_with("(set-logic QF_LIA)\n"));
                let offset = step
                    .split_once("(= p1 (+ p0 ")
                    .expect("affine edge")
                    .1
                    .split_once(')')
                    .expect("encoded affine offset")
                    .0;
                let offset =
                    filament_exact::Integer::parse_canonical(offset, exec.bounds(), exec.builder())
                        .expect("canonical positive offset");
                let coordinate = candidate
                    .decode_exact_coordinate(&offset, &exec)
                    .expect("a checked coordinate lookup");
                match (selection.obligation().domain(), coordinate) {
                    (ValueType::Rational(_), Some(Value::Rational(value))) => {
                        assert_eq!(value.numerator(), &filament_exact::Integer::one());
                        assert_eq!(value.denominator(), &filament_exact::Integer::from(2_u32));
                    }
                    (ValueType::Decimal(_), Some(Value::Decimal(value))) => {
                        assert_eq!(value.normalized().scale(), 1);
                    }
                    (domain, value) => panic!("incorrect inverse for {domain:?}: {value:?}"),
                }
                assert!(candidate
                    .decode_exact_coordinate(&filament_exact::Integer::from(999_u32), &exec)
                    .expect("coordinate lookup finishes")
                    .is_none());
                use fsl_replay::value_check::{
                    NativeInductionCheck, NativeInductionQualificationRefusal,
                };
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
                assert!(native.failures.iter().any(|finding| {
                    finding.check == NativeInductionCheck::RankDescent
                        && finding.predecessor.is_some()
                        && finding.stop.is_none()
                }));
                let evidence =
                    fsl_package::checked_package_evidence(&Default::default(), &Default::default())
                        .expect("model-free package evidence");
                let checked = fsl_package::admit_checked_package_with_catalog(
                    request.package().bytes(),
                    &evidence,
                    &Default::default(),
                    fsl_package::V2ReadLimits::fixture(),
                    exec.bounds(),
                    exec.builder(),
                )
                .expect("the authored package was independently admitted");
                let proof_part = |part| fsl_replay::RefutedQuery {
                    query: candidate.bytes(part).to_vec(),
                    proof: Vec::new(),
                };
                let mut certificate = fsl_replay::AuthoredInductionSmtCertificate {
                    base: proof_part(InductionQueryPart::Base),
                    step: proof_part(InductionQueryPart::Step),
                };
                let limits = fsl_replay::CertificateCheckLimits::default();
                let occurrence = selection.target().claim();
                match fsl_replay::check_exact_authored_induction_candidate_proof(
                    &checked,
                    occurrence,
                    &certificate,
                    &limits,
                    &mut exec,
                ) {
                    Err(rejection) => {
                        assert_ne!(rejection.rule, fsl_replay::CertificateRule::QueryMismatch)
                    }
                    Ok(other) => panic!(
                        "the empty proof must be rejected after matching both queries: {other:?}"
                    ),
                }
                certificate.step.query.push(b' ');
                let mismatch = fsl_replay::check_exact_authored_induction_candidate_proof(
                    &checked,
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
#[test]
#[trace("FR-1064-AC-12", "FSpec-FR-837-AC-5")]
fn exact_induction_candidate_keeps_production_gate_closed_and_decodes_original_types() {
    let descriptor = fsl_route::BackendDescriptor::new(
        Candidate::new(BackendId::new(EXTERNAL)),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [(Capability::ValueValidity, Mode::Bounded)],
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
                fsl_analyze::analyze::BackendTool::new("exact-induction-test", "1").unwrap(),
                Box::new(ExactInductionCandidate),
            )
            .unwrap(),
        )
        .unwrap();
    for (domain, offset) in [
        ("Rational[0, 1; 1, 2]", "rational(1, 2)"),
        ("Decimal[0, 2; 1, 1; exact]", "decimal(1, 1)"),
    ] {
        let fixture = induction_fixture_from_source(&format!(
            "predicate P using v(x: {domain}): Boolean {{ x = x }}
             predicate B using v(x: {domain}): Boolean {{ true }}
             predicate S using v(x: {domain}, y: {domain}): Boolean {{ y = x + {offset} }}
             function O using v(x: {domain}): Integer pure {{ 0 }}
             induction I of P {{ base B; step S; order O; }}"
        ));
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
#[trace("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-3", "FR-968-AC-6")]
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
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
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
