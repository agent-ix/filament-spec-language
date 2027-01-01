// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact model candidates crossing the ordinary linked provider and replay seam.

use std::{ffi::OsString, num::NonZeroU64};

use filament_checked::model::capability::Capability;
use filament_exact::{Cancel, Integer, Value as ExactValue};
use fsl_analyze::analyze::{
    analyze, AnalyzeLimits, AnalyzeRequest, BackendTool, ClaimItem, Counterexample, DeadlineSupply,
    Engine, Engines, ItemForm, ItemOptions, NegotiatedItem, SourceProvision, SubjectBinding,
    TemporalItem,
};
use fsl_analyze::model_check::smt::temporal_smt_outcome_evidence;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_analyze::provider::{
    ExactTemporalModelFailure, ExactTemporalModelInvocation, ExactTemporalSolverObservation,
    ExactTemporalSolverResult, ExternalProvider, PreparedLinkedTemporalQueries, ProviderAnswer,
    ProviderRequest, ProviderTarget, TemporalSmtFailure,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::smt::{encode_exact_model_candidate, ExactModelFailure};
use fsl_foundation::bound::DomainKind;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::{
    CounterexampleKind, CrossCheck, CrossCheckRun, CrossCheckVerdict, IncompleteCause,
    InconclusiveCause, ModelCheckItem, ModelCheckOutcome, ModelTraceObservation, ModelTraceSubject,
    ModelTraceValue, ProofFormat, RefutedQuery, SmtProofCertificate, SmtProofOutcome, SmtQueryKind,
    SolverStatus, TemporalCounterexample, TerminalValue,
};
use fsl_route::{
    request::ExtentClassification, routing::RouteDisposition, BackendDescriptor, Candidate, Mode,
    ObligationForm, ProviderOrigin, ProviderParty,
};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::exact_model_parity::execute;
use super::{ModelDocuments, CONTRACT};

const BACKEND: &str = "smt";
const SOLVER_MODEL: &[u8] = br"sat
(
  (define-fun h0 () Bool false) (define-fun h1 () Bool false)
  (define-fun s0.c.value () Int 0) (define-fun s1.c.value () Int 1)
  (define-fun s0.c.rate () Real (/ 3 2)) (define-fun s1.c.rate () Real (/ 3 2))
  (define-fun s0.c.rate.repr () Int 0) (define-fun s1.c.rate.repr () Int 0)
)
";

#[derive(Debug)]
struct ExactProvider {
    executable: Option<OsString>,
    expected_grant: bool,
}

#[derive(Debug)]
struct UnpreparedLegacyProvider {
    supplied_certificate: bool,
}

#[derive(Debug)]
struct ExactUnrollingProof {
    proof: Option<&'static [u8]>,
    stdout: &'static [u8],
    expect_refusal: bool,
    control: ExactReplyControl,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExactReplyControl {
    Ordinary,
    StalePrimary,
    ErasedAlternate,
    StaleAlternate,
    MissingAlternateObservation,
    MissingAlternateTool,
    LateStop,
}

impl ExternalProvider for ExactUnrollingProof {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        owner: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        let tool = BackendTool::new("cvc5", "1.4.2").unwrap();
        let z3 = BackendTool::new("z3", "4.16.0").unwrap();
        Ok(request
            .items()
            .iter()
            .enumerate()
            .filter_map(|(position, item)| {
                let PreparedLinkedTemporalQueries::Exact(attempt) = request
                    .prepare_linked_temporal_queries(item.index())
                    .expect("the host opt-in admits the bounded exact attempt")
                else {
                    panic!("the exact Decimal field does not admit legacy preparation");
                };
                assert!(request
                    .prepare_linked_temporal_queries(item.index())
                    .is_err());
                let role = attempt.role();
                let query = attempt.query().to_vec();
                let identity = u64::try_from(position).unwrap() + 1;
                let alternate_identity = matches!(
                    self.control,
                    ExactReplyControl::ErasedAlternate
                        | ExactReplyControl::StaleAlternate
                        | ExactReplyControl::MissingAlternateObservation
                        | ExactReplyControl::MissingAlternateTool
                )
                .then(|| NonZeroU64::new(identity + 2).unwrap());
                let alternate_tool_missing =
                    self.control == ExactReplyControl::MissingAlternateTool;
                let cross_check = if self.control == ExactReplyControl::StaleAlternate {
                    CrossCheckRun::Ran(CrossCheck {
                        tool: "z3".to_owned(),
                        verdict: CrossCheckVerdict::Refuted,
                    })
                } else {
                    CrossCheckRun::Absent {
                        tool: "z3".to_owned(),
                    }
                };
                let answer = attempt
                    .bind_solver_attempts(NonZeroU64::new(identity).unwrap(), alternate_identity)
                    .settle_with_late_stop(
                        request,
                        ExactTemporalSolverResult {
                            completion: SolverStatus::Unsat,
                            primary: Some(ExactTemporalSolverObservation {
                                role,
                                query: &query,
                                attempt: NonZeroU64::new(
                                    if self.control == ExactReplyControl::StalePrimary {
                                        3 - identity
                                    } else {
                                        identity
                                    },
                                )
                                .unwrap(),
                                tool: Some(&tool),
                                status: SolverStatus::Unsat,
                                started: true,
                                version_refused: false,
                                stdout: Some(self.stdout),
                            }),
                            alternate: alternate_identity
                                .filter(|_| {
                                    self.control != ExactReplyControl::MissingAlternateObservation
                                })
                                .map(|id| ExactTemporalSolverObservation {
                                    role,
                                    query: &query,
                                    attempt: if self.control == ExactReplyControl::StaleAlternate {
                                        NonZeroU64::new(5 - identity).unwrap()
                                    } else {
                                        id
                                    },
                                    tool: (!alternate_tool_missing).then_some(&z3),
                                    status: if alternate_tool_missing {
                                        SolverStatus::MissingTool
                                    } else {
                                        SolverStatus::Sat
                                    },
                                    started: !alternate_tool_missing,
                                    version_refused: false,
                                    stdout: (!alternate_tool_missing)
                                        .then_some(b"sat\n".as_slice()),
                                }),
                            cross_check,
                            proof: self.proof,
                        },
                        owner,
                        || {
                            (self.control == ExactReplyControl::LateStop)
                                .then_some(SolverStatus::StoppedAtWallClockLimit)
                        },
                    );
                if self.expect_refusal {
                    assert!(matches!(
                        answer,
                        Err(fsl_analyze::provider::TemporalSmtAnswerRefusal::Association)
                    ));
                    None
                } else {
                    Some(answer.expect("the original attempt is consumed at settlement"))
                }
            })
            .collect())
    }
}

impl ExternalProvider for UnpreparedLegacyProvider {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        owner: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        let [proof, model] = request.items() else {
            panic!("two checked linked temporal items");
        };
        let [ProviderTarget::Temporal(first), ProviderTarget::Temporal(second)] = request.targets()
        else {
            panic!("both items route to the linked temporal provider");
        };
        let caller = request.exec();
        let mut exec =
            EvalContext::route_root_with_owner(caller.bounds(), caller.builder().clone());
        let foreign = crate::route::TestRoot::new();
        let mut foreign_exec = foreign.exec();
        let first_bound = first.bind(&foreign_exec).unwrap().unwrap();
        let bare_proof = SmtProofOutcome {
            basis: first.proof_basis(),
            certificate: self
                .supplied_certificate
                .then(|| SmtProofCertificate::BoundedComplete {
                    format: ProofFormat::Alethe,
                    unrolling: RefutedQuery {
                        query: b"(check-sat)\n".to_vec(),
                        proof: Vec::new(),
                    },
                }),
        };
        let evidence = temporal_smt_outcome_evidence(
            &first_bound,
            Ok(&bare_proof),
            Vec::new(),
            first.certificate_limits(),
            owner,
            &mut foreign_exec,
        )
        .expect("the control assembles a certificate-free result before admission");
        let proof = request
            .temporal_smt_answer(proof.index(), evidence)
            .unwrap();

        let second_bound = second.bind(&foreign_exec).unwrap().unwrap();
        let candidate = second
            .exact_model_qualification(&mut exec)
            .unwrap()
            .counterexample(SOLVER_MODEL, &mut exec)
            .unwrap()
            .expect("the same candidate would replay through the exact route");
        let model = request
            .temporal_smt_counterexample(
                model.index(),
                &second_bound,
                SmtQueryKind::Unrolling { depth: 1 },
                candidate,
                CrossCheckRun::Absent {
                    tool: "z3".to_owned(),
                },
            )
            .unwrap();
        Ok(vec![proof, model])
    }
}

impl ExternalProvider for ExactProvider {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _owner: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        let [first, second] = request.items() else {
            panic!("two checked linked temporal items");
        };
        let [ProviderTarget::Temporal(selected), ProviderTarget::Temporal(other)] =
            request.targets()
        else {
            panic!("the linked provider received checked temporal selections");
        };
        let caller = request.exec();
        let mut exec =
            EvalContext::route_root_with_owner(caller.bounds(), caller.builder().clone());
        if !self.expected_grant {
            assert!(selected
                .bind(&exec)
                .expect("ordinary binding still works")
                .is_some());
            return Ok(request
                .items()
                .iter()
                .zip([selected, other])
                .map(|(item, target)| {
                    assert!(matches!(
                        request.prepare_linked_temporal_queries(item.index()),
                        Err(TemporalSmtFailure::Encoding(
                            fsl_replay::SmtEncodingRefusal::Refused(
                                fsl_eval::smt::Refusal::FieldSort { field, .. }
                            )
                        )) if field == "rate"
                    ));
                    let Err(ExactTemporalModelFailure::Selection(
                        failure @ TemporalSmtFailure::ExactModelRegistration,
                    )) = target.exact_model_qualification(&mut exec)
                    else {
                        panic!("a generic registration with the same metadata lacks the grant");
                    };
                    request
                        .temporal_smt_failure(item.index(), failure)
                        .expect("normal linked refusal contribution")
                })
                .collect());
        }
        let build = |exec: &mut EvalContext<'_>| {
            selected
                .exact_model_qualification(exec)
                .expect("the first checked invocation")
        };
        let invocation = build(&mut exec);
        let submitted = invocation.query().to_vec();
        let script = std::str::from_utf8(&submitted).expect("exact SMT-LIB");
        assert!(script.contains("(= s0.c.rate.repr 0)") && script.contains("(= s0.c.rate.repr 1)"));
        let captured = self
            .executable
            .as_ref()
            .map_or_else(|| SOLVER_MODEL.to_vec(), |path| execute(path, &submitted));
        let cross_check = || CrossCheckRun::Absent {
            tool: "z3".to_owned(),
        };
        assert!(matches!(
            invocation.qualification_counterexample_answer(
                request,
                second.index(),
                &submitted,
                &captured,
                cross_check(),
                &mut exec
            ),
            Err(ExactTemporalModelFailure::AttemptAssociation)
        ));
        let mut different = submitted.clone();
        different.push(b' ');
        assert!(matches!(
            build(&mut exec).qualification_counterexample_answer(
                request,
                first.index(),
                &different,
                &captured,
                cross_check(),
                &mut exec
            ),
            Err(ExactTemporalModelFailure::AttemptAssociation)
        ));
        assert!(matches!(
            build(&mut exec).qualification_counterexample_answer(
                request,
                first.index(),
                &submitted,
                b"unsat\n",
                cross_check(),
                &mut exec
            ),
            Err(ExactTemporalModelFailure::MalformedModel)
        ));

        let edited = mutate_later_selector(&captured);
        let rejected = build(&mut exec).qualification_counterexample_answer(
            request,
            first.index(),
            &submitted,
            &edited,
            cross_check(),
            &mut exec,
        );
        let Err(ExactTemporalModelFailure::Recovery(reason)) = rejected else {
            panic!("changing only the later Decimal selector must cause native rejection");
        };
        assert!(matches!(*reason, ExactModelFailure::Model { position: 1 }));

        let second_attempt = other
            .exact_model_qualification(&mut exec)
            .expect("the second checked invocation");
        assert_eq!(
            second_attempt.query(),
            submitted,
            "the item association distinguishes identical query bytes"
        );
        let first_answer = build(&mut exec)
            .qualification_counterexample_answer(
                request,
                first.index(),
                &submitted,
                &captured,
                cross_check(),
                &mut exec,
            )
            .expect("the solver model becomes the first ordinary answer")
            .expect("a candidate");
        let second_answer = second_attempt
            .qualification_counterexample_answer(
                request,
                second.index(),
                &submitted,
                &captured,
                cross_check(),
                &mut exec,
            )
            .expect("the solver model becomes the second ordinary answer")
            .expect("a candidate");
        Ok(vec![first_answer, second_answer])
    }
}

fn mutate_later_selector(model: &[u8]) -> Vec<u8> {
    let captured = std::str::from_utf8(model).expect("the captured UTF-8 model");
    let (_, entry) = captured
        .split_once("s1.c.rate.repr")
        .expect("captured later Decimal selector");
    let (_, integer) = entry.split_once("Int").expect("selector sort");
    let original = integer.trim_start();
    let start = captured.len() - original.len();
    let replacement = match original.as_bytes().first() {
        Some(b'0') => "1",
        Some(b'1') => "0",
        _ => panic!("the captured selector names one of two rows: {captured}"),
    };
    let mut edited = captured.to_owned();
    edited.replace_range(start..start + 1, replacement);
    edited.into_bytes()
}

pub(super) fn decimal_counter_inputs() -> (ModelDocuments, Vec<DocumentRef>) {
    let mut document: Value =
        serde_json::from_slice(&crate::counter::document(false)).expect("Counter document");
    let mut rate = document["types"][1]["fields"][0].clone();
    let identity = "ix://test/counter/Counter/rate";
    rate["identity"] = json!(identity);
    rate["name"] = json!("rate");
    rate["typeRef"] = json!("ix://filament/native/Decimal");
    rate["decimal"] = json!({"precision": 3, "scale": 2});
    rate["origin"]["generated"]["generatorIdentity"] = json!(identity);
    rate["origin"]["generated"]["inputIdentities"] = json!([identity]);
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Counter fields")
        .push(rate);
    let mut documents =
        ModelDocuments::new(serde_json::to_vec(&document).expect("expanded Counter document"));
    let initial: Vec<_> = [("one-place", "15", "1"), ("two-places", "150", "2")].into_iter().map(|(label, coefficient, scale)| {
        documents.write(label, crate::counter::PACKAGE, vec![json!({
            "population": "ix://test/counter/counters", "complete": true,
            "objects": [{"key": "c", "type": "ix://test/counter/Counter", "fields": {
                "value": {"integer": "0"}, "rate": {"kind":"decimal", "coefficient":coefficient, "scale":scale}
            }}],
        })])
    }).collect();
    (documents, initial)
}

#[trace("FR-315-AC-68", "FSpec-FR-837-AC-2")]
#[test]
fn exact_model_requires_a_required_immutable_decimal_field() {
    use fsl_eval::smt::{ExactModelFamily, Refusal};
    use fsl_replay::{SmtEncodingLimits, SmtEncodingRefusal};

    enum FieldShape {
        RequiredImmutable,
        Optional,
        Writable,
    }

    let unit =
        crate::counter::unit_text(CONTRACT).replace(
            "filament.temporal.infinite-trace/v1",
            "filament.temporal.event-position.false-extension/v1",
        ) + &crate::counter::clause_text("FieldShape", "", "always[0,1] holds(c.value <= 3)");
    for shape in [
        FieldShape::RequiredImmutable,
        FieldShape::Optional,
        FieldShape::Writable,
    ] {
        let (original, initial) = decimal_counter_inputs();
        let mut document: Value = serde_json::from_slice(&original.document).unwrap();
        let counter = &mut document["types"][1];
        match shape {
            FieldShape::RequiredImmutable => {}
            FieldShape::Optional => counter["fields"][1]["presence"] = json!("optional"),
            FieldShape::Writable => counter["operations"][0]["frame"]["modifies"]
                .as_array_mut()
                .expect("the Counter increment frame")
                .push(json!("ix://test/counter/Counter/rate")),
        }
        let mut documents = ModelDocuments::new(serde_json::to_vec(&document).unwrap());
        documents.snapshots = original.snapshots;
        if matches!(shape, FieldShape::Optional) {
            for bytes in documents.snapshots.values_mut() {
                let mut snapshot: Value = serde_json::from_slice(bytes).expect("Counter snapshot");
                let rate = snapshot["populations"][0]["objects"][0]["fields"]["rate"]
                    .as_object_mut()
                    .expect("the original Decimal snapshot value");
                let original = std::mem::take(rate);
                rate.insert("present".to_owned(), Value::Object(original));
                *bytes = serde_json::to_vec(&snapshot).expect("optional Counter snapshot");
            }
        }
        let package = crate::counter::package_from_text(&documents.document, &unit);
        let [node] = package.checked().temporal_clauses() else {
            panic!("one checked clause with an Integer predicate");
        };
        let subject = super::subject(&package, &documents, initial, &["c"]);
        let root = crate::route::TestRoot::new();
        let result = encode_exact_model_candidate(
            &subject,
            node.clause(),
            1,
            &SmtEncodingLimits::default(),
            &mut root.exec(),
        );
        match shape {
            FieldShape::RequiredImmutable => {
                let query = result.expect("the required untouched Decimal is in the exact model");
                assert_eq!(
                    query.first_exact_field(ExactModelFamily::Decimal),
                    Some(("c", "rate"))
                );
                assert!(query
                    .first_exact_predicate_node(ExactModelFamily::Decimal)
                    .is_none());
            }
            FieldShape::Optional => assert!(
                matches!(
                    &result,
                    Err(SmtEncodingRefusal::Refused(Refusal::FieldSort { object, field, sort: "a Decimal" }))
                        if object == "c" && field == "rate"
                ),
                "optional c.rate must refuse at field sort: {:?}",
                result.as_ref().map(|_| "query admitted")
            ),
            FieldShape::Writable => assert!(
                matches!(
                    &result,
                    Err(SmtEncodingRefusal::Refused(Refusal::FieldDomain { object, field }))
                        if object == "c" && field == "rate"
                ),
                "writable c.rate must refuse at field domain: {:?}",
                result.as_ref().map(|_| "query admitted")
            ),
        }
    }
}

#[trace("FR-315-AC-67", "FR-315-AC-68", "FR-950-AC-6")]
#[test]
fn exact_model_linked_contribution_checks_the_original_attempt_and_replays() {
    let (documents, initial) = decimal_counter_inputs();
    let formula = "always[0,1] holds(c.rate = c.rate and c.value = 0)";
    let unit = crate::counter::unit_text(CONTRACT).replace(
        "filament.temporal.infinite-trace/v1",
        "filament.temporal.event-position.false-extension/v1",
    ) + &crate::counter::clause_text("FirstExact", "", formula)
        + &crate::counter::clause_text("SecondExact", "", formula);
    let package = crate::counter::package_from_text(&documents.document, &unit);
    let expected = independent_decimal_witnesses(&package, &documents, &initial);
    let backend = BackendId::new(BACKEND);
    let candidate = Candidate::new(backend.clone());
    let descriptor = BackendDescriptor::new(
        candidate.clone(),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [
            (Capability::ValueValidity, Mode::Bounded),
            (Capability::ValueValidity, Mode::Unbounded),
            (Capability::TemporalSatisfaction, Mode::Bounded),
            (Capability::TemporalSatisfaction, Mode::Unbounded),
        ],
        Some(
            [
                DomainKind::Integer,
                DomainKind::Collection,
                DomainKind::Population,
            ]
            .into(),
        ),
        None,
    )
    .expect("a bounded linked candidate")
    .with_obligation_forms([
        ObligationForm::Quantification,
        ObligationForm::Induction,
        ObligationForm::MathematicalInteger,
    ]);
    let tool = BackendTool::new("filament-contract-codegen", "fixture").expect("tool identity");
    let lookalike = Engine::external(
        descriptor.clone(),
        tool.clone(),
        Box::new(ExactProvider {
            executable: None,
            expected_grant: false,
        }),
    )
    .expect("ordinary linked registration still admits");
    let trusted = Engine::trusted_linked_smt(
        descriptor.clone(),
        tool.clone(),
        Box::new(ExactProvider {
            executable: std::env::var_os("FILAMENT_CVC5_BIN"),
            expected_grant: true,
        }),
    )
    .expect("the linked fixture registration admits");
    let unprepared = |supplied_certificate| {
        Engine::trusted_linked_smt(
            descriptor.clone(),
            tool.clone(),
            Box::new(UnpreparedLegacyProvider {
                supplied_certificate,
            }),
        )
        .expect("the legacy control uses the same linked registration")
    };
    assert_eq!(lookalike.manifest_wire(), trusted.manifest_wire());
    let run = |engine| {
        let mut engines = Engines::fsl().expect("native FSL engines register");
        engines.with(engine).expect("one configured SMT backend");
        let items = package
            .checked()
            .temporal_clauses()
            .iter()
            .enumerate()
            .map(|(index, node)| NegotiatedItem {
                item: ClaimItem {
                    request_index: RequestIndex::new(index),
                    claim: fsl_replay::node_occurrence(node),
                    kind: Capability::TemporalSatisfaction,
                    extent: ExtentClassification::Bounded,
                    backend: Some(backend.clone()),
                    candidates: vec![candidate.clone()],
                    options: ItemOptions {
                        required: true,
                        ..Default::default()
                    },
                    form: Some(ItemForm::Temporal(TemporalItem {
                        max_depth: Some(1),
                        ..Default::default()
                    })),
                },
                disposition: RouteDisposition::Supported(candidate.clone()),
                diagnostic: None,
            })
            .collect();
        analyze(
            &package,
            &AnalyzeRequest {
                binding: SubjectBinding {
                    packages: &documents.packages,
                    snapshots: &documents.snapshots,
                    initial: initial.clone(),
                    universe_selectors: Vec::new(),
                    universes: crate::counter::universe(&["c"]),
                },
                items,
                provision: SourceProvision::single(
                    package.checker_record().source(),
                    unit.as_bytes(),
                )
                .with_temporal_selections(crate::fill::tcb_01_event_position_selection(&package)),
                certification: Default::default(),
                invocation: None,
            },
            &engines,
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &Cancel::new(),
        )
        .expect("the real linked analysis admits")
        .into_value()
    };
    let denied = run(lookalike);
    assert_eq!(denied.records.len(), 2);
    assert!(
        denied
            .records
            .iter()
            .all(|record| matches!(record.value().native_value(), TerminalValue::Unsupported(_))),
        "{:?}",
        denied.records
    );
    assert!(denied.counterexamples.is_empty());

    let denied = run(unprepared(false));
    assert_eq!(denied.records.len(), 2);
    assert!(
        denied
            .records
            .iter()
            .all(|record| matches!(record.value().native_value(), TerminalValue::Unsupported(_))),
        "the FSL legacy preparation must refuse both the bare proof and replayable model: {:?}",
        denied.records
    );
    assert!(denied.counterexamples.is_empty());

    let rejected = run(unprepared(true));
    assert!(matches!(
        rejected.records[0].value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { .. })
    ));
    assert!(matches!(
        rejected.records[1].value().native_value(),
        TerminalValue::Unsupported(_)
    ));
    assert!(rejected.counterexamples.is_empty());

    let exact_proof_engine = |proof, stdout, expect_refusal, control| {
        Engine::trusted_linked_smt(
            descriptor.clone(),
            tool.clone(),
            Box::new(ExactUnrollingProof {
                proof,
                stdout,
                expect_refusal,
                control,
            }),
        )
        .unwrap()
    };
    for (proof, stdout) in [
        (None, b"unsat\n".as_slice()),
        (Some(b"".as_slice()), b"unsat\n()"),
        (
            Some(b"(assume a0 false)".as_slice()),
            b"unsat\n((assume a0 false))",
        ),
    ] {
        let outcomes = run(exact_proof_engine(
            proof,
            stdout,
            false,
            ExactReplyControl::Ordinary,
        ));
        assert_eq!(outcomes.records.len(), 2);
        for record in outcomes.records {
            let value = record.value().native_value();
            if proof.is_none() {
                assert!(
                    matches!(
                        value,
                        TerminalValue::Proved {
                            certification: fsl_replay::Certification::Uncertified,
                            ..
                        }
                    ),
                    "model-only UNSAT uses the original bounded proof policy: {value:?}"
                );
            } else {
                assert!(
                    matches!(
                        value,
                        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { .. })
                    ),
                    "a supplied proof container reaches FR-314: {value:?}"
                );
            }
        }
    }
    for (proof, stdout, control) in [
        (None, b"unsat\n()".as_slice(), ExactReplyControl::Ordinary),
        (
            Some(b"(assume a0 true)".as_slice()),
            b"unsat\n((assume a0 false))",
            ExactReplyControl::Ordinary,
        ),
        (None, b"unsat\n", ExactReplyControl::StalePrimary),
        (None, b"unsat\n", ExactReplyControl::ErasedAlternate),
        (None, b"unsat\n", ExactReplyControl::StaleAlternate),
        (
            None,
            b"unsat\n",
            ExactReplyControl::MissingAlternateObservation,
        ),
    ] {
        let outcome = run(exact_proof_engine(proof, stdout, true, control));
        assert!(outcome.counterexamples.is_empty());
        assert!(outcome
            .records
            .iter()
            .all(|record| !matches!(record.value().native_value(), TerminalValue::Proved { .. })));
    }
    let absent_tool = run(exact_proof_engine(
        None,
        b"unsat\n",
        false,
        ExactReplyControl::MissingAlternateTool,
    ));
    assert_eq!(absent_tool.records.len(), 2);
    assert!(absent_tool.records.iter().all(|record| matches!(
        record.value().native_value(),
        TerminalValue::Proved {
            certification: fsl_replay::Certification::Uncertified,
            ..
        }
    )));
    let malformed = run(exact_proof_engine(
        None,
        b"unsat\n() junk",
        false,
        ExactReplyControl::Ordinary,
    ));
    assert!(malformed.records.iter().all(|record| matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(_)
    )));
    let timed_out = run(exact_proof_engine(
        None,
        b"unsat\n",
        false,
        ExactReplyControl::LateStop,
    ));
    assert_eq!(timed_out.records.len(), 2);
    assert!(timed_out.counterexamples.is_empty());
    assert!(timed_out.records.iter().all(|record| matches!(
        record.value().native_value(),
        TerminalValue::Incomplete(IncompleteCause::TimedOut)
    )));

    let result = run(trusted);
    assert_eq!(result.records.len(), 2);
    assert!(
        result
            .records
            .iter()
            .all(|record| matches!(record.value().native_value(), TerminalValue::Refuted)),
        "{:?}",
        result.records
    );
    assert_eq!(result.counterexamples.len(), 2);
    for replayed in result.counterexamples {
        let Counterexample::Temporal { counterexample, .. } = replayed.counterexample else {
            panic!("the ordinary finish path reproduces each native temporal witness");
        };
        let native = &expected[replayed.request_index.get()];
        assert_eq!(native.prefix.len(), 1);
        assert_eq!(counterexample.prefix.len(), 1);
        assert_eq!(counterexample.kind, native.kind);
        assert_eq!(replayed.backend, backend);
    }
}

#[trace("FR-315-AC-68", "FSpec-FR-837-AC-2")]
#[test]
fn integer_state_temporal_order_distinguishes_exact_and_other_operands() {
    use crate::counter::CounterStarts as _;
    use fsl_eval::smt::{ExactModelFamily, Refusal};
    use fsl_replay::{SmtEncodingLimits, SmtEncodingRefusal};

    let mut documents = ModelDocuments::new(crate::counter::document(false));
    let initial = vec![documents.start("integer", &[("c", 0)])];
    let unit = crate::counter::unit_text(CONTRACT).replace(
        "filament.temporal.infinite-trace/v1",
        "filament.temporal.event-position.false-extension/v1",
    ) + &crate::counter::clause_text(
        "RationalOrder",
        "",
        "always[0,1] holds((let q: Rational[0,8;1,4] = rational(1,2) in q) < rational(1,1) and c.value <= 3)",
    ) + &crate::counter::clause_text(
        "DecimalOrder",
        "",
        "always[0,1] holds((let d: Decimal[0,20;0,2;exact] = decimal(5,1) in d) < decimal(1,0) and c.value <= 3)",
    ) + &crate::counter::clause_text(
        "TextOrder",
        "",
        "always[0,1] holds((let a: Text[0,8;nfc] = Text(\"a\") in a) < Text(\"b\") and c.value <= 3)",
    );
    let package = crate::counter::package_from_text(&documents.document, &unit);
    let original = super::subject(&package, &documents, initial, &["c"]);
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let limits = SmtEncodingLimits::default();
    let clauses = package.checked().temporal_clauses();
    assert_eq!(clauses.len(), 3);
    for (node, family) in clauses.iter().zip([
        Some(ExactModelFamily::Rational),
        Some(ExactModelFamily::Decimal),
        None,
    ]) {
        let legacy = fsl_replay::encode_temporal_smt_query(
            &original,
            node.clause(),
            SmtQueryKind::Unrolling { depth: 1 },
            &limits,
            &mut exec,
        );
        if let Some(family) = family {
            assert!(
                matches!(legacy, Err(SmtEncodingRefusal::Refused(Refusal::ExactScalar {
                family: actual, operation: "order", ..
            })) if actual == family)
            );
            let exact =
                encode_exact_model_candidate(&original, node.clause(), 1, &limits, &mut exec)
                    .expect("the Integer state and rendered exact order admit");
            assert!(exact.first_exact_field(family).is_none());
            assert!(exact.first_exact_predicate_node(family).is_some());
        } else {
            assert!(matches!(
                legacy,
                Err(SmtEncodingRefusal::Refused(Refusal::OutOfFragment {
                    form: "ordering of non-integers",
                    ..
                }))
            ));
        }
    }
}

#[trace("FR-315-AC-44", "FR-315-AC-68", "FSpec-FR-837-AC-2")]
#[test]
fn exact_model_encoding_applies_constant_and_request_wide_candidate_limits() {
    use fsl_eval::smt::{Measure, Refusal};
    use fsl_replay::{SmtEncodingLimits, SmtEncodingRefusal};

    let (documents, initial) = decimal_counter_inputs();
    let unit = crate::counter::unit_text(CONTRACT).replace(
        "filament.temporal.infinite-trace/v1",
        "filament.temporal.event-position.false-extension/v1",
    ) + &crate::counter::clause_text(
        "ExactCandidateBudget",
        "",
        "always[0,1] holds(let d: Decimal[0,20;0,2;exact] = decimal(5,1) in d + d = decimal(1,0))",
    );
    let package = crate::counter::package_from_text(&documents.document, &unit);
    let [clause] = package.checked().temporal_clauses() else {
        panic!("one checked Decimal clause");
    };
    let original = super::subject(&package, &documents, initial, &["c"]);
    let encode = |depth, limits: &SmtEncodingLimits| {
        let root = crate::route::TestRoot::new();
        encode_exact_model_candidate(&original, clause.clause(), depth, limits, &mut root.exec())
    };
    let limits = SmtEncodingLimits::default();
    let baseline = encode(1, &limits).expect("the original Decimal query admits");
    assert!(matches!(
        encode(1, &SmtEncodingLimits { max_constants: 0, ..limits }),
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::Constants,
            value,
            limit: 0,
            setting: "smt_encoding.max_constants",
        })) if value > 0
    ));

    // The Counter operation has four ordinary candidates. Measure the exact
    // arithmetic's additional candidate count at a single temporal position.
    let Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
        measure: Measure::Candidates,
        value: per_position,
        limit: 4,
        setting: "smt_encoding.max_candidates",
    })) = encode(
        0,
        &SmtEncodingLimits {
            max_candidates: 4,
            ..limits
        },
    )
    else {
        panic!("one position must charge the Decimal arithmetic candidates");
    };
    assert!(per_position > 4);
    let total = 2 * per_position;
    let at_boundary = encode(
        1,
        &SmtEncodingLimits {
            max_candidates: total,
            ..limits
        },
    )
    .expect("two positions admit under the exact cumulative candidate count");
    assert_eq!(at_boundary.bytes(), baseline.bytes());

    let one_short = total - 1;
    assert!(matches!(
        encode(1, &SmtEncodingLimits { max_candidates: one_short, ..limits }),
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::Candidates,
            value,
            limit,
            setting: "smt_encoding.max_candidates",
        })) if value == total && limit == one_short
    ));
}

#[trace("FR-315-AC-68", "FSpec-FR-837-AC-2")]
#[test]
fn exact_model_live_solver_distinguishes_early_terminal_from_short_nonterminal() {
    let (documents, initial) = decimal_counter_inputs();
    let unit = crate::counter::unit_text(CONTRACT).replace(
        "filament.temporal.infinite-trace/v1",
        "filament.temporal.event-position.false-extension/v1",
    ) + &crate::counter::clause_text(
        "EndBeforeCover",
        "",
        "always[0,4] holds(c.rate = c.rate and c.value <= 3)",
    ) + &crate::counter::clause_text(
        "ShortPrefix",
        "",
        "always[0,4] holds(c.rate = c.rate and c.value = 0)",
    );
    let package = crate::counter::package_from_text(&documents.document, &unit);
    let native = independent_decimal_witnesses(&package, &documents, &initial);
    let [terminal_native, short_native] = native.as_slice() else {
        panic!("two independent native results");
    };
    assert_eq!(
        terminal_native.prefix.len(),
        3,
        "only the false end letter refutes"
    );
    assert_eq!(
        short_native.prefix.len(),
        1,
        "the live atom first fails at position one"
    );

    let original = || crate::counter::subject(&package, &documents, initial.clone(), &["c"]);
    let root = crate::route::TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(original().simulation, &mut ctx).expect("the Decimal model");
    for state in system
        .initial_states(&ctx)
        .expect("original initial states")
    {
        let first = system.successors(state, &mut ctx).expect("first expansion");
        let [(_, at_one)] = first.successors.as_slice() else {
            panic!("each initial Decimal row admits one increment");
        };
        let next = system
            .successors(at_one, &mut ctx)
            .expect("expand position one");
        assert_eq!(
            next.successors.len(),
            1,
            "each one-step prefix is still enabled"
        );
    }

    let [terminal, short] = package.checked().temporal_clauses() else {
        panic!("two source-checked clauses");
    };
    let subject = original();
    let limits = Default::default();
    let terminal_query =
        encode_exact_model_candidate(&subject, terminal.clause(), 4, &limits, &mut ctx)
            .expect("the unrolling covers the first end letter");
    let short_query = encode_exact_model_candidate(&subject, short.clause(), 1, &limits, &mut ctx)
        .expect("the unrolling stops while the operation is still enabled");
    let Some(executable) = std::env::var_os("FILAMENT_CVC5_BIN") else {
        eprintln!("FILAMENT_CVC5_BIN is unset; only the native and encoding checks ran");
        return;
    };
    let short_model = execute(&executable, short_query.bytes());
    assert!(
        short_model.starts_with(b"sat\n"),
        "the short live violation has a model"
    );
    assert!(
        ExactTemporalModelInvocation::decode_qualification_model(
            &short_query,
            &short_model,
            &mut ctx
        )
        .expect("the checked short model is valid")
        .is_none(),
        "the still-enabled prefix supplies no candidate before cover"
    );

    let terminal_model = execute(&executable, terminal_query.bytes());
    assert!(
        terminal_model.starts_with(b"sat\n"),
        "the real end letter has a model"
    );
    let terminal_witness = ExactTemporalModelInvocation::decode_qualification_model(
        &terminal_query,
        &terminal_model,
        &mut ctx,
    )
    .expect("the checked terminal model is valid")
    .expect("the real terminal closes the prefix");
    assert_eq!(terminal_witness.prefix.len(), terminal_native.prefix.len());
    assert_eq!(terminal_witness.kind, terminal_native.kind);

    let clocks = crate::fill::tcb_01_event_position_selection(&package);
    let claim = fsl_replay::node_occurrence(terminal);
    let witness = crate::model_settle_support::envelope_at(
        *terminal_witness,
        terminal.identity().clone(),
        claim,
    );
    let simulation = original().simulation;
    let replay_subject = ModelTraceSubject {
        timed: None,
        initial: simulation.initial,
        universes: simulation.universes,
        expansion: simulation.limits.expansion,
        stutter_closure: false,
    };
    let wire = crate::model_settle_support::request(
        &package,
        &clocks,
        &documents.document,
        documents.snapshot_bytes(),
        unit.as_bytes(),
    );
    let replay = fsl_replay::replay_model_trace_with_temporal_selections(
        wire,
        &documents.packages,
        fsl_replay::ModelTraceEvidence {
            subject: &replay_subject,
            envelope: &witness,
        },
        None,
        &clocks,
        Default::default(),
        &Cancel::new(),
    )
    .expect("ordinary FR-128 replay of the same original Decimal subject");
    assert!(
        matches!(
            replay.settlement(),
            ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Truth(false),
                ..
            }
        ),
        "{replay:?}"
    );
}

fn independent_decimal_witnesses(
    package: &fsl_package::CheckedPackage,
    documents: &ModelDocuments,
    initial: &[DocumentRef],
) -> Vec<TemporalCounterexample> {
    let clocks = crate::fill::tcb_01_event_position_selection(package);
    package
        .checked()
        .temporal_clauses()
        .iter()
        .map(|node| {
            let subject = || crate::counter::subject(package, documents, initial.to_vec(), &["c"]);
            let root = crate::route::TestRoot::new();
            let mut ctx = root.exec();
            let native = ModelSystem::new(subject().simulation, &mut ctx)
                .expect("the original Decimal model admits natively");
            let states = native
                .initial_states(&ctx)
                .expect("native Decimal initial states");
            assert_eq!(states.len(), 2);
            for (state, (coefficient, scale)) in states.iter().zip([(15_i64, 1), (150, 2)]) {
                let rate = &state.state().populations[&crate::counter::key("counters")]["c"].fields
                    [&crate::counter::key("Counter/rate")];
                let ExactValue::Decimal(rate) = &**rate else {
                    panic!("the native Counter rate must be Decimal");
                };
                assert_eq!(
                    rate.representation().coefficient(),
                    &Integer::from(coefficient)
                );
                assert_eq!(rate.representation().scale(), scale);
            }
            let letters = native
                .clause_letters_with_context(node, &mut ctx)
                .expect("the original checked atoms");
            let outcome = check_model(
                ModelCheckRequest {
                    native_execution_limits: Default::default(),
                    subject: subject(),
                    workers: 1,
                    temporal_clock_selections: &clocks,
                    item: ModelCheckItem::Clause {
                        clause: node.clause(),
                        letters: &letters,
                    },
                    max_depth: None,
                    limits: Default::default(),
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    reductions: Default::default(),
                    smt_encoding: Default::default(),
                    smt_run: Default::default(),
                },
                &mut ctx,
            )
            .expect("independent EN-1 evaluation of the exact same bound clause");
            let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
                panic!("the independent native result is {outcome:?}");
            };
            assert_eq!(counterexample.kind, CounterexampleKind::Formula);
            *counterexample
        })
        .collect()
}
