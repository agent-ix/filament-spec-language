// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_checked::model::capability::Capability;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::document::{
    settle_run_with_temporal_smt_outcomes, AnalyzeRun, ResolvedClaim, ResolvedItem,
    SubjectSelection, TemporalSmtOutcomeRefusal,
};
use fsl_analyze::analyze::{
    AnalyzeLimits, ClaimItem, DeadlineSupply, Engines, ItemForm, ItemOptions, SourceProvision,
    SubjectBinding, TemporalItem,
};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::{
    CertificateCheckLimits, IncompleteCause, ModelCheckItem, SolverStatus, TerminalValue,
};
use fsl_route::request::ExtentClassification;
use ix_trace_rs::trace;

/// The FR-290 negotiator, expiring the run's deadline as it answers when
/// asked to: the item is then still open, so it settles `incomplete`
/// (FR-276), where a handle expired before the call stops the whole run.
struct DeadlineAtNegotiation(bool);

#[derive(Debug)]
enum LinkedTemporal {
    Stop,
    ComparisonStop { caller_deadline: bool },
    UnsealedComparison,
    Model(&'static [u8]),
    PreparedModel(&'static [u8]),
    UncheckedProof,
    CheckerBudgetStop,
    WrongPreparationContext,
    ProbeMismatch,
    ToolLost,
}

impl fsl_analyze::provider::ExternalProvider for LinkedTemporal {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        cancel: &filament_exact::Cancel,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        let [item] = request.items() else {
            panic!("one routed item")
        };
        let [fsl_analyze::provider::ProviderTarget::Temporal(selected)] = request.targets() else {
            panic!("one checked temporal selection");
        };
        assert_eq!(item.occurrence(), selected.claim());
        assert_eq!(
            selected.proof_basis(),
            fsl_replay::SmtProofBasis::BoundedComplete { depth: 3 }
        );
        let limits = request.smt_run_limits(item.index()).unwrap();
        assert_eq!(limits.max_solver_steps, 1);
        assert_eq!(limits.max_solver_time, 5);
        assert_eq!(selected.certificate_limits().max_certificate_bytes, 4096);
        let wire = serde_json::to_value(request).unwrap();
        crate::provider_schema_support::assert_valid(
            &crate::provider_schema_support::provider_definition("RequestItem"),
            &wire["items"][0],
            "linked SMT request item",
        );
        assert_eq!(
            wire["items"][0]["temporal"]["limits"]["max_solver_steps"],
            1
        );
        assert_eq!(wire["items"][0]["temporal"]["limits"]["max_solver_time"], 5);

        let root = TestRoot::with_cancel(cancel);
        let mut exec = root.exec();
        let bound = selected
            .bind(&exec)
            .unwrap()
            .expect("the selected model subject binds");
        if matches!(self, Self::WrongPreparationContext) {
            use fsl_analyze::provider::TemporalSmtFailure;
            use fsl_eval::automaton::PolicyStateError;
            use fsl_replay::{SmtEncodingRefusal, SmtQueryKind};

            request
                .exec()
                .bounds()
                .cancel()
                .cancel(filament_exact::CancelCause::Deadline);
            let foreign = TestRoot::new();
            let mut foreign_exec = foreign.exec();
            let raw = bound.certificate_request();
            fsl_replay::encode_smt_query(
                &raw.subject,
                raw.item,
                SmtQueryKind::Unrolling { depth: 3 },
                &raw.smt_encoding,
                &mut foreign_exec,
            )
            .expect("an independent context can still encode the raw query");
            let Err(
                cause @ (TemporalSmtFailure::Subject(PolicyStateError::Stopped(_))
                | TemporalSmtFailure::Encoding(SmtEncodingRefusal::Stopped(_))),
            ) = request.prepare_legacy_temporal_queries(item.index())
            else {
                panic!("the caller's cancelled bounds must deny preparation");
            };
            return Ok(vec![request
                .temporal_smt_failure(item.index(), cause)
                .unwrap()]);
        }
        use fsl_analyze::provider::SmtToolUnavailable;
        let tool_failure = match self {
            Self::ProbeMismatch => Some(SmtToolUnavailable::VersionMismatch {
                expected_version: "1.4.2".into(),
                observed_version: "1.4.3".into(),
            }),
            Self::ToolLost => Some(SmtToolUnavailable::ToolLost),
            _ => None,
        };
        if let Some(failure) = tool_failure {
            return Ok(vec![request
                .smt_tool_unavailable(item.index(), failure, None)
                .unwrap()]);
        }
        if matches!(self, Self::UncheckedProof) {
            let (prepared, _) = request
                .prepare_legacy_temporal_queries(item.index())
                .unwrap();
            let outcome = fsl_replay::SmtProofOutcome {
                basis: selected.proof_basis(),
                certificate: None,
            };
            let evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
                &prepared,
                Ok(&outcome),
                Vec::new(),
                selected.certificate_limits(),
                owner,
                &mut exec,
            )
            .unwrap();
            return Ok(vec![request
                .temporal_smt_answer(item.index(), evidence)
                .unwrap()]);
        }
        if matches!(self, Self::CheckerBudgetStop) {
            let outcome = fsl_replay::SmtProofOutcome {
                basis: selected.proof_basis(),
                certificate: Some(fsl_replay::SmtProofCertificate::BoundedComplete {
                    format: fsl_replay::ProofFormat::Alethe,
                    unrolling: fsl_replay::RefutedQuery {
                        query: Vec::new(),
                        proof: Vec::new(),
                    },
                }),
            };
            let limits = fsl_replay::CertificateCheckLimits {
                max_certificate_bytes: 0,
                ..*selected.certificate_limits()
            };
            let evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
                &bound,
                Ok(&outcome),
                Vec::new(),
                &limits,
                owner,
                &mut exec,
            )
            .expect("the checker byte stop is retained in the outcome");
            return Ok(vec![request
                .temporal_smt_answer(item.index(), evidence)
                .unwrap()]);
        }
        let status = match self {
            Self::ComparisonStop { .. } => SolverStatus::StoppedAtWallClockLimit,
            Self::Model(model) | Self::PreparedModel(model) => {
                let prepared_bound;
                let model_bound = if matches!(self, Self::PreparedModel(_)) {
                    let (authorized, prepared) = request
                        .prepare_legacy_temporal_queries(item.index())
                        .unwrap();
                    let [(fsl_replay::SmtQueryKind::Unrolling { depth: 3 }, bytes)] =
                        prepared.queries()
                    else {
                        panic!("one canonical query at the negotiated depth");
                    };
                    assert!(bytes.ends_with(b"(check-sat)\n"));
                    prepared_bound = authorized;
                    &prepared_bound
                } else {
                    &bound
                };
                if let Some(candidate) = model_bound
                    .initial_model_counterexample(model, &mut exec)
                    .unwrap()
                {
                    return Ok(vec![request
                        .temporal_smt_counterexample(
                            item.index(),
                            model_bound,
                            fsl_replay::SmtQueryKind::Unrolling { depth: 3 },
                            candidate,
                            fsl_replay::CrossCheckRun::Absent { tool: "z3".into() },
                        )
                        .unwrap()]);
                }
                SolverStatus::Sat
            }
            _ => SolverStatus::StoppedAtStepLimit {
                bound: 1,
                needed: None,
            },
        };
        let evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
            &bound,
            Err(status),
            Vec::new(),
            selected.certificate_limits(),
            owner,
            &mut exec,
        )
        .unwrap();
        let mut answer = request.temporal_smt_answer(item.index(), evidence).unwrap();
        let z3 = || fsl_analyze::analyze::BackendTool::new("z3", "4.16.0").unwrap();
        match self {
            Self::ComparisonStop { caller_deadline } => {
                assert!(request
                    .attach_smt_cross_check_tool(RequestIndex::new(7), &mut answer, z3())
                    .is_err());
                request
                    .attach_smt_cross_check_tool(item.index(), &mut answer, z3())
                    .unwrap();
                if *caller_deadline {
                    cancel.cancel(filament_exact::CancelCause::Deadline);
                }
            }
            Self::UnsealedComparison => {
                use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};
                let mut accounting =
                    ItemAccounting::new(item.index(), AccountingSettlement::Result).unwrap();
                accounting.set_cross_check_tool(z3()).unwrap();
                answer = answer.with_accounting(accounting);
            }
            _ => {}
        }
        Ok(vec![answer])
    }
}

fn linked_temporal_result(
    property: &str,
    reply: LinkedTemporal,
) -> fsl_analyze::analyze::AnalyzeOutcome {
    let world = world(CONTRACT, &[("c", 0)]);
    let package = std::sync::Arc::new(crate::counter::bounded_package_with_clauses(
        &world.documents.document,
        &[("Bounded", "", property)],
    ));
    let source = (crate::counter::unit_text("")
        + &crate::counter::clause_text("Bounded", "", property))
        .replace(
            "filament.temporal.infinite-trace/v1",
            "filament.temporal.event-position.false-extension/v1",
        );
    let letters = crate::counter::Letters {
        atom: |value| Some(value <= 3),
    };
    linked_temporal_result_in_world(world, package, source, property, reply, 3, &letters, None)
}

#[allow(clippy::too_many_arguments)]
fn linked_temporal_result_in_world(
    world: super::World,
    package: std::sync::Arc<fsl_package::CheckedPackage>,
    source: String,
    property: &str,
    reply: LinkedTemporal,
    max_depth: usize,
    letters: &dyn fsl_eval::model_subject::ModelLetters,
    max_candidates: Option<u64>,
) -> fsl_analyze::analyze::AnalyzeOutcome {
    use fsl_analyze::analyze::{analyze_with_evidence, AnalyzeRequest, BackendTool, Engine, NegotiatedItem};
    use fsl_route::{
        BackendDescriptor, Candidate, Mode, ObligationForm, ProviderOrigin, ProviderParty,
    };
    let clause = &package.checked().temporal_clauses()[0];
    let claim = fsl_replay::node_occurrence(clause);
    let backend = BackendId::new("smt-fixture");
    let candidate = Candidate::new(backend.clone());
    let descriptor = BackendDescriptor::new(
        candidate.clone(),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [
            (Capability::TemporalSatisfaction, Mode::Bounded),
            (Capability::TemporalSatisfaction, Mode::Unbounded),
        ],
        Some(
            [fsl_foundation::bound::DomainKind::Population]
                .into_iter()
                .collect(),
        ),
        None,
    )
    .unwrap()
    .with_obligation_forms([ObligationForm::MathematicalInteger]);
    let mut engines = Engines::fsl().unwrap();
    let tool = BackendTool::new("linked-smt-fixture", "1").unwrap();
    let engine = if matches!(&reply, LinkedTemporal::UncheckedProof) {
        Engine::trusted_linked_smt(descriptor, tool, Box::new(reply))
    } else {
        Engine::external(descriptor, tool, Box::new(reply))
    };
    engines.with(engine.unwrap()).unwrap();
    let root = TestRoot::new();
    let exec = root.exec();
    let mut item = ClaimItem::new(
        &package,
        RequestIndex::new(7),
        claim.clone(),
        Capability::TemporalSatisfaction,
        ExtentClassification::Bounded,
        exec.bounds(),
        exec.builder(),
    )
    .unwrap();
    item.backend = Some(backend);
    item.candidates = vec![candidate.clone()];
    let mut temporal = TemporalItem {
        max_depth: Some(max_depth),
        smt_max_solver_steps: std::num::NonZeroU64::new(1),
        smt_max_solver_time: std::num::NonZeroU64::new(5),
        ..TemporalItem::default()
    };
    if let Some(max_candidates) = max_candidates {
        temporal.max_candidates = max_candidates;
    }
    item.form = Some(ItemForm::Temporal(temporal));
    let subject = world
        .request_in(
            &package,
            ModelCheckItem::Clause {
                clause: clause.clause(),
                letters,
            },
            Some(&item.claim),
        )
        .subject;
    let request = AnalyzeRequest {
        binding: SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &world.documents.packages,
            snapshots: &world.documents.snapshots,
            initial: world.initial.clone(),
            universes: subject.binding.universes,
        },
        provision: SourceProvision::single(package.checker_record().source(), source.as_bytes()),
        items: vec![NegotiatedItem {
            item,
            disposition: fsl_route::routing::RouteDisposition::Supported(candidate),
            diagnostic: None,
        }],
        certification: Default::default(),
        invocation: None,
    };
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    assert!(limits.engines.set(
        fsl_foundation::Setting::CertificateCheckMaxCertificateBytes,
        4096
    ));
    let result = analyze_with_evidence(
        &package,
        &request,
        &engines,
        &limits,
        fsl_foundation::evidence::EvidenceMode::Checked,
        &filament_exact::Cancel::new(),
    )
    .unwrap()
    .into_value();
    assert_eq!(result.records[0].request_index(), RequestIndex::new(7));
    result
}

struct HitLetters;

impl fsl_eval::model_subject::ModelLetters for HitLetters {
    crate::letters::unguarded!();

    fn reads(
        &self,
        _atom: filament_checked::model::temporal::FormulaNodeId,
        _ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> crate::letters::Reads {
        crate::letters::unread()
    }

    fn atom(
        &self,
        _atom: filament_checked::model::temporal::FormulaNodeId,
        instance: &fsl_eval::model_subject::ModelInstance,
        state: &fsl_eval::simulation::model::ModelSimState,
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<fsl_eval::temporal::AtomReading, fsl_eval::model_subject::AtomStop> {
        let value = state.state().populations[&crate::counter::key("counters")]
            [instance.key.as_str()]
            .fields[&crate::counter::key("Counter/hit")]
            .as_ref();
        match value {
            filament_exact::Value::Boolean(false) => Ok(fsl_eval::temporal::AtomReading::True),
            filament_exact::Value::Boolean(true) => Ok(fsl_eval::temporal::AtomReading::False),
            other => panic!("hit is not Boolean: {other:?}"),
        }
    }
}

#[test]
#[trace("FR-950-AC-6", "FR-315-AC-41")]
fn linked_temporal_provider_receives_selected_subject_and_retains_named_stop() {
    let result = linked_temporal_result("always[0,3] holds(c.value <= 3)", LinkedTemporal::Stop);
    assert!(
        matches!(result.records[0].value(), TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
        if stop.setting == Some("smt.max_solver_steps") && stop.bound == Some(1) && stop.needed.is_none())
    );
}

#[test]
#[trace("FR-950-AC-7", "FR-621-AC-50")]
fn linked_temporal_alternate_tool_survives_actual_result_and_late_deadline() {
    let property = "always[0,3] holds(c.value <= 3)";
    for caller_deadline in [false, true] {
        let mut result =
            linked_temporal_result(property, LinkedTemporal::ComparisonStop { caller_deadline });
        let terminal = result.records[0].value();
        assert!(
            if caller_deadline {
                matches!(
                    terminal,
                    TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                        if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
                )
            } else {
                matches!(
                    terminal,
                    TerminalValue::Incomplete(IncompleteCause::TimedOut)
                )
            },
            "{terminal:?}"
        );
        let tool = result.details[0]
            .accounting
            .as_ref()
            .unwrap()
            .cross_check_tool()
            .unwrap();
        assert_eq!((tool.name(), tool.version()), ("z3", "4.16.0"));
        if !caller_deadline {
            result.details[0]
                .accounting
                .as_mut()
                .unwrap()
                .set_cross_check_tool(
                    fsl_analyze::analyze::BackendTool::new("z3", "edited-version").unwrap(),
                )
                .unwrap();
            let document = result.document().unwrap();
            let original = document.items()[0].accounting().unwrap().unwrap();
            assert_eq!(original.request_index(), 7);
            assert_eq!(original.cross_check_tool().unwrap().version(), "4.16.0");

            result.records[0] = fsl_replay::TerminalRecord::incomplete(
                RequestIndex::new(7),
                BackendId::new("foreign-provider"),
                IncompleteCause::TimedOut,
            );
            let document = result.document().unwrap();
            let foreign = document.items()[0].accounting().unwrap().unwrap();
            assert!(foreign.cross_check_tool().is_none());
        }
    }
    for reply in [
        LinkedTemporal::ProbeMismatch,
        LinkedTemporal::UnsealedComparison,
    ] {
        let unsealed = matches!(reply, LinkedTemporal::UnsealedComparison);
        let result = linked_temporal_result(property, reply);
        assert!(result.details[0]
            .accounting
            .as_ref()
            .unwrap()
            .cross_check_tool()
            .is_none());
        if unsealed {
            assert!(matches!(
                result.records[0].value(),
                TerminalValue::ToolFailed(_) | TerminalValue::Failed
            ));
        }
    }
}

#[test]
#[trace("FR-950-AC-7", "FR-621-AC-50")]
fn native_document_ignores_alternate_tool_in_edited_details() {
    let mut result =
        linked_temporal_result("always[0,3] holds(c.value <= 3)", LinkedTemporal::Stop);
    let accounting = result.details[0].accounting.as_mut().unwrap();
    assert!(accounting.cross_check_tool().is_none());
    accounting
        .set_cross_check_tool(fsl_analyze::analyze::BackendTool::new("z3", "4.16.0").unwrap())
        .unwrap();

    let document = result.document().unwrap();
    let written = document.items()[0].accounting().unwrap().unwrap();
    assert_eq!(written.request_index(), 7);
    assert!(written.cross_check_tool().is_none());
}

#[test]
#[trace("FR-950-AC-6", "FR-128-AC-20")]
fn linked_temporal_model_refutation_requires_native_replay() {
    let captured = b"sat\n((define-fun s0.c.value () Int 0))\n";
    for reply in [
        LinkedTemporal::Model(captured),
        LinkedTemporal::PreparedModel(captured),
    ] {
        let result = linked_temporal_result("always[0,3] holds(c.value < 0)", reply);
        assert!(matches!(result.records[0].value(), TerminalValue::Refuted));
        assert!(matches!(
            &result.counterexamples[0].counterexample,
            fsl_analyze::analyze::Counterexample::Temporal { counterexample, .. }
                if counterexample.initial_state == 0 && counterexample.prefix.is_empty()
        ));
    }
    let foreign_state = linked_temporal_result(
        "always[0,3] holds(c.value < 0)",
        LinkedTemporal::Model(b"sat\n((define-fun s0.c.value () Int 2))\n"),
    );
    assert!(
        matches!(
            foreign_state.records[0].value(),
            TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::ReplayParity(_))
        ),
        "{:?}",
        foreign_state.records[0].value()
    );
    assert!(foreign_state.counterexamples.is_empty());

    let partial_step = linked_temporal_result(
        "always[0,3] holds(c.value < 0)",
        LinkedTemporal::Model(
            b"sat\n((define-fun h0 () Bool false)\n (define-fun h1 () Bool false)\n (define-fun s0.c.value () Int 0))\n",
        ),
    );
    assert!(matches!(
        partial_step.records[0].value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::ReplayParity(_))
    ));
    assert!(partial_step.counterexamples.is_empty());

    // The genuine initial state gives a prefix too short to refute the
    // holding bounded property. The native replay owner refuses that prefix.
    let short_prefix = linked_temporal_result(
        "always[0,3] holds(c.value <= 3)",
        LinkedTemporal::Model(b"sat\n((define-fun s0.c.value () Int 0))\n"),
    );
    assert!(
        matches!(
            short_prefix.records[0].value(),
            TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::ReplayRefused(
                fsl_foundation::Code::InvalidRuntimeInput
            ))
        ),
        "{:?}",
        short_prefix.records[0].value()
    );
    assert!(short_prefix.counterexamples.is_empty());
}

#[test]
#[trace("FR-950-AC-6", "FR-127-AC-22")]
fn linked_temporal_query_preparation_does_not_establish_an_unchecked_proof() {
    let run = linked_temporal_result(
        "always[0,3] holds(c.value <= 3)",
        LinkedTemporal::UncheckedProof,
    );
    assert!(matches!(
        run.records[0].value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::SolverInconclusive { .. })
    ));
    assert!(run.details[0].checker.is_none());
}

#[test]
#[trace("FR-950-AC-6", "FR-315-AC-71")]
fn linked_temporal_symbolic_parameter_model_decodes_transition_and_post_state() {
    let mut document: serde_json::Value =
        serde_json::from_slice(&crate::counter::document(true)).expect("Counter document");
    document["types"][0]["constraints"][1]["operands"]["value"] = serde_json::json!("70000");
    document["types"][1]["operations"]
        .as_array_mut()
        .expect("Counter operations")
        .remove(0);
    document["types"][1]["operations"][0]["params"][0]["typeRef"] =
        serde_json::json!("ix://test/counter/Level");
    let mut boolean_parameter = document["types"][1]["operations"][0]["params"][0].clone();
    boolean_parameter["identity"] = serde_json::json!("ix://test/counter/Counter/setTo/flag");
    boolean_parameter["name"] = serde_json::json!("flag");
    boolean_parameter["typeRef"] = serde_json::json!("ix://filament/native/Boolean");
    document["types"][1]["operations"][0]["params"]
        .as_array_mut()
        .expect("setTo parameters")
        .push(boolean_parameter);
    document["types"][1]["fields"][0]["typeRef"] =
        serde_json::json!("ix://filament/native/Boolean");
    let document = serde_json::to_vec(&document).expect("wide parameter document");
    let body = "post SetTo using v on M::Counter::setTo { self.value = (n = 70000) and flag }\n";
    let package = crate::counter::package_with_clauses(
        &document,
        body,
        &[("Bounded", "", "always[0,1] holds(not c.value)")],
    );
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = vec![documents.write(
        "s0",
        "test/counter",
        vec![serde_json::json!({
            "population": "ix://test/counter/counters", "complete": true,
            "objects": [{"key": "c", "type": "ix://test/counter/Counter",
                "fields": {"value": {"boolean": false}}}]
        })],
    )];
    let world = World {
        package: std::sync::Arc::clone(&package.0),
        documents,
        initial,
        extra: ClosureExtra {
            body: body.to_owned(),
            keys: vec!["c"],
            check_mode: CheckMode::Linked,
        },
    };
    let [node] = package.0.checked().temporal_clauses() else {
        panic!("one bounded clause");
    };
    let claim = fsl_replay::node_occurrence(node);
    let letters = crate::counter::Letters {
        atom: |_| Some(true),
    };
    let clock_selections = fsl_replay::spine::request_model_selections(&package.0)
        .expect("the clause clock selection is valid");
    let mut certificate_request = world.request_in(
        &package.0,
        ModelCheckItem::Clause {
            clause: node.clause(),
            letters: &letters,
        },
        Some(&claim),
    );
    certificate_request.temporal_clock_selections = &clock_selections;
    let backend = BackendId::new("smt-fixture");
    let item = ClaimItem {
        request_index: RequestIndex::new(0),
        claim: claim.clone(),
        kind: Capability::TemporalSatisfaction,
        extent: ExtentClassification::Bounded,
        backend: Some(backend.clone()),
        candidates: Vec::new(),
        options: ItemOptions {
            required: true,
            ..Default::default()
        },
        form: Some(ItemForm::Temporal(TemporalItem {
            max_depth: Some(1),
            ..Default::default()
        })),
    };
    let root = TestRoot::new();
    let mut exec = root.exec();
    let bound = fsl_analyze::model_check::smt::BoundSmtProofRequest::new(
        &item,
        backend,
        certificate_request,
        &exec,
    )
    .expect("the request identity is valid")
    .expect("the checked occurrence is bound");
    let model = b"sat\n((define-fun h0 () Bool false)\n (define-fun h1 () Bool false)\n (define-fun s0.c.value () Bool false)\n (define-fun s1.c.value () Bool true)\n (define-fun s0.a0.o0.p0 () Int 70000))\n";
    let counterexample = bound
        .initial_model_counterexample(model, &mut exec)
        .expect("the scalar model decodes")
        .expect("the model identifies a native initial state and step");
    assert_eq!(counterexample.initial_state, 0);
    let [step] = counterexample.prefix.as_slice() else {
        panic!("the one-step model produces exactly one prefix step");
    };
    assert_eq!(
        step.transition.arguments(),
        &[
            r#"{"type":"integer","value":"70000"}"#,
            r#"{"type":"boolean","value":true}"#,
        ]
    );
    assert!(
        step.post_state
            .as_bytes()
            .windows(b"true".len())
            .any(|window| window == b"true"),
        "the decoded native post-state key retains the SMT model's Boolean state"
    );

    for invalid in [
        b"sat\n((define-fun h0 () Bool false)\n (define-fun h1 () Bool false)\n (define-fun s0.c.value () Bool false)\n (define-fun s0.a0.o0.p0 () Int 70000))\n"
            .as_slice(),
        b"sat\n((define-fun h0 () Bool false)\n (define-fun h1 () Bool false)\n (define-fun s0.c.value () Bool false)\n (define-fun s1.c.value () Bool false)\n (define-fun s0.a0.o0.p0 () Int 70000))\n",
    ] {
        assert!(
            bound
                .initial_model_counterexample(invalid, &mut exec)
                .expect("the decoded values are well typed")
                .is_none(),
            "a reported live step needs a complete post-state reachable by its checked operation",
        );
    }

    let padded_model = b"sat\n((define-fun h0 () Bool false)\n (define-fun h1 () Bool true)\n (define-fun s0.c.value () Bool false)\n (define-fun s1.c.value () Bool true)\n (define-fun s0.a0.o0.p0 () Int 70000))\n";
    let padded = bound
        .initial_model_counterexample(padded_model, &mut exec)
        .expect("the end-marked scalar model decodes")
        .expect("the model identifies a native initial state");
    assert!(
        padded.prefix.is_empty(),
        "h1=true marks s1 as padding even when its state and operation constants exist"
    );
}

#[test]
#[trace("FR-950-AC-6", "FR-315-AC-69", "FR-315-AC-71")]
fn linked_temporal_unbounded_parameter_uses_direct_native_application() {
    let mut document: serde_json::Value =
        serde_json::from_slice(&crate::counter::document(true)).expect("Counter document");
    document["types"][1]["operations"]
        .as_array_mut()
        .expect("Counter operations")
        .remove(0);
    let mut boolean_parameter = document["types"][1]["operations"][0]["params"][0].clone();
    boolean_parameter["identity"] = serde_json::json!("ix://test/counter/Counter/setTo/flag");
    boolean_parameter["name"] = serde_json::json!("flag");
    boolean_parameter["typeRef"] = serde_json::json!("ix://filament/native/Boolean");
    document["types"][1]["operations"][0]["params"]
        .as_array_mut()
        .expect("setTo parameters")
        .push(boolean_parameter);
    document["types"][1]["fields"][0]["typeRef"] =
        serde_json::json!("ix://filament/native/Boolean");
    let document = serde_json::to_vec(&document).expect("unbounded parameter document");
    let body = "post SetTo using v on M::Counter::setTo { self.value = (n = 70000) and flag }\n";
    let package = crate::counter::package_with_clauses(
        &document,
        body,
        &[("Bounded", "", "always[0,1] holds(not c.value)")],
    );
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = vec![documents.write(
        "s0",
        "test/counter",
        vec![serde_json::json!({
            "population": "ix://test/counter/counters", "complete": true,
            "objects": [{"key": "c", "type": "ix://test/counter/Counter",
                "fields": {"value": {"boolean": false}}}]
        })],
    )];
    let world = World {
        package: std::sync::Arc::clone(&package.0),
        documents,
        initial,
        extra: ClosureExtra {
            body: body.to_owned(),
            keys: vec!["c"],
            check_mode: CheckMode::Linked,
        },
    };
    let [node] = package.0.checked().temporal_clauses() else {
        panic!("one bounded clause");
    };
    let claim = fsl_replay::node_occurrence(node);
    let letters = crate::counter::Letters {
        atom: |_| Some(true),
    };
    let clock_selections = fsl_replay::spine::request_model_selections(&package.0)
        .expect("the clause clock selection is valid");
    let mut request = world.request_in(
        &package.0,
        ModelCheckItem::Clause {
            clause: node.clause(),
            letters: &letters,
        },
        Some(&claim),
    );
    request.temporal_clock_selections = &clock_selections;
    let backend = BackendId::new("smt-fixture");
    let item = ClaimItem {
        request_index: RequestIndex::new(0),
        claim: claim.clone(),
        kind: Capability::TemporalSatisfaction,
        extent: ExtentClassification::Bounded,
        backend: Some(backend.clone()),
        candidates: Vec::new(),
        options: ItemOptions {
            required: true,
            ..Default::default()
        },
        form: Some(ItemForm::Temporal(TemporalItem {
            max_depth: Some(1),
            ..Default::default()
        })),
    };
    let root = TestRoot::new();
    let mut exec = root.exec();
    let bound =
        fsl_analyze::model_check::smt::BoundSmtProofRequest::new(&item, backend, request, &exec)
            .expect("the request identity is valid")
            .expect("the checked occurrence is bound");
    let model = b"sat\n((define-fun h0 () Bool false)\n (define-fun h1 () Bool false)\n (define-fun s0.c.value () Bool false)\n (define-fun s1.c.value () Bool true)\n (define-fun s0.a0.o0.p0 () Int 70000))\n";
    let counterexample = bound
        .initial_model_counterexample(model, &mut exec)
        .expect("the scalar model decodes")
        .expect("the model identifies a native initial state and step");
    let [step] = counterexample.prefix.as_slice() else {
        panic!("the one-step model produces exactly one prefix step");
    };
    assert_eq!(
        step.transition.arguments(),
        &[
            r#"{"type":"integer","value":"70000"}"#,
            r#"{"type":"boolean","value":true}"#,
        ]
    );
}

#[test]
#[trace("FR-950-AC-6", "FR-128-AC-20", "FR-315-AC-71")]
fn linked_temporal_wide_parameter_refutation_settles_and_replays_exactly() {
    let mut document: serde_json::Value =
        serde_json::from_slice(&crate::counter::document(true)).expect("Counter document");
    document["types"][0]["constraints"][1]["operands"]["value"] = serde_json::json!("70000");
    document["types"][1]["operations"]
        .as_array_mut()
        .expect("Counter operations")
        .remove(0);
    document["types"][1]["operations"][0]["params"][0]["typeRef"] =
        serde_json::json!("ix://test/counter/Level");
    document["types"][1]["fields"][0]["identity"] =
        serde_json::json!("ix://test/counter/Counter/hit");
    document["types"][1]["fields"][0]["name"] = serde_json::json!("hit");
    document["types"][1]["fields"][0]["typeRef"] =
        serde_json::json!("ix://filament/native/Boolean");
    document["types"][1]["operations"][0]["frame"]["modifies"][0] =
        serde_json::json!("ix://test/counter/Counter/hit");
    let document = serde_json::to_vec(&document).expect("wide parameter document");
    let body = "pre CanSet using v on M::Counter::setTo { not self.hit }\n\
                post SetTo using v on M::Counter::setTo { self.hit = (n = 70000) }\n";
    let property = "always[0,1] holds(c.hit = false)";
    let package = std::sync::Arc::new(crate::counter::bounded_package_with_body_and_clauses(
        &document,
        body,
        &[("Bounded", "", property)],
    ));
    let source = (crate::counter::unit_text(
        &(body.to_owned() + &crate::counter::clause_text("Bounded", "", property)),
    ))
    .replace(
        "filament.temporal.infinite-trace/v1",
        "filament.temporal.event-position.false-extension/v1",
    );
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = vec![documents.write(
        "s0",
        crate::counter::PACKAGE,
        vec![serde_json::json!({
            "population": "ix://test/counter/counters",
            "complete": true,
            "objects": [{
                "key": "c",
                "type": "ix://test/counter/Counter",
                "fields": {"hit": {"boolean": false}}
            }]
        })],
    )];
    let world = super::World {
        package: std::sync::Arc::clone(&package),
        documents,
        initial,
        extra: super::ClosureExtra {
            body: body.to_owned(),
            keys: vec!["c"],
            check_mode: CheckMode::Linked,
        },
    };
    let model = b"sat\n((define-fun h0 () Bool false)\n (define-fun h1 () Bool false)\n (define-fun h2 () Bool true)\n (define-fun h3 () Bool true)\n (define-fun s0.c.hit () Bool false)\n (define-fun s1.c.hit () Bool true)\n (define-fun s2.c.hit () Bool true)\n (define-fun s3.c.hit () Bool true)\n (define-fun s0.a0.o0.p0 () Int 70000))\n";
    let letters = HitLetters;
    let result = linked_temporal_result_in_world(
        world,
        package,
        source,
        property,
        LinkedTemporal::Model(model),
        3,
        &letters,
        Some(2),
    );
    assert!(matches!(result.records[0].value(), TerminalValue::Refuted));
    let [counterexample] = result.counterexamples.as_slice() else {
        panic!("the linked settlement retains its one refuted witness");
    };
    let fsl_analyze::analyze::Counterexample::Temporal { counterexample, .. } =
        &counterexample.counterexample
    else {
        panic!("the witness is a temporal counterexample");
    };
    let [step] = counterexample.prefix.as_slice() else {
        panic!("the witness replays exactly one step");
    };
    assert_eq!(
        step.transition.arguments(),
        &[r#"{"type":"integer","value":"70000"}"#]
    );
    assert!(
        step.post_state
            .as_bytes()
            .windows(b"true".len())
            .any(|window| window == b"true"),
        "the replayed post-key retains the Boolean hit"
    );
}

#[test]
#[trace("FR-950-AC-6", "FR-315-AC-68")]
fn linked_temporal_unprepared_checker_stop_is_retained() {
    let result = linked_temporal_result(
        "always[0,3] holds(c.value <= 3)",
        LinkedTemporal::CheckerBudgetStop,
    );
    assert!(
        matches!(
            result.records[0].value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                    && stop.setting == Some("certificate_check.max_certificate_bytes")
                    && stop.bound == Some(0)
        ),
        "the original zero-byte FR-314 limit must remain the recorded stop: {:?}",
        result.records[0].value()
    );
}

#[test]
#[trace("FR-950-AC-6", "FR-315-AC-68")]
fn linked_temporal_preparation_uses_caller_cancellation() {
    let result = linked_temporal_result(
        "always[0,3] holds(c.value <= 3)",
        LinkedTemporal::WrongPreparationContext,
    );
    assert!(matches!(
        result.records[0].value(),
        TerminalValue::Incomplete(_)
    ));
}

#[test]
#[trace("FSpec-FR-331-AC-102")]
fn linked_temporal_tool_refusals_keep_exact_probe_and_loss_diagnostics() {
    let property = "always[0,3] holds(c.value <= 3)";
    let mismatch = linked_temporal_result(property, LinkedTemporal::ProbeMismatch);
    let record = &mismatch.records[0];
    assert!(matches!(record.value(), TerminalValue::Unsupported(_)));
    assert!(!record.settled_by_disposition());
    assert_eq!(record.diagnostic().unwrap().cause(), "tool-unavailable");
    let detail = record.diagnostic_detail().unwrap();
    assert_eq!(detail["expected_version"], "1.4.2");
    assert_eq!(detail["observed_version"], "1.4.3");
    let loss = linked_temporal_result(property, LinkedTemporal::ToolLost);
    let record = &loss.records[0];
    assert!(matches!(record.value(), TerminalValue::Failed));
    assert_eq!(record.diagnostic().unwrap().cause(), "tool-unavailable");
    assert_eq!(record.diagnostic_detail().unwrap()["absent"], "cvc5");
}

#[derive(Debug)]
struct MixedLinked {
    induction: bool,
}

impl fsl_analyze::provider::ExternalProvider for MixedLinked {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        cancel: &filament_exact::Cancel,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        use fsl_analyze::provider::ProviderTarget;

        let wire = serde_json::to_value(request).unwrap();
        let local = RequestIndex::new(0);
        let second = RequestIndex::new(1);
        assert_eq!(request.targets().len(), if self.induction { 2 } else { 1 });
        for (position, row) in wire["items"].as_array().unwrap().iter().enumerate() {
            crate::provider_schema_support::assert_valid(
                &crate::provider_schema_support::provider_definition("RequestItem"),
                row,
                "mixed linked request item",
            );
            let steps = u64::try_from(position + 1).unwrap();
            let index = RequestIndex::new(position);
            assert_eq!(request.items()[position].index(), index);
            assert_eq!(
                request.smt_run_limits(index).unwrap().max_solver_steps,
                steps
            );
            assert_eq!(row["temporal"]["limits"]["max_solver_steps"], steps);
        }
        let ProviderTarget::Temporal(bounded) = &request.targets()[0] else {
            panic!("the bounded item stays in the selected batch")
        };
        let root = TestRoot::with_cancel(cancel);
        let mut exec = root.exec();
        let bound = bounded.bind(&exec).unwrap().unwrap();
        let prior = fsl_analyze::analyze::BackendTool::new("cvc5", "1.4.2").unwrap();
        let loss = request
            .smt_tool_lost_after_queries(local, prior, None)
            .unwrap();
        let mut results = vec![loss];
        if self.induction {
            let ProviderTarget::Temporal(inductive) = &request.targets()[1] else {
                panic!("the inductive item shares the selected batch")
            };
            let evidence =
                |bound,
                 exec: &mut fsl_eval::context::EvalContext<'_>,
                 owner: &mut fsl_foundation::budget::OutputAdmission| {
                    fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
                        bound,
                        Err(SolverStatus::Unknown),
                        Vec::new(),
                        inductive.certificate_limits(),
                        owner,
                        exec,
                    )
                    .unwrap()
                };
            assert!(request
                .temporal_smt_answer(second, evidence(&bound, &mut exec, owner))
                .is_err());
            let bound = inductive.bind(&exec).unwrap().unwrap();
            results.push(
                request
                    .temporal_smt_answer(second, evidence(&bound, &mut exec, owner))
                    .unwrap(),
            );
        }
        Ok(results)
    }
}

#[test]
#[trace("FR-950-AC-6", "FSpec-FR-349-AC-2", "FSpec-FR-331-AC-102")]
fn mixed_linked_provider_retains_indices_limits_and_post_probe_loss() {
    use fsl_analyze::analyze::{analyze, AnalyzeRequest, BackendTool, Engine, NegotiatedItem};
    use fsl_route::{
        BackendDescriptor, Candidate, Mode, ObligationForm, ProviderOrigin, ProviderParty,
    };

    let world = world(CONTRACT, &[("c", 0)]);
    let bounded = ("Bounded", "", "always[0,3] holds(c.value <= 3)");
    let inductive = ("Inductive", "", "always holds(c.value <= 3)");
    let (package, _) = crate::counter::mixed_package_with_clauses(
        &world.documents.document,
        &[bounded],
        &[inductive],
    );
    let text = crate::counter::unit_text("").replace(
        "profile t0 = \"filament.temporal.infinite-trace/v1\";",
        "profile t0 = \"filament.temporal.infinite-trace/v1\";\nprofile t1 = \"filament.temporal.event-position.false-extension/v1\";",
    ) + &crate::counter::clause_text(inductive.0, inductive.1, inductive.2)
        + &crate::counter::clause_text(bounded.0, bounded.1, bounded.2).replace(" using t0 ", " using t1 ");
    let root = TestRoot::new();
    let exec = root.exec();
    let backend = BackendId::new("mixed-smt-fixture");
    let candidate = Candidate::new(backend.clone());
    let items = || {
        [(7, 1), (19, 0)]
            .into_iter()
            .map(|(index, position)| {
                let claim =
                    fsl_replay::node_occurrence(&package.checked().temporal_clauses()[position]);
                let mut item = ClaimItem::new(
                    &package,
                    RequestIndex::new(index),
                    claim,
                    Capability::TemporalSatisfaction,
                    ExtentClassification::Bounded,
                    exec.bounds(),
                    exec.builder(),
                )
                .unwrap();
                item.backend = Some(backend.clone());
                item.candidates = vec![candidate.clone()];
                item.form = Some(ItemForm::Temporal(TemporalItem {
                    max_depth: Some(3),
                    smt_max_solver_steps: std::num::NonZeroU64::new(if index == 7 { 1 } else { 2 }),
                    ..TemporalItem::default()
                }));
                NegotiatedItem {
                    item,
                    disposition: fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                    diagnostic: None,
                }
            })
            .collect()
    };
    let clause = &package.checked().temporal_clauses()[1];
    let claim = fsl_replay::node_occurrence(clause);
    let letters = crate::counter::Letters {
        atom: |_| Some(true),
    };
    let subject = world
        .request_in(
            &package,
            ModelCheckItem::Clause {
                clause: clause.clause(),
                letters: &letters,
            },
            Some(&claim),
        )
        .subject;
    for induction in [true, false] {
        let forms = if induction {
            ObligationForm::Induction
        } else {
            ObligationForm::MathematicalInteger
        };
        let descriptor = BackendDescriptor::new(
            candidate.clone(),
            ProviderOrigin::Linked,
            ProviderParty::FirstParty,
            [
                (Capability::TemporalSatisfaction, Mode::Unbounded),
                (Capability::TemporalSatisfaction, Mode::Bounded),
            ],
            Some(
                [fsl_foundation::bound::DomainKind::Population]
                    .into_iter()
                    .collect(),
            ),
            None,
        )
        .unwrap()
        .with_obligation_forms([forms]);
        let mut engines = Engines::fsl().unwrap();
        engines
            .with(
                Engine::external(
                    descriptor,
                    BackendTool::new("mixed-smt-fixture", "1").unwrap(),
                    Box::new(MixedLinked { induction }),
                )
                .unwrap(),
            )
            .unwrap();
        let request = AnalyzeRequest {
            binding: SubjectBinding {
                universe_selectors: Vec::new(),
                packages: &world.documents.packages,
                snapshots: &world.documents.snapshots,
                initial: world.initial.clone(),
                universes: subject.binding.universes.clone(),
            },
            provision: SourceProvision::single(package.checker_record().source(), text.as_bytes()),
            items: items(),
            certification: Default::default(),
            invocation: None,
        };
        let result = analyze(
            &package,
            &request,
            &engines,
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &filament_exact::Cancel::new(),
        )
        .unwrap()
        .into_value();
        let [loss, other] = result.records.as_slice() else {
            panic!("both original items settle")
        };
        assert_eq!(loss.request_index(), RequestIndex::new(7));
        assert!(matches!(loss.value(), TerminalValue::Failed));
        assert_eq!(loss.diagnostic().unwrap().cause(), "tool-unavailable");
        assert_eq!(
            result.details[0]
                .accounting
                .as_ref()
                .unwrap()
                .tool()
                .unwrap()
                .version(),
            "1.4.2"
        );
        assert_eq!(other.request_index(), RequestIndex::new(19));
        if induction {
            assert!(matches!(
                other.value(),
                TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::SolverInconclusive { .. }
                )
            ));
        } else {
            assert!(matches!(other.value(), TerminalValue::Unsupported(_)));
            assert_eq!(other.disposition_detail().unwrap()["form"], "induction");
        }
    }
}

impl fsl_analyze::analyze::document::Negotiate for DeadlineAtNegotiation {
    fn negotiate(
        &mut self,
        item: &ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        use fsl_analyze::analyze::document::Negotiate as _;
        let answer =
            crate::analyze_cli_support::Fr290.negotiate(item, candidates, bounds, storage, cancel);
        if self.0 {
            cancel.cancel(filament_exact::CancelCause::Deadline);
        }
        answer
    }
}

fn settle_under_statuses(
    limit: i64,
    deadline: bool,
    statuses: &[SolverStatus],
) -> (
    TerminalValue,
    Vec<(SolverStatus, Result<TerminalValue, SolverStatus>)>,
) {
    let world = world(CONTRACT, &[("c", 0)]);
    let package = crate::counter::bounded_package_with_clauses(
        &world.documents.document,
        &[(
            "Bounded",
            "",
            &format!("always[0,3] holds(c.value <= {limit})"),
        )],
    );
    let clause_node = &package.checked().temporal_clauses()[0];
    let claim = OccurrenceKey::new(clause_node.identity().clone(), clause_node.claim().clone());
    let clause = clause_node.clause();
    let letters = crate::counter::Letters {
        atom: if limit == 3 {
            |value| Some(value <= 3)
        } else {
            |value| Some(value <= 2)
        },
    };
    let temporal_clock_selections = fsl_replay::spine::request_model_selections(&package)
        .expect("the temporal declaration has valid clock selections");
    let mut certificate_request = world.request_in(
        &package,
        ModelCheckItem::Clause {
            clause,
            letters: &letters,
        },
        Some(&claim),
    );
    certificate_request.temporal_clock_selections = &temporal_clock_selections;

    let backend = BackendId::new("en-1");
    let engines = Engines::fsl().expect("the manifests register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("a unique backend");
    }
    let candidates = registry.candidates_for_evidence(
        Capability::TemporalSatisfaction,
        &fsl_route::ItemEvidence::Absent,
        Some(&backend),
    );
    let fsl_route::CandidateOutcome::Candidates(candidates) = &candidates else {
        panic!("the temporal satisfaction item has an engine candidate");
    };
    let source = crate::counter::unit_text("")
        + &crate::counter::clause_text(
            "Bounded",
            "",
            &format!("always[0,3] holds(c.value <= {limit})"),
        );
    let source = source.replace(
        "filament.temporal.infinite-trace/v1",
        "filament.temporal.event-position.false-extension/v1",
    );
    let item = || ClaimItem {
        request_index: RequestIndex::new(0),
        claim: claim.clone(),
        kind: Capability::TemporalSatisfaction,
        extent: ExtentClassification::Bounded,
        backend: Some(backend.clone()),
        candidates: candidates.candidates().to_vec(),
        options: ItemOptions {
            required: true,
            ..ItemOptions::default()
        },
        form: Some(ItemForm::Temporal(TemporalItem::default())),
    };
    let bound_request = fsl_analyze::model_check::smt::BoundSmtProofRequest::new(
        &item(),
        backend.clone(),
        certificate_request,
        &TestRoot::new().exec(),
    )
    .expect("bounded proof-request identity")
    .expect("the proof request binds to the exact claim occurrence");
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &world.documents.packages,
        snapshots: &world.documents.snapshots,
        initial: world.initial.clone(),
        universes: bound_request
            .certificate_request()
            .subject
            .binding
            .universes
            .clone(),
    };
    let request_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&request_limits);
    let make_run = || AnalyzeRun {
        source_observation: None,
        selections: &[],
        package: &package,
        binding: binding.clone(),
        provision: SourceProvision::single(package.checker_record().source(), source.as_bytes()),
        items: vec![ResolvedItem::Claim(Box::new(ResolvedClaim {
            item: item(),
            claim_name: "Bounded".to_owned(),
            candidates: fsl_route::CandidateOutcome::Candidates(candidates.clone()),
            subject: SubjectSelection::default_over(&world.documents.snapshots),
            unrouted: false,
        }))],
        engines: &engines,
        limits: request_limits,
        certification: Default::default(),
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
        invocation: None,
    };

    let base = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
        make_run(),
        &mut DeadlineAtNegotiation(deadline),
        &filament_exact::Cancel::new(),
        Vec::new(),
    )
    .expect("the base temporal run settles");
    let base_value = base
        .records
        .into_iter()
        .next()
        .expect("one base record")
        .into_value();

    let mut outcomes = Vec::new();
    for &status in statuses {
        let evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
            &bound_request,
            Err(status),
            Vec::new(),
            &CertificateCheckLimits::default(),
            &mut output_admission,
            &mut TestRoot::new().exec(),
        )
        .expect("the observed solver status is recorded");
        let result = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut DeadlineAtNegotiation(deadline),
            &filament_exact::Cancel::new(),
            vec![evidence],
        );
        outcomes.push((
            status,
            match result {
                Ok(settled) => Ok(settled
                    .records
                    .into_iter()
                    .next()
                    .expect("one settled record")
                    .into_value()),
                Err(fsl_analyze::analyze::document::AnalyzeDocumentError::TemporalSmtOutcome(
                    TemporalSmtOutcomeRefusal::NonProofPrimaryMismatch { status: got, .. },
                )) => Err(got),
                Err(_) => panic!("{status:?} is refused for a reason other than the mismatch"),
            },
        ));
    }
    (base_value, outcomes)
}

/// The stop statuses FR-290-AC-16 leaves on the AnalyzeRun record.
const KEEP_STATUSES: [SolverStatus; 7] = [
    SolverStatus::MissingTool,
    SolverStatus::StoppedAtInputLimit,
    SolverStatus::StoppedAtWallClockLimit,
    SolverStatus::StoppedAtOutputLimit,
    SolverStatus::MalformedResponse,
    SolverStatus::ProcessFailed,
    SolverStatus::Cancelled,
];

#[trace("FR-290-AC-16")]
#[test]
fn non_proof_stop_status_cannot_preserve_a_proved_primary() {
    let all = [
        SolverStatus::Sat,
        SolverStatus::Unsat,
        SolverStatus::Unknown,
        SolverStatus::MissingTool,
        SolverStatus::StoppedAtInputLimit,
        SolverStatus::StoppedAtMemoryLimit,
        SolverStatus::StoppedAtWallClockLimit,
        SolverStatus::StoppedAtOutputLimit,
        SolverStatus::MalformedResponse,
        SolverStatus::ProcessFailed,
        SolverStatus::Cancelled,
    ];
    let (base, outcomes) = settle_under_statuses(3, false, &all);
    assert!(
        matches!(base, TerminalValue::Proved { .. }),
        "the control must begin with a decisive proved record"
    );
    for (status, outcome) in outcomes {
        match status {
            // Only these two replace the record with an inconclusive one.
            SolverStatus::Unknown | SolverStatus::StoppedAtMemoryLimit => assert!(
                matches!(outcome, Ok(TerminalValue::Inconclusive { .. })),
                "{status:?} settles inconclusive"
            ),
            _ => match outcome {
                Err(actual) => assert_eq!(
                    actual, status,
                    "{status:?} cannot preserve a decisive proved record"
                ),
                Ok(actual) => {
                    panic!("{status:?} cannot preserve a decisive proved record: {actual:?}")
                }
            },
        }
    }
}

#[trace("FR-290-AC-16")]
#[test]
fn non_proof_stop_status_cannot_preserve_a_refuted_primary() {
    let (base, outcomes) = settle_under_statuses(2, false, &KEEP_STATUSES);
    assert!(
        matches!(base, TerminalValue::Refuted),
        "the control begins refuted"
    );
    for (status, outcome) in outcomes {
        match outcome {
            Err(actual) => assert_eq!(
                actual, status,
                "{status:?} cannot preserve a decisive refuted record"
            ),
            Ok(actual) => {
                panic!("{status:?} cannot preserve a decisive refuted record: {actual:?}")
            }
        }
    }
}

#[trace("FR-290-AC-16")]
#[test]
fn non_proof_stop_status_keeps_a_non_decisive_primary_as_it_is() {
    let (base, outcomes) = settle_under_statuses(3, true, &KEEP_STATUSES);
    assert!(
        !matches!(base, TerminalValue::Proved { .. } | TerminalValue::Refuted),
        "the control begins non-decisive, got {base:?}"
    );
    let TerminalValue::Incomplete(IncompleteCause::Stopped { stop: base_stop }) = &base else {
        panic!("the explicitly deadline-cancelled control retains its native source: {base:?}");
    };
    for (status, outcome) in outcomes {
        match outcome {
            Ok(TerminalValue::Incomplete(IncompleteCause::Stopped { stop })) => {
                assert_eq!(stop, *base_stop, "{status:?} keeps the AnalyzeRun record");
            }
            actual => panic!("{status:?} keeps the AnalyzeRun record: {actual:?}"),
        }
    }
}
