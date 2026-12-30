// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native operation-contract issuers and the actual refinement certifier.

use crate::refinement_fixture::{cas_refines_counter, lost_update_refinement, Variant, World};
use crate::refinement_proofs::{certificate, with_request};
use crate::step_simulation_native::{hypotheses, issue, issue_with_limit, rows};
use filament_exact::{Bounds, Cancel, Origin, Role, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::step_simulation::{
    settle_step_simulations, StepRecordResult, StepSimulationItem, StepSimulationRefusal,
};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::{
    CertificateCheckLimits, Certification, InconclusiveCause, ItemLabel, ProofBasis, SolverStatus,
    TerminalValue,
};
use ix_trace_rs::trace;

#[derive(Clone, Copy, Debug)]
enum LinkedRefinement {
    CheckedProof,
    Unchecked,
    Unknown,
    Nonclosing,
}

struct RefinementAttempt {
    query: fsl_analyze::provider::RefinementSmtQuery,
    attempt: std::num::NonZeroU64,
    response: &'static [u8],
    status: SolverStatus,
    proof: Vec<u8>,
}

fn refinement_runs(
    attempts: &[RefinementAttempt],
) -> Vec<&dyn fsl_analyze::provider::RefinementSmtInvocationEvidence> {
    attempts
        .iter()
        .map(|attempt| attempt as &dyn fsl_analyze::provider::RefinementSmtInvocationEvidence)
        .collect()
}

impl fsl_analyze::provider::RefinementSmtInvocationEvidence for RefinementAttempt {
    fn query(&self) -> &fsl_analyze::provider::RefinementSmtQuery {
        &self.query
    }

    fn attempt(&self) -> std::num::NonZeroU64 {
        self.attempt
    }

    fn query_bytes(&self) -> &[u8] {
        self.query.query_bytes()
    }

    fn status(&self) -> fsl_replay::SolverStatus {
        self.status
    }

    fn stdout(&self) -> Option<&[u8]> {
        Some(self.response)
    }

    fn proof(&self) -> Option<&[u8]> {
        Some(&self.proof)
    }
}

impl fsl_analyze::provider::ExternalProvider for LinkedRefinement {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        cancel: &Cancel,
        _: &mut OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        use crate::refinement_proofs::{initial_proof, step_proof};
        use fsl_analyze::provider::{ProviderTarget, RefinementSmtInvocationEvidence};
        use fsl_replay::{CrossCheckRun, ProofFormat, RefinementQueryKind, RefutedQuery};

        let [ProviderTarget::Refinement(selected)] = request.targets() else {
            panic!("the linked provider receives the checked refinement")
        };
        let root = crate::route::TestRoot::with_cancel(cancel);
        let mut exec = root.exec();
        let steps = selected.query_request().step_count().unwrap() as u64;
        let mut attempts: Vec<_> = std::iter::once(RefinementQueryKind::Initial)
            .chain((0..steps).map(|row| RefinementQueryKind::Step { row }))
            .enumerate()
            .map(|(position, kind)| {
                let query = selected
                    .encode_query(kind, &mut exec)
                    .expect("per-side model query");
                let script = std::str::from_utf8(query.query_bytes()).unwrap();
                let proof = match (self, kind) {
                    (Self::CheckedProof, RefinementQueryKind::Initial) => initial_proof(script),
                    (Self::CheckedProof, RefinementQueryKind::Step { .. }) => step_proof(script),
                    (_, _) => String::new(),
                };
                RefinementAttempt {
                    query,
                    attempt: std::num::NonZeroU64::new(position as u64 + 1).unwrap(),
                    response: b"unsat\n",
                    status: SolverStatus::Unsat,
                    proof: proof.into_bytes(),
                }
            })
            .collect();
        let answer = |attempts: &[&dyn RefinementSmtInvocationEvidence], certificate| {
            request.refinement_smt_answer(
                RequestIndex::new(0),
                attempts,
                certificate,
                CrossCheckRun::Absent { tool: "z3".into() },
            )
        };
        match self {
            Self::Unknown => {
                attempts[1].status = SolverStatus::Unknown;
                attempts[1].response = b"unknown\n";
            }
            Self::Nonclosing => {
                attempts[1].status = SolverStatus::Sat;
                attempts[1].response = b"sat\n";
            }
            Self::Unchecked | Self::CheckedProof => {}
        }
        if !matches!(self, Self::CheckedProof) {
            return Ok(vec![answer(&refinement_runs(&attempts), None).unwrap()]);
        }
        assert!(answer(&[], None).is_err());
        {
            let mut runs = refinement_runs(&attempts);
            runs.swap(0, 1);
            assert!(answer(&runs, None).is_err());
        }
        attempts[0].response = b"sat\n";
        assert!(answer(&refinement_runs(&attempts), None).is_err());
        attempts[0].response = b"unsat\n";
        let mut parts = attempts.iter().map(|attempt| RefutedQuery {
            query: attempt.query.query_bytes().to_vec(),
            proof: attempt.proof.clone(),
        });
        let certificate = fsl_replay::RefinementSmtCertificate {
            format: ProofFormat::Alethe,
            base: parts.next().unwrap(),
            steps: parts.collect(),
        };
        Ok(vec![
            answer(&refinement_runs(&attempts), Some(certificate)).unwrap()
        ])
    }
}

#[test]
#[trace("FR-950-AC-6", "FR-146-AC-8", "FSpec-FR-009-AC-27")]
fn selected_linked_refinement_requires_a_complete_group_and_reports_its_checker() {
    use crate::refinement_fixture::unit_text;
    use filament_checked::model::capability::Capability;
    use fsl_analyze::analyze::{
        analyze, AnalyzeLimits, AnalyzeRequest, ClaimItem, DeadlineSupply, Engine, Engines,
        ItemForm, NegotiatedItem, SourceProvision, SubjectBinding, TemporalItem,
    };
    use fsl_route::request::{ExtentClassification, ItemKind};
    use fsl_route::{
        BackendDescriptor, Candidate, Mode, ObligationForm, ProviderOrigin, ProviderParty,
    };

    let refinement = cas_without_fairness();
    let world = World::new(&refinement);
    let package = world.package();
    let claim = world
        .refinement()
        .facts()
        .requirement_occurrence()
        .unwrap()
        .clone();
    let backend = BackendId::new("smt-refinement-fixture");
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
    .with_obligation_forms([ObligationForm::Induction]);
    let index = RequestIndex::new(7);
    let concrete = world.concrete_request();
    let item = ClaimItem {
        request_index: index,
        claim,
        kind: Capability::TemporalSatisfaction,
        extent: ExtentClassification::Unbounded {
            finite_bound_available: true,
        },
        backend: Some(backend),
        candidates: vec![candidate.clone()],
        options: Default::default(),
        form: Some(ItemForm::Temporal(TemporalItem {
            item_kind: ItemKind::Refinement,
            abstract_initial: Some(vec![world.abstract_initial()]),
            ..TemporalItem::default()
        })),
    };
    let source = unit_text(world.package_provision(), &refinement, Variant::CAS);
    let request = AnalyzeRequest {
        binding: SubjectBinding {
            universe_selectors: Vec::new(),
            packages: world.package_provision(),
            snapshots: world.snapshot_provision(),
            initial: concrete.initial,
            universes: concrete.universes,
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
    for (reply, trusted) in [
        (LinkedRefinement::CheckedProof, false),
        (LinkedRefinement::Unchecked, false),
        (LinkedRefinement::Unchecked, true),
        (LinkedRefinement::Unknown, false),
        (LinkedRefinement::Nonclosing, false),
    ] {
        let mut engines = Engines::fsl().unwrap();
        let tool = fsl_analyze::analyze::BackendTool::new("smt-refinement-fixture", "1").unwrap();
        let engine = if trusted {
            Engine::trusted_linked_smt(descriptor.clone(), tool, Box::new(reply))
        } else {
            Engine::external(descriptor.clone(), tool, Box::new(reply))
        };
        engines.with(engine.unwrap()).unwrap();
        let result = analyze(
            package,
            &request,
            &engines,
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &Cancel::new(),
        )
        .unwrap()
        .into_value();
        let record = &result.records[0];
        assert_eq!(record.request_index(), index);
        match reply {
            LinkedRefinement::CheckedProof => {
                assert_proved(record.value(), Certification::Certified);
                assert_eq!(
                    result.details[0].checker,
                    Some(fsl_replay::CertificateChecker::SmtProof)
                );
            }
            LinkedRefinement::Unchecked if trusted => {
                assert_proved(record.value(), Certification::Uncertified);
                assert!(result.details[0].checker.is_none());
            }
            LinkedRefinement::Unchecked | LinkedRefinement::Unknown => {
                assert!(matches!(
                    record.value(),
                    TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
                ));
                assert!(result.details[0].checker.is_none());
            }
            LinkedRefinement::Nonclosing => {
                assert!(matches!(
                    record.value(),
                    TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 })
                ));
                assert!(result.details[0].checker.is_none());
            }
        }
    }
}

fn cas_without_fairness() -> String {
    cas_refines_counter()
        .lines()
        .filter(|line| !line.contains("fair weak each"))
        .collect::<Vec<_>>()
        .join("\n")
}

#[derive(Debug)]
struct RecordMixedSmt {
    claims: Vec<OccurrenceKey>,
    calls: std::sync::Arc<std::sync::atomic::AtomicUsize>,
}

impl fsl_analyze::provider::ExternalProvider for RecordMixedSmt {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _: &Cancel,
        _: &mut OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        use fsl_analyze::provider::{ProviderTarget, SmtToolUnavailable};
        use std::sync::atomic::Ordering;

        self.calls.fetch_add(1, Ordering::Relaxed);
        assert!(matches!(
            request.targets(),
            [
                ProviderTarget::Value(_),
                ProviderTarget::Temporal(_),
                ProviderTarget::Refinement(_),
                ProviderTarget::Hyper(_)
            ]
        ));
        let wire = serde_json::to_value(request).unwrap();
        let rows = wire["items"].as_array().unwrap();
        assert_eq!(rows.len(), self.claims.len());
        let schema = crate::provider_schema_support::provider_definition("RequestItem");
        for (position, (row, claim)) in rows.iter().zip(&self.claims).enumerate() {
            crate::provider_schema_support::assert_valid(&schema, row, "mixed SMT item");
            let local = RequestIndex::new(position);
            assert_eq!(request.items()[position].index(), local);
            assert_eq!(request.items()[position].occurrence(), claim);
            assert_eq!(request.targets()[position].claim(), claim);
            let steps = [9, 2, 3, 4][position];
            assert_eq!(
                request.smt_run_limits(local).unwrap().max_solver_steps,
                steps
            );
            if position != 0 {
                assert_eq!(row["temporal"]["limits"]["max_solver_steps"], steps);
                assert_eq!(
                    row["temporal"]["subject"]["initial_states"]
                        .as_array()
                        .unwrap()
                        .len(),
                    1,
                );
            }
        }
        assert!(request.scalar_query_selection(RequestIndex::new(0)).is_ok());
        assert!(request
            .scalar_query_selection(RequestIndex::new(1))
            .is_err());
        Ok((0..self.claims.len())
            .map(|position| {
                request
                    .smt_tool_unavailable(
                        RequestIndex::new(position),
                        SmtToolUnavailable::VersionUnlisted {
                            observed_version: format!("0.0.{position}"),
                        },
                        None,
                    )
                    .unwrap()
            })
            .collect())
    }
}

#[test]
#[trace("FR-950-AC-6")]
fn selected_linked_smt_routes_four_checked_forms_in_one_batch() {
    use crate::refinement_fixture::unit_text;
    use filament_checked::model::capability::Capability;
    use fsl_analyze::analyze::{
        analyze, AnalyzeLimits, AnalyzeRequest, BackendTool, ClaimItem, DeadlineSupply, Engine,
        Engines, ItemForm, NegotiatedItem, SourceProvision, SubjectBinding, TemporalItem,
    };
    use fsl_route::request::{ExtentClassification, ItemKind};
    use fsl_route::{
        BackendDescriptor, Candidate, Mode, ObligationForm, ProviderOrigin, ProviderParty,
    };
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };

    let declaration = format!(
        "{}\nfunction Scalar using v(s: Set<Integer>): Boolean pure {{ forall(x in s: x + 1 > x) }}
         temporal Safety using inf over (c: Impl::Counter) clock \"model-steps\" on origin {{ always holds(c.value <= 2) }}
         hyper TwoRun using inf over behaviours () forall trace a of Impl forall trace b of Impl {{ always holds(true) }}",
        cas_without_fairness(),
    );
    let world = World::new(&declaration);
    let package = world.package();
    let graph = package.checker_record();
    let refinement = world.refinement();
    let abstract_subject = fsl_route::request::AbstractSubject {
        library: fsl_semantics::library::LibraryName::new(
            refinement
                .facts()
                .abstract_model_selection()
                .identity
                .clone(),
        )
        .unwrap(),
        initial_states: vec![world.abstract_initial()],
    };
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    let scalar = graph.checked().functions().callable("Scalar").unwrap();
    let body = graph
        .semantic_graph()
        .node(scalar.identity().clone())
        .unwrap()
        .function_body()
        .unwrap();
    let (node, origin, _) = graph
        .occurrences(exec.bounds(), exec.builder())
        .unwrap()
        .find(|(node, origin, _)| {
            node == &body && matches!(origin.role().as_str(), "declaration" | "claim")
        })
        .expect("checked scalar occurrence");
    let claims = vec![
        OccurrenceKey::new(node, origin),
        fsl_replay::node_occurrence(&package.checked().temporal_clauses()[0]),
        refinement.facts().requirement_occurrence().unwrap().clone(),
        package.checked().hyper_clauses()[0]
            .occurrence()
            .unwrap()
            .clone(),
    ];
    let backend = BackendId::new("mixed-smt-forms");
    let candidate = Candidate::new(backend.clone());
    let descriptor = BackendDescriptor::new(
        candidate.clone(),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [
            (Capability::ValueValidity, Mode::Unbounded),
            (Capability::TemporalSatisfaction, Mode::Unbounded),
        ],
        None,
        None,
    )
    .unwrap()
    .with_obligation_forms([ObligationForm::Quantification, ObligationForm::Induction]);
    let calls = Arc::new(AtomicUsize::new(0));
    let mut engines = Engines::fsl().unwrap();
    engines
        .with(
            Engine::external(
                descriptor,
                BackendTool::new(backend.as_str(), "1").unwrap(),
                Box::new(RecordMixedSmt {
                    claims: claims.clone(),
                    calls: Arc::clone(&calls),
                }),
            )
            .unwrap(),
        )
        .unwrap();
    let indices = [7, 13, 26, 52];
    let items = claims
        .into_iter()
        .zip(indices)
        .enumerate()
        .map(|(position, (claim, index))| {
            let refinement = position == 2;
            NegotiatedItem {
                item: ClaimItem {
                    request_index: RequestIndex::new(index),
                    claim,
                    kind: if position == 0 {
                        Capability::ValueValidity
                    } else {
                        Capability::TemporalSatisfaction
                    },
                    extent: ExtentClassification::Unbounded {
                        finite_bound_available: position != 0,
                    },
                    backend: Some(backend.clone()),
                    candidates: vec![candidate.clone()],
                    options: Default::default(),
                    form: (position != 0).then(|| {
                        ItemForm::Temporal(TemporalItem {
                            item_kind: if refinement {
                                ItemKind::Refinement
                            } else {
                                ItemKind::Formula
                            },
                            abstract_subject: refinement.then(|| abstract_subject.clone()),
                            abstract_initial: refinement
                                .then(|| abstract_subject.initial_states.clone()),
                            smt_max_solver_steps: std::num::NonZeroU64::new(position as u64 + 1),
                            ..TemporalItem::default()
                        })
                    }),
                },
                disposition: fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                diagnostic: None,
            }
        })
        .collect();
    let concrete = world.concrete_request();
    let source = unit_text(world.package_provision(), &declaration, Variant::CAS);
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    assert!(limits
        .engines
        .set(fsl_foundation::Setting::SmtMaxSolverSteps, 9));
    let result = analyze(
        package,
        &AnalyzeRequest {
            binding: SubjectBinding {
                universe_selectors: Vec::new(),
                packages: concrete.packages,
                snapshots: concrete.snapshots,
                initial: concrete.initial,
                universes: concrete.universes,
            },
            provision: SourceProvision::single(graph.source(), source.as_bytes()),
            items,
            certification: Default::default(),
            invocation: None,
        },
        &engines,
        &limits,
        &Cancel::new(),
    )
    .unwrap()
    .into_value();
    assert_eq!(calls.load(Ordering::Relaxed), 1);
    assert_eq!(result.records.len(), indices.len());
    for (position, (record, index)) in result.records.iter().zip(indices).enumerate() {
        assert_eq!(record.request_index(), RequestIndex::new(index));
        assert!(matches!(record.value(), TerminalValue::Unsupported(_)));
        assert_eq!(record.diagnostic().unwrap().cause(), "tool-unavailable");
        assert_eq!(
            record.diagnostic_detail().unwrap()["observed_version"],
            format!("0.0.{position}")
        );
    }
}

fn copy_occurrence(key: &OccurrenceKey, bounds: &Bounds, storage: &StorageBudget) -> OccurrenceKey {
    let role = Role::construct(key.origin().role().as_str().to_owned(), bounds, storage)
        .expect("the fixture occurrence role copies within bounds");
    let origin = Origin::construct(role, key.origin().ordinal(), bounds, storage)
        .expect("the fixture occurrence origin copies within bounds");
    OccurrenceKey::new(
        fsl_foundation::node_wire::node_key_from_view(key.node().view(), bounds, storage)
            .expect("the fixture occurrence node copies within bounds"),
        origin,
    )
}

// This concrete invariant is itself preserved by every native operation;
// the weaker busyA disjunction does not establish the retryA preservation case.
const CAS_INV: &str =
    "invariant CasInv using inf on Impl::Counter at current { self.tmpA <= self.value }\n";
// The SMT-only fixture never authored a clause for the empty-frame `peek`.
// Native contract execution needs that operation's actual admitted anchor.
const PEEK: &str = "pre PeekReady using v on Impl::Counter::peek { true }\n";

fn owner() -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 100_000_000,
    })
}

#[test]
#[trace("FR-289-AC-3", "FR-146-AC-8", "FSpec-FR-331-AC-87")]
fn original_row_parent_retains_its_own_cause_despite_matching_foreign_handle_metadata() {
    let world = World::new(&format!("{}\n{PEEK}", cas_refines_counter()));
    with_request(&world, |request| {
        let output = owner();
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let (mut records, _) = rows(request, &mut exec);
        let entries = world.refinement().facts().step_simulations();
        let claim = entries[1].occurrence();
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let first = issue_with_limit(
            request,
            copy_occurrence(claim, fixture.bounds(), fixture.storage()),
            1,
            1,
            &mut exec,
        );
        let other = issue_with_limit(
            request,
            copy_occurrence(claim, fixture.bounds(), fixture.storage()),
            1,
            2,
            &mut exec,
        );
        assert_eq!(
            first.transfer_context().unwrap().claim(),
            other.transfer_context().unwrap().claim()
        );
        assert_eq!(
            first.transfer_context().unwrap().contract_query,
            other.transfer_context().unwrap().contract_query
        );
        for (record, limit) in [(&first, 1), (&other, 2)] {
            assert!(
                matches!(record.value().incomplete_cause(), Some(fsl_replay::IncompleteCause::Stopped { stop })
                    if stop.setting == Some(fsl_replay::ModelCheckLimit::ContractCheckMaxCases.setting())
                        && stop.bound == Some(limit as u64))
            );
        }
        let (first, source) = first
            .try_share_value(exec.bounds(), exec.builder())
            .unwrap();
        let (_other, foreign) = other
            .try_share_value(exec.bounds(), exec.builder())
            .unwrap();
        assert!(!std::sync::Arc::ptr_eq(&source, &foreign));
        records[1] = StepRecordResult::from_terminal(first).unwrap();
        let settled = settle(request, records, None, Vec::new(), output).unwrap();
        assert!(std::ptr::eq(
            settled.records()[1].value(),
            source.as_ref().as_ref(),
        ));
        assert!(std::ptr::eq(
            settled.safety().value,
            source.as_ref().as_ref()
        ));
        let (items, aggregate) = settled.into_outcome_items(&exec).unwrap();
        assert_eq!(items[1]["result"], "incomplete");
        let TerminalValue::Shared(retained) = aggregate.value() else {
            panic!("aggregate consumes only this parent's original retained cause")
        };
        assert!(std::sync::Arc::ptr_eq(retained, &source));
        assert!(!std::sync::Arc::ptr_eq(retained, &foreign));
    });
}

fn settle(
    request: &fsl_eval::smt::RefinementCertificateRequest<'_>,
    records: Vec<StepRecordResult>,
    certificate: Option<fsl_replay::RefinementSmtCertificate>,
    hypotheses: Vec<fsl_replay::TerminalRecord>,
    output_owner: OutputAdmission,
) -> Result<fsl_analyze::step_simulation::StepSimulationRecords, StepSimulationRefusal> {
    settle_step_simulations(
        StepSimulationItem {
            request: &crate::refinement_proofs::smt_request(request),
            backend: BackendId::new("contract-checker"),
            records,
            certificate,
            hypotheses,
            certificate_limits: CertificateCheckLimits::default(),
            replay_initial: None,
            source_read: None,
            output_owner,
        },
        &mut crate::route::TestRoot::new().exec(),
    )
}

fn assert_proved(value: &TerminalValue, expected: Certification) {
    assert!(
        matches!(value.proof_view(), Some((ProofBasis::Inductive { depth: 1 }, actual)) if actual == expected),
        "original inductive output: {value:?}"
    );
}

#[test]
#[trace("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-7", "FR-146-AC-8")]
fn genuine_native_rows_and_invariant_keep_their_own_certificate_standing() {
    let world = World::new(&format!("{}\n{CAS_INV}{PEEK}", cas_refines_counter()));
    with_request(&world, |request| {
        let output = owner();
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let (records, _) = rows(request, &mut exec);
        let hypotheses = hypotheses(request, &mut exec);
        for hypothesis in &hypotheses {
            assert_eq!(
                hypothesis.value().certification(),
                Some(Certification::Uncertified),
                "the actual invariant issuer retains its native standing: {:?}",
                hypothesis.value()
            );
        }
        let settled = settle(
            request,
            records,
            Some(certificate(request, 7)),
            hypotheses,
            output,
        )
        .expect("the actual query/certificate selection settles");
        assert_eq!(settled.records().len(), 8);
        for record in settled.records() {
            assert_proved(record.value(), Certification::Certified);
        }
        assert_proved(settled.safety().value, Certification::Uncertified);
    });
}

#[test]
#[trace("TC-551", "FR-289-AC-3", "FR-146-AC-7", "FR-146-AC-8")]
fn genuine_native_rows_without_hypotheses_keep_the_certified_aggregate_control() {
    let world = World::new(&format!("{}\n{PEEK}", cas_refines_counter()));
    with_request(&world, |request| {
        let output = owner();
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let (records, labels) = rows(request, &mut exec);
        assert!(labels.iter().all(|label| *label == ItemLabel::Proved));
        let settled = settle(
            request,
            records,
            Some(certificate(request, 7)),
            Vec::new(),
            output,
        )
        .unwrap();
        assert_eq!(settled.records().len(), 8);
        for (index, record) in settled.records().iter().enumerate() {
            assert_proved(record.value(), Certification::Certified);
            assert_eq!(record.request_index(), RequestIndex::new(index));
            assert_eq!(
                record.native().unwrap().backend(),
                Some(&BackendId::new("contract-checker"))
            );
        }
        assert_proved(settled.safety().value, Certification::Certified);
    });
}

#[test]
#[trace("FR-289-AC-3", "FR-146-AC-8", "FR-1051-AC-43", "FR-1051-AC-44")]
fn genuine_initial_replay_refutes_only_the_aggregate_and_never_a_per_query_row() {
    let world = World::with(
        Variant {
            concrete_value: 1,
            ..Variant::CAS
        },
        &format!("{}\n{PEEK}", cas_refines_counter()),
    );
    with_request(&world, |request| {
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let concrete = world.concrete_system(&mut exec);
        let abstract_ = world.abstract_system(&mut exec);
        let states = concrete
            .initial_states(&exec)
            .expect("the original native initial domain");
        let fsl_replay::StepVerdict::Fails(failure) = fsl_replay::refinement::check_initial(
            &world.refinement(),
            &concrete,
            &abstract_,
            0,
            states[0].state(),
            &mut exec,
        ) else {
            panic!("the original concrete one cannot map to abstract zero")
        };
        assert_eq!(
            *failure,
            fsl_replay::RefinementFailure::InitialNotAbstract { initial: 0 }
        );
        let payload = fsl_replay::TemporalCounterexample {
            initial_state: 0,
            prefix: Vec::new(),
            over_binding: None,
            fairness: Vec::new(),
            kind: fsl_replay::CounterexampleKind::Formula,
            lasso: None,
            blocked: Vec::new(),
            refinement: Some(*failure),
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let output = owner();
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let (records, labels) = rows(request, &mut exec);
        assert_eq!(
            labels[0],
            ItemLabel::Refuted,
            "the Initial row comes from its actual native issuer"
        );
        let hypotheses = hypotheses(request, &mut exec);
        let settled = settle_step_simulations(
            StepSimulationItem {
                request: &crate::refinement_proofs::smt_request(request),
                backend: BackendId::new("contract-checker"),
                records,
                certificate: None,
                hypotheses,
                certificate_limits: CertificateCheckLimits::default(),
                replay_initial: Some(fsl_replay::InitialRefinementReplay {
                    record: 0,
                    query: fsl_replay::QueryPart::Base,
                    initial: 0,
                    payload: &payload,
                }),
                source_read: None,
                output_owner: output,
            },
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the original selected Initial query independently reproduces");
        assert_eq!(settled.records().len(), 8);
        assert!(settled
            .records()
            .iter()
            .all(|record| !matches!(record.value().native_value(), TerminalValue::Refuted)));
        assert!(matches!(
            settled.records()[0].value().native_value(),
            TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::InductionNotClosed {
                depth: 1
            })
        ));
        assert!(matches!(
            settled.safety().value.native_value(),
            TerminalValue::Refuted
        ));
        assert_eq!(
            settled.safety().basis,
            fsl_replay::SettlementBasis::DecisiveCounterexample
        );
        let (items, aggregate) = settled
            .into_outcome_items(&exec)
            .expect("the original owner funds row presentation before aggregate extraction");
        assert_eq!(items.len(), 8);
        assert!(matches!(
            aggregate.value().native_value(),
            TerminalValue::Refuted
        ));
    });
}

#[test]
#[trace("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8")]
fn actual_query_identity_rejects_empty_truncated_extra_and_different_outcome_permutations() {
    let world = World::new(&format!("{}\n{PEEK}", cas_refines_counter()));
    with_request(&world, |request| {
        for size in [0, 1, 9] {
            let output = owner();
            let root = crate::route::TestRoot::new();
            let mut exec = root.exec();
            let (mut records, _) = rows(request, &mut exec);
            if size < 8 {
                records.truncate(size);
            } else {
                let entry = &world.refinement().facts().step_simulations()[0];
                let fixture = fsl_replay_base::test_support::FixtureContext::new();
                records.push(
                    StepRecordResult::from_terminal(issue(
                        request,
                        copy_occurrence(entry.occurrence(), fixture.bounds(), fixture.storage()),
                        8,
                        &mut exec,
                    ))
                    .unwrap(),
                );
            }
            assert!(
                matches!(settle(request, records, None, Vec::new(), output), Err(StepSimulationRefusal::RecordCount { expected: 8, given }) if given == size)
            );
        }
    });
    let lost = World::with(
        Variant::LOST_UPDATE,
        &format!("{}\n{PEEK}", lost_update_refinement()),
    );
    with_request(&lost, |request| {
        let output = owner();
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let (mut records, labels) = rows(request, &mut exec);
        let other = labels
            .iter()
            .position(|label| *label != labels[0])
            .expect("the genuine Initial and lost-update step have different native outcomes");
        records.swap(0, other);
        assert!(matches!(
            settle(request, records, None, Vec::new(), output),
            Err(StepSimulationRefusal::Binding { position: 0 })
        ));
    });
}

#[test]
#[trace("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8")]
fn public_step_boundary_rejects_empty_rows_after_actual_request_certification() {
    let world = World::new(&format!("{}\n{PEEK}", cas_refines_counter()));
    with_request(&world, |request| {
        let selected = crate::refinement_proofs::smt_request(request);
        let cancel = Cancel::new();
        let certification = fsl_replay::certify_step_records(
            &selected,
            None,
            &CertificateCheckLimits::default(),
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
            owner(),
        )
        .expect("the real checked refinement emits Initial and seven rows");
        assert!(matches!(
            fsl_replay::settle_step_records(
                &[],
                certification,
                &[],
                None,
                None,
                &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
            ),
            Err(StepSimulationRefusal::RecordCount {
                expected: 8,
                given: 0
            })
        ));
    });
}

#[test]
#[trace("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8")]
fn native_hypothesis_issuance_preserves_unproved_and_foreign_owner_results() {
    let body = format!("{}\n{CAS_INV}{PEEK}", cas_refines_counter());
    let world = World::new(&body);
    let foreign = World::new(&body);
    with_request(&world, |request| {
        let output = owner();
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let (records, _) = rows(request, &mut exec);
        let native = hypotheses(request, &mut exec);
        let settled = settle(request, records, None, native, output).unwrap();
        assert_proved(settled.safety().value, Certification::Uncertified);
        with_request(&foreign, |foreign_request| {
            let output = owner();
            let root = crate::route::TestRoot::new();
            let mut exec = root.exec();
            let (records, _) = rows(request, &mut exec);
            let foreign_root = crate::route::TestRoot::new();
            let mut foreign_exec = foreign_root.exec();
            let other_owner = hypotheses(foreign_request, &mut foreign_exec);
            assert!(matches!(
                settle(request, records, None, other_owner, output),
                Err(StepSimulationRefusal::Hypotheses)
            ));
        });
        let output = owner();
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let (records, _) = rows(request, &mut exec);
        assert!(matches!(
            settle(request, records, None, Vec::new(), output),
            Err(StepSimulationRefusal::Hypotheses)
        ));
    });
    let weak = World::new(&format!("{}\ninvariant CasInv using inf on Impl::Counter at current {{ self.busyA or self.tmpA <= self.value }}\n{PEEK}", cas_refines_counter()));
    with_request(&weak, |request| {
        let output = owner();
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let (records, _) = rows(request, &mut exec);
        let native = hypotheses(request, &mut exec);
        let label = ItemLabel::of(native[0].value());
        assert_ne!(
            label,
            ItemLabel::Proved,
            "retryA does not preserve the weak invariant for every admitted pre-state"
        );
        let settled = settle(request, records, None, native, output).unwrap();
        assert!(
            matches!(settled.safety().value, TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::HypothesesNotEstablished { result, .. }) if *result == label)
        );
    });
}

#[test]
#[trace("FR-314-AC-17", "FR-146-AC-8", "FR-289-AC-3")]
fn an_empty_base_proof_keeps_the_real_rejection_locus() {
    let world = World::new(&format!("{}\n{CAS_INV}{PEEK}", cas_refines_counter()));
    with_request(&world, |request| {
        let output = owner();
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let (records, _) = rows(request, &mut exec);
        let hypotheses = hypotheses(request, &mut exec);
        let mut proof = certificate(request, 7);
        proof.base.proof.clear();
        let settled = settle(request, records, Some(proof), hypotheses, output).unwrap();
        for value in [settled.records()[0].value(), settled.safety().value] {
            assert!(
                matches!(value, TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::CertificateRejected { rule: fsl_replay::CertificateRule::NotRefutation, at }) if matches!(at.as_locus(), fsl_replay::CertificateLocus::Query { part: fsl_replay::QueryPart::Base }))
            );
        }
        for record in &settled.records()[1..] {
            assert_proved(record.value(), Certification::Uncertified);
        }
    });
}
