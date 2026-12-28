// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical requests preserve the external value-provider boundary.
//!
//! The provider is a deterministic I/O-boundary double. Counterexamples still
//! pass through the production native evaluator and replay; these tests do
//! not claim an SMT solver cross-check or genuine CG negotiation coverage.

mod induction;
mod universal;

use fsl_semantics::check::capability_wire;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use crate::provider_test_support::copy_verdict;
use filament_checked::model::capability::Capability;
use filament_checked::node::{IntegerDivisionOperator, NodeKind};
use filament_exact::{Cancel, CancelCause, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{
    analyze, AnalyzeLimits, AnalyzeOutcome, AnalyzeRequest, ClaimItem, Counterexample,
    DeadlineSupply, Engine, Engines, ItemCounterexample, NegotiatedItem, SourceProvision,
    SubjectBinding,
};
use fsl_analyze::provider::{self, ProviderResults};
use fsl_analyze::provider::{
    ExternalProvider, ProviderAnswer, ProviderLimit, ProviderPluginInput, ProviderRequest,
    ProviderResultArrayOffset, ProviderVerdict,
};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::CheckedPackage;
use fsl_replay::value_check::ValueTarget;
use fsl_replay::{
    Certification, CertificationPolicy, DeclineCode, IncompleteCause, InconclusiveCause,
    OutcomeDiagnostic, ProofBasis, ProofRefusalCause, TerminalValue, ToolFailure,
};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_integer_value, fixture_storage, FixtureContext,
};
use fsl_route::request::ExtentClassification;
use fsl_route::routing::RouteDisposition;
use fsl_route::{Candidate, Mode, ProviderOrigin};
use ix_trace_rs::trace;

fn assert_same_terminal_records(
    left: &[fsl_replay::TerminalRecord],
    right: &[fsl_replay::TerminalRecord],
) {
    assert_eq!(left.len(), right.len());
    for (left, right) in left.iter().zip(right) {
        assert_eq!(left.request_index(), right.request_index());
        assert_eq!(left.backend(), right.backend());
        assert_eq!(left.diagnostic(), right.diagnostic());
        assert_eq!(left.diagnostic_detail(), right.diagnostic_detail());
        assert_eq!(left.disposition_detail(), right.disposition_detail());
        assert_eq!(
            left.settled_by_disposition(),
            right.settled_by_disposition()
        );
        assert_eq!(left.warning_copy_bytes(), right.warning_copy_bytes());
        assert_eq!(left.verdict_cancellation(), right.verdict_cancellation());
        assert_eq!(
            left.exact_certificate_document(),
            right.exact_certificate_document()
        );
        assert_eq!(
            left.exact_counterpart_document(),
            right.exact_counterpart_document()
        );
        assert_eq!(
            std::mem::discriminant(left.value()),
            std::mem::discriminant(right.value())
        );
    }
}

pub(crate) const EXTERNAL: &str = "fsl.canonical-test-provider";
const UNBOUNDED: &str = "function q using v(a: Integer, b: Integer): Integer pure { a div b }";
const DIV14_HOLDING: &str =
    "function q using v(a: Integer, b: Integer): Integer pure { if b != 0 then a div b else 0 }";
const DEAD_NONLINEAR_DIV: &str =
    "function q using v(a: Integer, b: Integer): Integer pure { if false then a * b else a div b }";
const FINITE_VIOLATED: &str =
    "function q using v(a: Int[0,3], b: Int[0,1]): Integer pure { a div b }";
const FINITE_HOLDING: &str =
    "function q using v(a: Int[0,3], b: Int[1,2]): Integer pure { a div b }";

struct Fixture {
    package: CheckedPackage,
    source: Vec<u8>,
    claim: OccurrenceKey,
}

impl Fixture {
    fn new(declaration: &str) -> Self {
        let (package, source) = crate::value_validity_support::package_with_source(declaration);
        let graph = package.checker_record();
        let callable = graph
            .checked()
            .functions()
            .callable("q")
            .expect("the checked function is callable");
        let body = graph
            .checked()
            .functions()
            .function_by_identity(&callable.identity().clone())
            .expect("the checked callable has an admitted body")
            .body();
        let mut pending = vec![body];
        let mut division_nodes = Vec::new();
        while let Some(node) = pending.pop() {
            if matches!(
                node.kind(),
                NodeKind::IntegerDivision {
                    operator: IntegerDivisionOperator::Div,
                    ..
                }
            ) {
                if let Some(key) = graph.checked().node_key(node) {
                    division_nodes.push(key.clone());
                }
            }
            pending.extend(node.children_iter());
        }
        let claims = graph
            .requirements()
            .iter()
            .filter(|(key, record)| {
                record.requirements().kind() == Capability::ValueValidity
                    && record.owner() == Some("q")
                    && division_nodes.iter().any(|node| node == key.node())
            })
            .map(|(key, _)| key.clone())
            .collect::<Vec<_>>();
        let [claim] = claims.as_slice() else {
            panic!("one producer-recorded division claim: {claims:?}")
        };
        ValueTarget::select(&package, "q", claim, fixture_bounds(), fixture_storage())
            .expect("the producer's division occurrence selects a real target");
        Self {
            package,
            source,
            claim: claim.clone(),
        }
    }

    fn item(&self, engines: &Engines, extent: ExtentClassification) -> NegotiatedItem {
        self.item_at(engines, extent, RequestIndex::new(7))
    }

    fn item_at(
        &self,
        engines: &Engines,
        extent: ExtentClassification,
        index: RequestIndex,
    ) -> NegotiatedItem {
        self.item_for(engines, extent, index, EXTERNAL)
    }

    fn item_for(
        &self,
        engines: &Engines,
        extent: ExtentClassification,
        index: RequestIndex,
        backend: &str,
    ) -> NegotiatedItem {
        let mut registry = fsl_route::Registry::new();
        for descriptor in engines.registrations() {
            registry
                .register(descriptor.clone())
                .expect("unique registered backends");
        }
        let backend = BackendId::new(backend);
        let fsl_route::CandidateOutcome::Candidates(candidates) = registry.candidates_for_evidence(
            Capability::ValueValidity,
            &fsl_route::ItemEvidence::Absent,
            Some(&backend),
        ) else {
            panic!("the external provider is a registered candidate")
        };
        let [candidate] = candidates.candidates() else {
            panic!("one named registered external candidate")
        };
        let mut item = ClaimItem::new(
            &self.package,
            index,
            self.claim.clone(),
            Capability::ValueValidity,
            extent,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the checked constructor admits the producer's claim");
        item.backend = Some(backend);
        item.candidates = vec![candidate.clone()];
        item.options.required = true;
        NegotiatedItem {
            item,
            disposition: RouteDisposition::Supported(candidate.clone()),
            diagnostic: None,
        }
    }
}

#[derive(Debug)]
enum PluginFactory {
    DeclinedRuntime {
        message: String,
    },
    Failed,
    FailedWithDiagnostic {
        message: String,
    },
    Diagnostic {
        message: String,
    },
    NoInstanceInconclusive,
    ResultRefusal {
        refusal: fsl_replay::PluginResultRefusal,
        result_index: ProviderResultArrayOffset,
        received: String,
    },
    EntryRefusal {
        feature: String,
    },
}

impl PluginFactory {
    fn result_refusal(results: &[serde_json::Value], index: usize) -> Option<Self> {
        let cause = results.get(index)?.get("cause")?;
        let received = cause.get("type")?.as_str()?.to_owned();
        let refusal = fsl_replay::read_plugin_inconclusive_cause(cause)
            .expect("the fixture cause fits bounded decoding")
            .expect_err("fixture spelling is an FSL-only or unknown cause");
        let result_index = ProviderResultArrayOffset::new(results, index)?;
        Some(Self::ResultRefusal {
            refusal,
            result_index,
            received,
        })
    }

    fn build(&self) -> ProviderPluginInput {
        match self {
            Self::DeclinedRuntime { message } => ProviderPluginInput::Terminal {
                value: Box::new(TerminalValue::Declined {
                    cause: ProofRefusalCause::InvalidInput,
                    code: DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                }),
                diagnostic: Some(Box::new(invalid_runtime_diagnostic(message))),
            },
            Self::Failed => ProviderPluginInput::Terminal {
                value: Box::new(TerminalValue::Failed),
                diagnostic: None,
            },
            Self::FailedWithDiagnostic { message } => ProviderPluginInput::Terminal {
                value: Box::new(TerminalValue::Failed),
                diagnostic: Some(Box::new(invalid_runtime_diagnostic(message))),
            },
            Self::Diagnostic { message } => {
                ProviderPluginInput::Diagnostic(Box::new(invalid_runtime_diagnostic(message)))
            }
            Self::NoInstanceInconclusive => ProviderPluginInput::Terminal {
                value: Box::new(TerminalValue::Inconclusive(InconclusiveCause::NoInstance)),
                diagnostic: None,
            },
            Self::ResultRefusal {
                refusal,
                result_index,
                received,
            } => ProviderPluginInput::ResultRefusal {
                refusal: refusal.clone(),
                result_index: *result_index,
                received: received.clone(),
            },
            Self::EntryRefusal { feature } => ProviderPluginInput::EntryRefusal {
                refusal: fsl_replay::planner::ResultEntryRefusal {
                    original_inconclusive: None,
                    item_index: 0,
                    pointer: "/basis/type".to_owned(),
                    cause: fsl_replay::planner::EntryCause::UnsupportedFeature {
                        feature: feature.clone(),
                    },
                },
                received: feature.clone(),
            },
        }
    }
}

#[derive(Debug)]
struct SequenceProvider {
    answers: Vec<(ProviderVerdict, Option<PluginFactory>)>,
}

impl ExternalProvider for SequenceProvider {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        Ok({
            assert_eq!(request.items().len(), self.answers.len());
            self.answers
                .iter()
                .zip(request.items())
                .map(|((verdict, plugin), item)| {
                    let answer =
                        ProviderAnswer::new(item.index(), item.kind(), copy_verdict(verdict))
                            .expect("a test request index is an FR-331-safe count");
                    match plugin {
                        Some(plugin) => answer.with_plugin_input(plugin.build()),
                        None => answer,
                    }
                })
                .collect()
        })
    }
}

#[derive(Debug)]
struct RecordingProvider {
    verdict: ProviderVerdict,
    calls: Arc<AtomicUsize>,
    cancel_during_check: bool,
}

impl ExternalProvider for RecordingProvider {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        Ok({
            self.calls.fetch_add(1, Ordering::SeqCst);
            if self.cancel_during_check {
                cancel.cancel(CancelCause::Deadline);
            }
            request
                .items()
                .iter()
                .map(|item| {
                    ProviderAnswer::new(item.index(), item.kind(), copy_verdict(&self.verdict))
                        .expect("a test request index is an FR-331-safe count")
                })
                .collect()
        })
    }
}

#[derive(Debug)]
struct ScalarQueryProvider {
    query: Arc<Mutex<Option<(Vec<u8>, OccurrenceKey)>>>,
    owners: Option<Arc<Mutex<Vec<u64>>>>,
}

#[derive(Debug)]
struct ScalarQueryRefusalProvider(Arc<Mutex<Option<provider::ScalarQueryEncodingRefusal>>>);

#[derive(Debug)]
struct ScalarUnsatProvider;

struct ScalarUnsat<'s, 'r>(provider::ScalarSmtInvocation<'s, 'r>);

impl provider::ScalarSmtInvocationEvidence for ScalarUnsat<'_, '_> {
    fn invocation(&self) -> &provider::ScalarSmtInvocation<'_, '_> { &self.0 }
    fn status(&self) -> fsl_replay::SolverStatus { fsl_replay::SolverStatus::Unsat }
    fn stdout(&self) -> Option<&[u8]> { Some(b"unsat\n") }
    fn model(&self) -> Option<&[u8]> { None }
    fn proof(&self) -> Option<&[u8]> { None }
}

impl provider::ScalarSmtExecutionEvidence for ScalarUnsat<'_, '_> {
    fn primary(&self) -> &dyn provider::ScalarSmtInvocationEvidence { self }
    fn z3(&self) -> Option<&dyn provider::ScalarSmtInvocationEvidence> { None }
}

impl ExternalProvider for ScalarUnsatProvider {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        let item = request.items().first().expect("one routed scalar item");
        let selection = request.scalar_query_selection(item.index()).expect("a selected target");
        let root = crate::route::TestRoot::with_cancel(cancel);
        let mut exec = root.exec();
        let query = provider::encode_scalar_smt_query(
            &selection, &fsl_replay::SmtEncodingLimits::default(), output_admission, &exec,
        ).expect("the source-checked scalar query encodes");
        let invocation = provider::scalar_smt_invocation(
            &selection, &query, std::num::NonZeroU64::MIN, provider::ScalarSmtInvocationRole::Primary,
        ).expect("the query is bound to the invocation");
        let answer = provider::settle_scalar_smt_provider_answer(
            &selection, &query, &ScalarUnsat(invocation), &mut exec,
        ).expect("the response can be settled");
        Ok(vec![answer])
    }
}

#[test]
#[trace("FR-1065-AC-3", "FR-1065-AC-10", "FSpec-FR-483-AC-2", "FSpec-FR-483-AC-4")]
fn scalar_unsat_distinguishes_unreached_from_reached_division() {
    const DEAD: &str = "function q using v(b: Int[0,3]): Integer pure {
        let a: Integer = 10 in if b > 5 then a div b else 0 }";
    const REACHED: &str = "function q using v(b: Int[1,2]): Integer pure {
        let a: Integer = 10 in a div b }";
    const UNBOUNDED_DEAD: &str = "function q using v(b: Integer): Integer pure {
        let a: Integer = 10 in if b > 0 and b < 0 then a div b else 0 }";
    const LARGE_REACHED: &str = "function q using v(b: Integer): Integer pure {
        let a: Integer = 10 in if b > 1267650600228229401496703205377 then a div b else 0 }";
    enum Expected {
        Proved,
        Vacuous,
        Inconclusive,
        MaxCases,
    }
    let engine = engines_for(
        Box::new(ScalarUnsatProvider),
        false,
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::ThirdParty,
    );
    let mut mismatches = Vec::new();
    for (declaration, expected) in [
        (REACHED, Expected::Proved),
        (DEAD, Expected::Vacuous),
        (DIV14_HOLDING, Expected::Proved),
        (LARGE_REACHED, Expected::Proved),
        (UNBOUNDED_DEAD, Expected::Inconclusive),
        (REACHED, Expected::MaxCases),
    ] {
        let fixture = Fixture::new(declaration);
        let mut item = fixture.item(
            &engine,
            ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
        );
        if matches!(expected, Expected::MaxCases) {
            item.item.options.max_cases = Some(std::num::NonZeroU64::MIN);
        }
        let (_, served) = both_entries_under(
            &fixture,
            &engine,
            false,
            CertificationPolicy::AdmitAny,
            vec![item],
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
        );
        let actual = served.records[0].value();
        let correct = match expected {
            Expected::Proved => matches!(actual, TerminalValue::Proved { .. }),
            Expected::Vacuous => matches!(
                actual,
                TerminalValue::Inconclusive(InconclusiveCause::KaniVacuousProof)
            ),
            Expected::Inconclusive => matches!(
                actual,
                TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
            ),
            Expected::MaxCases => matches!(
                actual,
                TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                    if **stop == fsl_replay_base::result::terminal_data::ModelCheckLimit::ValueCheckMaxCases
                        .stop_record(1, None)
            ),
        };
        if !correct {
            mismatches.push((declaration, format!("{actual:?}")));
        }
    }
    assert!(mismatches.is_empty(), "{mismatches:?}");
}

impl ExternalProvider for ScalarQueryRefusalProvider {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        let item = request.items().first().expect("one routed scalar item");
        let selection = request
            .scalar_query_selection(item.index())
            .expect("the request pairs this exact value target");
        if let Err(refusal) = provider::encode_scalar_smt_query(
            &selection,
            &fsl_replay::SmtEncodingLimits::default(),
            output_admission,
            &crate::route::TestRoot::with_cancel(cancel).exec(),
        ) {
            *self.0.lock().expect("the refusal record lock") = Some(refusal);
        }
        Ok(vec![ProviderAnswer::new(
            item.index(),
            item.kind(),
            ProviderVerdict::Unknown,
        )
        .expect("a test request index is an FR-331-safe count")])
    }
}

impl ExternalProvider for ScalarQueryProvider {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        if let Some(owners) = &self.owners {
            owners
                .lock()
                .expect("the owner observations")
                .push(request.exec().bounds().limits().value_occurrences);
        }
        if let Some(path) = std::env::var_os("FSL_SCALAR_CHECKED_PACKAGE_OUT") {
            std::fs::write(path, request.package().bytes())
                .expect("emit the admitted checked-package bytes for IR's static reader fixture");
        }
        let item = request.items().first().expect("one routed scalar item");
        let selection = request
            .scalar_query_selection(item.index())
            .expect("the request pairs this exact value target");
        let root = crate::route::TestRoot::with_cancel(cancel);
        let exec = root.exec();
        let before = exec.builder().live();
        let query = provider::encode_scalar_smt_query(
            &selection,
            &fsl_replay::SmtEncodingLimits::default(),
            output_admission,
            &exec,
        )
        .expect("the source-checked div target encodes");
        let reserved_bytes = exec.builder().live().saturating_sub(before);
        assert!(
            reserved_bytes >= u64::try_from(query.bytes().len()).expect("query bytes fit u64"),
            "the bounded builder holds the emitted query bytes"
        );
        *self.query.lock().expect("the query record lock") = Some((
            query.bytes().to_vec(),
            selection.item().occurrence().clone(),
        ));
        Ok(vec![ProviderAnswer::new(
            item.index(),
            item.kind(),
            ProviderVerdict::Unknown,
        )
        .expect("a test request index is an FR-331-safe count")])
    }
}

/// FR-1065 derives canonical zero-divisor bytes from the exact provider item
/// and reserves those retained bytes on the route's storage owner.
#[trace("FR-1065-AC-1", "FR-1065-AC-4", "FR-1065-AC-9")]
#[test]
fn scalar_query_selection_is_request_bound_and_canonical() {
    let fixture = Fixture::new(UNBOUNDED);
    let observed = Arc::new(Mutex::new(None));
    let owners = Arc::new(Mutex::new(Vec::new()));
    let engine = engines_for(
        Box::new(ScalarQueryProvider {
            query: observed.clone(),
            owners: Some(Arc::clone(&owners)),
        }),
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    );
    let mut caller_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    caller_limits.value.value_occurrences = 83;
    let (_, served) = both_entries_under(
        &fixture,
        &engine,
        false,
        CertificationPolicy::AdmitAny,
        vec![fixture.item(
            &engine,
            ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
        )],
        caller_limits,
    );
    assert_eq!(served.records.len(), 1);
    let recorded = observed.lock().expect("the query record lock").clone();
    let Some((bytes, claim)) = recorded else {
        panic!("the provider encoded its paired scalar query")
    };
    assert_eq!(claim, fixture.claim);
    assert_eq!(
        bytes,
        b"(set-logic QF_LIA)\n(declare-const p0 Int)\n(declare-const p1 Int)\n(assert (= p1 0))\n(check-sat)\n"
    );
    assert_eq!(
        owners.lock().expect("the owner observations").as_slice(),
        &[83, 83,]
    );
}

/// Scalar fragment admission examines dead syntax, not only terms emitted by
/// the selected division's reachability path.
#[trace("FR-1065-AC-2", "FR-1065-AC-4")]
#[test]
fn scalar_refuses_nonlinear_multiplication_in_dead_branch() {
    let fixture = Fixture::new(DEAD_NONLINEAR_DIV);
    let refusal = Arc::new(Mutex::new(None));
    let engine = engines_for(
        Box::new(ScalarQueryRefusalProvider(refusal.clone())),
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    );
    let (_, served) = both_entries_with_items(
        &fixture,
        &engine,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
        vec![fixture.item(
            &engine,
            ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
        )],
    );
    assert_eq!(served.records.len(), 1);
    let refusal = refusal.lock().expect("the refusal record lock");
    assert!(matches!(
        refusal.as_ref(),
        Some(provider::ScalarQueryEncodingRefusal::Encoding(
            fsl_replay::ScalarSmtEncodingRefusal::Unsupported(_)
        ))
    ));
}

/// DIV-14's holding source keeps its nonzero reachability guard in the actual
/// query; the optional environment output is the exact reader-admitted v2
/// package for IR's static fixture.
#[trace("FR-1065-AC-1", "FR-1065-AC-3", "FR-1065-AC-4", "FR-1065-AC-9")]
#[test]
fn div14_holding_query_retains_guard_and_emits_checked_package() {
    holding_division_query();
}

fn holding_division_query() -> Vec<u8> {
    let fixture = Fixture::new(DIV14_HOLDING);
    let observed = Arc::new(Mutex::new(None));
    let engine = engines_for(
        Box::new(ScalarQueryProvider {
            query: observed.clone(),
            owners: None,
        }),
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    );
    let (_, served) = both_entries_with_items(
        &fixture,
        &engine,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
        vec![fixture.item(
            &engine,
            ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
        )],
    );
    assert_eq!(served.records.len(), 1);
    let recorded = observed.lock().expect("the query record lock").clone();
    let Some((bytes, claim)) = recorded else {
        panic!("the provider encoded its paired DIV-14 target")
    };
    assert_eq!(claim, fixture.claim);
    let text = std::str::from_utf8(&bytes).expect("canonical SMT-LIB is ASCII");
    assert!(
        text.contains("(assert (and (not (= p1 0)) (= p1 0)))"),
        "{text}"
    );
    bytes
}

#[trace("FR-1065-AC-3")]
#[test]
#[ignore = "requires the budgeted cvc5 1.4.2 capture in FSL_CVC5_DIVISION_CAPTURE"]
fn cvc5_checks_the_original_definedness_query_for_guarded_division() {
    use fsl_replay::QueryPart;
    use fsl_replay_certificate_check::certificate::smt::{qualification, SmtProofCheck};

    let directory =
        std::path::PathBuf::from(std::env::var_os("FSL_CVC5_DIVISION_CAPTURE").unwrap());
    let proof = qualification::read_capture(&directory, "division", "query.smt2");
    let root = crate::route::TestRoot::with_cancel(&Cancel::new());
    let (result, unchecked) = qualification::captured_proof(
        QueryPart::Unrolling,
        &holding_division_query(),
        &proof,
        &mut root.exec(),
    )
    .expect("the capture corresponds to the original checked division query");
    assert!(
        matches!(result, SmtProofCheck::Verified),
        "{result:?}: {unchecked:?}"
    );
    assert!(unchecked.is_empty(), "{unchecked:?}");
}

pub(crate) fn engines(
    verdict: ProviderVerdict,
    bounded: bool,
    origin: ProviderOrigin,
    party: fsl_route::ProviderParty,
    cancel_during_check: bool,
) -> (Engines, Arc<AtomicUsize>) {
    let calls = Arc::new(AtomicUsize::new(0));
    let engines = engines_for(
        Box::new(RecordingProvider {
            verdict,
            calls: calls.clone(),
            cancel_during_check,
        }),
        bounded,
        origin,
        party,
    );
    (engines, calls)
}

fn engines_for(
    provider: Box<dyn ExternalProvider>,
    bounded: bool,
    origin: ProviderOrigin,
    party: fsl_route::ProviderParty,
) -> Engines {
    let mut engines = Engines::fsl().expect("FSL manifests register");
    engines
        .with(provider_engine(EXTERNAL, provider, bounded, origin, party))
        .expect("the external backend is distinct");
    engines
}

fn provider_engine(
    id: &str,
    provider: Box<dyn ExternalProvider>,
    bounded: bool,
    origin: ProviderOrigin,
    party: fsl_route::ProviderParty,
) -> Engine {
    let mut advertised = vec![(
        Some(capability_wire(Capability::ValueValidity)),
        Some(Mode::Unbounded.to_wire()),
    )];
    if bounded {
        advertised.push((
            Some(capability_wire(Capability::ValueValidity)),
            Some(Mode::Bounded.to_wire()),
        ));
    }
    let descriptor = fsl_route::descriptor_from_manifest(
        Candidate::new(BackendId::new(id)),
        origin,
        party,
        advertised,
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the descriptor advertises the real external value arm");
    Engine::external(
        descriptor,
        fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
        provider,
    )
    .expect("the provider advertises unbounded value-validity")
}

fn both_entries(
    fixture: &Fixture,
    engines: &Engines,
    extent: ExtentClassification,
    pre_cancelled: bool,
) -> (AnalyzeOutcome, ProviderResults) {
    both_entries_with_items(
        fixture,
        engines,
        extent,
        pre_cancelled,
        vec![fixture.item(engines, extent)],
    )
}

fn both_entries_with_items(
    fixture: &Fixture,
    engines: &Engines,
    _extent: ExtentClassification,
    pre_cancelled: bool,
    items: Vec<NegotiatedItem>,
) -> (AnalyzeOutcome, ProviderResults) {
    both_entries_under(
        fixture,
        engines,
        pre_cancelled,
        CertificationPolicy::AdmitAny,
        items,
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
    )
}

fn both_entries_under(
    fixture: &Fixture,
    engines: &Engines,
    pre_cancelled: bool,
    certification: CertificationPolicy,
    items: Vec<NegotiatedItem>,
    limits: AnalyzeLimits,
) -> (AnalyzeOutcome, ProviderResults) {
    let context = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        std::iter::empty::<&[u8]>(),
        context.bounds(),
        context.storage(),
    )
    .expect("no domain packages are required");
    let snapshots = fsl_semantics::model::observation::DocumentProvision::default();
    let request = AnalyzeRequest {
        binding: SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &packages,
            snapshots: &snapshots,
            initial: Vec::new(),
            universes: Vec::new(),
        },
        provision: SourceProvision::single(
            fixture.package.checker_record().source(),
            &fixture.source,
        ),
        items,
        certification,
        invocation: None,
    };
    let analyze_cancel = Cancel::new();
    let provider_cancel = Cancel::new();
    if pre_cancelled {
        analyze_cancel.cancel(CancelCause::Requested);
        provider_cancel.cancel(CancelCause::Requested);
    }
    let analyze_fixture = FixtureContext::new().with_cancel(analyze_cancel);
    let provider_fixture = FixtureContext::new().with_cancel(provider_cancel);
    let analyzed = analyze(
        &fixture.package,
        &request,
        engines,
        &limits,
        analyze_fixture.bounds().cancel(),
    )
    .expect("the canonical request admits")
    .into_value();
    let served = provider::run(
        &fixture.package,
        &request.binding,
        &request.provision,
        &request.items,
        engines,
        &limits,
        provider_fixture.bounds().cancel(),
        certification,
    );
    assert_eq!(analyzed.records.len(), request.items.len());
    assert_same_terminal_records(&analyzed.records, &served.records);
    assert!(analyzed
        .records
        .iter()
        .zip(&request.items)
        .all(|(record, item)| record.request_index() == item.item.request_index));
    (analyzed, served)
}

fn large_division_assignment() -> Vec<Value> {
    vec![
        Value::Integer(fixture_integer_value(1_i128 << 100)),
        Value::Integer(fixture_integer_value(i128::from(0_i64))),
    ]
}

fn assert_division_assignment(assignment: &[Value]) {
    let [Value::Integer(dividend), Value::Integer(divisor)] = assignment else {
        panic!("the two reported mathematical integers: {assignment:?}")
    };
    assert_eq!(dividend, &fixture_integer_value(1_i128 << 100));
    assert_eq!(divisor, &fixture_integer_value(i128::from(0_i64)));
}

fn assignment_counterexample(
    counterexamples: &[ItemCounterexample],
) -> &fsl_analyze::value_check::ValueCounterexample {
    let [item] = counterexamples else {
        panic!("one reproduced value counterexample: {counterexamples:?}")
    };
    assert_eq!(item.request_index, RequestIndex::new(7));
    assert_eq!(item.backend.as_str(), EXTERNAL);
    let Counterexample::Assignments(counterexample) = &item.counterexample else {
        panic!("the native-replayed assignment: {:?}", item.counterexample)
    };
    counterexample
}

#[trace("TC-1337", "FR-281-AC-14", "TC-761", "FR-280-AC-2")]
#[test]
fn external_unbounded_counterexamples_are_called_and_replayed_by_both_entries() {
    let fixture = Fixture::new(UNBOUNDED);
    let (engines, calls) = engines(
        ProviderVerdict::Refuted {
            counterexample: large_division_assignment(),
        },
        false,
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        false,
    );
    let (mut analyzed, mut served) = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    assert_eq!(
        calls.load(Ordering::SeqCst),
        2,
        "each entry calls the provider"
    );
    assert!(matches!(
        analyzed.records[0].value(),
        TerminalValue::Refuted
    ));
    assert_eq!(
        analyzed.records[0].backend().map(BackendId::as_str),
        Some(EXTERNAL)
    );
    let target = ValueTarget::select(
        &fixture.package,
        "q",
        &fixture.claim,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the replay target is the producer's division claim");
    for result in [&analyzed.counterexamples, &served.counterexamples] {
        let kept = assignment_counterexample(result);
        assert_eq!(kept.claim, fixture.claim);
        assert_division_assignment(kept.reproduced.assignment());
        let replayed = target
            .replay(
                kept.reproduced.assignment(),
                kept.reproduced.violation(),
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("the native evaluator admits the assignment")
            .expect("the assignment fits the fixture bounds")
            .expect("the violation reproduces independently");
        assert_division_assignment(replayed.assignment());
        assert_eq!(replayed.violation(), kept.reproduced.violation());
    }
}

/// FR-281-AC-27: process-provider assignments settle only after the native replay agrees.
/// This exercises the reproduced and parity cases; the external-provider
/// fixture cannot express AC-2's missing named-function-parameter refusal.
#[trace("TC-1337", "FR-288-AC-4", "FR-281-AC-27")]
#[test]
fn process_counterexamples_require_replay_agreement_before_terminal_settlement() {
    let reproduced = Fixture::new(UNBOUNDED);
    let (replay_engines, _) = engines(
        ProviderVerdict::Refuted {
            counterexample: large_division_assignment(),
        },
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        false,
    );
    let (mut outcome, _) = both_entries(
        &reproduced,
        &replay_engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    let descriptor_id = replay_engines
        .registrations()
        .find(|descriptor| descriptor.id().as_str() == EXTERNAL)
        .expect("the routed process provider has one registered descriptor")
        .id()
        .clone();
    assert!(matches!(outcome.records[0].value(), TerminalValue::Refuted));
    let replayed = assignment_counterexample(&outcome.counterexamples);
    assert_eq!(outcome.counterexamples[0].backend, descriptor_id);
    assert_eq!(outcome.records[0].backend(), Some(&descriptor_id));
    assert_division_assignment(replayed.reproduced.assignment());

    let parity = Fixture::new(UNBOUNDED);
    let (engines, _) = engines(
        ProviderVerdict::Refuted {
            counterexample: vec![
                Value::Integer(fixture_integer_value(i128::from(7_i64))),
                Value::Integer(fixture_integer_value(i128::from(2_i64))),
            ],
        },
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        false,
    );
    let (mut outcome, _) = both_entries(
        &parity,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    assert!(matches!(
        outcome.records[0].value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
            fsl_replay::DisagreementCause::Verdicts { .. }
        ))
    ));
    assert!(outcome.counterexamples.is_empty());
}

#[trace("TC-1337", "FR-281-AC-15", "TC-761", "FR-280-AC-2")]
#[test]
fn a_bounded_external_candidate_keeps_its_unknown_verdict_instead_of_a_native_result() {
    let fixture = Fixture::new(FINITE_VIOLATED);
    let native = fsl_analyze::value_check::check_value(
        &fsl_analyze::value_check::ValueRequest {
            target: fsl_analyze::value_check::NativeValueTarget::new(
                ValueTarget::select(
                    &fixture.package,
                    "q",
                    &fixture.claim,
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("the finite native target exists"),
            ),
            max_cases: None,
            reported: None,
        },
        fsl_analyze::value_check::manifest::DEFAULT_MAX_CASES,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the native control evaluates");
    assert!(matches!(
        native,
        fsl_analyze::value_check::ValueOutcome::Refuted(_)
    ));
    let (engines, calls) = engines(
        ProviderVerdict::Unknown,
        true,
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        false,
    );
    let (mut analyzed, mut served) =
        both_entries(&fixture, &engines, ExtentClassification::Bounded, false);
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    assert!(matches!(
        analyzed.records[0].value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
    ));
    assert_eq!(
        analyzed.records[0].backend().map(BackendId::as_str),
        Some(EXTERNAL)
    );
    assert!(analyzed.counterexamples.is_empty());
    assert!(served.counterexamples.is_empty());
}

#[trace("TC-1337", "FR-281-AC-15", "TC-761", "FR-280-AC-2")]
#[test]
fn a_nonviolating_external_assignment_is_never_promoted_to_refuted() {
    let fixture = Fixture::new(UNBOUNDED);
    let (engines, calls) = engines(
        ProviderVerdict::Refuted {
            counterexample: vec![
                Value::Integer(fixture_integer_value(i128::from(7_i64))),
                Value::Integer(fixture_integer_value(i128::from(2_i64))),
            ],
        },
        false,
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        false,
    );
    let (mut analyzed, mut served) = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    assert!(matches!(
        analyzed.records[0].value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
    ));
    assert!(analyzed.counterexamples.is_empty());
    assert!(served.counterexamples.is_empty());
}

#[trace("TC-1337", "FR-281-AC-18", "FR-281-AC-27", "TC-761", "FR-280-AC-2")]
#[test]
fn external_proofs_preserve_the_selected_provider_origin_through_both_entries() {
    let fixture = Fixture::new(FINITE_HOLDING);
    for (origin, party, certification) in [
        (
            ProviderOrigin::Linked,
            fsl_route::ProviderParty::FirstParty,
            Certification::Uncertified,
        ),
        (
            ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
            Certification::Trusted,
        ),
        (
            ProviderOrigin::Linked,
            fsl_route::ProviderParty::ThirdParty,
            Certification::Trusted,
        ),
        (
            ProviderOrigin::Process,
            fsl_route::ProviderParty::FirstParty,
            Certification::Uncertified,
        ),
    ] {
        let (engines, calls) = engines(ProviderVerdict::Proved, true, origin, party, false);
        let (analyzed, served) =
            both_entries(&fixture, &engines, ExtentClassification::Bounded, false);
        assert_eq!(calls.load(Ordering::SeqCst), 2);
        assert!(matches!(
            analyzed.records[0].value(),
            TerminalValue::Proved {
                basis: ProofBasis::Inductive { depth: 0 },
                certification: actual,
            } if *actual == certification
        ));
        assert_eq!(
            analyzed.records[0].backend().map(BackendId::as_str),
            Some(EXTERNAL)
        );
        assert!(analyzed.counterexamples.is_empty());
        assert!(served.counterexamples.is_empty());
    }
}

fn invalid_runtime_diagnostic(message: &str) -> OutcomeDiagnostic {
    OutcomeDiagnostic::new(
        Some("invalid-value"),
        "invalid_runtime_input",
        None,
        message,
    )
}

/// FR-281-AC-27: a process provider's admitted decline keeps its native code,
/// cause, plugin identity and complete diagnostic through item settlement.
#[trace("FR-281-AC-27")]
#[test]
fn an_external_provider_decline_preserves_native_code_and_diagnostic() {
    let fixture = Fixture::new(UNBOUNDED);
    let diagnostic = invalid_runtime_diagnostic("plugin rejected this runtime value");
    let engines = engines_for(
        Box::new(SequenceProvider {
            answers: vec![(
                ProviderVerdict::Unknown,
                Some(PluginFactory::DeclinedRuntime {
                    message: diagnostic.message().to_owned(),
                }),
            )],
        }),
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    );
    let (mut outcome, mut served) = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    for result in [&outcome.records[0], &served.records[0]] {
        assert!(matches!(
            result.value(),
            TerminalValue::Declined {
                cause: ProofRefusalCause::InvalidInput,
                code: DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            }
        ));
        assert_eq!(result.backend().map(BackendId::as_str), Some(EXTERNAL));
    }
    let document: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(
            &outcome.document().expect("analyze document"),
        )
        .expect("document writes"),
    )
    .expect("document serializes");
    assert_eq!(document["diagnostics"][0]["code"], "invalid_runtime_input");
    assert_eq!(document["diagnostics"][0]["cause"], "invalid-value");
    assert_eq!(document["diagnostics"][0]["message"], diagnostic.message());
}

/// FR-281-AC-27: the owner-valid cause-only `failed` terminal remains failed
/// without manufacturing a diagnostic.
#[trace("FR-281-AC-27")]
#[test]
fn an_external_provider_cause_only_failure_settles_without_diagnostic() {
    let fixture = Fixture::new(UNBOUNDED);
    let engines = engines_for(
        Box::new(SequenceProvider {
            answers: vec![(ProviderVerdict::Unknown, Some(PluginFactory::Failed))],
        }),
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    );
    let (mut outcome, mut served) = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );

    for result in [&outcome.records[0], &served.records[0]] {
        assert!(matches!(result.value(), TerminalValue::Failed));
        assert_eq!(result.backend().map(BackendId::as_str), Some(EXTERNAL));
    }
    let document: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(
            &outcome.document().expect("analyze document"),
        )
        .expect("document writes"),
    )
    .expect("document serializes");
    assert_eq!(document["diagnostics"], serde_json::json!([]));
}

/// FR-281-AC-27: a request-body refusal carries a distinct diagnostic for
/// every routed item while each item keeps the plugin's `failed` terminal.
#[trace("FR-281-AC-27")]
#[test]
fn external_request_body_refusal_keeps_each_items_diagnostic() {
    let fixture = Fixture::new(UNBOUNDED);
    let first = invalid_runtime_diagnostic("item 0: non-canonical package spelling");
    let second = invalid_runtime_diagnostic("item 1: non-canonical package spelling");
    let engines = engines_for(
        Box::new(SequenceProvider {
            answers: vec![
                (
                    ProviderVerdict::Unknown,
                    Some(PluginFactory::FailedWithDiagnostic {
                        message: first.message().to_owned(),
                    }),
                ),
                (
                    ProviderVerdict::Unknown,
                    Some(PluginFactory::FailedWithDiagnostic {
                        message: second.message().to_owned(),
                    }),
                ),
            ],
        }),
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    );
    let items = vec![
        fixture.item_at(
            &engines,
            ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            RequestIndex::new(7),
        ),
        fixture.item_at(
            &engines,
            ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            RequestIndex::new(8),
        ),
    ];
    let (mut outcome, mut served) = both_entries_with_items(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
        items,
    );
    assert_eq!(outcome.records.len(), 2);
    assert_same_terminal_records(&outcome.records, &served.records);
    assert!(outcome
        .records
        .iter()
        .all(|record| matches!(record.value(), TerminalValue::Failed)));
    assert_eq!(outcome.diagnostics[0].0, RequestIndex::new(7));
    assert_eq!(outcome.diagnostics[0].1.message(), first.message());
    assert_eq!(outcome.diagnostics[1].0, RequestIndex::new(8));
    assert_eq!(outcome.diagnostics[1].1.message(), second.message());
    let document: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(
            &outcome.document().expect("analyze document"),
        )
        .expect("document writes"),
    )
    .expect("document serializes");
    assert_eq!(document["diagnostics"].as_array().map(Vec::len), Some(2));
    assert_eq!(document["diagnostics"][0]["message"], first.message());
    assert_eq!(document["diagnostics"][1]["message"], second.message());
}

/// FR-281-AC-27: the owner plugin reader's typed refusal settles failed with
/// its own diagnostic, including both supported FSL-only and unknown wire
/// spellings.
#[trace("FR-281-AC-27")]
#[test]
fn plugin_result_refusals_keep_the_owner_readers_typed_diagnostic() {
    let fixture = Fixture::new(UNBOUNDED);
    for spelling in [
        "replay-parity",
        "replay-refused",
        "kani_vacuous_proof",
        "kani-vacuous-proof",
    ] {
        let results = vec![serde_json::json!({"cause": {"type": spelling}})];
        let engines = engines_for(
            Box::new(SequenceProvider {
                answers: vec![(
                    ProviderVerdict::Unknown,
                    Some(
                        PluginFactory::result_refusal(&results, 0)
                            .expect("offset zero is in the one-result array"),
                    ),
                )],
            }),
            false,
            ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
        );
        let (mut outcome, _) = both_entries(
            &fixture,
            &engines,
            ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            false,
        );
        assert!(matches!(outcome.records[0].value(), TerminalValue::Failed));
        assert_eq!(
            outcome.records[0].backend().map(BackendId::as_str),
            Some(EXTERNAL)
        );
        let document: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(
                &outcome.document().expect("analyze document"),
            )
            .expect("document writes"),
        )
        .expect("document serializes");
        assert_eq!(document["diagnostics"][0]["code"], "invalid_result");
        assert_eq!(document["diagnostics"][0]["cause"], "unknown-cause");
        assert!(document["diagnostics"][0]["message"]
            .as_str()
            .is_some_and(|message| message.contains(spelling)));
    }
}

/// A plugin cause admitted by FR-290-AC-8 remains its native terminal through
/// the shared external-provider settlement path.
#[trace("FR-290-AC-8", "FR-281-AC-27")]
#[test]
fn plugin_no_instance_inconclusive_keeps_the_owner_cause() {
    let fixture = Fixture::new(UNBOUNDED);
    let engines = engines_for(
        Box::new(SequenceProvider {
            answers: vec![(
                ProviderVerdict::Unknown,
                Some(PluginFactory::NoInstanceInconclusive),
            )],
        }),
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    );
    let (outcome, served) = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );

    assert_eq!(outcome.records.len(), 1);
    assert!(matches!(
        outcome.records[0].value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInstance)
    ));
    assert_same_terminal_records(&outcome.records, &served.records);
}

/// A result-array offset is not the provider-local request position. The first
/// answer has no result and remains on its existing unknown path; the second
/// item's refusal points to result-array element zero.
#[trace("FR-290-AC-11", "FR-281-AC-27")]
#[test]
fn sparse_plugin_result_refusal_keeps_array_offset_and_other_item() {
    let fixture = Fixture::new(UNBOUNDED);
    let results = vec![serde_json::json!({"cause": {"type": "replay-parity"}})];
    let refusal =
        PluginFactory::result_refusal(&results, 0).expect("offset zero is in the one-result array");
    let engines = engines_for(
        Box::new(SequenceProvider {
            answers: vec![
                (ProviderVerdict::Unknown, None),
                (ProviderVerdict::Unknown, Some(refusal)),
            ],
        }),
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    );
    let extent = ExtentClassification::Unbounded {
        finite_bound_available: false,
    };
    let (mut outcome, served) = both_entries_with_items(
        &fixture,
        &engines,
        extent,
        false,
        vec![
            fixture.item_at(&engines, extent, RequestIndex::new(7)),
            fixture.item_at(&engines, extent, RequestIndex::new(8)),
        ],
    );

    assert_same_terminal_records(&outcome.records, &served.records);
    assert!(matches!(
        outcome.records[0].value(),
        TerminalValue::Inconclusive(InconclusiveCause::SolverInconclusive { .. })
    ));
    assert!(matches!(outcome.records[1].value(), TerminalValue::Failed));
    assert_eq!(outcome.diagnostics.len(), 1);
    assert_eq!(outcome.diagnostics[0].0, RequestIndex::new(8));
    let message = outcome.diagnostics[0].1.message();
    assert!(message.contains("result item 0"), "{message}");
    assert!(message.contains("/cause/type"), "{message}");

    let document: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(
            &outcome.document().expect("analyze document"),
        )
        .expect("document writes"),
    )
    .expect("document serializes");
    assert_eq!(document["diagnostics"].as_array().map(Vec::len), Some(1));
    assert_eq!(document["diagnostics"][0]["code"], "invalid_result");
    assert_eq!(document["diagnostics"][0]["cause"], "unknown-cause");
    assert!(document["diagnostics"][0]["message"]
        .as_str()
        .is_some_and(|message| message.contains("/cause/type")));
}

/// Result offsets must be constructed from the inspected result array. An
/// out-of-range offset has no typed input to publish, while a valid offset
/// still settles at provider-local request position one and preserves its
/// valid neighbor.
#[trace("FR-290-AC-11", "FR-281-AC-27")]
#[test]
fn sparse_plugin_result_refusal_requires_an_offset_in_the_actual_result_slice() {
    let fixture = Fixture::new(UNBOUNDED);
    let results = vec![serde_json::json!({"cause": {"type": "replay-parity"}})];
    assert!(ProviderResultArrayOffset::new(&results, 1).is_none());
    assert!(PluginFactory::result_refusal(&results, 1).is_none());
    let refusal =
        PluginFactory::result_refusal(&results, 0).expect("offset zero is in the one-result array");
    let engines = engines_for(
        Box::new(SequenceProvider {
            answers: vec![
                (ProviderVerdict::Proved, None),
                (ProviderVerdict::Unknown, Some(refusal)),
            ],
        }),
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    );
    let extent = ExtentClassification::Unbounded {
        finite_bound_available: false,
    };
    let (mut outcome, served) = both_entries_with_items(
        &fixture,
        &engines,
        extent,
        false,
        vec![
            fixture.item_at(&engines, extent, RequestIndex::new(7)),
            fixture.item_at(&engines, extent, RequestIndex::new(8)),
        ],
    );

    assert_same_terminal_records(&outcome.records, &served.records);
    assert!(matches!(
        outcome.records[0].value(),
        TerminalValue::Proved { .. }
    ));
    assert!(matches!(outcome.records[1].value(), TerminalValue::Failed));
    assert_eq!(outcome.diagnostics.len(), 1);
    assert_eq!(outcome.diagnostics[0].0, RequestIndex::new(8));
    assert!(outcome.diagnostics[0].1.message().contains("result item 0"));
    assert!(!outcome.diagnostics[0].1.message().contains("result item 1"));

    let document: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(
            &outcome.document().expect("analyze document"),
        )
        .expect("document writes"),
    )
    .expect("document serializes");
    assert_eq!(document["diagnostics"].as_array().map(Vec::len), Some(1));
    assert!(document["diagnostics"][0]["message"]
        .as_str()
        .is_some_and(|message| message.contains("result item 0")));
    assert!(!document.to_string().contains("result item 1"));
}

/// A real disposition-only item stays unchanged while the supported neighbor's
/// sparse provider result is refused at its result-array coordinate.
#[trace("FR-290-AC-11", "FR-281-AC-27")]
#[test]
fn sparse_plugin_result_refusal_preserves_disposition_only_item() {
    let fixture = Fixture::new(UNBOUNDED);
    let results = vec![serde_json::json!({"cause": {"type": "replay-parity"}})];
    let refusal =
        PluginFactory::result_refusal(&results, 0).expect("offset zero is in the one-result array");
    let engines = engines_for(
        Box::new(SequenceProvider {
            answers: vec![(ProviderVerdict::Unknown, Some(refusal))],
        }),
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    );
    let extent = ExtentClassification::Unbounded {
        finite_bound_available: false,
    };
    let mut baseline_item = fixture.item_at(&engines, extent, RequestIndex::new(7));
    baseline_item.disposition = RouteDisposition::Unsupported;
    let (baseline, _) =
        both_entries_with_items(&fixture, &engines, extent, false, vec![baseline_item]);

    let mut disposition_only = fixture.item_at(&engines, extent, RequestIndex::new(7));
    disposition_only.disposition = RouteDisposition::Unsupported;
    let (mut outcome, served) = both_entries_with_items(
        &fixture,
        &engines,
        extent,
        false,
        vec![
            disposition_only,
            fixture.item_at(&engines, extent, RequestIndex::new(8)),
        ],
    );

    assert_same_terminal_records(&baseline.records, &outcome.records[..1]);
    assert!(outcome.records[0].settled_by_disposition());
    assert!(matches!(
        outcome.records[0].value(),
        TerminalValue::Unsupported(_)
    ));
    assert_same_terminal_records(&outcome.records, &served.records);
    assert!(matches!(outcome.records[1].value(), TerminalValue::Failed));
    assert_eq!(outcome.diagnostics.len(), 1);
    assert_eq!(outcome.diagnostics[0].0, RequestIndex::new(8));
    let message = outcome.diagnostics[0].1.message();
    assert!(message.contains("result item 0"), "{message}");
    assert!(message.contains("/cause/type"), "{message}");
}

/// FR-281-AC-27: free-form provider detail changes only the diagnostic, never
/// the typed terminal chosen for the item.
#[trace("FR-281-AC-27")]
#[test]
fn changing_only_external_diagnostic_text_keeps_terminal_selection() {
    let fixture = Fixture::new(UNBOUNDED);
    let run = |message: &str| {
        let engines = engines_for(
            Box::new(SequenceProvider {
                answers: vec![(
                    ProviderVerdict::Unknown,
                    Some(PluginFactory::Diagnostic {
                        message: message.to_owned(),
                    }),
                )],
            }),
            false,
            ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
        );
        both_entries(
            &fixture,
            &engines,
            ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            false,
        )
        .0
    };
    let mut first = run("request parse failed: package member");
    let mut second = run("request parse failed with different free text");
    assert_same_terminal_records(&first.records, &second.records);
    let first: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(
            &first.document().expect("first document"),
        )
        .expect("first document writes"),
    )
    .expect("first document serializes");
    let second: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(
            &second.document().expect("second document"),
        )
        .expect("second document writes"),
    )
    .expect("second document serializes");
    assert_eq!(first["items"], second["items"]);
    assert_ne!(first["diagnostics"], second["diagnostics"]);
}

/// FR-281-AC-27: a valid wire form outside the FSL provider mapping remains a
/// typed owner refusal and cannot fall through to a generic provider result.
#[trace("FR-281-AC-27")]
#[test]
fn unsupported_owner_result_forms_remain_typed_failed_refusals() {
    let fixture = Fixture::new(UNBOUNDED);
    let engines = engines_for(
        Box::new(SequenceProvider {
            answers: vec![(
                ProviderVerdict::Unknown,
                Some(PluginFactory::EntryRefusal {
                    feature: "zone-certified".to_owned(),
                }),
            )],
        }),
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    );
    let (mut outcome, _) = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    assert!(matches!(outcome.records[0].value(), TerminalValue::Failed));
    let document: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(
            &outcome.document().expect("analyze document"),
        )
        .expect("document writes"),
    )
    .expect("document serializes");
    assert_eq!(
        document["diagnostics"][0]["code"],
        "unknown_required_feature"
    );
    assert_eq!(document["diagnostics"][0]["cause"], "unsupported-feature");
    assert!(document["diagnostics"][0]["message"]
        .as_str()
        .is_some_and(|message| message.contains("zone-certified")));
}

#[trace("TC-757", "FR-276-AC-1", "TC-1337", "FR-281-AC-19")]
#[test]
fn pre_cancelled_external_requests_do_not_invoke_the_provider() {
    let fixture = Fixture::new(UNBOUNDED);
    let (engines, calls) = engines(
        ProviderVerdict::Refuted {
            counterexample: large_division_assignment(),
        },
        false,
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        false,
    );
    let context = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        std::iter::empty::<&[u8]>(),
        context.bounds(),
        context.storage(),
    )
    .expect("no domain packages are required");
    let snapshots = fsl_semantics::model::observation::DocumentProvision::default();
    let request = AnalyzeRequest {
        binding: SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &packages,
            snapshots: &snapshots,
            initial: Vec::new(),
            universes: Vec::new(),
        },
        provision: SourceProvision::single(
            fixture.package.checker_record().source(),
            &fixture.source,
        ),
        items: vec![fixture.item(
            &engines,
            ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
        )],
        certification: CertificationPolicy::AdmitAny,
        invocation: None,
    };
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let analyzed = analyze(&fixture.package, &request, &engines, &limits, &cancel)
        .expect("the decoded request settles its items")
        .into_value();
    assert_eq!(analyzed.records.len(), request.items.len());
    for (record, item) in analyzed.records.iter().zip(&request.items) {
        assert_eq!(record.request_index(), item.item.request_index);
        assert!(matches!(
            record.value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ));
    }
    assert!(analyzed.counterexamples.is_empty());
    let served = provider::run(
        &fixture.package,
        &request.binding,
        &request.provision,
        &request.items,
        &engines,
        &limits,
        &cancel,
        CertificationPolicy::AdmitAny,
    );
    assert_eq!(calls.load(Ordering::SeqCst), 0);
    assert_eq!(
        served.stopped,
        Some(fsl_foundation::stop_record::StopRecord::interruption(
            CancelCause::Requested,
        ))
    );
    assert!(served.counterexamples.is_empty());
}

#[trace("TC-1337", "FR-281-AC-19", "TC-763", "FR-281-AC-12")]
#[test]
fn cancellation_from_each_external_callback_keeps_no_candidate_counterexample() {
    let fixture = Fixture::new(UNBOUNDED);
    let (engines, calls) = engines(
        ProviderVerdict::Refuted {
            counterexample: large_division_assignment(),
        },
        false,
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        true,
    );
    let (mut analyzed, mut served) = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    assert!(matches!(
        analyzed.records[0].value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
    ));
    assert_eq!(
        analyzed.records[0].backend().map(BackendId::as_str),
        Some(EXTERNAL)
    );
    assert!(analyzed.counterexamples.is_empty());
    assert!(served.counterexamples.is_empty());
}

fn process_failure_result(verdict: ProviderVerdict) -> (AnalyzeOutcome, ProviderResults) {
    let fixture = Fixture::new(UNBOUNDED);
    let (engines, calls) = engines(
        verdict,
        false,
        ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        false,
    );
    let result = both_entries(
        &fixture,
        &engines,
        ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
        false,
    );
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    result
}

fn assert_process_failure(verdict: ProviderVerdict, cause: ToolFailure) {
    let (mut analyzed, mut served) = process_failure_result(verdict);
    assert!(matches!(
        analyzed.records[0].value(),
        TerminalValue::ToolFailed(actual) if *actual == cause
    ));
    assert_eq!(
        analyzed.records[0].backend().map(BackendId::as_str),
        Some(EXTERNAL)
    );
    assert!(analyzed.counterexamples.is_empty());
    assert!(served.counterexamples.is_empty());
    let document = served
        .document()
        .expect("failed provider result has an outcome document");
    assert_eq!(document.category().exit_code(), 30);
    let written: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document).expect("encodes"),
    )
    .expect("JSON outcome");
    assert_eq!(written["items"][0]["result"], "failed");
    let mut expected = serde_json::json!({
        "kind": "tool-failure", "defect": cause.defect(),
    });
    if let ToolFailure::FrameLength { limit, value } | ToolFailure::TotalBytes { limit, value } =
        cause
    {
        expected["limit"] = limit.into();
        expected["value"] = value.into();
    }
    assert_eq!(written["items"][0]["cause"], expected);
}

/// Explicit memory breaches preserve the observed FR-462 process death.
#[trace("FR-291-AC-4")]
#[test]
fn process_memory_limits_settle_typed_failures_through_both_entries() {
    assert_eq!(ProviderLimit::MaxMemoryBytes.as_str(), "max_memory_bytes");
    for cause in [ToolFailure::Crash, ToolFailure::NonzeroExit] {
        assert_process_failure(
            ProviderVerdict::Failed {
                limit: ProviderLimit::MaxMemoryBytes,
                cause,
            },
            cause,
        );
    }
}

/// A CPU-limit signal is a crash; no unobserved CPU count is fabricated.
#[trace("FR-291-AC-4")]
#[test]
fn process_cpu_limits_settle_typed_failures_through_both_entries() {
    assert_eq!(ProviderLimit::MaxCpuMs.as_str(), "max_cpu_ms");
    assert_process_failure(
        ProviderVerdict::Failed {
            limit: ProviderLimit::MaxCpuMs,
            cause: ToolFailure::Crash,
        },
        ToolFailure::Crash,
    );
}

/// A process death with no evidence of which limit fired retains only its defect.
#[trace("FR-291-AC-4")]
#[test]
fn process_deaths_without_limit_evidence_keep_only_the_observed_cause() {
    for cause in [ToolFailure::Crash, ToolFailure::NonzeroExit] {
        assert_process_failure(ProviderVerdict::ProcessFailed { cause }, cause);
    }
}

/// A malformed process verdict is rejected, rather than accepted as a limit breach.
#[trace("FR-291-AC-4")]
#[test]
fn process_failure_verdicts_reject_nonprocess_and_mismatched_causes() {
    for verdict in [
        ProviderVerdict::Failed {
            limit: ProviderLimit::MaxMemoryBytes,
            cause: ToolFailure::FrameLength {
                limit: 10,
                value: 11,
            },
        },
        ProviderVerdict::Failed {
            limit: ProviderLimit::MaxCpuMs,
            cause: ToolFailure::NonzeroExit,
        },
        ProviderVerdict::ProcessFailed {
            cause: ToolFailure::MalformedFrame,
        },
    ] {
        let (analyzed, _) = process_failure_result(verdict);
        assert!(matches!(analyzed.records[0].value(), TerminalValue::Failed));
    }
}

/// Frame and total byte limits accept only their own typed failure.
#[trace("FR-291-AC-4")]
#[test]
fn process_byte_limits_settle_typed_failures_through_both_entries() {
    let frame = ToolFailure::FrameLength {
        limit: 10,
        value: 11,
    };
    let total = ToolFailure::TotalBytes {
        limit: 10,
        value: 11,
    };
    assert_process_failure(
        ProviderVerdict::Failed {
            limit: ProviderLimit::MaxFrameBytes,
            cause: frame,
        },
        frame,
    );
    assert_process_failure(
        ProviderVerdict::Failed {
            limit: ProviderLimit::MaxTotalBytes,
            cause: total,
        },
        total,
    );
}

/// Every limit refuses each failure it does not accept (`limit-cause-mismatch`),
/// and a process failure refuses every cause but `Crash` and `NonzeroExit`
/// (`process-cause-mismatch`); none settles as a typed tool failure.
#[trace("FR-291-AC-4")]
#[test]
fn limit_and_process_failures_refuse_non_accepted_causes() {
    let frame = ToolFailure::FrameLength {
        limit: 10,
        value: 11,
    };
    let total = ToolFailure::TotalBytes {
        limit: 10,
        value: 11,
    };
    let all = [
        ToolFailure::Crash,
        ToolFailure::NonzeroExit,
        ToolFailure::MalformedFrame,
        ToolFailure::NoncanonicalFrame,
        frame,
        total,
        ToolFailure::UnknownProtocol,
        ToolFailure::UnknownFrameKind,
        ToolFailure::EnvelopeMember,
        ToolFailure::UnknownRequestId,
        ToolFailure::MalformedBody,
        ToolFailure::UnroutedItem,
        ToolFailure::UnadvertisedKind,
        ToolFailure::MissingTerminalRecord,
    ];
    let limit_mismatch =
        InternalFault::new("external-provider", "limit-cause-mismatch").catalog_code();
    let process_mismatch =
        InternalFault::new("external-provider", "process-cause-mismatch").catalog_code();
    let accepts = |limit: ProviderLimit, cause: ToolFailure| match limit {
        ProviderLimit::MaxMemoryBytes => {
            matches!(cause, ToolFailure::Crash | ToolFailure::NonzeroExit)
        }
        ProviderLimit::MaxCpuMs => matches!(cause, ToolFailure::Crash),
        ProviderLimit::MaxFrameBytes => matches!(cause, ToolFailure::FrameLength { .. }),
        ProviderLimit::MaxTotalBytes => matches!(cause, ToolFailure::TotalBytes { .. }),
    };
    for limit in [
        ProviderLimit::MaxMemoryBytes,
        ProviderLimit::MaxCpuMs,
        ProviderLimit::MaxFrameBytes,
        ProviderLimit::MaxTotalBytes,
    ] {
        for cause in all {
            if accepts(limit, cause) {
                continue;
            }
            let (analyzed, served) =
                process_failure_result(ProviderVerdict::Failed { limit, cause });
            assert!(
                matches!(analyzed.records[0].value(), TerminalValue::Failed),
                "{limit:?} {cause:?}"
            );
            assert_eq!(
                analyzed.records[0].diagnostic(),
                Some(limit_mismatch),
                "{limit:?} {cause:?}"
            );
            assert_same_terminal_records(&analyzed.records, &served.records);
        }
    }
    for cause in all {
        if matches!(cause, ToolFailure::Crash | ToolFailure::NonzeroExit) {
            continue;
        }
        let (analyzed, _) = process_failure_result(ProviderVerdict::ProcessFailed { cause });
        assert!(
            matches!(analyzed.records[0].value(), TerminalValue::Failed),
            "{cause:?}"
        );
        assert_eq!(
            analyzed.records[0].diagnostic(),
            Some(process_mismatch),
            "{cause:?}"
        );
    }
}

/// FR-1052: the policy withholds a linked provider's `uncertified` proof and
/// a process provider's `trusted` one at both library entries.
#[trace("TC-3240", "FR-1052-AC-2", "FR-1052-AC-4", "FR-1052-AC-8")]
#[test]
fn a_required_certification_withholds_provider_proofs_at_both_entries() {
    let fixture = Fixture::new(FINITE_HOLDING);
    for (origin, party, certification) in [
        (
            ProviderOrigin::Linked,
            fsl_route::ProviderParty::FirstParty,
            Certification::Uncertified,
        ),
        (
            ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
            Certification::Trusted,
        ),
        (
            ProviderOrigin::Linked,
            fsl_route::ProviderParty::ThirdParty,
            Certification::Trusted,
        ),
        (
            ProviderOrigin::Process,
            fsl_route::ProviderParty::FirstParty,
            Certification::Uncertified,
        ),
    ] {
        let (engines, _) = engines(ProviderVerdict::Proved, true, origin, party, false);
        let (mut analyzed, mut served) = both_entries_under(
            &fixture,
            &engines,
            false,
            CertificationPolicy::RequireCertified,
            vec![fixture.item(&engines, ExtentClassification::Bounded)],
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
        );
        let analyzed_document: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(
                &analyzed.document().expect("the analyze outcome projects"),
            )
            .expect("the analyze outcome writes"),
        )
        .expect("the analyze document is JSON");
        let served_document: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(
                &served.document().expect("the provider outcome projects"),
            )
            .expect("the provider outcome writes"),
        )
        .expect("the provider document is JSON");
        assert_eq!(analyzed_document["items"], served_document["items"]);
        for item in [&analyzed_document["items"][0], &served_document["items"][0]] {
            assert_eq!(item["result"], "inconclusive", "{item}");
            assert!(item["record"].get("certification").is_none(), "{item}");
            assert_eq!(item["cause"]["kind"], "proof-not-certified", "{item}");
            assert_eq!(
                item["cause"]["basis"],
                serde_json::json!({"type": "inductive", "depth": 0}),
                "{item}"
            );
            assert_eq!(item["cause"]["certification"], certification.as_str());
        }
    }
}

/// FR-968-AC-6: a `ToolFailed` verdict settles `failed` with its typed
/// `tool-failure{defect}` through both entries.
#[trace("FR-968-AC-6", "FSpec-FR-305-AC-3", "FSpec-FR-462-AC-10")]
#[test]
fn a_tool_failed_verdict_settles_failed_with_its_defect_through_both_entries() {
    for cause in [
        ToolFailure::MalformedBody,
        ToolFailure::NoncanonicalFrame,
        ToolFailure::FrameLength {
            limit: 1_048_576,
            value: 1_048_577,
        },
        ToolFailure::TotalBytes {
            limit: 10,
            value: 11,
        },
    ] {
        assert_process_failure(ProviderVerdict::ToolFailed { cause }, cause);
    }
}

/// FR-968-AC-6: a `TimedOut` verdict, a deadline overrun, settles
/// `incomplete` with cause `timed-out`, and is never `failed` or a verdict.
#[trace("FR-968-AC-6", "FSpec-FR-305-AC-3", "FSpec-FR-462-AC-10")]
#[test]
fn a_timed_out_verdict_settles_incomplete_timed_out_through_both_entries() {
    let (analyzed, mut served) = process_failure_result(ProviderVerdict::TimedOut);
    assert!(matches!(
        analyzed.records[0].value(),
        TerminalValue::Incomplete(IncompleteCause::TimedOut)
    ));
    let document = served
        .document()
        .expect("an incomplete provider result has an outcome document");
    let written: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document).expect("encodes"),
    )
    .expect("JSON outcome");
    assert_eq!(written["items"][0]["result"], "incomplete");
    assert_eq!(written["items"][0]["cause"]["kind"], "timed-out");
}

/// FR-968-AC-6: a `ToolFailed` or `TimedOut` verdict of one provider leaves an
/// independent item routed to another provider unchanged.
#[trace("FR-968-AC-6")]
#[test]
fn a_failed_providers_verdict_leaves_an_item_routed_elsewhere_unchanged() {
    const OTHER: &str = "fsl.test-other";
    let fixture = Fixture::new(UNBOUNDED);
    let extent = ExtentClassification::Unbounded {
        finite_bound_available: false,
    };
    for failing in [
        ProviderVerdict::ToolFailed {
            cause: ToolFailure::MalformedBody,
        },
        ProviderVerdict::TimedOut,
    ] {
        let calls = Arc::new(AtomicUsize::new(0));
        let mut engines = engines_for(
            Box::new(RecordingProvider {
                verdict: copy_verdict(&failing),
                calls: calls.clone(),
                cancel_during_check: false,
            }),
            false,
            ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
        );
        engines
            .with(provider_engine(
                OTHER,
                Box::new(RecordingProvider {
                    verdict: ProviderVerdict::Proved,
                    calls: Arc::new(AtomicUsize::new(0)),
                    cancel_during_check: false,
                }),
                false,
                ProviderOrigin::Process,
                fsl_route::ProviderParty::ThirdParty,
            ))
            .expect("the second backend is distinct");
        let items = vec![
            fixture.item_for(&engines, extent, RequestIndex::new(7), EXTERNAL),
            fixture.item_for(&engines, extent, RequestIndex::new(8), OTHER),
        ];
        let (analyzed, served) = both_entries_with_items(&fixture, &engines, extent, false, items);
        for records in [&analyzed.records, &served.records] {
            assert_eq!(records.len(), 2, "{failing:?}");
            assert_eq!(
                records[0].backend().map(BackendId::as_str),
                Some(EXTERNAL),
                "{failing:?}"
            );
            assert!(
                !matches!(records[0].value(), TerminalValue::Proved { .. }),
                "{failing:?}"
            );
            assert_eq!(
                records[1].backend().map(BackendId::as_str),
                Some(OTHER),
                "{failing:?}"
            );
            assert!(
                matches!(
                    records[1].value(),
                    TerminalValue::Proved {
                        certification: Certification::Trusted,
                        ..
                    }
                ),
                "{failing:?}: {:?}",
                records[1].value()
            );
        }
        assert_eq!(calls.load(Ordering::SeqCst), 2, "{failing:?}");
    }
}
