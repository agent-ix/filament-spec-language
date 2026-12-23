// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-962 (TC-2702): an unnamed item whose matching set is the linked
//! `operation-contract` tie reaches negotiation with the one provider FR-489's
//! claim-form rule selects, and any other multi-candidate set stays whole.

use crate::counter::CounterStarts as _;
use fsl_semantics::check::capability_wire;
use std::sync::Mutex;

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, counter_request, label, package_selection, Fr290, Workspace,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};

fn node_for_package(
    node: filament_exact::NodeKeyView<'_>,
    package: Option<&str>,
) -> filament_exact::NodeKey {
    let path = node
        .path()
        .map(|segment| match segment {
            filament_exact::PathSegmentView::Text(text) => {
                filament_exact::PathSegment::Text(text.to_owned())
            }
            filament_exact::PathSegmentView::Node(child) => {
                filament_exact::PathSegment::Node(node_for_package(child, None))
            }
        })
        .collect();
    filament_exact::NodeKey::construct(
        package.unwrap_or_else(|| node.package()).to_owned(),
        path,
        node.ordinal(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the bounded fixture node identity is admissible")
}

const AT_MOST_THREE: &str =
    "invariant AtMostThree using v on M::Counter at current { self.value <= 3 }\n";

/// FSpec FR-290's double, recording the candidate identities of each item it
/// is handed.
#[derive(Default)]
struct Recording(Mutex<Vec<Vec<String>>>);

impl fsl_analyze::analyze::document::Negotiate for Recording {
    fn negotiate(
        &mut self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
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
        let ids = match candidates {
            fsl_route::CandidateOutcome::Candidates(set) => set
                .candidates()
                .iter()
                .map(|candidate| candidate.id().as_str().to_owned())
                .collect(),
            fsl_route::CandidateOutcome::UnknownBackend(backend) => {
                vec![format!("unknown:{}", backend.as_str())]
            }
        };
        self.0.lock().expect("the record lock").push(ids);
        fsl_analyze::analyze::document::Negotiate::negotiate(
            &mut Fr290, item, candidates, _bounds, _storage, _cancel,
        )
    }
}

fn analyze_recording(
    request: &std::path::Path,
    providers: Vec<fsl_analyze::analyze::Engine>,
) -> (Value, Vec<Vec<String>>) {
    let mut negotiate = Recording::default();
    let document = match fsl_command::command::analyze_with_providers(
        request,
        &mut negotiate,
        providers,
        &fsl_analyze::provider::ProviderOptions::default(),
        &filament_exact::Cancel::new(),
    ) {
        Ok(result) => serde_json::from_str(&result.value.to_string()).expect("one JSON document"),
        Err(error) => serde_json::from_slice::<Value>(
            &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                .expect("the edge writer serializes the outcome"),
        )
        .expect("one JSON document"),
    };
    let seen = negotiate.0.into_inner().expect("the record lock");
    (document, seen)
}

/// FR-962-AC-1, FR-962-AC-2: the unnamed invariant item over a model subject
/// reaches the negotiator with candidates exactly `[en-1]`, settles on `en-1`,
/// and its request item names no backend.
#[trace("TC-2702", "FR-962-AC-1")]
#[trace("TC-2702", "FR-962-AC-2")]
#[test]
fn an_unnamed_tied_item_reaches_negotiation_with_one_candidate() {
    let ws = Workspace::new("tied-item-one-candidate");
    let request = counter_request(&ws, AT_MOST_THREE, json!([{"claim": "AtMostThree"}]));
    let (document, seen) = analyze_recording(&request, Vec::new());
    assert_eq!(seen, vec![vec!["en-1".to_owned()]], "{document}");
    let item = &document["items"][0];
    assert_eq!(label(item), "proved", "{item}");
    assert_eq!(item["record"]["backend"], "en-1", "{item}");
    assert!(item["request"].get("backend").is_none(), "{item}");
    assert_eq!(
        item["request"]["candidates"],
        json!({"type": "set", "backends": ["en-1"]}),
        "{item}"
    );
    assert!(
        !document.to_string().contains("ambiguous-backend"),
        "{document}"
    );
}

/// FR-962-AC-3: a third backend matching the tied item leaves the set whole,
/// so the unnamed item settles `ambiguous-backend` naming all three.
#[trace("TC-2702", "FR-962-AC-3")]
#[test]
fn an_undecided_tie_settles_ambiguous_backend() {
    use filament_checked::model::capability::Capability;
    let descriptor = fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new("fsl.test-contract")),
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        vec![(
            Some(capability_wire(Capability::OperationContract)),
            Some(fsl_route::Mode::Unbounded.to_wire()),
        )],
        fsl_route::ManifestMembers {
            domains: None,
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the descriptor advertises operation-contract");
    #[derive(Debug)]
    struct Never;
    impl fsl_analyze::provider::ExternalProvider for Never {
        fn settle(
            &self,
            _request: &fsl_analyze::provider::ProviderRequest<'_>,
            _cancel: &filament_exact::Cancel,
            _output_admission: &mut fsl_foundation::budget::OutputAdmission,
        ) -> Result<
            Vec<fsl_analyze::provider::ProviderAnswer>,
            fsl_foundation::budget::OutputAdmissionFailure,
        > {
            panic!("an ambiguous item is sent to no provider")
        }
    }
    let provider = fsl_analyze::analyze::Engine::external(
        descriptor,
        fsl_analyze::analyze::BackendTool::new("test-contract", "1").expect("a tool"),
        Box::new(Never),
    )
    .expect("an operation-contract process provider registers (FR-635)");
    let ws = Workspace::new("tied-item-undecided");
    let request = counter_request(&ws, AT_MOST_THREE, json!([{"claim": "AtMostThree"}]));
    let (document, seen) = analyze_recording(&request, vec![provider]);
    assert_eq!(
        seen,
        vec![vec![
            "contract-checker".to_owned(),
            "en-1".to_owned(),
            "fsl.test-contract".to_owned()
        ]],
        "{document}"
    );
    assert!(
        document["items"][0]
            .to_string()
            .contains("ambiguous-backend"),
        "{document}"
    );
}

/// A process descriptor `id` advertising `pairs`.
fn advertising(
    id: &str,
    pairs: &[(
        filament_checked::model::capability::Capability,
        fsl_route::Mode,
    )],
) -> fsl_route::BackendDescriptor {
    fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new(id)),
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        pairs
            .iter()
            .map(|(kind, mode)| (Some(capability_wire(*kind)), Some(mode.to_wire())))
            .collect::<Vec<_>>(),
        fsl_route::ManifestMembers {
            domains: pairs
                .iter()
                .any(|(_, mode)| *mode == fsl_route::Mode::Bounded)
                .then_some(&["population"]),
            fairness_kinds: pairs
                .iter()
                .any(|(kind, _)| {
                    *kind == filament_checked::model::capability::Capability::TemporalSatisfaction
                })
                .then_some(fsl_route::FairnessKindsMember::List(&[])),
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("a well-formed descriptor")
}

/// FR-968-AC-1: a provider registers for the kinds it advertises; one that
/// advertises `value-validity` without `unbounded`, or nothing, is refused
/// naming its `BackendId`, and a refused provider is never called.
#[trace("TC-2725", "FR-968-AC-1")]
#[test]
fn a_provider_registers_for_the_kinds_it_advertises() {
    use filament_checked::model::capability::Capability::{
        OperationContract, Schedulability, TemporalSatisfaction, ValueValidity,
    };
    use fsl_route::Mode;
    #[derive(Debug)]
    struct Never;
    impl fsl_analyze::provider::ExternalProvider for Never {
        fn settle(
            &self,
            _request: &fsl_analyze::provider::ProviderRequest<'_>,
            _cancel: &filament_exact::Cancel,
            _output_admission: &mut fsl_foundation::budget::OutputAdmission,
        ) -> Result<
            Vec<fsl_analyze::provider::ProviderAnswer>,
            fsl_foundation::budget::OutputAdmissionFailure,
        > {
            panic!("registration calls no provider")
        }
    }
    let build = |descriptor| {
        fsl_analyze::analyze::Engine::external(
            descriptor,
            fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
            Box::new(Never),
        )
    };
    for (id, pairs) in [
        (
            "fsl.test-contract",
            vec![(OperationContract, Mode::Unbounded)],
        ),
        (
            "fsl.test-both",
            vec![
                (OperationContract, Mode::Bounded),
                (ValueValidity, Mode::Unbounded),
            ],
        ),
    ] {
        let engine = build(advertising(id, &pairs))
            .unwrap_or_else(|refusal| panic!("{id} registers: {refusal:?}"));
        assert_eq!(engine.id().as_str(), id);
    }
    let id = "fsl.test-bounded-validity";
    let pairs = [
        (OperationContract, Mode::Unbounded),
        (ValueValidity, Mode::Bounded),
    ];
    let refusal = build(advertising(id, &pairs)).expect_err("refused at registration");
    assert_eq!(refusal.backend.as_str(), id);
    // FR-968-AC-4: the refusal names the rule the descriptor breaks.
    let bounded_only = build(advertising(
        "fsl.test-bounded-only",
        &[(ValueValidity, Mode::Bounded)],
    ))
    .expect_err("value-validity in bounded mode only is refused");
    assert_eq!(bounded_only.backend.as_str(), "fsl.test-bounded-only");
    assert!(
        bounded_only
            .to_string()
            .contains("value-validity-not-unbounded"),
        "{bounded_only}"
    );
    // FR-968-AC-4: any other kind registers, whatever its mode.
    for (id, pairs) in [
        ("fsl.test-temporal", [(TemporalSatisfaction, Mode::Bounded)]),
        (
            "fsl.test-schedulability",
            [(Schedulability, Mode::Unbounded)],
        ),
    ] {
        build(advertising(id, &pairs))
            .unwrap_or_else(|refusal| panic!("{id} registers: {refusal:?}"));
    }
    // No advertised pair: refused by the manifest reader (FR-288-AC-3) or at
    // registration, never registered.
    let empty = fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new("fsl.test-nothing")),
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        Vec::new(),
        fsl_route::ManifestMembers {
            domains: None,
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    );
    if let Ok(descriptor) = empty {
        let refusal = build(descriptor).expect_err("an empty advertisement is refused");
        assert_eq!(refusal.backend.as_str(), "fsl.test-nothing");
        assert!(refusal.to_string().contains("absent-kind"), "{refusal}");
    }
}

/// The Counter `post` clause the operation `setTo` keeps.
const KEEPS: &str = "post Keeps using v on M::Counter::setTo { self.value = n }\n";

/// A Counter invariant `inc` breaks from the pre-state `value = 1`: a
/// preservation violation (FSpec FR-485).
const WRONG: &str = "invariant Wrong using v on M::Counter at current { self.value <= 1 }\n";

/// A request over the Counter model whose operation `setTo(n: Level)` the
/// `post` clause `body` names, from counter `a` at 0, with `items`.
fn set_to_request(ws: &Workspace, body: &str, items: Value) -> std::path::PathBuf {
    crate::analyze_cli_support::request_over(
        ws,
        &crate::counter::unit_text(&format!("{}{body}", crate::counter::CONTRACT)),
        &crate::counter::document_with_ranged_parameter(),
        &[crate::analyze_cli_support::counter_snapshot(&[("a", 0)])],
        json!({"items": items}),
    )
}

/// A provider `fsl.test-contract` advertising (`operation-contract`,
/// `unbounded`) that answers every item with `verdict` and records the
/// FSpec FR-331 request it is sent.
#[derive(Debug)]
struct Answering {
    verdict: fsl_analyze::provider::ProviderVerdict,
    sent: std::sync::Arc<Mutex<Vec<Value>>>,
    targets: std::sync::Arc<
        Mutex<
            Vec<(
                fsl_replay::contract_check::ContractForm,
                filament_semantic_value::provenance::OccurrenceKey,
                fsl_replay::contract_check::ContractSubject,
            )>,
        >,
    >,
}

impl fsl_analyze::provider::ExternalProvider for Answering {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            let wire = serde_json::to_value(request).expect("the request serializes");
            self.sent.lock().expect("the record lock").push(wire);
            for (item, target) in request.items().iter().zip(request.targets()) {
                if let fsl_analyze::provider::ProviderTarget::Contract(claim) = target {
                    assert_eq!(claim.claim(), item.occurrence());
                    self.targets.lock().expect("the target lock").push((
                        claim.form(),
                        claim.claim().clone(),
                        claim.subject().clone(),
                    ));
                }
            }
            request
                .targets()
                .iter()
                .zip(request.items())
                .map(|(target, item)| {
                    let mut verdict = crate::provider_test_support::copy_verdict(&self.verdict);
                    // A provider that refutes a contract claim names that claim as
                    // the one the counterexample violates.
                    if let (
                        fsl_analyze::provider::ProviderVerdict::RefutedContract { counterexample },
                        fsl_analyze::provider::ProviderTarget::Contract(claim),
                    ) = (&mut verdict, target)
                    {
                        counterexample.violated = fsl_replay::contract_check::DocumentLocus::new(
                            claim.claim().node(),
                            claim.claim().origin(),
                        );
                        // The document was written over the same unit checked as
                        // another package: its operation anchor names the
                        // item's package.
                        let package = claim.claim().node().package();
                        for execution in &mut counterexample.executions {
                            if let Some(operation) = &mut execution.operation {
                                operation.0 = node_for_package(operation.0.view(), Some(package));
                            }
                        }
                    }
                    fsl_analyze::provider::ProviderAnswer::new(item.index(), item.kind(), verdict)
                        .expect("a test request index is an FR-331-safe count")
                })
                .collect()
        })
    }
}

type ContractTarget = (
    fsl_replay::contract_check::ContractForm,
    filament_semantic_value::provenance::OccurrenceKey,
    fsl_replay::contract_check::ContractSubject,
);
type ContractProvider = (
    fsl_analyze::analyze::Engine,
    std::sync::Arc<Mutex<Vec<Value>>>,
    std::sync::Arc<Mutex<Vec<ContractTarget>>>,
);

fn contract_provider(verdict: fsl_analyze::provider::ProviderVerdict) -> ContractProvider {
    use filament_checked::model::capability::Capability::OperationContract;
    let sent = std::sync::Arc::new(Mutex::new(Vec::new()));
    let targets = std::sync::Arc::new(Mutex::new(Vec::new()));
    let engine = fsl_analyze::analyze::Engine::external(
        advertising(
            "fsl.test-contract",
            &[(OperationContract, fsl_route::Mode::Unbounded)],
        ),
        fsl_analyze::analyze::BackendTool::new("test-contract", "1").expect("a tool"),
        Box::new(Answering {
            verdict,
            sent: std::sync::Arc::clone(&sent),
            targets: std::sync::Arc::clone(&targets),
        }),
    )
    .expect("an operation-contract provider registers (FR-968)");
    (engine, sent, targets)
}

/// FR-968-AC-2: with the provider registered, an unnamed `post` item matches
/// exactly `[contract-checker, <provider>]` (FR-962 excludes `en-1`) and
/// settles `ambiguous-backend`; naming the provider sends it one
/// `operation-contract` request item.
#[trace("TC-2725", "FR-968-AC-2")]
#[test]
fn a_post_item_with_a_provider_matches_contract_checker_and_the_provider() {
    use fsl_analyze::provider::ProviderVerdict;
    let ws = Workspace::new("post-item-with-provider");
    let (provider, sent, _) = contract_provider(ProviderVerdict::Unknown);
    let request = set_to_request(&ws, KEEPS, json!([{"claim": "Keeps"}]));
    let (document, seen) = analyze_recording(&request, vec![provider]);
    assert_eq!(
        seen,
        vec![vec![
            "contract-checker".to_owned(),
            "fsl.test-contract".to_owned()
        ]],
        "{document}"
    );
    assert!(
        document["items"][0]
            .to_string()
            .contains("ambiguous-backend"),
        "{document}"
    );
    assert!(sent.lock().expect("the record lock").is_empty());

    let ws = Workspace::new("post-item-named-provider");
    let (provider, sent, targets) = contract_provider(ProviderVerdict::Unknown);
    let request = set_to_request(
        &ws,
        KEEPS,
        json!([{"claim": "Keeps", "backend": "fsl.test-contract"}]),
    );
    let (document, _) = analyze_recording(&request, vec![provider]);
    let sent = sent.lock().expect("the record lock");
    assert_eq!(sent.len(), 1, "{document}");
    let items = sent[0]["items"].as_array().expect("request items");
    assert_eq!(items.len(), 1, "{document}");
    assert_eq!(items[0]["kind"], "operation-contract", "{}", sent[0]);
    let targets = targets.lock().expect("the target lock");
    assert_eq!(targets.len(), 1, "{document}");
    let (form, claim, subject) = &targets[0];
    assert_eq!(*form, fsl_replay::contract_check::ContractForm::Clause);
    assert_eq!(claim.origin().role().as_str(), "claim");
    assert_eq!(
        claim.origin().ordinal(),
        items[0]["claim"]["occurrence"]["ordinal"]
            .as_u64()
            .expect("the request occurrence ordinal")
    );
    let fsl_replay::contract_check::ContractSubject::Postcondition {
        clause,
        context,
        operation: (owner, operation),
    } = subject
    else {
        panic!("the provider can inspect the selected postcondition subject: {subject:?}");
    };
    assert_eq!(clause, claim.node());
    assert_eq!(context, owner);
    assert_eq!(operation, "setTo");
}
/// The FR-968-AC-3 contract counterexamples of `Wrong`.
#[derive(Clone, Copy, Debug)]
enum ContractRow {
    /// Obligation `preservation`, `violated` `Wrong`'s claim occurrence,
    /// `bound` `false`, one execution of `inc` from the pre-state
    /// `value = 1` to the post-state `value = 2`: FSpec FR-485 "Replay"
    /// reproduces it.
    Reproduces,
    /// `Reproduces` with the post-state `value = 1`: the `inc` post premise
    /// `Inc` (`self.value - pre(self.value) = 1`) fails on the recorded
    /// values, so the replay does not reproduce the violation.
    PremiseFails,
    /// `Reproduces` with `bound` `true`: a reader with no implementation
    /// engine cannot re-execute it.
    Bound,
}

/// The verdict a provider returns to refute `Wrong` with `row`'s FSpec
/// FR-485 `contract-counterexample` (FR-968 "Verdicts"): the counterexample
/// the linked contract arm reproduces for `Wrong` (one execution of `inc`
/// from `value = 1` to `value = 2`), with the post-state of
/// [`ContractRow::PremiseFails`] or the `bound` flag of [`ContractRow::Bound`]
/// changed as the row states.
fn contract_verdict(row: ContractRow) -> fsl_analyze::provider::ProviderVerdict {
    use fsl_analyze::contract_check::{check_contract, ContractOutcome, ContractRequest};
    use fsl_engine_kernel::contract_selection::select_contract;

    let document = crate::counter::document(false);
    let package =
        crate::counter::package(&document, &format!("{}{WRONG}", crate::counter::CONTRACT));
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let start = documents.start("start", &[("a", 0)]);
    let subject = crate::counter::subject(&package, &documents, vec![start], &["a"]);
    let clause = package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Wrong")
        .expect("the clause Wrong is checked");
    let claim = fsl_replay::OccurrenceKey::new(clause.identity().clone(), clause.claim().clone());
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let selected = select_contract(&package, &claim, exec.bounds(), exec.builder())
        .expect("bounded claim selection")
        .expect("the operation form is selected");
    let system =
        fsl_eval::simulation::model::ModelSystem::new(subject.simulation.clone(), &mut exec)
            .expect("the contract subject is admitted");
    let request = ContractRequest {
        package: Some(&package),
        input: None,
        claim: selected,
        subject: subject.simulation,
        abstract_subject: None,
        max_cases: None,
    };
    let outcome = check_contract(request, &mut exec, |request, candidate, wire, ctx| {
        fsl_replay::contract_check::replay_contract_counterexample(request, candidate, ctx).map(
            |result| {
                result.map(|reproduced| {
                    let selected = select_contract(&package, &claim, ctx.bounds(), ctx.builder())
                        .expect("the item claim fits the route")
                        .expect("the item claim selects its operation contract");
                    let target = fsl_replay::contract_check::contract_target_new(
                        selected,
                        Some(&package),
                        &system,
                        None,
                        ctx,
                    )
                    .expect("the typed provider target fits the route")
                    .expect("the operation contract has a document target");
                    let document = fsl_replay::contract_check::contract_target_document(
                        &target,
                        reproduced.counterexample(),
                        ctx,
                    )
                    .expect("the reproduced contract has a typed document");
                    (document, wire(reproduced.counterexample(), ctx))
                })
            },
        )
    })
    .expect("the direct contract check runs");
    let ContractOutcome::Refuted(document, _) = outcome else {
        panic!("the Wrong contract is refuted: {outcome:?}");
    };
    let mut document = *document;
    match row {
        ContractRow::Reproduces => {}
        ContractRow::PremiseFails => {
            // The post-state record of `a`: its first part and its entry in
            // the population `counters`.
            let post = document.executions[0]
                .post_state
                .as_mut()
                .expect("the contract execution has a post-state");
            let one = json!({"type": "integer", "value": "1"});
            post["fields"][0]["value"] = one.clone();
            post["fields"][1]["value"]["entries"][0]["value"]["fields"][0]["value"] = one;
        }
        ContractRow::Bound => document.bound = true,
    }
    fsl_analyze::provider::ProviderVerdict::RefutedContract {
        counterexample: Box::new(document),
    }
}

/// FR-968-AC-3: a provider's verdict on an `operation-contract` item settles
/// by FR-281's provider-arm rules and FR-968 "Verdicts": `proved` `trusted`,
/// `unknown` as `solver-inconclusive`, a `contract-counterexample` the
/// FSpec FR-485 replay reproduces as `refuted` with that counterexample, one
/// it does not reproduce as `replay-parity`, a `bound` one as
/// `replay-refused`, and an `assignments` counterexample as `replay-parity`,
/// none of the last three recording a counterexample.
#[trace("TC-2725", "FR-968-AC-3")]
#[test]
fn a_provider_contract_verdict_settles_after_replay() {
    use fsl_analyze::provider::ProviderVerdict;
    let settle = |name: &str, verdict: ProviderVerdict| {
        let ws = Workspace::new(name);
        let (provider, _, _) = contract_provider(verdict);
        let request = counter_request(
            &ws,
            WRONG,
            json!([{"claim": "Wrong", "backend": "fsl.test-contract"}]),
        );
        analyze_recording(&request, vec![provider]).0
    };
    let inconclusive = |document: &Value, cause: &str| {
        let item = &document["items"][0];
        assert_eq!(label(item), "inconclusive", "{item}");
        assert!(item["record"].to_string().contains(cause), "{item}");
        assert!(item.get("counterexample").is_none(), "{item}");
        assert!(
            document["counterexamples"]
                .as_array()
                .is_none_or(Vec::is_empty),
            "{document}"
        );
    };

    let proved = settle("contract-provider-proved", ProviderVerdict::Proved);
    let item = &proved["items"][0];
    assert_eq!(label(item), "proved", "{item}");
    assert_eq!(item["record"]["backend"], "fsl.test-contract", "{item}");
    assert_eq!(item["record"]["certification"], "trusted", "{item}");

    let unknown = settle("contract-provider-unknown", ProviderVerdict::Unknown);
    inconclusive(&unknown, "solver-inconclusive");

    let refuted = settle(
        "contract-provider-refuted",
        contract_verdict(ContractRow::Reproduces),
    );
    let item = &refuted["items"][0];
    assert_eq!(label(item), "refuted", "{item}");
    assert_eq!(item["record"]["backend"], "fsl.test-contract", "{item}");
    // FR-286: a refuted item carries its one `counterexample` member.
    let counterexample = &item["counterexample"];
    assert_eq!(
        counterexample["type"], "contract-counterexample",
        "{refuted}"
    );
    assert_eq!(counterexample["obligation"], "preservation", "{refuted}");
    assert_eq!(counterexample["bound"], false, "{refuted}");

    let parity = settle(
        "contract-provider-parity",
        contract_verdict(ContractRow::PremiseFails),
    );
    inconclusive(&parity, "replay-parity");

    let bound = settle(
        "contract-provider-bound",
        contract_verdict(ContractRow::Bound),
    );
    inconclusive(&bound, "replay-refused");

    let assignments = settle(
        "contract-provider-assignments",
        ProviderVerdict::Refuted {
            counterexample: vec![filament_exact::Value::Integer(0_i64.into())],
        },
    );
    inconclusive(&assignments, "replay-parity");
}

/// FR-968-AC-3: an assignments counterexample returned for a contract target
/// cannot be replayed as a contract counterexample, so it settles as
/// `replay-parity` without publishing a counterexample.
#[trace("TC-2725", "FR-968-AC-3")]
#[test]
fn a_provider_contract_assignments_counterexample_settles_replay_parity() {
    use fsl_analyze::provider::ProviderVerdict;

    let ws = Workspace::new("contract-provider-assignments-replay-parity");
    let (provider, _, _) = contract_provider(ProviderVerdict::Refuted {
        counterexample: vec![filament_exact::Value::Integer(0_i64.into())],
    });
    let request = set_to_request(
        &ws,
        KEEPS,
        json!([{"claim": "Keeps", "backend": "fsl.test-contract"}]),
    );
    let document = analyze_recording(&request, vec![provider]).0;
    let item = &document["items"][0];
    assert_eq!(label(item), "inconclusive", "{item}");
    assert!(
        item["record"].to_string().contains("replay-parity"),
        "{item}"
    );
    assert!(item.get("counterexample").is_none(), "{item}");
    assert!(
        document["counterexamples"]
            .as_array()
            .is_none_or(Vec::is_empty),
        "{document}"
    );
}

/// FR-962-AC-1 (`post` half): an unnamed `operation-contract` item for an
/// operation's `post` contract reaches the negotiator with exactly
/// `[contract-checker]`, names no backend, and never settles
/// `ambiguous-backend`.
#[trace("TC-2702", "FR-962-AC-1")]
#[test]
fn an_operation_post_item_reaches_negotiation_with_contract_checker() {
    let ws = Workspace::new("post-item-one-candidate");
    let request = set_to_request(&ws, KEEPS, json!([{"claim": "Keeps"}]));
    let (document, seen) = analyze_recording(&request, Vec::new());
    assert_eq!(
        seen,
        vec![vec!["contract-checker".to_owned()]],
        "{document}"
    );
    let item = &document["items"][0];
    assert!(item["request"].get("backend").is_none(), "{item}");
    assert_eq!(
        item["request"]["candidates"],
        json!({"type": "set", "backends": ["contract-checker"]}),
        "{item}"
    );
    assert!(
        !document.to_string().contains("ambiguous-backend"),
        "{document}"
    );
}

/// FR-489 and FR-940: a named `pre` clause resolves to its operation-contract
/// occurrence and reaches the contract checker through the source route.
#[trace("TC-2702", "FR-489-AC-2")]
#[test]
fn an_operation_pre_item_reaches_negotiation_with_contract_checker() {
    let ws = Workspace::new("pre-item-one-candidate");
    let body = "pre CanSet using v on M::Counter::setTo { true }\n";
    let request = set_to_request(&ws, body, json!([{"claim": "CanSet"}]));
    let (document, seen) = analyze_recording(&request, Vec::new());
    assert_eq!(
        seen,
        vec![vec!["contract-checker".to_owned()]],
        "{document}"
    );
    let item = &document["items"][0];
    assert!(item["request"].get("backend").is_none(), "{item}");
    assert_eq!(
        item["request"]["candidates"],
        json!({"type": "set", "backends": ["contract-checker"]}),
        "{item}"
    );
    assert!(
        !document.to_string().contains("unknown-claim"),
        "{document}"
    );
}

/// The bound that makes the Counter population, and so the extent of its
/// operation clauses, finite.
const BOUNDED_COUNTERS: &str = "bound CountersBound on M::counters [2]\n";

/// A `pre` or `post` clause over a bounded population reaches the negotiator
/// with `[contract-checker]` over a package as over its source, and the
/// package route writes the item the source route writes (FR-940-AC-37): the
/// same verdict, assurance, `settled_by`, basis, kind and extent
/// classification, the same backends asked in the same order, and the same
/// exit. An item naming `en-1` or an unknown backend, and an undecided tie,
/// are written as the source route writes them.
#[trace("TC-2702", "FR-962-AC-1", "FR-940-AC-37")]
#[test]
fn a_bounded_contract_check_item_over_a_package_equals_the_source_route_item() {
    let unit =
        crate::counter::unit_text(&format!("{}{BOUNDED_COUNTERS}", crate::counter::CONTRACT));
    let routes = |case: &str, item: Value| {
        let ws = Workspace::new(&format!("tied-item-bounded-package-{case}"));
        let program = crate::analyze_cli_support::request_over(
            &ws,
            &unit,
            &crate::counter::document(false),
            &[crate::analyze_cli_support::counter_snapshot(&[("a", 0)])],
            json!({"items": [item]}),
        );
        let request: Value =
            serde_json::from_slice(&std::fs::read(&program).expect("the request")).expect("JSON");
        let (members, _) = package_selection(&ws, &request["request"]);
        let package = ws.write(
            "analyze-package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        );
        (ws, program, package)
    };
    for name in ["CanInc", "Inc"] {
        for backend in [None, Some("contract-checker")] {
            let mut item = json!({"claim": name});
            if let Some(backend) = backend {
                item["backend"] = json!(backend);
            }
            let case = format!("{name}-{}", backend.unwrap_or("default"));
            let (_ws, program, package) = routes(&case, item);
            let (source, source_seen) = analyze_recording(&program, Vec::new());
            assert_eq!(
                source["items"][0]["request"]["extent"]["classification"], "bounded",
                "{source}"
            );
            let (answered, seen) = analyze_recording(&package, Vec::new());
            assert_eq!(
                seen,
                vec![vec!["contract-checker".to_owned()]],
                "{answered}"
            );
            assert_eq!(seen, source_seen, "{answered}");
            assert_eq!(answered["diagnostics"], source["diagnostics"], "{answered}");
            let (left, right) = (&source["items"][0], &answered["items"][0]);
            assert_eq!(answered["items"].as_array().map(Vec::len), Some(1));
            assert_eq!(right["record"]["result"], left["record"]["result"]);
            assert_eq!(
                right["record"]["certification"],
                left["record"]["certification"]
            );
            assert_eq!(right["record"]["settled_by"], left["record"]["settled_by"]);
            assert_eq!(right["record"]["basis"], left["record"]["basis"]);
            assert!(left.to_string().contains("operation-contract"), "{left}");
            assert_eq!(right["request"]["kind"], left["request"]["kind"], "{right}");
            assert_eq!(
                right["request"]["extent"]["classification"],
                left["request"]["extent"]["classification"],
                "{right}"
            );
            assert_eq!(right, left, "{answered}");
            let (source_run, package_run) = (analyze(&program), analyze(&package));
            assert_eq!(package_run.exit, source_run.exit, "{answered}");
        }
    }

    // EN-1 decides invariants alone, so naming it for either clause settles
    // as over the source, and no invariant check runs on the clause.
    for name in ["CanInc", "Inc"] {
        let named = json!({"claim": name, "backend": "en-1"});
        let (_ws, program, package) = routes(&format!("{name}-en-1"), named);
        let (source, package) = (analyze(&program), analyze(&package));
        assert_eq!(
            source.item(0)["record"]["diagnostic"]["cause"],
            "unsupported-requested-capability",
            "{}",
            source.document()
        );
        assert_eq!(package.item(0), source.item(0), "{}", package.document());
        assert_eq!(package.exit, source.exit, "{}", package.document());
    }

    let unknown = json!({"claim": "Inc", "backend": "fsl.absent"});
    let (_ws, program, package) = routes("unknown-backend", unknown);
    let (source, package) = (analyze(&program), analyze(&package));
    assert!(
        package.item(0).to_string().contains("unknown-backend"),
        "{}",
        package.document()
    );
    assert_eq!(package.item(0), source.item(0), "{}", package.document());
    assert_eq!(package.exit, source.exit, "{}", package.document());

    let (_ws, program, package) = routes("tied", json!({"claim": "Inc"}));
    let providers = || vec![contract_provider(fsl_analyze::provider::ProviderVerdict::Unknown).0];
    let (source, _) = analyze_recording(&program, providers());
    let (tied, seen) = analyze_recording(&package, providers());
    assert_eq!(
        seen,
        vec![vec![
            "contract-checker".to_owned(),
            "fsl.test-contract".to_owned()
        ]],
        "{tied}"
    );
    assert!(
        tied["items"][0].to_string().contains("ambiguous-backend"),
        "{tied}"
    );
    assert_eq!(tied["items"], source["items"], "{tied}");
}

/// How a provider misanswers the first of a two-item request (FR-968 "Result
/// admission"); the second item is answered correctly.
#[derive(Clone, Copy, Debug)]
enum Fault {
    /// An answer whose accounting index is not the item's local index.
    WrongIndex,
    /// Correct answers and one beyond the routed items.
    Extra,
    /// An answer naming another kind of the descriptor's registry.
    WrongKind,
    /// An answer naming a kind the descriptor does not advertise.
    UnadvertisedKind,
    /// An answer to the first item only.
    Short,
}

/// A provider `fsl.test-contract` that misanswers as `0` names and proves
/// every other item it answers.
#[derive(Debug)]
struct Misanswering(Fault);

impl fsl_analyze::provider::ExternalProvider for Misanswering {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        use filament_checked::model::capability::Capability;
        use fsl_analyze::provider::{ProviderAnswer, ProviderVerdict};
        let answer = |index: usize, kind: Capability| {
            ProviderAnswer::new(
                fsl_foundation::RequestIndex::new(index),
                kind,
                ProviderVerdict::Proved,
            )
            .expect("a test request index is an FR-331-safe count")
        };
        let items = request.items();
        let correct = |position: usize| {
            let item = &items[position];
            answer(item.index().get(), item.kind())
        };
        let first = &items[0];
        Ok(match self.0 {
            Fault::WrongIndex => std::iter::once(answer(first.index().get() + 7, first.kind()))
                .chain((1..items.len()).map(correct))
                .collect(),
            Fault::Extra => (0..items.len())
                .map(correct)
                .chain([answer(items.len(), Capability::OperationContract)])
                .collect(),
            Fault::WrongKind => {
                std::iter::once(answer(first.index().get(), Capability::ValueValidity))
                    .chain((1..items.len()).map(correct))
                    .collect()
            }
            Fault::UnadvertisedKind => std::iter::once(answer(
                first.index().get(),
                Capability::TemporalSatisfaction,
            ))
            .chain((1..items.len()).map(correct))
            .collect(),
            Fault::Short => vec![correct(0)],
        })
    }
}

/// FR-968-AC-5, FSpec FR-462-AC-4: FSL's settle loop settles a provider's
/// missing, misplaced, surplus and wrong-kind answers `failed` with the typed
/// `tool-failure`, never `inconclusive`, for a plugin registered `Process` and
/// for one registered `Linked`; a correctly answered second item keeps its
/// record, an unanswered one is `missing-terminal-record`, and surplus answers
/// make the whole request `unrouted-item`.
#[trace("TC-2725", "FR-968-AC-5", "FSpec-FR-462-AC-4", "FSpec-FR-305-AC-1")]
#[test]
fn a_misanswering_provider_settles_failed_with_the_typed_tool_failure() {
    use filament_checked::model::capability::Capability::OperationContract;
    let tool_failure = |defect: &str| json!({"kind": "tool-failure", "defect": defect});
    for (fault, first, second) in [
        (Fault::WrongIndex, Some("unrouted-item"), None),
        (Fault::Extra, Some("unrouted-item"), Some("unrouted-item")),
        (Fault::WrongKind, Some("unadvertised-kind"), None),
        (Fault::UnadvertisedKind, Some("unadvertised-kind"), None),
        (Fault::Short, None, Some("missing-terminal-record")),
    ] {
        for origin in [
            fsl_route::ProviderOrigin::Process,
            fsl_route::ProviderOrigin::Linked,
        ] {
            let ws = Workspace::new("misanswering-provider");
            let descriptor = fsl_route::descriptor_from_manifest(
                fsl_route::Candidate::new(fsl_foundation::BackendId::new("fsl.test-contract")),
                origin,
                fsl_route::ProviderParty::ThirdParty,
                [(
                    Some(capability_wire(OperationContract)),
                    Some(fsl_route::Mode::Unbounded.to_wire()),
                )],
                fsl_route::ManifestMembers {
                    domains: None,
                    fairness_kinds: None,
                    evidence_kinds: None,
                    memory_models: None,
                    reductions: None,
                },
            )
            .expect("a well-formed descriptor");
            let provider = fsl_analyze::analyze::Engine::external(
                descriptor,
                fsl_analyze::analyze::BackendTool::new("test-contract", "1").expect("a tool"),
                Box::new(Misanswering(fault)),
            )
            .expect("an operation-contract provider registers (FR-968)");
            let request = set_to_request(
                &ws,
                &format!("{KEEPS}post Holds using v on M::Counter::setTo {{ self.value = n }}\n"),
                json!([
                    {"claim": "Keeps", "backend": "fsl.test-contract"},
                    {"claim": "Holds", "backend": "fsl.test-contract"},
                ]),
            );
            let (document, _) = analyze_recording(&request, vec![provider]);
            for (position, defect) in [first, second].into_iter().enumerate() {
                let record = &document["items"][position]["record"];
                let context = format!("{fault:?} {origin:?} item {position}: {document}");
                match defect {
                    Some(defect) => {
                        assert_eq!(record["result"], "failed", "{context}");
                        assert_eq!(record["cause"], tool_failure(defect), "{context}");
                    }
                    None => {
                        assert_eq!(record["result"], "proved", "{context}");
                        assert_eq!(record["backend"], "fsl.test-contract", "{context}");
                    }
                }
            }
        }
    }
}
