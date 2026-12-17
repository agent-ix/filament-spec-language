// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Driver's actual before/after state, arguments and result.

use super::*;
fn implementation_document(
    system: &ModelSystem<'_>,
    request: &fsl_replay::contract_check::ContractReplayRequest<'_>,
    obligation: ContractObligation,
    pre: &fsl_eval::simulation::model::ModelSimState,
    post: Option<&fsl_eval::simulation::model::ModelSimState>,
) -> ContractCounterexampleDocument {
    use fsl_eval::simulation::model::ContractExecutionSource;
    use fsl_foundation::node_wire::WireNodeId;
    use fsl_replay::contract_check::{
        ConcreteContractExecutionDocument, ContractCounterexampleTag, ContractExecutionDocument,
        DocumentLocus,
    };
    use serde_json::json;

    let input = system.input();
    let selected = input
        .state_clauses
        .iter()
        .find(|clause| {
            &clause.identity == request.claim.node() && &clause.claim == request.claim.origin()
        })
        .unwrap();
    let (declaring, operation) = selected.operation.as_ref().unwrap();
    let (anchor, bound) = input
        .contract_operation(declaring, operation)
        .unwrap()
        .unwrap();
    assert!(bound);
    let context = system.declaration_key_of_type(&selected.context).unwrap();
    let [receiver]: [_; 1] = system.objects_of(pre).unwrap().try_into().unwrap();
    let parts = system
        .contract_execution(ContractExecutionSource {
            context: &context,
            receiver: Some(&receiver),
            pre_state: pre.state(),
            post_state: post.map(|state| state.state()),
            arguments: Vec::new(),
            result: None,
            abstract_arguments: None,
            reads: &[],
        })
        .unwrap();

    ContractCounterexampleDocument {
        kind: ContractCounterexampleTag::ContractCounterexample,
        obligation,
        violated: DocumentLocus::new(request.claim.node(), request.claim.origin()),
        bound: true,
        executions: vec![ContractExecutionDocument {
            operation: Some(WireNodeId(anchor)),
            context_object: parts.context_object,
            pre_state: parts.pre_state,
            arguments: parts
                .arguments
                .into_iter()
                .map(
                    |(parameter, value)| fsl_replay::contract_check::DocumentArgument {
                        parameter,
                        value,
                    },
                )
                .collect(),
            result: parts.result,
            post_state: parts.post_state,
            concrete: Some(Box::new(ConcreteContractExecutionDocument {
                receiver: Some(json!({"type":"integer","value":version(pre.state()).to_string()})),
                pre_state: json!({"type":"integer","value":version(pre.state()).to_string()}),
                arguments: Vec::new(),
                result: None,
                post_state: post.map(
                    |state| json!({"type":"integer","value":version(state.state()).to_string()}),
                ),
            })),
            abstract_arguments: None,
        }],
    }
}

fn implementation_invariant_document(
    system: &ModelSystem<'_>,
    request: &fsl_replay::contract_check::ContractReplayRequest<'_>,
    pre: &fsl_eval::simulation::model::ModelSimState,
    post: &fsl_eval::simulation::model::ModelSimState,
) -> ContractCounterexampleDocument {
    use fsl_eval::simulation::model::ContractExecutionSource;
    use fsl_foundation::node_wire::WireNodeId;
    use fsl_replay::contract_check::{
        ConcreteContractExecutionDocument, ContractCounterexampleTag, ContractExecutionDocument,
        DocumentLocus,
    };
    use serde_json::json;

    let input = system.input();
    let selected = input
        .state_clauses
        .iter()
        .find(|clause| {
            &clause.identity == request.claim.node() && &clause.claim == request.claim.origin()
        })
        .unwrap();
    let context = system.declaration_key_of_type(&selected.context).unwrap();
    let (_, _, anchor) = system
        .context_operations(selected.context.clone())
        .into_iter()
        .find_map(|(declaring, operation)| {
            input
                .contract_operation(&declaring, &operation)
                .unwrap()
                .filter(|(_, bound)| *bound)
                .map(|(anchor, _)| (declaring, operation, anchor))
        })
        .expect("the invariant context has a bound operation");
    let [receiver]: [_; 1] = system.objects_of(pre).unwrap().try_into().unwrap();
    let parts = system
        .contract_execution(ContractExecutionSource {
            context: &context,
            receiver: Some(&receiver),
            pre_state: pre.state(),
            post_state: Some(post.state()),
            arguments: Vec::new(),
            result: None,
            abstract_arguments: None,
            reads: &[],
        })
        .unwrap();
    let concrete = |state: &fsl_eval::simulation::model::ModelSimState| json!({"type":"integer","value":version(state.state()).to_string()});
    ContractCounterexampleDocument {
        kind: ContractCounterexampleTag::ContractCounterexample,
        obligation: ContractObligation::Preservation,
        violated: DocumentLocus::new(request.claim.node(), request.claim.origin()),
        bound: true,
        executions: vec![ContractExecutionDocument {
            operation: Some(WireNodeId(anchor)),
            context_object: parts.context_object,
            pre_state: parts.pre_state,
            arguments: parts
                .arguments
                .into_iter()
                .map(
                    |(parameter, value)| fsl_replay::contract_check::DocumentArgument {
                        parameter,
                        value,
                    },
                )
                .collect(),
            result: parts.result,
            post_state: parts.post_state,
            concrete: Some(Box::new(ConcreteContractExecutionDocument {
                receiver: Some(concrete(pre)),
                pre_state: concrete(pre),
                arguments: Vec::new(),
                result: None,
                post_state: Some(concrete(post)),
            })),
            abstract_arguments: None,
        }],
    }
}

#[test]
#[trace("FR-940-AC-34")]
fn implementation_replay_checks_bound_invariant_preservation_on_both_routes() {
    use fsl_foundation::node_wire::WireNodeId;
    use fsl_replay::contract_check::{
        read_implementation_contract, DriverContractReplay, ImplementationContractRefusal,
    };
    use serde_json::json;

    const INVARIANT: &str =
        "pre Enabled using v on Config::ConfigVersion::attemptUpdate { self.versionNumber > 0 }\n\
         invariant BelowTwo using v on Config::ConfigVersion at current { self.versionNumber < 2 }\n";
    let world = bound_world(&format!("{INVARIANT}{}", relation(true)));
    let claim = clause(&world, "BelowTwo");
    let subject = world.subject(&["a"], UNLIMITED).simulation;
    let system = ModelSystem::new(subject.clone()).unwrap();
    let states: Vec<_> = system
        .declared_states()
        .unwrap()
        .map(Result::unwrap)
        .filter(|state| system.objects_of(state).unwrap().len() == 1)
        .collect();
    let state = |value| {
        states
            .iter()
            .find(|state| version(state.state()) == value)
            .unwrap()
    };
    let request = replay_request(
        &fsl_replay::checked_subject(&subject, Vec::new()).unwrap(),
        &claim,
    );
    let broken = implementation_invariant_document(&system, &request, state(1), state(2));
    let kept = implementation_invariant_document(&system, &request, state(1), state(1));
    let already_broken = implementation_invariant_document(&system, &request, state(2), state(2));
    let false_precondition =
        implementation_invariant_document(&system, &request, state(0), state(2));
    on_both_routes(&world, &request, |request| {
        let read = |document: &ContractCounterexampleDocument| {
            read_implementation_contract(
                request,
                DriverContractReplay::from_authenticated_execution(document.clone()),
                &Cancel::new(),
            )
        };
        assert!(matches!(
            read(&broken).unwrap(),
            ReadDocument::Reproduced(_)
        ));
        let read_record = |document: &ContractCounterexampleDocument| {
            let mut output = fsl_foundation::budget::OutputAdmission::new(
                fsl_foundation::budget::OutputAdmissionLimits {
                    work_units: u64::MAX,
                    output_bytes: u64::MAX,
                },
            );
            fsl_engine_arms::contract_check::read_contract_record(
                request,
                None,
                document,
                std::num::NonZeroU64::new(10).unwrap(),
                &Cancel::new(),
                &mut output,
            )
        };
        let report = read_record(&broken)
            .expect("linked invariant preservation uses the implementation reader");
        assert!(matches!(
            report.outcome(),
            Ok(fsl_engine_arms::contract_check::ContractOutcome::Refuted(
                ..
            ))
        ));
        let mut err = broken.clone();
        err.executions[0].concrete.as_mut().unwrap().result = Some(json!({"Err": 1}));
        assert!(matches!(read(&err).unwrap(), ReadDocument::Reproduced(_)));
        assert!(matches!(
            read(&kept).unwrap(),
            ReadDocument::NotReproduced(_)
        ));
        assert!(matches!(
            read(&already_broken).unwrap(),
            ReadDocument::NotReproduced(_)
        ));
        assert!(matches!(
            read(&false_precondition).unwrap(),
            ReadDocument::NotReproduced(_)
        ));

        let foreign_model = crate::graph_world::Model {
            package: "test/foreign",
            alias: "Foreign",
            object: "ForeignContext",
            population: "foreign_contexts",
            symmetric: false,
            fields: vec![crate::graph_world::Field {
                name: "versionNumber",
                range: Some((0, 3)),
            }],
            operations: vec![crate::graph_world::Operation {
                name: "mutate",
                modifies: &["versionNumber"],
            }],
        };
        let foreign_world = World::with_profiles(
            foreign_model,
            "profile m = \"filament.model.complete/v1\";\n",
            "post ForeignPost using v on Foreign::ForeignContext::mutate { self.versionNumber > 0 }\n\
             abstraction ForeignBinding using v {\n\
             type Foreign::ForeignContext to \"foreign::Context\" { versionNumber to \"value\"; };\n\
             population Foreign::foreign_contexts to \"foreign::contexts\";\n\
             operation Foreign::ForeignContext::mutate to \"foreign::mutate\" receiver \"self\" ();\n\
             }\n",
            &[&[("a", &[("versionNumber", 0)])]],
        );
        let foreign_subject = foreign_world.subject(&["a"], UNLIMITED).simulation;
        let foreign_system = ModelSystem::new(foreign_subject).unwrap();
        let foreign_clause = clause(&foreign_world, "ForeignPost");
        let foreign_checked_clause = foreign_system
            .input()
            .state_clauses
            .iter()
            .find(|entry| entry.identity == *foreign_clause.node())
            .unwrap();
        let (declaring, operation) = foreign_checked_clause.operation.as_ref().unwrap();
        let (foreign_anchor, bound) = foreign_system
            .input()
            .contract_operation(declaring, operation)
            .unwrap()
            .unwrap();
        assert!(bound);
        let mut foreign = broken.clone();
        foreign.executions[0].operation = Some(WireNodeId(foreign_anchor));
        assert!(matches!(
            read(&foreign),
            Err(ImplementationContractRefusal::Member(ref member)) if member == "operation"
        ));
        assert!(matches!(
            read_record(&foreign).unwrap().outcome(),
            Ok(fsl_engine_arms::contract_check::ContractOutcome::ReplayParity)
        ));
        let mut missing_post = broken.clone();
        missing_post.executions[0].post_state = None;
        assert!(matches!(
            read(&missing_post),
            Err(ImplementationContractRefusal::Member(member)) if member == "post_state"
        ));
        let mut initial_state = broken.clone();
        initial_state.obligation = ContractObligation::InitialState;
        assert!(matches!(
            read(&initial_state).unwrap(),
            ReadDocument::ReplayRefused
        ));
        assert!(matches!(
            read_record(&initial_state).unwrap().outcome(),
            Ok(fsl_engine_arms::contract_check::ContractOutcome::ReplayRefused)
        ));
    });

    let unbound_world = bound_world(INVARIANT);
    let unbound_claim = clause(&unbound_world, "BelowTwo");
    let unbound_subject = unbound_world.subject(&["a"], UNLIMITED).simulation;
    let unbound_request = replay_request(
        &fsl_replay::checked_subject(&unbound_subject, Vec::new()).unwrap(),
        &unbound_claim,
    );
    on_both_routes(&unbound_world, &unbound_request, |request| {
        let result = read_implementation_contract(
            request,
            DriverContractReplay::from_authenticated_execution(broken.clone()),
            &Cancel::new(),
        );
        assert!(
            matches!(
                result,
                Err(ImplementationContractRefusal::Member(ref member)) if member == "operation"
            ),
            "unbound operation refusal: {result:?}"
        );
    });
}

fn on_both_routes(
    world: &World,
    request: &fsl_replay::contract_check::ContractReplayRequest<'_>,
    mut check: impl FnMut(&fsl_replay::contract_check::ContractReplayRequest<'_>),
) {
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .unwrap();
    let limits = fsl_package::V2ReadLimits::fixture();
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &world.documents.packages,
        limits,
    )
    .unwrap();
    let mut preparation = limits.native_join_budget();
    let identities = fsl_package::identity_rows(&emission, &admitted, &mut preparation).unwrap();
    let equality = fsl_package::equality_witness(&emission, &admitted, &mut preparation).unwrap();
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut preparation,
        )
        .unwrap();
    let owner = fsl_eval::simulation::model::PackageModelInput::of(
        &bare,
        &world.documents.packages,
        Default::default(),
    )
    .unwrap();
    for package in [
        request.subject.package,
        fsl_replay::SubjectPackage::Package(&owner),
    ] {
        let mut request = replay_request(&request.subject, &request.claim);
        request.subject.package = package;
        check(&request);
    }
}

#[derive(Debug)]
enum LinkedContractResult {
    Refuted(serde_json::Value),
    Proved(Vec<OccurrenceKey>),
    Disposition {
        kind: &'static str,
        diagnostic: Option<serde_json::Value>,
    },
}

#[derive(Debug)]
struct LinkedContractStage {
    result: LinkedContractResult,
    calls: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    package_route: bool,
    mutation: Option<&'static str>,
}

impl fsl_analyze::analyze::LinkedResultProvider for LinkedContractStage {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<serde_json::Value, fsl_replay::ToolFailure> {
        use serde_json::json;
        use std::sync::atomic::Ordering;

        self.calls.fetch_add(1, Ordering::Relaxed);
        let [item] = request.items() else {
            panic!("one linked item in this batch")
        };
        let [fsl_analyze::provider::ProviderTarget::Contract(claim)] = request.targets() else {
            panic!("the linked item must carry the selected contract claim")
        };
        assert!(claim.bound());
        assert_eq!(claim.claim(), item.occurrence());
        assert_eq!(item.index(), RequestIndex::new(0));
        if self.package_route {
            let refusal = request
                .bound_item(0)
                .expect("the package request retains a selected FR-307 item")
                .expect_err("the package route must not invent an FR-307 binding");
            assert_eq!(
                refusal,
                &fsl_analyze::provider::ProviderBoundItemRefusal::AdmittedPackageBindingUnavailable {
                    item: claim.claim().clone(),
                },
                "the admitted-package route names the exact unavailable claim"
            );
        } else if matches!(
            claim.subject(),
            fsl_replay::contract_check::ContractSubject::Invariant { .. }
        ) && request.checked_package().is_some()
        {
            let bound = request
                .bound_item(0)
                .expect("the source request retains the FR-307 result")
                .expect("the bound invariant's model operations export");
            let fsl_analyze::provider::ProviderBoundItem::InvariantOperations(links) = bound else {
                panic!("invariants expose their ordered FR-307 operation links");
            };
            assert!(!links.is_empty(), "the fixture context has an operation");
            assert!(links
                .iter()
                .all(|link| link.bound.item == item.occurrence().clone()));
            let context = request
                .model_context(0)
                .expect("the invariant request retains its model context")
                .expect("the selected package admits its model context");
            assert!(std::ptr::eq(
                context.replay_request(),
                request
                    .contract_replay_request(0)
                    .expect("the same replay request is exposed directly")
            ));
            assert_eq!(context.operations().len(), links.len());
            assert!(!context.receiver_state().is_null());
            assert!(!context.state_shape().types.is_empty());
            assert!(context
                .operations()
                .iter()
                .all(|operation| !operation.parameters.is_empty()));
        } else if claim.bound() {
            let bound = request
                .bound_item(0)
                .expect("the source request retains the FR-307 result")
                .expect("the selected contract item's bindings export");
            let fsl_analyze::provider::ProviderBoundItem::Bound(bound) = bound else {
                panic!("non-invariant contract items expose their direct FR-307 binding");
            };
            assert_eq!(bound.item, item.occurrence().clone());
        }
        let backend = request.backend().as_str();
        let (mut dispositions, results, counterexamples, mut accounting) = match &self.result {
            LinkedContractResult::Refuted(body) => (
                vec![json!({"request_index":0,"disposition":"supported"})],
                vec![
                    json!({"request_index":0,"backend":backend,"kind":"operation-contract",
                       "result":"refuted","counterexample":0}),
                ],
                vec![json!({"request_index":0,"backend":backend,"counterexample":body})],
                vec![json!({"request_index":0,"settled_by":"result",
                    "tool":{"name":"contract-fixture","version":"1"}})],
            ),
            LinkedContractResult::Proved(premises) => {
                let graph =
                    fsl_replay::WireGraph::read_package_bytes(request.package().bytes()).unwrap();
                let dependency = request
                    .dependencies()
                    .iter()
                    .find(|dependency| dependency.identity == "test/config");
                let model_bytes = dependency
                    .map(|dependency| dependency.package.as_slice())
                    .unwrap_or_else(|| request.package().bytes());
                let model_document: serde_json::Value =
                    serde_json::from_slice(model_bytes).unwrap();
                let model_node = model_document["semantic_graph"]["nodes"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|node| {
                        node["owner"]["identity"] == "test/config"
                            && node["owner"]["node"] == "ix://test/config/ConfigVersion"
                    })
                    .expect("the model package retains its declaring type");
                let model_id: filament_contract_model::CheckedNodeId =
                    serde_json::from_value(model_node["node_id"].clone()).unwrap();
                let dependency_graph =
                    fsl_replay::WireGraph::read_package_bytes(model_bytes).unwrap();
                let model_key = dependency_graph.key(&model_id).unwrap();
                let occurrence = model_node["occurrences"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|occurrence| occurrence["role"] == "declaration")
                    .or_else(|| model_node["occurrences"].as_array().unwrap().first())
                    .expect("the selected model type has a package occurrence");
                let range = json!({"kind":"effective-range", "locus": {
                    "node": dependency_graph.wire_value(&model_key).unwrap(),
                    "occurrence": occurrence,
                    "members": ["versionNumber"]
                }, "lower":"0", "upper":"3"});
                let mut premise_scope = premises.iter().map(|premise| {
                    let locus = json!({"node": graph.wire_value(premise.node()).unwrap(), "occurrence": {
                        "role": premise.origin().role().as_str(), "ordinal": premise.origin().ordinal()
                    }});
                    json!({"kind":"authored-precondition","locus":locus})
                }).collect::<Vec<_>>();
                premise_scope.sort_by_cached_key(|entry| entry["locus"].to_string());
                let mut scope = vec![range];
                scope.extend(premise_scope);
                (
                    vec![json!({"request_index":0,"disposition":"supported"})],
                    vec![
                        json!({"request_index":0,"backend":backend,"kind":"operation-contract",
                            "result":"proved","basis":{"type":"bounded-proof","checks":3},
                            "certification":"uncertified",
                            "scope":scope
                        }),
                    ],
                    Vec::new(),
                    vec![json!({"request_index":0,"settled_by":"result",
                        "tool":{"name":"contract-fixture","version":"1"}})],
                )
            }
            LinkedContractResult::Disposition { kind, diagnostic } => {
                let mut disposition = json!({"request_index":0,"disposition":kind});
                if let Some(diagnostic) = diagnostic {
                    disposition["diagnostic"] = diagnostic.clone();
                }
                (
                    vec![disposition],
                    Vec::new(),
                    Vec::new(),
                    vec![json!({"request_index":0,"settled_by":"disposition"})],
                )
            }
        };
        match self.mutation {
            Some("duplicate-disposition") => dispositions.push(dispositions[0].clone()),
            Some("missing-disposition") => dispositions.clear(),
            Some("mismatched-accounting") => {
                accounting[0]["settled_by"] = json!("result");
                accounting[0]["tool"] = json!({"name":"contract-fixture","version":"1"});
            }
            Some("missing-accounting") => accounting.clear(),
            None => {}
            Some(other) => panic!("unknown linked-stage mutation {other}"),
        }
        Ok(json!({
            "contract_version":"filament.backend-provider/v1",
            "capability_vocabulary":"filament.capability-kind/v1",
            "dispositions":dispositions, "artifacts":[],
            "results":results,
            "counterexamples":counterexamples,
            "accounting":accounting
        }))
    }
}

#[test]
#[trace("FSpec-FR-485-AC-13")]
fn prove_linked_bound_contract_settles_the_indexed_execution_on_source_and_package() {
    use fsl_analyze::analyze::document::{
        resolve_items, settle_prove_run, with_admitted_package_prove, AnalyzeRun, ItemSelection,
        PackageRun, SubjectSelection,
    };
    use fsl_analyze::analyze::{AnalyzeLimits, BackendTool, DeadlineSupply, Engine};
    use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, ProviderParty};
    use serde_json::json;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    let world = bound_world(&format!(
        "{}bound History on Config::config_history [1]\n\
          pre CanAdvance using v on Config::ConfigVersion::attemptUpdate {{ self.versionNumber >= 0 }}\n\
          pre BelowLimit using v on Config::ConfigVersion::attemptUpdate {{ self.versionNumber < 3 }}\n",
        relation(true)
    ));
    let claim = clause(&world, "Advance");
    let mut premises = vec![clause(&world, "CanAdvance"), clause(&world, "BelowLimit")];
    let subject = world.subject(&["a"], UNLIMITED).simulation;
    let system = ModelSystem::new(subject.clone()).unwrap();
    let states: Vec<_> = system
        .declared_states()
        .unwrap()
        .map(Result::unwrap)
        .filter(|state| system.objects_of(state).unwrap().len() == 1)
        .collect();
    let state = |value| {
        states
            .iter()
            .find(|state| version(state.state()) == value)
            .unwrap()
    };
    let replay = replay_request(
        &fsl_replay::checked_subject(&subject, Vec::new()).unwrap(),
        &claim,
    );
    let counterexample = |post| {
        serde_json::to_value(implementation_document(
            &system,
            &replay,
            ContractObligation::Postcondition,
            state(0),
            Some(state(post)),
        ))
        .unwrap()
    };
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .unwrap();
    let bytes = emission.package().bytes();
    let wire_graph = fsl_replay::WireGraph::read_package_bytes(bytes).unwrap();
    premises
        .sort_by_cached_key(|premise| wire_graph.wire_value(premise.node()).unwrap().to_string());
    let read_limits = fsl_package::V2ReadLimits::fixture();
    let admitted =
        fsl_package::admit_checked_package(bytes, world.packages(), read_limits).unwrap();
    let mut budget = read_limits.native_join_budget();
    let identities = fsl_package::identity_rows(&emission, &admitted, &mut budget).unwrap();
    let equality = fsl_package::equality_witness(&emission, &admitted, &mut budget).unwrap();
    let identity_bytes = identities.to_bytes(&admitted).unwrap();
    let equality_bytes = equality.to_bytes(&admitted).unwrap();
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .unwrap();
    let catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let descriptor = BackendDescriptor::new(
        Candidate::new(fsl_foundation::BackendId::new("kani")),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [(Capability::OperationContract, Mode::Bounded)],
        Some(std::collections::BTreeSet::from([
            fsl_foundation::bound::DomainKind::Integer,
            fsl_foundation::bound::DomainKind::Population,
        ])),
        None,
    )
    .unwrap()
    .with_options([
        ("crate".to_owned(), String::new()),
        ("toolchain".to_owned(), String::new()),
    ]);
    let selections = [
        ItemSelection {
            claim: Some("Missing".to_owned()),
            required: Some(false),
            ..Default::default()
        },
        ItemSelection {
            claim: Some("Advance".to_owned()),
            kind: Some("operation-contract".to_owned()),
            backend: Some("kani".to_owned()),
            options: Some(std::collections::BTreeMap::from([
                (
                    "crate".to_owned(),
                    format!("{}/Cargo.toml", env!("CARGO_MANIFEST_DIR")),
                ),
                ("toolchain".to_owned(), "/fixture/cargo-kani".to_owned()),
            ])),
            ..Default::default()
        },
    ];
    for package_route in [false, true] {
        let mut unbound = counterexample(2);
        unbound["bound"] = json!(false);
        for (stage_result, result, cause, scope_difference, disposition, diagnostic, mutation) in [
            (
                LinkedContractResult::Refuted(counterexample(2)),
                "refuted",
                None,
                None,
                "result",
                None,
                None,
            ),
            (
                LinkedContractResult::Refuted(counterexample(1)),
                "inconclusive",
                Some("replay-parity"),
                None,
                "result",
                None,
                None,
            ),
            (
                LinkedContractResult::Refuted(unbound),
                "inconclusive",
                Some("replay-refused"),
                None,
                "result",
                None,
                None,
            ),
            (
                LinkedContractResult::Proved(premises.clone()),
                "proved",
                None,
                None,
                "result",
                None,
                None,
            ),
            (
                LinkedContractResult::Proved(vec![premises[0].clone()]),
                "failed",
                None,
                Some("/scope/2"),
                "result",
                None,
                None,
            ),
            (
                LinkedContractResult::Proved(vec![premises[1].clone()]),
                "failed",
                None,
                Some("/scope/1"),
                "result",
                None,
                None,
            ),
            (
                LinkedContractResult::Proved(vec![claim.clone()]),
                "failed",
                None,
                Some("/scope/1"),
                "result",
                None,
                None,
            ),
            (
                LinkedContractResult::Disposition {
                    kind: "requires-bound",
                    diagnostic: None,
                },
                "unsupported",
                Some("requires-bound"),
                None,
                "disposition",
                Some(("requires_bound", "requires-bound")),
                None,
            ),
            (
                LinkedContractResult::Disposition {
                    kind: "unsupported",
                    diagnostic: Some(json!({
                        "code":"unsupported_construct",
                        "cause":"not-yet-implemented",
                        "detail":{"feature":"linked-contract-fixture"}
                    })),
                },
                "unsupported",
                Some("not-yet-implemented"),
                None,
                "disposition",
                Some(("unsupported_construct", "not-yet-implemented")),
                None,
            ),
            (
                LinkedContractResult::Disposition {
                    kind: "invalid-request",
                    diagnostic: Some(json!({
                        "code":"invalid_capability",
                        "cause":"inapplicable-kind",
                        "detail":{"kind":"operation-contract"}
                    })),
                },
                "invalid-request",
                Some("inapplicable-kind"),
                None,
                "disposition",
                Some(("invalid_capability", "inapplicable-kind")),
                None,
            ),
            (
                LinkedContractResult::Disposition {
                    kind: "unsupported",
                    diagnostic: Some(json!({
                        "code":"unsupported_construct",
                        "cause":"not-yet-implemented",
                        "detail":{"feature":"linked-contract-fixture"}
                    })),
                },
                "failed",
                None,
                None,
                "disposition",
                None,
                Some("duplicate-disposition"),
            ),
            (
                LinkedContractResult::Disposition {
                    kind: "unsupported",
                    diagnostic: Some(json!({
                        "code":"unsupported_construct",
                        "cause":"not-yet-implemented",
                        "detail":{"feature":"linked-contract-fixture"}
                    })),
                },
                "failed",
                None,
                None,
                "disposition",
                None,
                Some("missing-disposition"),
            ),
            (
                LinkedContractResult::Disposition {
                    kind: "unsupported",
                    diagnostic: Some(json!({
                        "code":"unsupported_construct",
                        "cause":"not-yet-implemented",
                        "detail":{"feature":"linked-contract-fixture"}
                    })),
                },
                "failed",
                None,
                None,
                "disposition",
                None,
                Some("mismatched-accounting"),
            ),
            (
                LinkedContractResult::Disposition {
                    kind: "unsupported",
                    diagnostic: Some(json!({
                        "code":"unsupported_construct",
                        "cause":"not-yet-implemented",
                        "detail":{"feature":"linked-contract-fixture"}
                    })),
                },
                "failed",
                None,
                None,
                "disposition",
                None,
                Some("missing-accounting"),
            ),
        ] {
            let calls = Arc::new(AtomicUsize::new(0));
            let mut engines = Engines::fsl().unwrap();
            engines
                .with(
                    Engine::linked_results(
                        descriptor.clone(),
                        BackendTool::new("contract-fixture", "1").unwrap(),
                        Box::new(LinkedContractStage {
                            result: stage_result,
                            calls: Arc::clone(&calls),
                            package_route,
                            mutation,
                        }),
                    )
                    .unwrap(),
                )
                .unwrap();
            let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
            let binding = world.binding(&["a"]);
            let subject = SubjectSelection::default();
            let cancel = Cancel::new();
            let negotiate = crate::analyze_cli_support::Fr290;
            let run = if package_route {
                with_admitted_package_prove(
                    PackageRun {
                        package: &bare,
                        package_bytes: bytes,
                        supply: fsl_replay::HandoffSupply {
                            dependencies: &[],
                            identities: &identity_bytes,
                            equality: Some(&equality_bytes),
                            definition_catalog: &catalog,
                        },
                        subject,
                        binding,
                        items: Some(&selections),
                        engines: &engines,
                        limits,
                        budget: read_limits.native_join_budget(),
                        certification: Default::default(),
                        invocation: None,
                        source_observation: None,
                    },
                    &negotiate,
                    &cancel,
                    |admitted| admitted.execute().map(|(_, settled)| settled),
                )
                .unwrap()
                .unwrap()
            } else {
                let mut registry = fsl_route::Registry::new();
                for registration in engines.registrations() {
                    registry.register(registration.clone()).unwrap();
                }
                let items = resolve_items(
                    &world.package,
                    &subject,
                    Some(&selections),
                    &registry,
                    &[world.package.checker_record().source().clone()],
                    &binding,
                    &limits,
                );
                settle_prove_run(
                    AnalyzeRun {
                        package: &world.package,
                        binding,
                        provision: world.source_provision(),
                        items,
                        engines: &engines,
                        limits,
                        certification: Default::default(),
                        invocation: None,
                        source_observation: None,
                        selections: &selections,
                    },
                    &negotiate,
                    &cancel,
                )
                .unwrap()
            };
            assert_eq!(
                calls.load(Ordering::Relaxed),
                1,
                "one implementation stage invocation for package={package_route}: {}",
                run.document
            );
            let item = &run.items[1];
            assert_eq!(item["request_index"], 1, "{package_route} {item}");
            assert_eq!(
                item["accounting"]["request_index"], 1,
                "{package_route} {item}"
            );
            if let Some(mutation) = mutation {
                assert_eq!(item["result"], result, "{package_route} {item}");
                let defect = match mutation {
                    "duplicate-disposition" => "unrouted-item",
                    "missing-disposition" => "missing-terminal-record",
                    "missing-accounting" => "missing-terminal-record",
                    "mismatched-accounting" => "malformed-body",
                    _ => unreachable!("the mutation is from the focused table"),
                };
                assert_eq!(
                    item["record"]["cause"],
                    json!({"kind":"tool-failure","defect":defect}),
                    "invalid disposition/accounting association is a typed protocol failure: {item}"
                );
                assert!(run.counterexamples.is_empty(), "{item}");
                continue;
            }
            if disposition == "disposition" {
                assert!(item.get("result").is_none(), "{package_route} {item}");
                if result == "invalid-request" {
                    assert_eq!(item["category"], "refusal", "{package_route} {item}");
                    assert!(item["record"].get("result").is_none(), "{item}");
                } else {
                    assert_eq!(item["record"]["result"], result, "{package_route} {item}");
                }
            } else {
                assert_eq!(item["result"], result, "{package_route} {item}");
            }
            assert_eq!(item["accounting"]["settled_by"], disposition, "{item}");
            assert_eq!(item["record"]["settled_by"], disposition, "{item}");
            if let Some((code, expected_cause)) = diagnostic {
                assert_eq!(item["record"]["diagnostic"]["code"], code, "{item}");
                assert_eq!(
                    item["record"]["diagnostic"]["cause"], expected_cause,
                    "{item}"
                );
                assert!(item["accounting"].get("tool").is_none(), "{item}");
                assert!(item.get("counterexample").is_none(), "{item}");
                assert!(run.counterexamples.is_empty(), "{item}");
                if expected_cause == "not-yet-implemented" {
                    assert_eq!(
                        item["record"]["diagnostic"]["detail"]["feature"],
                        "linked-contract-fixture",
                        "the typed provider diagnostic detail survives settlement: {item}"
                    );
                } else if expected_cause == "inapplicable-kind" {
                    assert_eq!(
                        item["record"]["diagnostic"]["detail"]["kind"], "operation-contract",
                        "the invalid-request diagnostic detail survives settlement: {item}"
                    );
                }
                continue;
            }
            if result == "refuted" {
                let [counterexample] = run.counterexamples.as_slice() else {
                    panic!("the routed item owns the reproduced counterexample");
                };
                assert_eq!(counterexample.request_index, RequestIndex::new(1));
                assert_eq!(counterexample.backend.as_str(), "kani");
                let wire = counterexample.wire.as_ref().unwrap();
                assert_eq!(wire["bound"], json!(true));
                assert_eq!(
                    wire["executions"][0]["concrete"]["post_state"],
                    json!({"type":"integer","value":"2"})
                );
                assert_eq!(
                    item["counterexample"]["executions"][0]["concrete"],
                    wire["executions"][0]["concrete"]
                );
                assert_eq!(item["counterexample"]["violated"], item["request"]["claim"]);
            } else {
                if let Some(cause) = cause {
                    assert_eq!(item["record"]["cause"]["kind"], cause, "{item}");
                } else if result == "proved" {
                    let scope = item["record"]["scope"].as_array().unwrap();
                    assert_eq!(scope.len(), 3, "{item}");
                    assert_eq!(scope[0]["kind"], "effective-range", "{item}");
                    assert_eq!(scope[0]["locus"]["members"], json!(["versionNumber"]));
                    assert!(scope[1..]
                        .iter()
                        .all(|entry| entry["kind"] == "authored-precondition"));
                } else {
                    let wire = run.document.to_string();
                    assert!(
                        wire.contains("invalid-value") && wire.contains(scope_difference.unwrap()),
                        "{wire}"
                    );
                }
                assert!(run.counterexamples.is_empty());
                assert!(item.get("counterexample").is_none());
            }
        }
    }
}

#[test]
#[trace("FSpec-FR-485-AC-13", "FSpec-FR-485-AC-18")]
fn prove_linked_bound_reader_funds_the_actual_post_state_on_both_routes() {
    use fsl_engine_arms::contract_check::{read_contract_record, ContractOutcome, ContractRefusal};
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_replay::contract_check::{
        read_implementation_contract, DriverContractReplay, ImplementationContractRefusal,
    };

    let world = bound_world(&relation(true));
    let selected = clause(&world, "Advance");
    let subject = world.subject(&["a"], UNLIMITED).simulation;
    let system = ModelSystem::new(subject.clone()).unwrap();
    let states: Vec<_> = system
        .declared_states()
        .unwrap()
        .map(Result::unwrap)
        .filter(|state| system.objects_of(state).unwrap().len() == 1)
        .collect();
    let state = |value| {
        states
            .iter()
            .find(|state| version(state.state()) == value)
            .unwrap()
    };
    let request = replay_request(
        &fsl_replay::checked_subject(&subject, Vec::new()).unwrap(),
        &selected,
    );
    let violating = implementation_document(
        &system,
        &request,
        ContractObligation::Postcondition,
        state(0),
        Some(state(2)),
    );
    let holding = implementation_document(
        &system,
        &request,
        ContractObligation::Postcondition,
        state(0),
        Some(state(1)),
    );
    on_both_routes(&world, &request, |request| {
        let read = |document: &ContractCounterexampleDocument| {
            read_implementation_contract(
                request,
                DriverContractReplay::from_authenticated_execution(document.clone()),
                &Cancel::new(),
            )
        };
        // The actual post-state 2 is not a successor of the model at 0.
        let wire = serde_json::to_vec(&violating).unwrap();
        let decoded: ContractCounterexampleDocument = serde_json::from_slice(&wire).unwrap();
        assert!(matches!(
            fsl_replay::contract_check::read_contract_counterexample_document(request, &decoded),
            Ok(ReadDocument::ReplayRefused)
        ));
        let owner = |work_units, output_bytes| {
            OutputAdmission::new(OutputAdmissionLimits {
                work_units,
                output_bytes,
            })
        };
        let settle = |document: &ContractCounterexampleDocument,
                      cancel: &Cancel,
                      output: &mut OutputAdmission| {
            read_contract_record(
                request,
                None,
                document,
                NonZeroU64::new(10).unwrap(),
                cancel,
                output,
            )
        };
        let mut output = owner(u64::MAX, u64::MAX);
        let cancel = Cancel::new();
        let report = settle(&decoded, &cancel, &mut output).unwrap();
        let (work, bytes) = (output.work_units(), output.output_bytes());
        let published = match report.outcome() {
            Ok(ContractOutcome::Refuted(_, wire)) => wire.as_ref().as_ref().unwrap(),
            _ => panic!("the operation-contract reader selects the bound execution reader"),
        };
        assert_eq!(published, &serde_json::to_value(&violating).unwrap());
        let mut exact = owner(work, bytes);
        let exact_report = settle(&decoded, &cancel, &mut exact).unwrap();
        assert!(matches!(
            exact_report.outcome(),
            Ok(ContractOutcome::Refuted(_, wire)) if wire.as_ref().as_ref().unwrap() == published
        ));
        assert_eq!((exact.work_units(), exact.output_bytes()), (work, bytes));
        assert!(matches!(
            settle(&decoded, &cancel, &mut owner(work, bytes - 1)),
            Err(ContractRefusal::OutputAdmission(OutputAdmissionFailure::OutputBytes { limit, .. })) if limit == bytes - 1
        ));
        assert!(matches!(
            settle(&decoded, &cancel, &mut owner(work - 1, bytes)),
            Err(ContractRefusal::OutputAdmission(OutputAdmissionFailure::Work { limit, .. })) if limit == work - 1
        ));
        let mut wrong_occurrence = decoded.clone();
        wrong_occurrence.violated.occurrence.ordinal += 1;
        assert!(matches!(
            settle(&wrong_occurrence, &cancel, &mut owner(u64::MAX, u64::MAX))
                .unwrap()
                .outcome(),
            Ok(ContractOutcome::ReplayParity)
        ));
        let cancelled = Cancel::new();
        cancelled.cancel(filament_exact::CancelCause::Requested);
        let mut empty = owner(0, 0);
        assert!(matches!(
            settle(&decoded, &cancelled, &mut empty).unwrap().outcome(),
            Ok(ContractOutcome::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        ));
        assert_eq!((empty.work_units(), empty.output_bytes()), (0, 0));
        let ReadDocument::Reproduced(found) = read(&decoded).expect("driver execution admits")
        else {
            panic!("the supplied post-state violates Advance")
        };
        assert_eq!(found.implementation_document(), Some(&decoded));
        let evidence = found.counterexample();
        assert!(evidence.bound);
        assert_eq!(evidence.obligation, ContractObligation::Postcondition);
        assert_eq!(
            version(evidence.executions[0].post_state.as_ref().unwrap()),
            2
        );
        assert!(matches!(
            read(&holding).unwrap().inconclusive_cause(),
            Some(InconclusiveCause::ReplayParity(_))
        ));

        let mut bad = violating.clone();
        let execution = &mut bad.executions[0];
        let field = serde_json::json!({"type":"boolean","value":false});
        let post = execution.post_state.as_mut().unwrap();
        post["fields"][0]["value"] = field.clone();
        post["fields"][1]["value"]["entries"][0]["value"]["fields"][0]["value"] = field;
        assert!(
            matches!(read(&bad), Err(ImplementationContractRefusal::Member(name)) if name == "versionNumber")
        );
        bad = violating.clone();
        bad.executions[0].result = Some(serde_json::json!({"type":"boolean","value":false}));
        assert!(
            matches!(read(&bad), Err(ImplementationContractRefusal::Member(name)) if name == "result")
        );
        bad = violating.clone();
        bad.executions[0].concrete = None;
        assert!(
            matches!(read(&bad), Err(ImplementationContractRefusal::Member(name)) if name == "concrete")
        );
        bad = violating.clone();
        bad.executions[0].operation = None;
        assert!(
            matches!(read(&bad), Err(ImplementationContractRefusal::Member(name)) if name == "operation")
        );
    });
}

#[test]
#[trace("FSpec-FR-485-AC-18")]
fn implementation_replay_a_defined_false_precondition_is_not_a_violation() {
    use fsl_replay::contract_check::{read_implementation_contract, DriverContractReplay};
    let rule =
        "pre Nonzero using v on Config::ConfigVersion::attemptUpdate { self.versionNumber > 0 }\n";
    let world = bound_world(&format!("{rule}{}", relation(true)));
    let selected = clause(&world, "Nonzero");
    let subject = world.subject(&["a"], UNLIMITED).simulation;
    let system = ModelSystem::new(subject.clone()).unwrap();
    let request = replay_request(
        &fsl_replay::checked_subject(&subject, Vec::new()).unwrap(),
        &selected,
    );
    let pre = system.initial_states().unwrap();
    let doc = implementation_document(
        &system,
        &request,
        ContractObligation::Definedness,
        &pre[0],
        None,
    );
    let read = read_implementation_contract(
        &request,
        DriverContractReplay::from_authenticated_execution(doc),
        &Cancel::new(),
    )
    .unwrap();
    assert!(matches!(
        read.inconclusive_cause(),
        Some(InconclusiveCause::ReplayParity(_))
    ));
}

#[test]
#[trace("FSpec-FR-485-AC-18")]
fn implementation_replay_refutes_undefinedness_at_the_selected_observation() {
    use fsl_replay::contract_check::{read_implementation_contract, DriverContractReplay};
    let binder = "using v on Config::ConfigVersion::attemptUpdate";
    let body = format!(
        "function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
         pre PreRatio {binder} {{ quotient(2 - self.versionNumber) >= 0 }}\n\
         post PostRatio {binder} {{ quotient(2 - self.versionNumber) >= 0 }}\n{}",
        relation(true),
    );
    let model = config_version();
    let document = model.document();
    let world = World::from_model_document(
        model,
        document,
        "profile d = \"filament.value.integer-division.truncating/v1\";\n\
         profile m = \"filament.model.complete/v1\";\n",
        &body,
        &[
            &[("a", &[("versionNumber", 0)])],
            &[("a", &[("versionNumber", 2)])],
        ],
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let subject = world.subject(&["a"], UNLIMITED).simulation;
    let system = ModelSystem::new(subject.clone()).unwrap();
    let original = fsl_replay::checked_subject(&subject, Vec::new()).unwrap();
    let states = system.initial_states().unwrap();
    let zero = states
        .iter()
        .find(|state| version(state.state()) == 0)
        .unwrap();
    let two = states
        .iter()
        .find(|state| version(state.state()) == 2)
        .unwrap();
    for (name, obligation, pre, post) in [
        ("PreRatio", ContractObligation::Definedness, two, None),
        (
            "PostRatio",
            ContractObligation::Postcondition,
            zero,
            Some(two),
        ),
    ] {
        let request = replay_request(&original, &clause(&world, name));
        let document = implementation_document(&system, &request, obligation, pre, post);
        let replay = DriverContractReplay::from_authenticated_execution(document);
        let read = read_implementation_contract(&request, replay, &Cancel::new()).unwrap();
        let ReadDocument::Reproduced(found) = read else {
            panic!("undefined {name} must refute")
        };
        assert_eq!(found.counterexample().obligation, obligation);
        assert!(found.counterexample().undefined.is_some());
    }
}

#[test]
#[trace("FSpec-FR-485-AC-18")]
fn implementation_replay_binds_the_declared_parameter_and_returned_value() {
    use fsl_replay::contract_check::{
        read_implementation_contract, DocumentArgument, DriverContractReplay,
        ImplementationContractRefusal,
    };
    use serde_json::{json, Value as Json};

    let model = config_version();
    let mut domain: Json = serde_json::from_slice(&model.document()).unwrap();
    let operation = &mut domain["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://test/config/ConfigVersion")
        .unwrap()["operations"][0];
    let identity = "ix://test/config/ConfigVersion/attemptUpdate/delta";
    let one = json!({"lower":1,"upper":1,"ordered":false,"unique":true});
    operation["params"] = json!([{
        "identity": identity, "name":"delta", "typeRef":"ix://filament/native/Integer",
        "presence":"required", "nullable":false, "defaultKind":"none",
        "multiplicity": one,
        "origin":{"generated":{"generatorIdentity":identity,"generatorVersion":"1.0.0","inputIdentities":[identity]}}
    }]);
    operation["returns"] = json!({
        "typeRef":"ix://filament/native/Boolean", "nullable":false, "multiplicity":one,
    });
    let operation = "using v on Config::ConfigVersion::attemptUpdate";
    let binding = relation(true).replace(
        "receiver \"self\" ()",
        "receiver \"self\" (delta to \"delta\")",
    );
    let body = format!(
        "pre Nonnegative {operation} {{ delta >= 0 }}\n\
         post Actual {operation} {{ delta = 2 and result }}\n{binding}",
    );
    let world = World::from_model_document(
        model,
        serde_json::to_vec(&domain).unwrap(),
        "profile m = \"filament.model.complete/v1\";\n",
        &body,
        &[
            &[("a", &[("versionNumber", 0)])],
            &[("a", &[("versionNumber", 2)])],
        ],
        filament_semantic_value::checking::CheckMode::Linked,
    );
    let subject = world.subject(&["a"], UNLIMITED).simulation;
    let system = ModelSystem::new(subject.clone()).unwrap();
    let claim = clause(&world, "Actual");
    let request = replay_request(
        &fsl_replay::checked_subject(&subject, Vec::new()).unwrap(),
        &claim,
    );
    let states = system.initial_states().unwrap();
    let zero = states
        .iter()
        .find(|state| version(state.state()) == 0)
        .unwrap();
    let two = states
        .iter()
        .find(|state| version(state.state()) == 2)
        .unwrap();
    let mut document = implementation_document(
        &system,
        &request,
        ContractObligation::Postcondition,
        zero,
        Some(two),
    );
    let input = system.input();
    let selected = input
        .state_clauses
        .iter()
        .find(|item| item.identity == *claim.node())
        .unwrap();
    let (declaring, name) = selected.operation.as_ref().unwrap();
    let parameters = system
        .operation_parameter_identities(declaring, name)
        .unwrap();
    let mut supply = |argument: Json, result: Json| {
        let execution = &mut document.executions[0];
        execution.arguments = vec![DocumentArgument {
            parameter: parameters[0].clone(),
            value: argument,
        }];
        execution.result = Some(result);
        let concrete = execution.concrete.as_mut().unwrap();
        concrete.arguments.clone_from(&execution.arguments);
        concrete.result.clone_from(&execution.result);
        read_implementation_contract(
            &request,
            DriverContractReplay::from_authenticated_execution(document.clone()),
            &Cancel::new(),
        )
    };
    let number = |value: i32| json!({"type":"integer","value":value.to_string()});
    let boolean = |value| json!({"type":"boolean","value":value});
    assert!(matches!(
        supply(number(2), boolean(true)).unwrap(),
        ReadDocument::NotReproduced(_)
    ));
    assert!(matches!(
        supply(number(2), boolean(false)).unwrap(),
        ReadDocument::Reproduced(_)
    ));
    assert!(matches!(
        supply(number(1), boolean(true)).unwrap(),
        ReadDocument::Reproduced(_)
    ));
    // A real run outside the checked entry premise cannot refute the rule.
    assert!(matches!(
        supply(number(-1), boolean(false)).unwrap(),
        ReadDocument::NotReproduced(_)
    ));
    assert!(
        matches!(supply(boolean(true), boolean(true)), Err(ImplementationContractRefusal::Member(name)) if name == "delta")
    );
    assert!(
        matches!(supply(number(2), number(0)), Err(ImplementationContractRefusal::Member(name)) if name == "result")
    );
    let read_arguments = |values: Vec<Json>| {
        let mut document = document.clone();
        let execution = &mut document.executions[0];
        execution.result = Some(boolean(true));
        execution.arguments = values
            .into_iter()
            .map(|value| DocumentArgument {
                parameter: parameters[0].clone(),
                value,
            })
            .collect();
        read_implementation_contract(
            &request,
            DriverContractReplay::from_authenticated_execution(document),
            &Cancel::new(),
        )
    };
    assert!(
        matches!(read_arguments(vec![number(1), number(2)]), Err(ImplementationContractRefusal::Member(name)) if name == "arguments")
    );
    assert!(
        matches!(read_arguments(Vec::new()), Err(ImplementationContractRefusal::Member(name)) if name == "delta")
    );
}

#[test]
#[trace("FSpec-FR-485-AC-18")]
fn implementation_replay_preserves_evaluation_stops_and_cancellation_during_restore() {
    use fsl_eval::simulation::model::{ClauseOutcome, ModelSystem};
    use fsl_replay::contract_check::{
        read_implementation_contract, DriverContractReplay, ImplementationContractRefusal,
    };
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};

    let world = bound_world(&relation(true));
    let selected = clause(&world, "Advance");
    let subject = world.subject(&["a"], UNLIMITED).simulation;
    let system = ModelSystem::new(subject.clone()).unwrap();
    let pre = system
        .declared_states()
        .unwrap()
        .map(Result::unwrap)
        .filter(|state| system.objects_of(state).unwrap().len() == 1)
        .find(|state| version(state.state()) == 0)
        .unwrap();
    let request = replay_request(
        &fsl_replay::checked_subject(&subject, Vec::new()).unwrap(),
        &selected,
    );
    let document = implementation_document(
        &system,
        &request,
        ContractObligation::Postcondition,
        &pre,
        Some(&pre),
    );

    let mut limited_subject = subject.clone();
    limited_subject.limits.meter.work_units = 0;
    let limited_request = replay_request(
        &fsl_replay::checked_subject(&limited_subject, Vec::new()).unwrap(),
        &selected,
    );
    on_both_routes(&world, &limited_request, |request| {
        let result = read_implementation_contract(
            request,
            DriverContractReplay::from_authenticated_execution(document.clone()),
            &Cancel::new(),
        );
        assert!(
            matches!(result, Err(ImplementationContractRefusal::EvaluationUndecided(ref outcome))
                if matches!(outcome.as_ref(), ClauseOutcome::Incomplete(_) | ClauseOutcome::FamilyIncomplete(_))
            ),
            "a real evaluator budget stop must remain typed, got {result:?}"
        );
    });

    let setup_charges = Arc::new(AtomicUsize::new(0));
    let observed_setup = Arc::clone(&setup_charges);
    let setup_cancel = Cancel::observing(move || {
        observed_setup.fetch_add(1, Ordering::Relaxed);
    });
    ModelSystem::new_with_cancel(subject.clone(), &setup_cancel).unwrap();
    let after_setup = setup_charges.load(Ordering::Relaxed);

    let cancel_handle = Arc::new(OnceLock::<Cancel>::new());
    let observer_handle = Arc::clone(&cancel_handle);
    let polls = Arc::new(AtomicUsize::new(0));
    let observer_polls = Arc::clone(&polls);
    let cancel = Cancel::observing(move || {
        if observer_polls.fetch_add(1, Ordering::Relaxed) == after_setup + 5 {
            observer_handle
                .get()
                .expect("the observed cancellation handle is initialized")
                .cancel(filament_exact::CancelCause::Requested);
        }
    });
    cancel_handle
        .set(cancel.clone())
        .expect("the observed cancellation handle initializes once");
    let result = read_implementation_contract(
        &request,
        DriverContractReplay::from_authenticated_execution(document),
        &cancel,
    );
    assert!(
        matches!(
            result,
            Err(ImplementationContractRefusal::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        ),
        "cancellation during typed restoration must stop the Driver reader: {result:?}"
    );
    assert_eq!(
        cancel.tripped(),
        Some(filament_exact::CancelCause::Requested)
    );
}

#[test]
#[trace("FSpec-FR-485-AC-18")]
fn implementation_replay_preserves_invariant_stops_and_completed_false_premises() {
    use fsl_eval::simulation::model::{ClauseOutcome, ModelSystem};
    use fsl_replay::contract_check::{
        read_implementation_contract, DriverContractReplay, ImplementationContractRefusal,
    };

    let world = bound_world(&format!(
        "invariant Negative using v on Config::ConfigVersion at current {{ self.versionNumber < 0 }}\n{}",
        relation(true),
    ));
    let selected = clause(&world, "Advance");
    let subject = world.subject(&["a"], UNLIMITED).simulation;
    let system = ModelSystem::new(subject.clone()).unwrap();
    let pre = system
        .declared_states()
        .unwrap()
        .map(Result::unwrap)
        .filter(|state| system.objects_of(state).unwrap().len() == 1)
        .find(|state| version(state.state()) == 0)
        .unwrap();
    let request = replay_request(
        &fsl_replay::checked_subject(&subject, Vec::new()).unwrap(),
        &selected,
    );
    let document = implementation_document(
        &system,
        &request,
        ContractObligation::Postcondition,
        &pre,
        Some(&pre),
    );

    let mut limited_subject = subject.clone();
    limited_subject.limits.meter.work_units = 0;
    let limited_request = replay_request(
        &fsl_replay::checked_subject(&limited_subject, Vec::new()).unwrap(),
        &selected,
    );
    on_both_routes(&world, &limited_request, |request| {
        let result = read_implementation_contract(
            request,
            DriverContractReplay::from_authenticated_execution(document.clone()),
            &Cancel::new(),
        );
        assert!(
            matches!(result, Err(ImplementationContractRefusal::EvaluationUndecided(ref outcome))
                if matches!(outcome.as_ref(), ClauseOutcome::Incomplete(_) | ClauseOutcome::FamilyIncomplete(_))
            ),
            "an invariant budget stop must remain typed, got {result:?}"
        );
    });

    on_both_routes(&world, &request, |request| {
        let result = read_implementation_contract(
            request,
            DriverContractReplay::from_authenticated_execution(document.clone()),
            &Cancel::new(),
        );
        assert!(
            matches!(result, Ok(ReadDocument::NotReproduced(None))),
            "a completed false invariant must remain a completed nonviolation, got {result:?}"
        );
    });
}

#[test]
#[trace("FSpec-FR-485-AC-16", "FSpec-FR-485-AC-18", "FSpec-FR-485-AC-19")]
fn implementation_replay_binds_the_unpopulated_root_on_both_routes() {
    use fsl_foundation::node_wire::WireNodeId;
    use fsl_replay::contract_check::{
        read_implementation_contract, ConcreteContractExecutionDocument, ContractCounterexampleTag,
        ContractExecutionDocument, DocumentLocus, DriverContractReplay,
        ImplementationContractRefusal,
    };
    use serde_json::{json, Value as Json};

    let model = config_version();
    let mut domain: Json = serde_json::from_slice(&model.document()).unwrap();
    domain["populations"] = json!([]);
    domain["constructs"]
        .as_array_mut()
        .unwrap()
        .retain(|construct| construct["kind"]["name"] != "population");
    let object = domain["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://test/config/ConfigVersion")
        .unwrap();
    let requires = "ix://test/config/ConfigVersion/RootRequires";
    let source = json!({
        "sourceIdentity":"ix://test/config/spec", "path":"spec.fspec", "startLine":2, "startColumn":1,
    });
    object["operations"][0]["pre"] = json!(["RootRequires"]);
    object["clauses"] = json!([{
        "identity": requires, "clauseId": "RootRequires", "language":"filament",
        "text": "self.versionNumber > 0",
        "origin": {"source":source}, "sourceSpan":source,
    }]);
    let world = World::from_model_document(
        model,
        serde_json::to_vec(&domain).unwrap(),
        "profile m = \"filament.model.complete/v1\";\n",
        &format!(
            "{CONFIG_CONTRACT}\n\
             invariant Room using v on Config::ConfigVersion at current {{ self.versionNumber <= 2 }}\n\
             pre Gate using v on Config::ConfigVersion::attemptUpdate {{ self.versionNumber < 2 }}\n{}",
            relation(true).lines().filter(|line| !line.starts_with("population")).collect::<Vec<_>>().join("\n"),
        ),
        &[],
        filament_semantic_value::checking::CheckMode::Linked,
    );
    let mut subject = world.subject(&[], UNLIMITED).simulation;
    subject.universes.clear();
    let system = ModelSystem::new(subject.clone()).unwrap();
    let claim = clause(&world, "Advance");
    let request = replay_request(
        &fsl_replay::checked_subject(&subject, Vec::new()).unwrap(),
        &claim,
    );
    let input = system.input();
    let selected = input
        .state_clauses
        .iter()
        .find(|entry| &entry.identity == claim.node())
        .unwrap();
    let (declaring, operation) = selected.operation.as_ref().unwrap();
    let (anchor, bound) = input
        .contract_operation(declaring, operation)
        .unwrap()
        .unwrap();
    assert!(bound);
    let context = system.declaration_key_of_type(&selected.context).unwrap();
    let shape = system.contract_state_shape(&context).unwrap();
    assert!(shape.populations.is_empty());
    let integer = |value: i32| json!({"type":"integer", "value":value.to_string()});
    let record = |value: i32| {
        json!({
            "type": "record", "name": shape.context,
            "fields": [{"name":"versionNumber", "value":integer(value)}],
        })
    };
    let document = |pre: i32, post: i32| ContractCounterexampleDocument {
        kind: ContractCounterexampleTag::ContractCounterexample,
        obligation: ContractObligation::Postcondition,
        violated: DocumentLocus::new(claim.node(), claim.origin()),
        bound: true,
        executions: vec![ContractExecutionDocument {
            operation: Some(WireNodeId(anchor.clone())),
            context_object: None,
            pre_state: record(pre),
            arguments: Vec::new(),
            result: None,
            post_state: Some(record(post)),
            concrete: Some(Box::new(ConcreteContractExecutionDocument {
                receiver: Some(integer(pre)),
                pre_state: integer(pre),
                arguments: Vec::new(),
                result: None,
                post_state: Some(integer(post)),
            })),
            abstract_arguments: None,
        }],
    };
    on_both_routes(&world, &request, |request| {
        let read = |document| {
            read_implementation_contract(
                request,
                DriverContractReplay::from_authenticated_execution(document),
                &Cancel::new(),
            )
        };
        let input = document(1, 1);
        assert!(serde_json::to_value(&input).unwrap()["executions"][0]["context_object"].is_null());
        let ReadDocument::Reproduced(found) = read(input.clone()).unwrap() else {
            panic!("nonadvancing root must violate Advance");
        };
        assert_eq!(found.implementation_document(), Some(&input));
        assert!(found.counterexample().executions[0].subject.is_none());
        assert!(found.counterexample().executions[0]
            .pre_state
            .populations
            .is_empty());
        assert!(matches!(
            read(document(1, 2)).unwrap(),
            ReadDocument::NotReproduced(_)
        ));
        assert!(matches!(
            read(document(0, 2)).unwrap(),
            ReadDocument::NotReproduced(_)
        ));
        assert!(matches!(
            read(document(2, 2)).unwrap(),
            ReadDocument::NotReproduced(_)
        ));
        assert!(matches!(
            read(document(3, 3)).unwrap(),
            ReadDocument::NotReproduced(_)
        ));

        let mut mistyped = input.clone();
        mistyped.executions[0].post_state.as_mut().unwrap()["fields"][0]["value"] =
            json!({"type":"boolean", "value":true});
        assert!(
            matches!(read(mistyped), Err(ImplementationContractRefusal::Member(name)) if name == "versionNumber")
        );
        let mut named = input;
        named.executions[0].context_object = Some(integer(1));
        assert!(
            matches!(read(named), Err(ImplementationContractRefusal::Member(name)) if name == "context_object")
        );
    });
}
