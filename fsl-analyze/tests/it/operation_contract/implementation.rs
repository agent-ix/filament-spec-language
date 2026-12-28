// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Driver's actual before/after state, arguments and result.

use super::*;

fn operation_eval_stop_limits() -> filament_exact::ValueLimits {
    let mut limits = crate::counter::ZERO;
    // Contract selection must construct the checked operation identifier
    // before the value evaluator reaches the deliberately exhausted limits.
    limits.text_input_bytes = 128;
    limits.text_scalars = 128;
    limits.normalized_scalars = 128;
    limits
}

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
        .contract_operation(
            declaring,
            operation,
            crate::route::TestRoot::new().bounds(),
            crate::route::TestRoot::new().exec().builder(),
        )
        .unwrap()
        .unwrap();
    assert!(bound);
    let context = system.declaration_key_of_type(&selected.context).unwrap();
    let [receiver]: [_; 1] = system
        .objects_of(pre, &crate::route::TestRoot::new().exec())
        .unwrap()
        .try_into()
        .unwrap();
    let parts = system
        .contract_execution(
            ContractExecutionSource {
                context: &context,
                receiver: Some(&receiver),
                pre_state: pre.state(),
                post_state: post.map(|state| state.state()),
                arguments: Vec::new(),
                result: None,
                abstract_arguments: None,
                reads: &[],
            },
            &crate::route::TestRoot::new().exec(),
        )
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
        .context_operations(&selected.context, &crate::route::TestRoot::new().exec())
        .expect("the context operations fit")
        .into_iter()
        .find_map(|(declaring, operation)| {
            input
                .contract_operation(
                    &declaring,
                    &operation,
                    crate::route::TestRoot::new().bounds(),
                    crate::route::TestRoot::new().exec().builder(),
                )
                .unwrap()
                .filter(|(_, bound)| *bound)
                .map(|(anchor, _)| (declaring, operation, anchor))
        })
        .expect("the invariant context has a bound operation");
    let [receiver]: [_; 1] = system
        .objects_of(pre, &crate::route::TestRoot::new().exec())
        .unwrap()
        .try_into()
        .unwrap();
    let parts = system
        .contract_execution(
            ContractExecutionSource {
                context: &context,
                receiver: Some(&receiver),
                pre_state: pre.state(),
                post_state: Some(post.state()),
                arguments: Vec::new(),
                result: None,
                abstract_arguments: None,
                reads: &[],
            },
            &crate::route::TestRoot::new().exec(),
        )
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
    let subject = world.subject(&["a"]).simulation;
    let system =
        ModelSystem::new(subject.clone(), &mut crate::route::TestRoot::new().exec()).unwrap();
    let states: Vec<_> = declared_states_of(&system)
        .into_iter()
        .filter(|state| {
            system
                .objects_of(state, &crate::route::TestRoot::new().exec())
                .unwrap()
                .len()
                == 1
        })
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
                &mut crate::route::TestRoot::new().exec(),
            )
        };
        assert!(matches!(
            read(&broken).unwrap(),
            ReadDocument::Reproduced(_)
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
                boolean: false,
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
             type Foreign::ForeignContext to \"foreign::Context\" { versionNumber to \"value\" means Int[0, 3]; };\n\
             population Foreign::foreign_contexts to \"foreign::contexts\";\n\
             operation Foreign::ForeignContext::mutate to \"foreign::mutate\" receiver \"self\" ();\n\
             }\n",
            &[&[("a", &[("versionNumber", 0)])]],
        );
        let foreign_subject = foreign_world.subject(&["a"]).simulation;
        let foreign_system =
            ModelSystem::new(foreign_subject, &mut crate::route::TestRoot::new().exec()).unwrap();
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
            .contract_operation(
                declaring,
                operation,
                crate::route::TestRoot::new().bounds(),
                crate::route::TestRoot::new().exec().builder(),
            )
            .unwrap()
            .unwrap();
        assert!(bound);
        let mut foreign = broken.clone();
        foreign.executions[0].operation = Some(WireNodeId(foreign_anchor));
        assert!(matches!(
            read(&foreign),
            Err(ImplementationContractRefusal::Member(ref member)) if member == "operation"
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
    });

    let unbound_world = bound_world(INVARIANT);
    let unbound_claim = clause(&unbound_world, "BelowTwo");
    let unbound_subject = unbound_world.subject(&["a"]).simulation;
    let unbound_request = replay_request(
        &fsl_replay::checked_subject(&unbound_subject, Vec::new()).unwrap(),
        &unbound_claim,
    );
    on_both_routes(&unbound_world, &unbound_request, |request| {
        let result = read_implementation_contract(
            request,
            DriverContractReplay::from_authenticated_execution(broken.clone()),
            &mut crate::route::TestRoot::new().exec(),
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
    // The world links with a prepared source owner, so emission spends it.
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            .through_original_operation(),
    )
    .unwrap();
    let limits = fsl_package::V2ReadLimits::fixture();
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &world.documents.packages,
        limits,
    )
    .unwrap();
    let preparation_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, preparation_storage) = limits.execution_resources(preparation_bounds.cancel());
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        preparation_bounds,
        &preparation_storage,
    )
    .unwrap();
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        preparation_bounds,
        &preparation_storage,
    )
    .unwrap();
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            preparation_bounds,
            &preparation_storage,
        )
        .unwrap();
    let owner = fsl_eval::simulation::model::PackageModelInput::of_bounded(
        &bare,
        &world.documents.packages,
        Default::default(),
        preparation_bounds,
        &preparation_storage,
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

#[test]
#[trace("FSpec-FR-485-AC-13", "FSpec-FR-485-AC-18")]
fn implementation_replay_reads_the_actual_post_state_on_both_routes() {
    use fsl_replay::contract_check::{
        read_implementation_contract, DriverContractReplay, ImplementationContractRefusal,
    };

    let world = bound_world(&relation(true));
    let selected = clause(&world, "Advance");
    let subject = world.subject(&["a"]).simulation;
    let system =
        ModelSystem::new(subject.clone(), &mut crate::route::TestRoot::new().exec()).unwrap();
    let states: Vec<_> = declared_states_of(&system)
        .into_iter()
        .filter(|state| {
            system
                .objects_of(state, &crate::route::TestRoot::new().exec())
                .unwrap()
                .len()
                == 1
        })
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
                &mut crate::route::TestRoot::new().exec(),
            )
        };
        // The actual post-state 2 is not a successor of the model at 0.
        let decoded = violating.clone();
        assert!(matches!(
            fsl_replay::contract_check::read_contract_counterexample_document(
                request,
                &decoded,
                &mut crate::route::TestRoot::new().exec()
            ),
            Ok(ReadDocument::ReplayRefused)
        ));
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
    let subject = world.subject(&["a"]).simulation;
    let system =
        ModelSystem::new(subject.clone(), &mut crate::route::TestRoot::new().exec()).unwrap();
    let request = replay_request(
        &fsl_replay::checked_subject(&subject, Vec::new()).unwrap(),
        &selected,
    );
    let pre = system
        .initial_states(&crate::route::TestRoot::new().exec())
        .unwrap();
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
        &mut crate::route::TestRoot::new().exec(),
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
    let subject = world.subject(&["a"]).simulation;
    let system =
        ModelSystem::new(subject.clone(), &mut crate::route::TestRoot::new().exec()).unwrap();
    let original = fsl_replay::checked_subject(&subject, Vec::new()).unwrap();
    let states = system
        .initial_states(&crate::route::TestRoot::new().exec())
        .unwrap();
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
        let read = read_implementation_contract(
            &request,
            replay,
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap();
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
    let subject = world.subject(&["a"]).simulation;
    let system =
        ModelSystem::new(subject.clone(), &mut crate::route::TestRoot::new().exec()).unwrap();
    let claim = clause(&world, "Actual");
    let request = replay_request(
        &fsl_replay::checked_subject(&subject, Vec::new()).unwrap(),
        &claim,
    );
    let states = system
        .initial_states(&crate::route::TestRoot::new().exec())
        .unwrap();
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
            &mut crate::route::TestRoot::new().exec(),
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
            &mut crate::route::TestRoot::new().exec(),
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

    let world = bound_world(&relation(true));
    let selected = clause(&world, "Advance");
    let subject = world.subject(&["a"]).simulation;
    let system =
        ModelSystem::new(subject.clone(), &mut crate::route::TestRoot::new().exec()).unwrap();
    let pre = declared_states_of(&system)
        .into_iter()
        .filter(|state| {
            system
                .objects_of(state, &crate::route::TestRoot::new().exec())
                .unwrap()
                .len()
                == 1
        })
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

    on_both_routes(&world, &request, |request| {
        let result = read_implementation_contract(
            request,
            DriverContractReplay::from_authenticated_execution(document.clone()),
            &mut crate::route::TestRoot::with_limits(operation_eval_stop_limits(), &Cancel::new())
                .exec(),
        );
        assert!(
            matches!(&result, Err(ImplementationContractRefusal::EvaluationUndecided(outcome))
                if matches!(outcome.as_ref(), ClauseOutcome::KernelStopped(record) if record.cause == fsl_foundation::stop_record::StopCause::ValueLimit) || matches!(outcome.as_ref(), ClauseOutcome::FamilyIncomplete(_))
            ) || matches!(&result, Err(ImplementationContractRefusal::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::ValueLimit),
            "a real value bound stop must remain typed, got {result:?}"
        );
    });

    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new().with_cancel(cancel);
    let result = read_implementation_contract(
        &request,
        DriverContractReplay::from_authenticated_execution(document),
        &mut crate::route::TestRoot::with_cancel(fixture.bounds().cancel()).exec(),
    );
    assert!(
        matches!(
            &result,
            Err(ImplementationContractRefusal::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ),
        "a cancelled handle must stop the Driver reader: {result:?}"
    );
    assert_eq!(
        fixture.bounds().cancel().cause(),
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
    let subject = world.subject(&["a"]).simulation;
    let system =
        ModelSystem::new(subject.clone(), &mut crate::route::TestRoot::new().exec()).unwrap();
    let pre = declared_states_of(&system)
        .into_iter()
        .filter(|state| {
            system
                .objects_of(state, &crate::route::TestRoot::new().exec())
                .unwrap()
                .len()
                == 1
        })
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

    on_both_routes(&world, &request, |request| {
        let result = read_implementation_contract(
            request,
            DriverContractReplay::from_authenticated_execution(document.clone()),
            &mut crate::route::TestRoot::with_limits(operation_eval_stop_limits(), &Cancel::new())
                .exec(),
        );
        assert!(
            matches!(&result, Err(ImplementationContractRefusal::EvaluationUndecided(outcome))
                if matches!(outcome.as_ref(), ClauseOutcome::KernelStopped(record) if record.cause == fsl_foundation::stop_record::StopCause::ValueLimit) || matches!(outcome.as_ref(), ClauseOutcome::FamilyIncomplete(_))
            ) || matches!(&result, Err(ImplementationContractRefusal::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::ValueLimit),
            "an invariant value bound stop must remain typed, got {result:?}"
        );
    });

    on_both_routes(&world, &request, |request| {
        let result = read_implementation_contract(
            request,
            DriverContractReplay::from_authenticated_execution(document.clone()),
            &mut crate::route::TestRoot::new().exec(),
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
    let mut subject = world.subject(&[]).simulation;
    subject.universes.clear();
    let system =
        ModelSystem::new(subject.clone(), &mut crate::route::TestRoot::new().exec()).unwrap();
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
        .contract_operation(
            declaring,
            operation,
            crate::route::TestRoot::new().bounds(),
            crate::route::TestRoot::new().exec().builder(),
        )
        .unwrap()
        .unwrap();
    assert!(bound);
    let context = system.declaration_key_of_type(&selected.context).unwrap();
    let shape = system
        .contract_state_shape(&context, &crate::route::TestRoot::new().exec())
        .expect("the state shape fits fixture limits")
        .expect("the state shape");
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
                &mut crate::route::TestRoot::new().exec(),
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
