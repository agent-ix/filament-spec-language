// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored pre/post contract execution and independent package replay.

use crate::analyze_cli_support::{
    analyze, counter_request, label, package_selection, Workspace, HANDOFF,
};
use crate::graph_world::{config_kernel_world_over, config_version, World, CONFIG_CONTRACT};
use fsl_analyze::contract_check::{check_contract, ContractOutcome, ContractRequest};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;
use serde_json::{json, Value};

#[test]
#[trace("FR-940-AC-28", "FR-940-AC-33")]
fn bounded_authored_pre_and_post_execute_after_sources_are_removed() {
    let ws = Workspace::new("authored-package-contract");
    let items = json!([
        {"claim":"CanInc", "kind":"operation-contract", "backend":"contract-checker"},
        {"claim":"Inc", "kind":"operation-contract", "backend":"contract-checker"}
    ]);
    let path = counter_request(&ws, "bound Counters on M::counters [1]\n", items);
    let source = analyze(&path);
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let (members, _) = package_selection(&ws, &request["request"]);
    request["request"]["items"]
        .as_array_mut()
        .unwrap()
        .reverse();
    let reversed_source = analyze(&ws.write("reverse-source.json", request.to_string().as_bytes()));
    std::fs::remove_file(ws.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    for (reversed, source) in [(false, source), (true, reversed_source)] {
        let mut members = members.clone();
        if reversed {
            members["items"].as_array_mut().unwrap().reverse();
        }
        let package = analyze(
            &ws.write(
                "package.json",
                json!({"format":"native-analyze/1", "request":members})
                    .to_string()
                    .as_bytes(),
            ),
        );
        assert_eq!(package.exit, source.exit, "{}", package.document());
        for index in 0..2 {
            assert_eq!(
                label(&source.item(index)),
                "proved",
                "{}",
                source.document()
            );
            assert_eq!(package.item(index)["record"], source.item(index)["record"]);
        }
    }
}

fn with_owner(world: &World, run: impl FnOnce(&PackageModelInput<'_>)) {
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .unwrap();
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &world.documents.packages,
        V2ReadLimits::fixture(),
    )
    .unwrap();
    let mut budget = V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let identities = fsl_package::identity_rows(&emission, &admitted, &mut budget).unwrap();
    let equality = fsl_package::equality_witness(&emission, &admitted, &mut budget).unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .unwrap();
    let owner =
        PackageModelInput::of_bounded(
            &bare, &world.documents.packages, Default::default(), budget.bounds(), budget.storage(),
        )
            .unwrap();
    run(&owner);
}

/// Native issuance preserves the actual invariant owner on both input routes;
/// its newly prepared copies use the original projected-node and output-byte
/// limits.
#[test]
#[trace("FR-289-AC-3", "FR-1030-AC-13", "FSpec-FR-485-AC-2")]
fn native_invariant_issuer_keeps_scope_and_first_output_denial_on_both_routes() {
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_engine_arms::contract_check::check_contract_record;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_replay::contract_check::{ContractForm, ContractReplayRequest, ContractSubject};
    use fsl_replay::{Certification, SubjectPackage};
    use fsl_replay_base::contract_check::vocabulary::ContractRefusal;
    use fsl_replay_base::proof_result::transfer_context::TransferOwner;

    let world = config_kernel_world_over(
        "invariant Small using v on Config::ConfigVersion at current { self.versionNumber <= 2 }\n",
        "",
        &["a"],
        &[vec![0]],
    );
    let clause = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Small")
        .expect("the genuine invariant");
    let claim = OccurrenceKey::new(clause.identity().clone(), clause.claim().clone());
    with_owner(&world, |package_owner| {
        for package in [
            SubjectPackage::Source {
                package: &world.package,
                read: None,
            },
            SubjectPackage::Package(package_owner),
        ] {
            let mut subject = fsl_replay::checked_subject(
                &world.subject(&["a"]).simulation,
                Vec::new(),
            )
            .expect("the original native subject");
            subject.package = package;
            let request = ContractReplayRequest {
                subject,
                claim: claim.clone(),
                abstract_initial: Vec::new(),
            };
            let fixture = FixtureContext::new();
            let mut ctx = fsl_replay_spine::route::route_ctx(
                fixture.bounds(),
                filament_eval::StorageLimits::default(),
            );
            let max_cases = std::num::NonZeroU64::new(1000).unwrap();
            let mut denied = OutputAdmission::new(OutputAdmissionLimits {
                work_units: 1,
                output_bytes: 1_000_000,
            });
            denied.admit_work(1).unwrap();
            let refusal = check_contract_record(&request, None, max_cases, &mut ctx, &mut denied)
                .err()
                .expect("the first new projected node exceeds the output bound");
            assert!(
                matches!(
                    refusal,
                    ContractRefusal::OutputAdmission(OutputAdmissionFailure::Work {
                        limit: 1,
                        consumed: 1,
                        requested: 1
                    })
                ),
                "the original first denial remains typed: {refusal:?}"
            );
            assert_eq!(denied.work_units(), 1);
            assert_eq!(denied.output_bytes(), 0);

            let mut output = OutputAdmission::new(OutputAdmissionLimits {
                work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                output_bytes: 10_000_000,
            });
            let report = check_contract_record(&request, None, max_cases, &mut ctx, &mut output)
                .expect("the same real request is funded");
            assert!(matches!(
                report.outcome(),
                Ok(ContractOutcome::Proved { .. })
            ));
            let (terminal, witness, refusal) = fsl_replay::settle::settle_contract_report(
                fsl_foundation::RequestIndex::new(0),
                fsl_foundation::BackendId::new("contract-checker"),
                report,
                &mut output,
                ctx.route(),
            )
            .expect("the original owner retains the same native report");
            assert!(witness.is_none() && refusal.is_none());
            assert_eq!(
                terminal.value().certification(),
                Some(Certification::Uncertified)
            );
            let context = terminal
                .transfer_context()
                .expect("native invariant custody");
            assert_eq!(
                context.kind,
                filament_checked::model::capability::Capability::OperationContract
            );
            assert_eq!(context.claim(), &claim);
            let selected = context
                .contract
                .as_ref()
                .expect("the actual selected contract");
            assert_eq!(selected.form(), ContractForm::Invariant);
            assert!(
                matches!(selected.subject(), ContractSubject::Invariant { clause: found, .. }
                if found == claim.node())
            );
            assert!(
                context.contract_query.is_none(),
                "an invariant is not a generated row query"
            );
            assert!(context.matches_value(terminal.value()));
            assert_eq!(context.initial(), request.subject.binding.initial);
            assert_eq!(context.universes(), request.subject.binding.universes);
            match (package, context.owner()) {
                (SubjectPackage::Source { package, .. }, TransferOwner::Source(graph)) => {
                    assert!(std::sync::Arc::ptr_eq(graph, &package.shared_graph()))
                }
                (SubjectPackage::Package(owner), TransferOwner::Admitted { binding, .. }) => {
                    assert!(owner.package().package().retains(binding))
                }
                _ => panic!("the actual source/admitted owner cannot change route"),
            }

            let foreign = ContractReplayRequest {
                claim: OccurrenceKey::new(
                    claim.node().clone(),
                    fsl_replay_base::test_support::fixture_origin("not-contract", 0),
                ),
                ..request
            };
            let mut untouched = OutputAdmission::new(OutputAdmissionLimits {
                work_units: 0,
                output_bytes: 0,
            });
            assert!(matches!(
                check_contract_record(&foreign, None, max_cases, &mut ctx, &mut untouched),
                Err(ContractRefusal::Admission)
            ));
            assert_eq!(
                untouched.work_units(),
                0,
                "selection refuses before any new copy"
            );
        }
    });
}

fn result<'a>(world: &'a World, owner: Option<&'a PackageModelInput<'a>>, name: &str) -> Value {
    result_with_replay(world, owner, name, |_, _, _| {})
}

fn result_with_replay<'a>(
    world: &'a World,
    owner: Option<&'a PackageModelInput<'a>>,
    name: &str,
    verify: impl FnOnce(
        &fsl_replay::contract_check::ContractReplayRequest<'_>,
        &fsl_replay::contract_check::ContractCounterexample,
        &mut EvalContext<'_>,
    ),
) -> Value {
    let clause = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == name)
        .unwrap();
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        clause.identity().clone(),
        clause.claim().clone(),
    );
    let mut subject = world.subject(&["a"]).simulation;
    let fixture = FixtureContext::new();
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let selection = match owner {
        Some(owner) => {
            subject.input = owner.input();
            fsl_analyze::contract_check::select_package_contract(
                owner, &claim, ctx.bounds(), ctx.builder(),
            )
        }
        None => fsl_replay::contract_check::select_contract(&world.package, &claim, ctx.route()),
    }
    .expect("the fixture selection fits its bounds")
    .unwrap();
    let request = ContractRequest {
        package: owner.is_none().then_some(&world.package),
        input: None,
        claim: selection,
        subject,
        abstract_subject: None,
        max_cases: None,
    };
    let outcome = check_contract(
        request,
        &mut ctx,
        |request, candidate, wire, ctx| {
            verify(request, candidate, ctx);
            fsl_replay::contract_check::replay_contract_counterexample(request, candidate, ctx)
                .map(|result| result.map(|reproduced| ((), wire(reproduced.counterexample(), ctx))))
        },
    );
    let outcome = match outcome {
        Err(fsl_analyze::contract_check::ContractRefusal::Unsupported(form, reason)) => {
            return json!({"result":"unsupported", "form":form.as_str(), "reason":reason.as_str()});
        }
        other => other.unwrap(),
    };
    match outcome {
        ContractOutcome::Proved { cases } => json!({"result":"proved", "cases":cases}),
        ContractOutcome::Refuted(_, wire) => {
            json!({"result":"refuted", "counterexample":(*wire).expect("the reproduced counterexample has its original typed value encoding")})
        }
        other => panic!("the actual contract must settle: {other:?}"),
    }
}

/// Keep the actual native counterexample's typed document for received replay.
fn received_document<'a>(
    world: &'a World,
    owner: Option<&'a PackageModelInput<'a>>,
    name: &str,
) -> (Value, fsl_replay::contract_check::ContractCounterexampleDocument) {
    let mut document = None;
    let value = result_with_replay(world, owner, name, |request, candidate, ctx| {
        let mut subject = world.subject(&["a"]).simulation;
        let selected = match owner {
            Some(owner) => {
                subject.input = owner.input();
                fsl_analyze::contract_check::select_package_contract(
                    owner, &request.claim, ctx.bounds(), ctx.builder(),
                )
            }
            None => fsl_replay::contract_check::select_contract(
                &world.package, &request.claim, ctx.route(),
            ),
        }
        .expect("the genuine selection fits the route limits")
        .expect("the genuine subject selects the claim");
        let system = fsl_eval::simulation::model::ModelSystem::new(subject, ctx)
            .expect("the original subject is admitted");
        let target = fsl_replay::contract_check::contract_target_new(
            selected,
            owner.is_none().then_some(&world.package),
            &system,
            None,
            ctx,
        )
        .expect("the original target fits the route")
        .expect("the original target is supported");
        document = Some(
            fsl_replay::contract_check::contract_target_document(&target, candidate, ctx)
                .expect("the genuine counterexample has a typed document"),
        );
    });
    let document = document.expect("the checked violation produced a counterexample");
    assert_eq!(serde_json::to_value(&document).unwrap(), value["counterexample"]);
    (value, document)
}

#[test]
#[trace("FR-940-AC-28", "FSpec-FR-485-AC-4", "FSpec-FR-485-AC-18")]
fn package_pre_and_post_definedness_violations_replay_with_original_operation_anchors() {
    for kind in ["pre", "post"] {
        let world = config_kernel_world_over("", &format!("{kind} Ratio using v on Config::ConfigVersion::attemptUpdate {{ quotient(2 - self.versionNumber) >= 0 }}\n"), &["a"], &[vec![0]]);
        let source = result(&world, None, "Ratio");
        assert_eq!(source["result"], "refuted");
        assert_eq!(source["counterexample"]["obligation"], "definedness");
        let anchor = &source["counterexample"]["executions"][0]["operation"];
        assert!(
            anchor.is_object() || anchor.is_string(),
            "the original operation anchor is retained"
        );
        with_owner(&world, |owner| {
            assert_eq!(result(&world, Some(owner), "Ratio"), source, "{kind}");
        });
    }
}

#[test]
#[trace("FR-940-AC-28", "FSpec-FR-485-AC-7")]
fn package_bound_contracts_preserve_missing_abstraction_provenance() {
    for (typed, population_bound) in [(false, true), (true, false), (true, true)] {
        let object = if typed {
            "type Config::ConfigVersion to \"store::Version\" { versionNumber to \"number\"; };"
        } else {
            ""
        };
        let population = if population_bound {
            "population Config::config_history to \"store::history\";"
        } else {
            ""
        };
        let world = World::with_profiles(config_version(),
            "profile m = \"filament.model.complete/v1\";\n",
            &format!("{CONFIG_CONTRACT}\npost Bounded using v on Config::ConfigVersion::attemptUpdate {{ self.versionNumber >= 0 }}\nabstraction A using v {{ {object}\n{population}\noperation Config::ConfigVersion::attemptUpdate to \"store::update\" receiver \"self\" ();\n}}"),
            &[&[("a", &[("versionNumber", 0)])]],
        );
        let clause = world
            .package
            .checked()
            .state_clauses()
            .iter()
            .find(|clause| clause.name() == "Bounded")
            .unwrap();
        let claim = filament_semantic_value::provenance::OccurrenceKey::new(
            clause.identity().clone(),
            clause.claim().clone(),
        );
        let fixture = FixtureContext::new();
        let source = fsl_replay::contract_check::select_contract(
            &world.package, &claim, &fixture.exec(),
        ).expect("the source selection fits fixture limits");
        with_owner(&world, |owner| {
            let package = fsl_analyze::contract_check::select_package_contract(
                owner, &claim, fixture.bounds(), fixture.storage(),
            ).expect("the package selection fits fixture limits");
            if typed && population_bound {
                assert_eq!(package.as_ref().unwrap(), source.as_ref().unwrap());
                assert!(source.as_ref().unwrap().bound());
            } else {
                assert!(matches!(
                    source,
                    Err(fsl_replay::contract_check::ContractSelection::Unbound(_))
                ));
                assert_eq!(package, source, "the original missing element is retained");
            }
        });
    }
}

#[test]
#[trace("FR-940-AC-33")]
fn package_contract_selector_refuses_a_real_other_package_claim() {
    let world = crate::graph_world::config_world_over("", "", &["a"], &[vec![0]]);
    let text = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nmodel Config = \"test/config\";\npost Other using v on Config::ConfigVersion::attemptUpdate { true }\n";
    let declarations = crate::shared_world::declarations(
        text,
        &crate::shared_world::UnitSource {
            authority: "test",
            identity: "foreign",
            path: "foreign.native",
        },
        "foreign-package",
        &world.documents.packages,
        crate::shared_world::OperationClauses::Parsed,
        Vec::new(),
    )
    .expect("the foreign unit assembles against the same genuine model");
    let graph = declarations
        .check(
            filament_semantic_value::checking::CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let foreign = fsl_package::CheckedPackage::link(graph);
    let clause = &foreign.checked().state_clauses()[0];
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        clause.identity().clone(),
        clause.claim().clone(),
    );
    with_owner(&world, |owner| {
        let fixture = FixtureContext::new();
        assert!(matches!(
            fsl_analyze::contract_check::select_package_contract(
                owner, &claim, fixture.bounds(), fixture.storage(),
            ),
            Ok(Err(fsl_replay::contract_check::ContractSelection::NoForm))
        ));
    });
}

#[test]
#[trace("FR-940-AC-28", "FR-1051-AC-16", "FSpec-FR-485-AC-18")]
fn package_replay_recomputes_a_preserved_invariant_instead_of_trusting_a_forged_violation() {
    let world = crate::graph_world::config_world_over(
        "",
        "invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n\
         invariant Small using v on Config::ConfigVersion at current { self.versionNumber <= 2 }\n",
        &["a"],
        &[vec![0]],
    );
    let small = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Small")
        .unwrap();
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        small.identity().clone(),
        small.claim().clone(),
    );
    with_owner(&world, |owner| {
        let low =
            result_with_replay(&world, Some(owner), "Low", |request, honest, ctx| {
                assert!(
                    matches!(
                        fsl_replay::contract_check::replay_contract_counterexample(request, honest, ctx),
                        Ok(Some(_))
                    ),
                    "the genuine package violation is a positive replay control"
                );
                let copy_value = |value: &filament_exact::Value| {
                    value.checked_copy(ctx.bounds(), ctx.builder())
                        .expect("the admitted fixture value copies within the route bounds")
                };
                assert!(honest.undefined.is_none(), "the original invariant is false");
                let forged = fsl_replay::contract_check::ContractCounterexample {
                    obligation: honest.obligation,
                    violated: claim.clone(),
                    bound: honest.bound,
                    executions: honest.executions.iter().map(|execution| {
                        fsl_replay::contract_check::ContractExecution {
                            operation: execution.operation.clone(),
                            transition: execution.transition.clone(),
                            subject: execution.subject.as_ref().map(|subject| {
                                filament_exact::ObjectReference::construct(
                                    filament_exact::UniverseId::construct(
                                        subject.universe().root_type().clone(),
                                        ctx.bounds(),
                                        ctx.builder(),
                                    )
                                    .expect("the fixture universe copies within limits"),
                                    subject
                                        .object_type()
                                        .checked_copy(ctx.bounds(), ctx.builder())
                                        .expect("the fixture object type copies within limits"),
                                    filament_exact::ObjectId::construct(
                                        subject.object().as_str().to_owned(),
                                        ctx.bounds(),
                                        ctx.builder(),
                                    )
                                    .expect("the fixture object id copies within limits"),
                                    ctx.bounds(),
                                    ctx.builder(),
                                )
                                .expect("the fixture subject copies within limits")
                            }),
                            context: execution.context.clone(),
                            abstract_arguments: execution.abstract_arguments.as_ref().map(
                                |(declaration, values)| (
                                    declaration.clone(),
                                    values.iter().map(&copy_value).collect(),
                                ),
                            ),
                            pre_state: execution.pre_state.clone(),
                            arguments: execution.arguments.iter().map(&copy_value).collect(),
                            result: execution.result.as_ref().map(&copy_value),
                            post_state: execution.post_state.clone(),
                        }
                    }).collect(),
                    undefined: None,
                };
                let request = fsl_replay::contract_check::ContractReplayRequest {
                    subject: fsl_replay::CheckedSubject {
                        package: request.subject.package,
                        binding: request.subject.binding.clone(),
                        limits: request.subject.limits,
                        proof_bounds: request.subject.proof_bounds.iter()
                            .map(FixtureCheckedCopy::fixture_copy).collect(),
                        reference_budget: request.subject.reference_budget.clone(),
                    },
                    claim: claim.clone(),
                    abstract_initial: request.abstract_initial.clone(),
                };
                assert!(matches!(
                fsl_replay::contract_check::replay_contract_counterexample(&request, &forged, ctx),
                Ok(None)
            ), "the package's own preserved invariant rejects the producer's substituted claim");
            });
        assert_eq!(low["result"], "refuted");
        assert_eq!(result(&world, Some(owner), "Small")["result"], "proved");
    });
}

#[test]
#[trace("FR-940-AC-28")]
fn package_invariant_over_a_bound_frame_refuses_without_running_a_contract_check() {
    let world = World::with_profiles(
        config_version(),
        "profile m = \"filament.model.complete/v1\";\n",
        &format!("{CONFIG_CONTRACT}\ninvariant Low using v on Config::ConfigVersion at current {{ self.versionNumber <= 1 }}\nabstraction A using v {{\noperation Config::ConfigVersion::attemptUpdate to \"store::update\" receiver \"self\" ();\n}}"),
        &[&[("a", &[("versionNumber", 0)])]],
    );
    let source = result_with_replay(&world, None, "Low", |_, _, _| {
        panic!("a bound invariant cannot produce a violation without an implementation engine")
    });
    assert_eq!(
        source,
        json!({"result":"unsupported", "form":"invariant", "reason":"no-implementation-engine"})
    );
    with_owner(&world, |owner| {
        assert_eq!(
            result_with_replay(&world, Some(owner), "Low", |_, _, _| panic!(
                "the admitted frame binding must refuse before producing a violation"
            )),
            source
        );
    });
}

#[test]
#[trace("FR-940-AC-28", "FR-940-AC-33")]
fn authored_requests_authenticate_the_full_selection_before_check_and_received_replay() {
    use fsl_analyze::contract_check::{read_received, ContractRefusal, ReceivedContract};
    let world = crate::graph_world::config_world_over(
        "",
        "invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n\
         invariant Small using v on Config::ConfigVersion at current { self.versionNumber <= 2 }\n",
        &["a"],
        &[vec![0]],
    );
    with_owner(&world, |owner| {
        for owner in [None, Some(owner)] {
            let (low, document) = received_document(&world, owner, "Low");
            assert_eq!(low["result"], "refuted");
            assert_eq!(result(&world, owner, "Small")["result"], "proved");
            let fixture = FixtureContext::new();
            let mut ctx = fsl_replay_spine::route::route_ctx(
                fixture.bounds(),
                filament_eval::StorageLimits::default(),
            );
            let selected = |name| {
                let clause = world
                    .package
                    .checked()
                    .state_clauses()
                    .iter()
                    .find(|clause| clause.name() == name)
                    .unwrap();
                let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
                    clause.identity().clone(),
                    clause.claim().clone(),
                );
                match owner {
                    Some(owner) => {
                        fsl_analyze::contract_check::select_package_contract(
                            owner, &occurrence, fixture.bounds(), fixture.storage(),
                        )
                    }
                    None => fsl_engine_kernel::contract_selection::select_contract(
                        &world.package,
                        &occurrence,
                        fixture.bounds(),
                        fixture.storage(),
                    ),
                }
                .expect("the original selection fits fixture bounds")
                .unwrap()
            };
            let wrong_target = || {
                let mut wrong = selected("Low");
                wrong.target = selected("Small").target;
                wrong
            };
            let wrong_bound = || {
                let mut wrong = selected("Low");
                wrong.bound = !wrong.bound;
                wrong
            };
            let wrong_form = || {
                let mut wrong = selected("Low");
                wrong.form = fsl_replay::contract_check::ContractForm::Clause;
                wrong
            };
            let forgeries: [&dyn Fn() -> fsl_replay::contract_check::ContractClaim; 3] =
                [&wrong_target, &wrong_bound, &wrong_form];
            for forged_claim in forgeries {
                let request = || {
                    let mut subject = world.subject(&["a"]).simulation;
                    if let Some(owner) = owner {
                        subject.input = owner.input();
                    }
                    ContractRequest {
                        package: owner.is_none().then_some(&world.package),
                        input: None,
                        claim: forged_claim(),
                        subject,
                        abstract_subject: None,
                        max_cases: None,
                    }
                };
                assert!(
                    matches!(
                        check_contract::<()>(
                            request(),
                            &mut ctx,
                            |_, _, _, _| panic!("mixed selection is refused before replay")
                        ),
                        Err(ContractRefusal::Admission)
                    ),
                    "the complete authored selection is authenticated before deciding"
                );
                assert!(
                    matches!(
                        read_received::<()>(
                            request(),
                            &document,
                            &mut ctx,
                            |_, _, _, _| -> Result<ReceivedContract<()>, ContractRefusal> {
                                panic!("mixed selection is refused before received replay")
                            }
                        ),
                        Err(ContractRefusal::Admission)
                    ),
                    "received replay authenticates the same complete authored selection"
                );
            }
        }
    });
}

#[test]
#[trace("FR-940-AC-28", "FSpec-FR-485-AC-7", "FSpec-FR-485-AC-5")]
fn missing_binding_item_results_name_the_original_declaration_and_preserve_a_bound_post_sibling() {
    use crate::analyze_cli_support::request_over;
    for (typed, population_bound, missing) in [
        (false, true, "ConfigVersion"),
        (true, false, "config_history"),
        (true, true, ""),
    ] {
        let object = if typed {
            "type Config::ConfigVersion to \"store::Version\" { versionNumber to \"number\"; };"
        } else {
            ""
        };
        let population = if population_bound {
            "population Config::config_history to \"store::history\";"
        } else {
            ""
        };
        let world = World::with_profiles(config_version(),
            "profile m = \"filament.model.complete/v1\";\n",
            &format!("{CONFIG_CONTRACT}\nbound HistoryBound on Config::config_history [1]\npost Bounded using v on Config::ConfigVersion::attemptUpdate {{ self.versionNumber >= 0 }}\npost Sibling using v on Config::ConfigVersion::attemptUpdate {{ true }}\nabstraction A using v {{ {object}\n{population}\noperation Config::ConfigVersion::attemptUpdate to \"store::update\" receiver \"self\" ();\n}}"),
            &[&[("a", &[("versionNumber", 0)])]],
        );
        let ws = Workspace::new(&format!(
            "missing-contract-binding-{typed}-{population_bound}"
        ));
        // Independent declared object/population domains share this one admitted
        // model, while the sibling retains all three of its real bindings.
        let unit = std::str::from_utf8(world.source_bytes())
            .unwrap()
            .replace(
                "post Sibling using v on Config::ConfigVersion",
                "post Sibling using v on Config::SiblingVersion",
            )
            .replace(
                "abstraction A using v {",
                r#"bound SiblingHistory on Config::siblings [1]
abstraction A using v {
type Config::SiblingVersion to "bound::Version" { versionNumber to "number"; };
population Config::siblings to "bound::history";
operation Config::SiblingVersion::attemptUpdate to "bound::update" receiver "self" ();"#,
            );
        let mut model: Value = serde_json::from_slice(world.document_bytes()).unwrap();
        let original = model["types"]
            .as_array()
            .unwrap()
            .iter()
            .find(|node| node["identity"] == "ix://test/config/ConfigVersion")
            .unwrap();
        let sibling_type: Value = serde_json::from_str(&original.to_string().replace(
            "ix://test/config/ConfigVersion",
            "ix://test/config/SiblingVersion",
        ))
        .unwrap();
        model["types"].as_array_mut().unwrap().push(sibling_type);
        let mut sibling_population: Value = serde_json::from_str(
            &model["populations"][0]
                .to_string()
                .replace(
                    "ix://test/config/config_history",
                    "ix://test/config/siblings",
                )
                .replace(
                    "ix://test/config/ConfigVersion",
                    "ix://test/config/SiblingVersion",
                ),
        )
        .unwrap();
        sibling_population["members"] = json!(["ix://test/config/SiblingVersion"]);
        model["populations"]
            .as_array_mut()
            .unwrap()
            .push(sibling_population);
        let (_, bytes) = world.snapshot_bytes().next().unwrap();
        let mut snapshot: Value = serde_json::from_slice(bytes).unwrap();
        let mut sibling_population = snapshot["populations"][0].clone();
        sibling_population["population"] = json!("ix://test/config/siblings");
        sibling_population["objects"][0]["type"] = json!("ix://test/config/SiblingVersion");
        snapshot["populations"]
            .as_array_mut()
            .unwrap()
            .push(sibling_population);
        let path = request_over(
            &ws,
            &unit,
            &serde_json::to_vec(&model).unwrap(),
            &[serde_json::to_vec(&snapshot).unwrap()],
            json!({"items":[{"claim":"Bounded", "kind":"operation-contract"}, {"claim":"Sibling", "kind":"operation-contract"}]}),
        );
        let request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        let source = analyze(&path);
        assert_eq!(
            source.document()["items"].as_array().map(Vec::len),
            Some(2),
            "the genuine two-object source request settles items: {}",
            source.document()
        );
        let (members, _) = package_selection(&ws, &request["request"]);
        std::fs::remove_file(ws.path("program.fsl")).unwrap();
        std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
        let package = analyze(
            &ws.write(
                "package.json",
                json!({"format":"native-analyze/1", "request":members})
                    .to_string()
                    .as_bytes(),
            ),
        );
        assert_eq!(package.exit, source.exit, "{}", package.document());
        assert!(
            package.document()["items"]
                .as_array()
                .is_some_and(|items| items.len() == 2),
            "the source-removed package request settles both items: {}",
            package.document()
        );
        for index in 0..2 {
            assert_eq!(
                package.item(index)["record"],
                source.item(index)["record"],
                "{}",
                package.document()
            );
        }
        let item = package.item(0);
        if missing.is_empty() {
            assert_eq!(label(&item), "unsupported", "{item}");
            assert_eq!(
                item["record"]["cause"]["refusal"], "no-implementation-engine",
                "{item}"
            );
        } else {
            assert_eq!(label(&item), "declined", "{item}");
            assert_eq!(
                item["record"]["cause"]["kind"], "incomplete-input",
                "{item}"
            );
            assert_eq!(
                item["record"]["diagnostic"]["code"], "missing_declaration",
                "{item}"
            );
            assert_eq!(
                item["record"]["diagnostic"]["cause"], "missing-name",
                "{item}"
            );
            assert_eq!(
                item["record"]["diagnostic"]["detail"]["declaration"],
                json!({"package":"test/config", "node":format!("ix://test/config/{missing}")}),
                "{item}"
            );
        }
        let sibling = package.item(1);
        assert_eq!(
            label(&sibling),
            "unsupported",
            "the bound sibling is unaffected: {sibling}"
        );
        assert_eq!(
            sibling["record"]["cause"]["refusal"], "no-implementation-engine",
            "{sibling}"
        );
    }
}

#[test]
#[trace("FR-940-AC-28", "FR-940-AC-33")]
fn foreign_source_owners_cannot_answer_a_bound_request_before_subject_authentication() {
    use fsl_analyze::contract_check::{read_received, ContractInput, ContractRefusal};
    let original = crate::graph_world::config_world_over(
        "",
        "invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n",
        &["a"],
        &[vec![0]],
    );
    let foreign = World::with_profiles(config_version(),
        "profile m = \"filament.model.complete/v1\";\n",
        &format!("{CONFIG_CONTRACT}\npost Bound using v on Config::ConfigVersion::attemptUpdate {{ self.versionNumber >= 0 }}\nabstraction A using v {{\ntype Config::ConfigVersion to \"store::Version\" {{ versionNumber to \"number\"; }};\npopulation Config::config_history to \"store::history\";\noperation Config::ConfigVersion::attemptUpdate to \"store::update\" receiver \"self\" ();\n}}"),
        &[&[("a", &[("versionNumber", 0)])]],
    );
    let (_, document) = received_document(&original, None, "Low");
    let clause = foreign
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Bound")
        .unwrap();
    let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
        clause.identity().clone(),
        clause.claim().clone(),
    );
    let fixture = FixtureContext::new();
    let foreign_claim = || {
        fsl_engine_kernel::contract_selection::select_contract(
            &foreign.package, &occurrence, fixture.bounds(), fixture.storage(),
        )
        .expect("the foreign selection fits fixture bounds")
        .unwrap()
    };
    assert!(foreign_claim().bound());
    with_owner(&foreign, |foreign_owner| {
        for owner in [None, Some(foreign_owner)] {
            assert_eq!(
                result(&foreign, owner, "Bound"),
                json!({"result":"unsupported", "form":"clause", "reason":"no-implementation-engine"}),
                "an honest bound post retains its refusal"
            );
            let mut subject = foreign.subject(&["a"]).simulation;
            if let Some(owner) = owner {
                subject.input = owner.input();
            }
            let request = ContractRequest {
                package: owner.is_none().then_some(&foreign.package),
                input: None,
                claim: foreign_claim(),
                subject,
                abstract_subject: None,
                max_cases: None,
            };
            let mut ctx = fsl_replay_spine::route::route_ctx(
                fixture.bounds(),
                filament_eval::StorageLimits::default(),
            );
            assert!(matches!(
                read_received::<()>(request, &document, &mut ctx, |_, _, _, _| panic!(
                    "honest bound request refuses without an implementation engine"
                )),
                Err(ContractRefusal::Unsupported(_, _))
            ));
        }
    });
    with_owner(&original, |owner| {
        for package_subject in [false, true] {
            for explicit_input in [false, true] {
                let mut ctx = fsl_replay_spine::route::route_ctx(
                    fixture.bounds(),
                    filament_eval::StorageLimits::default(),
                );
                let request = || {
                    let mut subject = original.subject(&["a"]).simulation;
                    if package_subject {
                        subject.input = owner.input();
                    }
                    ContractRequest {
                        package: (!explicit_input).then_some(&foreign.package),
                        input: explicit_input
                            .then_some(ContractInput::SourcePackage(&foreign.package)),
                        claim: foreign_claim(),
                        subject,
                        abstract_subject: None,
                        max_cases: None,
                    }
                };
                assert!(
                    matches!(
                        check_contract::<()>(
                            request(),
                            &mut ctx,
                            |_, _, _, _| panic!("foreign owner never reaches replay")
                        ),
                        Err(ContractRefusal::Admission)
                    ),
                    "source owner identity is checked before a bound refusal"
                );
                assert!(
                    matches!(
                        read_received::<()>(request(), &document, &mut ctx, |_, _, _, _| panic!(
                            "foreign source never overrides a package-owned subject"
                        )),
                        Err(ContractRefusal::Admission)
                    ),
                    "received replay authenticates the original subject before a bound refusal"
                );
            }
        }
    });
}
