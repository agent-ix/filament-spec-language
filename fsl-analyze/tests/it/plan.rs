// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-753 coordinator preflight and dispatch through the existing engines.

use std::cell::RefCell;
use std::collections::BTreeMap;

use filament_exact::Cancel;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{
    AnalyzeLimits, ClaimItem, DeadlineSupply, DispositionDiagnostic, Engine, Engines,
};
use fsl_analyze::plan::{
    execute_plan as execute_resolved_plan, PlanInputs, PlanOutcome, PlanPackage, PlanRefusal,
    PlanResult, PlanStatus, ResolvedPlan,
};
use fsl_foundation::diagnostic::StageFailure;
use fsl_package::verification_plan::{VerificationPlan, VerificationPlanRefusal};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureContext};
use fsl_route::routing::RouteDisposition;
use fsl_route::{CandidateOutcome, NegotiationOutcome};
use ix_trace_rs::trace;
use serde_json::json;

use crate::clause_item::world;
use crate::model_world::World;

#[path = "plan/fault_ownership.rs"]
mod fault_ownership;
#[path = "plan/review_controls.rs"]
mod review_controls;

fn execute_plan(
    package: &fsl_package::CheckedPackage,
    document: &VerificationPlan,
    inputs: &PlanInputs<'_>,
    engines: &Engines,
    negotiate: &mut dyn Negotiate,
    limits: &AnalyzeLimits,
    cancel: &Cancel,
) -> Result<fsl_foundation::diagnostic::Staged<PlanOutcome>, StageFailure<PlanRefusal>> {
    let plan = ResolvedPlan::admit(PlanPackage::Source(package), document, limits, cancel)?;
    execute_resolved_plan(&plan, inputs, engines, negotiate, limits, cancel)
}

#[derive(Default)]
struct Recording {
    calls: RefCell<Vec<usize>>,
    items: RefCell<Vec<RecordedItem>>,
    refuse: bool,
}

struct RecordedItem {
    claim: filament_semantic_value::provenance::OccurrenceKey,
    kind: filament_checked::model::capability::Capability,
    extent: fsl_route::request::ExtentClassification,
    candidates: Vec<fsl_route::Candidate>,
    max_cases: Option<std::num::NonZeroU64>,
    probabilistic: Option<(fsl_route::EvidenceKind, Option<u64>)>,
}

impl Negotiate for Recording {
    fn negotiate(
        &mut self,
        item: &ClaimItem,
        candidates: &CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<(RouteDisposition, Option<DispositionDiagnostic>), filament_exact::Stop> {
        self.calls.borrow_mut().push(item.request_index.get());
        self.items.borrow_mut().push(RecordedItem {
            claim: item.claim.clone(),
            kind: item.kind,
            extent: item.extent,
            candidates: item.candidates.clone(),
            max_cases: item.options.max_cases,
            probabilistic: match &item.form {
                Some(fsl_analyze::analyze::ItemForm::Probabilistic(form)) => {
                    Some((form.evidence, form.seed))
                }
                _ => None,
            },
        });
        if self.refuse {
            return Ok((
                RouteDisposition::Unsupported,
                Some(DispositionDiagnostic::new(
                    NegotiationOutcome::UnsupportedRequestedCapability.code(),
                )),
            ));
        }
        Ok(match candidates {
            CandidateOutcome::Candidates(set) if set.candidates().len() == 1 => (
                RouteDisposition::Supported(set.candidates()[0].clone()),
                None,
            ),
            _ => (
                RouteDisposition::Unsupported,
                Some(DispositionDiagnostic::new(
                    NegotiationOutcome::UnsupportedRequestedCapability.code(),
                )),
            ),
        })
    }
}

fn plan(world: &World, steps: &[(&str, &str)], edges: &[(&str, &str)]) -> VerificationPlan {
    let clause = &world.package.checked().temporal_clauses()[0];
    let nodes: Vec<_> = steps
        .iter()
        .map(|(name, method)| {
            json!({
                "name": name,
                "claim": {
                    "node": fsl_package::wire_id::structural_id(&clause.identity()),
                    "occurrence": {"role": "claim", "ordinal": clause.claim().ordinal()},
                },
                "method": fsl_package::VerificationPlanMethod::named(method, true).expect("closed fixture method"),
                "domain": {"package": "test/counter", "node": "ix://test/counter/Counter"},
                "bound": "5",
            })
        })
        .collect();
    serde_json::from_value(json!({
        "format": "filament.verification-plan/v1", "package": world.package.checked().package_name(),
        "plan": {"name": "Release", "qualified_name": ["Release"],
            "source_location": {"source": {"authority": "test", "identity": "plan"}, "start": 0, "end": 1}},
        "profile": "p", "nodes": nodes,
        "edges": edges.iter().map(|(from, to)| json!({"from": from, "to": to, "type": "requires"})).collect::<Vec<_>>(),
    })).expect("plan document")
}

fn inputs<'a>(world: &'a World, plan: &VerificationPlan) -> PlanInputs<'a> {
    PlanInputs {
        backend: None,
        backend_options: BTreeMap::new(),
        bindings: plan
            .nodes
            .iter()
            .map(|step| (step.name.clone(), world.binding(&["c"])))
            .collect(),
        provision: world.extra.provision.clone(),
        seed: Some(7),
        max_trace_length: None,
        max_value_bits: None,
        certification: fsl_replay::CertificationPolicy::AdmitAny,
    }
}

#[test]
#[trace("FR-753-AC-5", "FR-753-AC-8", "FR-356-AC-14")]
fn native_plan_reader_and_executor_keep_deep_blocked_identity_and_preflight_order() {
    use fsl_package::verification_plan::{
        read_verification_plan, VerificationPlanNodeIdentity, VerificationPlanPathSegment,
    };
    use fsl_package::write_verification_plan;
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let world = holding_world();
            let mut document = plan(
                &world,
                &[("safe", "model_check"), ("later", "model_check")],
                &[("later", "safe")],
            );
            let mut identity = VerificationPlanNodeIdentity {
                package: "deepest".into(),
                path: vec![],
                ordinal: u64::MAX,
            };
            for _ in 0..100_000 {
                identity = VerificationPlanNodeIdentity {
                    package: "nested".into(),
                    path: vec![VerificationPlanPathSegment::Node(Box::new(identity))],
                    ordinal: 0,
                };
            }
            document.nodes[1].claim.node = identity;
            let bytes =
                write_verification_plan(&document).expect("native writer traverses the identity");
            let mut document = read_verification_plan(world.package.as_ref(), &bytes)
                .expect("native reader admits the same plan");
            let mut negotiate = Recording {
                refuse: true,
                ..Recording::default()
            };
            let engines = Engines::fsl().expect("real registry");
            let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
            let failure = execute_plan(
                &world.package,
                &document,
                &inputs(&world, &document),
                &engines,
                &mut negotiate,
                &limits,
                &Cancel::new(),
            )
            .expect_err("every node is resolved before a prerequisite can block it");
            let StageFailure::Refused(PlanRefusal::InvalidMember { pointer, .. }) = failure else {
                panic!("the absent deep claim is a typed document refusal");
            };
            assert_eq!(pointer, "/nodes/1/claim/node/package");
            assert!(negotiate.calls.borrow().is_empty());
            document.nodes[1].method =
                fsl_package::VerificationPlanMethod::named("model_based_test", true).unwrap();
            let calls = negotiate.calls.borrow().len();
            let failure = execute_plan(
                &world.package,
                &document,
                &inputs(&world, &document),
                &engines,
                &mut negotiate,
                &limits,
                &Cancel::new(),
            )
            .expect_err("an unknown model-based-test claim still fails consumer preflight");
            let StageFailure::Refused(PlanRefusal::InvalidMember { pointer, .. }) = failure else {
                panic!("the tester uses that same resolved-document refusal");
            };
            assert_eq!(pointer, "/nodes/1/claim/node/package");
            assert_eq!(negotiate.calls.borrow().len(), calls);
            document.format = "invalid".into();
            document.package = "different-package".into();
            document.nodes[1].name = document.nodes[0].name.clone();
            let calls = negotiate.calls.borrow().len();
            let failure = execute_plan(
                &world.package,
                &document,
                &inputs(&world, &document),
                &engines,
                &mut negotiate,
                &limits,
                &Cancel::new(),
            )
            .expect_err("format fails before package, graph, inputs and negotiation");
            let StageFailure::Refused(PlanRefusal::Reader(
                VerificationPlanRefusal::InvalidDocument { reason },
            )) = failure
            else {
                panic!("format owns the first refusal");
            };
            assert_eq!(reason, "unsupported format \"invalid\"");
            assert_eq!(negotiate.calls.borrow().len(), calls);
            document.format = "filament.verification-plan/v1".into();
            let failure = execute_plan(
                &world.package,
                &document,
                &inputs(&world, &document),
                &engines,
                &mut negotiate,
                &limits,
                &Cancel::new(),
            )
            .expect_err("package identity fails before graph and consumer validation");
            let StageFailure::Refused(PlanRefusal::Reader(
                VerificationPlanRefusal::PackageIdentityMismatch { expected, actual },
            )) = failure
            else {
                panic!("package identity owns the next refusal");
            };
            assert_eq!(expected, world.package.checked().package_name());
            assert_eq!(actual, "different-package");
            document.package = expected;
            let failure = execute_plan(
                &world.package,
                &document,
                &inputs(&world, &document),
                &engines,
                &mut negotiate,
                &limits,
                &Cancel::new(),
            )
            .expect_err("graph validation precedes the unknown consumer claim");
            let StageFailure::Refused(PlanRefusal::Reader(
                VerificationPlanRefusal::InvalidDocument { reason },
            )) = failure
            else {
                panic!("the duplicate node owns the next refusal");
            };
            assert_eq!(reason, "empty or duplicate node name \"safe\"");
            assert_eq!(negotiate.calls.borrow().len(), calls);
        })
        .expect("small-stack worker starts")
        .join()
        .expect("coordinator and normal owner teardown fit the small stack");
}

#[trace("FR-753-AC-8")]
#[test]
fn a_malformed_later_step_refuses_before_any_negotiation_even_when_blocked() {
    let world = holding_world();
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    for (mutation, pointer) in [
        (0, "/nodes/1/claim/occurrence/ordinal"),
        (1, "/nodes/1/domain/node"),
        (2, "/nodes/1/method/kind"),
        (3, "/nodes/1/bound"),
    ] {
        let mut document = plan(
            &world,
            &[("safe", "model_check"), ("later", "model_check")],
            &[("later", "safe")],
        );
        match mutation {
            0 => document.nodes[1].claim.occurrence.ordinal = u64::MAX,
            1 => document.nodes[1].domain.node = "ix://absent/Counter".into(),
            2 => document.nodes[1].method.kind = "value-validity".into(),
            3 => document.nodes[1].bound = Some("0".into()),
            _ => unreachable!(),
        }
        let mut negotiation = Recording {
            refuse: true,
            ..Recording::default()
        };
        let failure = execute_plan(
            &world.package,
            &document,
            &inputs(&world, &document),
            &Engines::default(),
            &mut negotiation,
            &limits,
            &Cancel::new(),
        )
        .expect_err("complete preflight refuses the later node");
        let StageFailure::Refused(refusal @ PlanRefusal::InvalidMember { .. }) = failure else {
            panic!("a located plan refusal")
        };
        assert_eq!(
            refusal.catalog_code(),
            CatalogCode::new("invalid_runtime_input", "invalid-value")
        );
        let PlanRefusal::InvalidMember {
            pointer: actual, ..
        } = refusal
        else {
            unreachable!()
        };
        assert_eq!(actual, pointer);
        assert!(negotiation.calls.borrow().is_empty());
        assert!(negotiation.items.borrow().is_empty());
    }
}

fn value_world(parameter: &str) -> World {
    value_world_with(&format!(
        "function Subject using v(x: {parameter}): Boolean pure {{ x = x }}\n"
    ))
}

fn value_world_with(declarations: &str) -> World {
    World::with_kernel_functions(
        crate::model_world::counter(),
        crate::counter::CONTRACT,
        declarations,
        crate::model_world::INFINITE,
        &[crate::model_world::Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(c.value <= 1)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    )
}

fn select_value_claim(
    world: &World,
    node: &mut fsl_package::verification_plan::VerificationPlanNode,
) {
    let graph = world.package.checker_record();
    let callable = graph
        .checked()
        .functions()
        .callable("Subject")
        .expect("value function");
    let body = graph
        .semantic_graph()
        .node(callable.identity().clone())
        .and_then(|node| node.function_body())
        .expect("Boolean body");
    let (key, origin, _) = graph
        .occurrences(fixture_bounds(), fixture_storage())
        .expect("the fixture occurrences fit")
        .find(|(key, origin, _)| *key == body && origin.role().as_str() == "declaration")
        .expect("value declaration occurrence");
    node.claim.node = serde_json::from_value(
        serde_json::to_value(fsl_package::wire_id::structural_id(&key))
            .expect("structural identity"),
    )
    .expect("plan identity");
    node.claim.occurrence.role = filament_contract_model::CheckedOccurrenceRole::Declaration;
    node.claim.occurrence.ordinal = origin.ordinal();
    node.method =
        fsl_package::VerificationPlanMethod::named(&node.method.name, node.bound.is_some())
            .unwrap();
}

#[trace("FR-753-AC-4", "TC-2103")]
#[test]
fn value_generation_requires_only_its_consumed_bound_and_reports_catalog_fields() {
    let world = value_world("Integer");
    let mut plan = plan(
        &world,
        &[
            ("safe", "model_check"),
            ("value", "model_based_test"),
            ("later", "model_based_test"),
        ],
        &[],
    );
    select_value_claim(&world, &mut plan.nodes[1]);
    select_value_claim(&world, &mut plan.nodes[2]);
    let mut negotiate = Recording::default();
    let mut inputs = inputs(&world, &plan);
    let failure = execute_plan(
        &world.package,
        &plan,
        &inputs,
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect_err("unbounded value requires size, but no trace bound");
    let StageFailure::Refused(refusal @ PlanRefusal::MissingMember { .. }) = failure else {
        panic!("missing value size");
    };
    assert_eq!(
        refusal.catalog_code(),
        CatalogCode::new("invalid_runtime_input", "missing-member")
    );
    assert_eq!(
        refusal.catalog_fields(),
        Some(BTreeMap::from([
            ("member", "max_value_bits".into()),
            ("step", "value".into()),
        ]))
    );
    assert!(negotiate.calls.borrow().is_empty());
    inputs.max_value_bits = Some(8);
    let outcome = execute_plan(
        &world.package,
        &plan,
        &inputs,
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("the plan runs once its consumed size is supplied")
    .into_value();
    assert_eq!(*negotiate.calls.borrow(), [0]);
    for (name, disposition) in &outcome.dispositions[1..] {
        assert_eq!(disposition.status, PlanStatus::Tested, "{name}");
        assert_eq!(disposition.evidence.as_deref(), Some("tested"), "{name}");
        let Some(PlanResult::ModelBasedTest(record)) = &disposition.result else {
            panic!("{name} carries its FR-190 record: {disposition:?}");
        };
        assert_eq!(record.max_cases, 5, "{name}: the step bound is max_cases");
        assert_eq!(record.seed, 7, "{name}");
        assert_eq!(record.max_value_bits, Some(8), "{name}");
    }
}

#[trace("FR-753-AC-4", "TC-2103")]
#[test]
fn declared_finite_value_generation_consumes_neither_trace_nor_size() {
    for parameter in ["Int[0, 3]", "Text[0, 8; unicode-scalars]"] {
        let world = value_world(parameter);
        let mut plan = plan(&world, &[("value", "model_based_test")], &[]);
        select_value_claim(&world, &mut plan.nodes[0]);
        let mut negotiate = Recording::default();
        let outcome = execute_plan(
            &world.package,
            &plan,
            &inputs(&world, &plan),
            &Engines::default(),
            &mut negotiate,
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &Cancel::new(),
        )
        .expect("a finite value runs on the FR-752 entry without generation bounds")
        .into_value();
        let (_, disposition) = &outcome.dispositions[0];
        assert_eq!(disposition.status, PlanStatus::Tested, "{parameter}");
        let Some(PlanResult::ModelBasedTest(record)) = &disposition.result else {
            panic!("{parameter}: the FR-190 record: {disposition:?}");
        };
        assert_eq!(record.max_value_bits, None, "{parameter}");
        assert!(negotiate.calls.borrow().is_empty());
    }
}

#[trace("FR-753-AC-5", "TC-3028")]
#[test]
fn value_check_negotiates_value_validity_without_generation_inputs() {
    let world = value_world("Integer");
    let mut plan = plan(&world, &[("value", "value_check")], &[]);
    select_value_claim(&world, &mut plan.nodes[0]);
    let mut negotiate = Recording::default();
    let outcome = execute_plan(
        &world.package,
        &plan,
        &inputs(&world, &plan),
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("negotiated value route")
    .into_value();
    assert_eq!(*negotiate.calls.borrow(), [0]);
    let items = negotiate.items.borrow();
    assert_eq!(
        items[0].kind,
        filament_checked::model::capability::Capability::ValueValidity
    );
    assert_eq!(outcome.dispositions[0].1.status, PlanStatus::Unsupported);
    assert_eq!(outcome.dispositions[0].1.evidence, None);
    let Some(PlanResult::Analysis(record)) = &outcome.dispositions[0].1.result else {
        panic!("value terminal record");
    };
    assert_eq!(
        record.diagnostic_detail().expect("unsupported kind")["kind"],
        "value-validity"
    );
}

#[test]
#[trace("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
fn a_bounded_plan_cannot_enumerate_an_induction_through_a_named_value_checker() {
    let world = value_world_with(
        "predicate Subject using v(x: Integer): Boolean { x = x }
         predicate Base using v(x: Integer): Boolean { true }
         predicate Step using v(x: Integer, y: Integer): Boolean { false }
         function Rank using v(x: Integer): Integer pure { 0 }
         induction I of Subject { base Base; step Step; order Rank; }\n",
    );
    let mut plan = plan(&world, &[("value", "value_check")], &[]);
    select_value_claim(&world, &mut plan.nodes[0]);
    let mut inputs = inputs(&world, &plan);
    inputs.backend = Some(fsl_foundation::BackendId::new("value-checker"));
    let mut negotiate = Recording::default();
    let outcome = execute_plan(
        &world.package,
        &plan,
        &inputs,
        &Engines::fsl().unwrap(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .unwrap()
    .into_value();
    let negotiated = negotiate.items.borrow();
    assert!(negotiated[0].candidates.is_empty());
    assert!(matches!(
        negotiated[0].extent,
        fsl_route::request::ExtentClassification::Unbounded { .. }
    ));
    let step = &outcome.dispositions[0].1;
    assert_eq!(step.status, PlanStatus::Unsupported);
    let Some(PlanResult::Analysis(record)) = &step.result else {
        panic!("expected an unsupported record")
    };
    let detail = record.diagnostic_detail().unwrap();
    assert_eq!(detail["kind"], "induction");
    assert_eq!(detail["extent"], "unbounded");
}

/// FR-1052 (TC-3240): a verification plan step proved by a process provider,
/// trusted, settles `inconclusive` when the run requires certified proofs.
#[trace("TC-3240", "FR-1052-AC-13")]
#[test]
fn a_plan_that_requires_certified_proofs_withholds_a_provider_step() {
    use crate::provider_external_contract::{engines, EXTERNAL};
    let world = value_world("Integer");
    let mut plan = plan(&world, &[("value", "value_check")], &[]);
    select_value_claim(&world, &mut plan.nodes[0]);
    let (engines, _) = engines(
        fsl_analyze::provider::ProviderVerdict::Proved,
        true,
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        false,
    );
    for (certification, status) in [
        (
            fsl_replay::CertificationPolicy::AdmitAny,
            PlanStatus::Proved,
        ),
        (
            fsl_replay::CertificationPolicy::RequireCertified,
            PlanStatus::Inconclusive,
        ),
    ] {
        let mut inputs = inputs(&world, &plan);
        inputs.backend = Some(fsl_foundation::BackendId::new(EXTERNAL));
        inputs.certification = certification;
        let outcome = execute_plan(
            &world.package,
            &plan,
            &inputs,
            &engines,
            &mut Recording::default(),
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &Cancel::new(),
        )
        .expect("a provider route")
        .into_value();
        assert_eq!(outcome.dispositions[0].1.status, status);
    }
}

#[trace("FR-753-AC-4", "FR-753-AC-5", "TC-2103", "TC-3028")]
#[test]
fn an_exhausted_simulation_proves_nothing_and_blocks_its_dependents() {
    let world = world();
    let plan = plan(
        &world,
        &[("runs", "simulate"), ("dependent", "model_check")],
        &[("dependent", "runs")],
    );
    let mut negotiate = Recording::default();
    let outcome = execute_plan(
        &world.package,
        &plan,
        &inputs(&world, &plan),
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("simulation prerequisite")
    .into_value();
    // Simulation never evaluates the step's claim, so an exhausted run is
    // `inconclusive`: it satisfies no `requires` edge and its dependent is
    // blocked without being negotiated.
    assert!(negotiate.calls.borrow().is_empty());
    assert_eq!(outcome.dispositions[0].1.status, PlanStatus::Inconclusive);
    assert_eq!(
        outcome.dispositions[0].1.evidence.as_deref(),
        Some("simulation-runs")
    );
    assert_eq!(outcome.dispositions[1].1.status, PlanStatus::Blocked);
    assert_eq!(
        outcome.dispositions[1].1.blocked_by.as_deref(),
        Some("runs")
    );
}

#[trace("FR-753-AC-4", "TC-2103")]
#[test]
fn absent_initial_still_requires_the_first_state_trace_consumer() {
    let world = value_world("Integer");
    let mut plan = plan(
        &world,
        &[("value", "model_based_test"), ("state", "model_based_test")],
        &[],
    );
    select_value_claim(&world, &mut plan.nodes[0]);
    let mut inputs = inputs(&world, &plan);
    for binding in inputs.bindings.values_mut() {
        binding.initial.clear();
    }
    let mut negotiate = Recording::default();
    let failure = execute_plan(
        &world.package,
        &plan,
        &inputs,
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect_err("state trace bound precedes earlier value size consumer");
    assert!(
        matches!(failure, StageFailure::Refused(PlanRefusal::MissingMember {
        member: "max_trace_length", step,
    }) if step == "state")
    );
    assert!(negotiate.calls.borrow().is_empty());
}

#[trace("FR-753-AC-4", "TC-2103")]
#[test]
fn proved_prerequisite_runs_its_dependent_and_transitive_blocking_skips_descendants() {
    let world = World::new(
        crate::model_world::counter(),
        &format!(
            "{}invariant AtMostThree using v on M::Counter at current {{ self.value <= 3 }}\n",
            crate::counter::CONTRACT
        ),
        crate::model_world::INFINITE,
        &[crate::model_world::Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(c.value <= 3)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let plan = plan(
        &world,
        &[
            ("last", "model_check"),
            ("middle", "model_check"),
            ("first", "model_check"),
            ("independent", "model_check"),
        ],
        &[("last", "middle"), ("middle", "first")],
    );
    let mut engines = Engines::default();
    engines
        .with(Engine::model_check().expect("EN-1 manifest"))
        .expect("one engine");
    for (engines, calls, statuses) in [
        (&engines, vec![2, 1, 0, 3], vec![PlanStatus::Proved; 4]),
        (
            &Engines::default(),
            vec![2, 3],
            vec![
                PlanStatus::Blocked,
                PlanStatus::Blocked,
                PlanStatus::Unsupported,
                PlanStatus::Unsupported,
            ],
        ),
    ] {
        let mut negotiate = Recording::default();
        let outcome = execute_plan(
            &world.package,
            &plan,
            &inputs(&world, &plan),
            engines,
            &mut negotiate,
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &Cancel::new(),
        )
        .expect("dependency graph")
        .into_value();
        assert_eq!(*negotiate.calls.borrow(), calls);
        assert_eq!(
            outcome
                .dispositions
                .iter()
                .map(|(_, step)| step.status)
                .collect::<Vec<_>>(),
            statuses
        );
        if outcome.dispositions[0].1.status == PlanStatus::Blocked {
            assert_eq!(
                outcome.dispositions[0].1.blocked_by.as_deref(),
                Some("middle")
            );
            assert_eq!(
                outcome.dispositions[1].1.blocked_by.as_deref(),
                Some("first")
            );
        }
    }
}

#[trace("FR-753-AC-4", "FR-753-AC-5", "TC-2103", "TC-3028")]
#[test]
fn missing_trace_names_first_consumer_before_any_negotiation() {
    let world = world();
    let plan = plan(
        &world,
        &[
            ("safe", "model_check"),
            ("tested", "model_based_test"),
            ("other", "model_based_test"),
        ],
        &[],
    );
    let mut negotiate = Recording::default();
    let failure = execute_plan(
        &world.package,
        &plan,
        &inputs(&world, &plan),
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect_err("missing trace bound");
    assert!(
        matches!(failure, StageFailure::Refused(PlanRefusal::MissingMember {
        member: "max_trace_length", step,
    }) if step == "tested")
    );
    assert!(negotiate.calls.borrow().is_empty());
}

#[trace("FR-753-AC-5", "TC-3028")]
#[test]
fn package_identity_precedes_missing_inputs_and_names_both_identities() {
    let world = world();
    let mut plan = plan(&world, &[("tested", "model_based_test")], &[]);
    let expected = plan.package.clone();
    plan.package = "different-package".into();
    let mut negotiate = Recording::default();
    for max_trace_length in [Some(8), None] {
        let mut inputs = inputs(&world, &plan);
        inputs.bindings = BTreeMap::new();
        inputs.max_trace_length = max_trace_length;
        let failure = execute_plan(
            &world.package,
            &plan,
            &inputs,
            &Engines::default(),
            &mut negotiate,
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &Cancel::new(),
        )
        .expect_err("identity mismatch");
        assert!(matches!(failure, StageFailure::Refused(PlanRefusal::Reader(
            VerificationPlanRefusal::PackageIdentityMismatch { expected: wanted, actual }
        )) if wanted == expected && actual == "different-package"));
    }
    assert!(negotiate.calls.borrow().is_empty());
}

#[trace("FR-753-AC-4", "FR-753-AC-5", "TC-2103", "TC-3028")]
#[test]
fn unsupported_blocks_only_descendants_and_does_not_require_trace_bound() {
    let world = world();
    let plan = plan(
        &world,
        &[
            ("safe", "model_check"),
            ("independent", "model_check"),
            ("timely", "model_check"),
        ],
        &[("timely", "safe")],
    );
    let mut negotiate = Recording::default();
    let result = execute_plan(
        &world.package,
        &plan,
        &inputs(&world, &plan),
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("model-only plan")
    .into_value();
    assert_eq!(*negotiate.calls.borrow(), [0, 1]);
    assert_eq!(
        result
            .dispositions
            .iter()
            .map(|(name, step)| (name.as_str(), step.status))
            .collect::<Vec<_>>(),
        [
            ("safe", PlanStatus::Unsupported),
            ("independent", PlanStatus::Unsupported),
            ("timely", PlanStatus::Blocked)
        ]
    );
    let Some(PlanResult::Analysis(safe)) = result.dispositions[0].1.result.as_ref() else {
        panic!("terminal record");
    };
    let detail = safe
        .diagnostic_detail()
        .expect("unsupported kind and extent");
    assert_eq!(detail["kind"], "temporal-satisfaction");
    assert_eq!(detail["extent"], "bounded");
    assert_eq!(
        safe.diagnostic(),
        Some(NegotiationOutcome::UnsupportedRequestedCapability.code())
    );
    assert_eq!(result.dispositions[2].1.blocked_by.as_deref(), Some("safe"));
    assert!(result.dispositions[2].1.result.is_none());
}

#[trace("FR-753-AC-4", "TC-2103")]
#[test]
fn a_real_refutation_blocks_a_forward_dependent_but_runs_independent_work() {
    let world = world();
    let plan = plan(
        &world,
        &[
            ("timely", "model_check"),
            ("safe", "model_check"),
            ("independent", "model_check"),
        ],
        &[("timely", "safe")],
    );
    let mut engines = Engines::default();
    engines
        .with(Engine::model_check().expect("EN-1 manifest"))
        .expect("one engine");
    let mut negotiate = Recording::default();
    let result = execute_plan(
        &world.package,
        &plan,
        &inputs(&world, &plan),
        &engines,
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("plan executes")
    .into_value();
    assert_eq!(*negotiate.calls.borrow(), [1, 2]);
    assert_eq!(result.dispositions[0].1.status, PlanStatus::Blocked);
    assert_eq!(result.dispositions[1].1.status, PlanStatus::Refuted);
    assert_eq!(result.dispositions[2].1.status, PlanStatus::Refuted);
    assert_eq!(
        result.dispositions[1].1.evidence.as_deref(),
        Some("refutation")
    );
}

#[trace("FR-753-AC-4", "TC-2103", "FR-1038-AC-4")]
#[test]
fn missing_value_size_follows_trace_bound_and_names_first_unbounded_consumer() {
    let mut domain = crate::model_world::counter();
    domain.document = crate::counter::document(true);
    let world = World::new(
        domain,
        crate::counter::CONTRACT,
        crate::model_world::INFINITE,
        &[crate::model_world::Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(c.value <= 1)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let plan = plan(&world, &[("tested", "model_based_test")], &[]);
    let mut negotiate = Recording::default();
    let mut input = inputs(&world, &plan);
    let failure = execute_plan(
        &world.package,
        &plan,
        &input,
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect_err("trace first");
    assert!(matches!(
        failure,
        StageFailure::Refused(PlanRefusal::MissingMember {
            member: "max_trace_length",
            ..
        })
    ));
    input.max_trace_length = Some(8);
    let failure = execute_plan(
        &world.package,
        &plan,
        &input,
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect_err("value size next");
    assert!(
        matches!(failure, StageFailure::Refused(PlanRefusal::MissingMember {
        member: "max_value_bits", step,
    }) if step == "tested")
    );
    assert!(negotiate.calls.borrow().is_empty());
}

#[trace("FR-753-AC-5", "TC-3028")]
#[test]
fn reader_refusal_precedes_identity_and_missing_runtime_inputs() {
    let world = world();
    let mut plan = plan(&world, &[("tested", "model_based_test")], &[]);
    plan.format = "unknown-format".into();
    plan.package = "other".into();
    let mut negotiate = Recording::default();
    let failure = execute_plan(
        &world.package,
        &plan,
        &inputs(&world, &plan),
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect_err("format refusal");
    assert!(matches!(
        failure,
        StageFailure::Refused(PlanRefusal::Reader(
            VerificationPlanRefusal::InvalidDocument { .. }
        ))
    ));
    assert!(negotiate.calls.borrow().is_empty());
}

#[trace("FR-753-AC-4", "FR-753-AC-5", "TC-2103", "TC-3028")]
#[test]
fn initial_admission_precedes_missing_generation_bounds() {
    let world = world();
    let plan = plan(&world, &[("tested", "model_based_test")], &[]);
    let mut inputs = inputs(&world, &plan);
    inputs.bindings.get_mut("tested").expect("binding").initial =
        vec![fsl_semantics::model::observation::DocumentRef {
            authority: "test".into(),
            identity: "absent-snapshot".into(),
        }];
    let mut negotiate = Recording::default();
    let failure = execute_plan(
        &world.package,
        &plan,
        &inputs,
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect_err("initial refusal first");
    assert!(matches!(
        failure,
        StageFailure::Refused(PlanRefusal::Initial(_))
    ));
    assert!(negotiate.calls.borrow().is_empty());
}

#[trace("FR-753-AC-4", "TC-2103")]
#[test]
fn finite_model_generation_consumes_no_value_size_and_runs_on_the_model_based_test_entry() {
    let world = world();
    let plan = plan(&world, &[("tested", "model_based_test")], &[]);
    let mut inputs = inputs(&world, &plan);
    inputs.max_trace_length = Some(8);
    let mut negotiate = Recording::default();
    let outcome = execute_plan(
        &world.package,
        &plan,
        &inputs,
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("a finite model needs no value size")
    .into_value();
    let (name, disposition) = &outcome.dispositions[0];
    assert_eq!(name, "tested");
    let Some(PlanResult::ModelBasedTest(record)) = &disposition.result else {
        panic!("the FR-752 entry's FR-190 record: {disposition:?}");
    };
    assert_eq!(record.max_cases, 5);
    assert_eq!(record.seed, 7);
    assert_eq!(record.max_trace_length, 8);
    assert_eq!(record.max_value_bits, None);
    assert_eq!(disposition.status, PlanStatus::Refuted);
    assert!(negotiate.calls.borrow().is_empty(), "never negotiated");
}

#[trace("FR-753-AC-5", "TC-3028")]
#[test]
fn simulation_runs_on_its_language_route_without_negotiation() {
    let world = world();
    let plan = plan(&world, &[("runs", "simulate")], &[]);
    let mut negotiate = Recording::default();
    let result = execute_plan(
        &world.package,
        &plan,
        &inputs(&world, &plan),
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("simulation route")
    .into_value();
    assert!(negotiate.calls.borrow().is_empty());
    assert_eq!(result.dispositions.len(), 1);
    assert_eq!(
        result.dispositions[0].1.evidence.as_deref(),
        Some("simulation-runs")
    );
    let Some(PlanResult::Simulation(runs)) = &result.dispositions[0].1.result else {
        panic!("simulation runs");
    };
    assert_eq!(runs["kind"], "simulation");
    assert!(runs["coverage"].is_object(), "{runs}");
}

#[trace("FR-753-AC-4", "TC-2103")]
#[test]
fn blocked_by_names_first_prerequisite_in_source_order_not_edge_order() {
    let world = world();
    let plan = plan(
        &world,
        &[
            ("first", "model_check"),
            ("second", "model_check"),
            ("dependent", "model_check"),
        ],
        &[("dependent", "second"), ("dependent", "first")],
    );
    let mut negotiate = Recording::default();
    let result = execute_plan(
        &world.package,
        &plan,
        &inputs(&world, &plan),
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("plan")
    .into_value();
    assert_eq!(
        result.dispositions[2].1.blocked_by.as_deref(),
        Some("first")
    );
    assert_eq!(*negotiate.calls.borrow(), [0, 1]);
}

#[trace("FR-753-AC-2", "TC-2103")]
#[test]
fn direct_call_cycle_is_rejected_before_negotiation() {
    let world = world();
    let plan = plan(
        &world,
        &[("a", "model_check"), ("b", "model_check")],
        &[("a", "b"), ("b", "a")],
    );
    let mut negotiate = Recording::default();
    let failure = execute_plan(
        &world.package,
        &plan,
        &inputs(&world, &plan),
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect_err("requires cycle");
    assert!(matches!(failure, StageFailure::Refused(PlanRefusal::Reader(
        VerificationPlanRefusal::InvalidDocument { reason }
    )) if reason == "requires cycle"));
    assert!(negotiate.calls.borrow().is_empty());
}

#[trace("FR-753-AC-5", "TC-3028")]
#[test]
fn contract_method_negotiates_an_operation_contract_item() {
    let world = world();
    let mut plan = plan(&world, &[("contract", "contract_check")], &[]);
    let clause = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "Inc")
        .expect("postcondition");
    plan.nodes[0].claim.node = serde_json::from_value(
        serde_json::to_value(fsl_package::wire_id::structural_id(&clause.identity()))
            .expect("identity"),
    )
    .expect("plan identity");
    plan.nodes[0].claim.occurrence.ordinal = clause.claim().ordinal();
    plan.nodes[0].method.kind = "operation-contract".into();
    let mut negotiate = Recording::default();
    let result = execute_plan(
        &world.package,
        &plan,
        &inputs(&world, &plan),
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("contract route")
    .into_value();
    assert_eq!(*negotiate.calls.borrow(), [0]);
    let items = negotiate.items.borrow();
    assert_eq!(
        items[0].kind,
        filament_checked::model::capability::Capability::OperationContract
    );
    assert_eq!(items[0].max_cases.map(std::num::NonZeroU64::get), Some(5));
    assert_eq!(result.dispositions[0].1.status, PlanStatus::Unsupported);
    let Some(PlanResult::Analysis(record)) = &result.dispositions[0].1.result else {
        panic!("contract record");
    };
    assert_eq!(
        record.diagnostic(),
        Some(NegotiationOutcome::UnsupportedRequestedCapability.code())
    );
}

#[trace("FR-753-AC-5", "TC-3028")]
#[test]
fn probability_methods_keep_their_evidence_and_only_statistical_consumes_seed() {
    let model = crate::prob_world::service(
        "probabilistic P95 using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }",
    );
    let world = crate::prob_world::World::new(&model);
    let template = crate::clause_item::world();
    let mut plan = plan(
        &template,
        &[
            ("exact", "probabilistic_exact"),
            ("statistical", "probabilistic_statistical"),
        ],
        &[],
    );
    plan.package = world.package.checked().package_name().into();
    let claim = world.package.checked().probabilistic_model().claims()[0]
        .occurrence()
        .expect("claim occurrence");
    for (node, evidence) in plan.nodes.iter_mut().zip(["exact", "statistical"]) {
        node.claim.node = serde_json::from_value(
            serde_json::to_value(fsl_package::wire_id::structural_id(claim.node()))
                .expect("identity"),
        )
        .expect("plan identity");
        node.claim.occurrence.ordinal = claim.origin().ordinal();
        node.method.kind = "probabilistic-satisfaction".into();
        node.method.evidence_kind = vec![evidence.into()];
        node.domain.package = "test/service".into();
        node.domain.node = "ix://test/service/Server".into();
    }
    let inputs = PlanInputs {
        backend: None,
        backend_options: BTreeMap::new(),
        bindings: plan
            .nodes
            .iter()
            .map(|node| (node.name.clone(), world.binding()))
            .collect(),
        provision: world.extra.provision.clone(),
        seed: Some(7),
        max_trace_length: None,
        max_value_bits: None,
        certification: fsl_replay::CertificationPolicy::AdmitAny,
    };
    let mut negotiate = Recording {
        refuse: true,
        ..Recording::default()
    };
    let result = execute_plan(
        &world.package,
        &plan,
        &inputs,
        &Engines::fsl().expect("native manifests"),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("probability routes")
    .into_value();
    assert_eq!(result.dispositions.len(), 2);
    let items = negotiate.items.borrow();
    assert_eq!(items.len(), 2);
    for (item, evidence, seed, backend) in [
        (&items[0], fsl_route::EvidenceKind::Exact, None, "en-5"),
        (
            &items[1],
            fsl_route::EvidenceKind::Statistical,
            Some(7),
            "en-4",
        ),
    ] {
        assert_eq!(
            item.kind,
            filament_checked::model::capability::Capability::ProbabilisticSatisfaction
        );
        let Some((actual_evidence, actual_seed)) = item.probabilistic else {
            panic!("probabilistic item");
        };
        assert_eq!(actual_evidence, evidence);
        assert_eq!(actual_seed, seed);
        assert_eq!(
            item.candidates
                .iter()
                .map(|candidate| candidate.id().as_str())
                .collect::<Vec<_>>(),
            [backend]
        );
    }
}

/// A counter world whose clauses hold in every reachable state: `inc` stops
/// at 3 (`CanInc`), so `value <= 3` is never violated. `AtMostThree` is the
/// state invariant a `model_based_test` step checks.
fn holding_world() -> World {
    World::new(
        crate::model_world::counter(),
        &format!(
            "{}invariant AtMostThree using v on M::Counter at current {{ self.value <= 3 }}\n",
            crate::counter::CONTRACT
        ),
        crate::model_world::INFINITE,
        &[crate::model_world::Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(c.value <= 3)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    )
}

/// FR-753-AC-5: over `Release` with no `temporal-satisfaction` engine,
/// `safe` settles `unsupported`, `tested` runs on the FR-752 entry with
/// `max_cases` 500, the seed and `max_trace_length` 8 and settles `tested`,
/// and `timely` is blocked by `safe`; only `safe` is negotiated.
#[trace("FR-753-AC-5", "TC-3028")]
#[trace("FR-753-AC-4", "TC-2103")]
#[test]
fn release_dispatches_tested_to_the_model_based_test_entry_and_negotiates_safe_only() {
    let world = holding_world();
    let mut plan = plan(
        &world,
        &[
            ("safe", "model_check"),
            ("tested", "model_based_test"),
            ("timely", "model_check"),
        ],
        &[("timely", "safe")],
    );
    plan.nodes[0].bound = Some("20".into());
    plan.nodes[1].bound = Some("500".into());
    plan.nodes[2].bound = None;
    plan.nodes[2].method =
        fsl_package::VerificationPlanMethod::named("model_check", false).unwrap();
    select_invariant(&world, &mut plan.nodes[1]);
    let mut inputs = inputs(&world, &plan);
    inputs.max_trace_length = Some(8);
    let mut negotiate = Recording::default();
    let outcome = execute_plan(
        &world.package,
        &plan,
        &inputs,
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("Release runs")
    .into_value();
    assert_eq!(*negotiate.calls.borrow(), [0], "only `safe` is negotiated");
    let [(safe, safe_step), (tested, tested_step), (timely, timely_step)] =
        outcome.dispositions.as_slice()
    else {
        panic!("one disposition per node: {:?}", outcome.dispositions);
    };
    assert_eq!(
        (safe.as_str(), safe_step.status),
        ("safe", PlanStatus::Unsupported)
    );
    let Some(PlanResult::Analysis(record)) = &safe_step.result else {
        panic!("safe's terminal record");
    };
    assert_eq!(
        record.diagnostic(),
        Some(NegotiationOutcome::UnsupportedRequestedCapability.code())
    );
    assert_eq!(tested, "tested");
    let Some(PlanResult::ModelBasedTest(record)) = &tested_step.result else {
        panic!("tested's FR-190 record: {tested_step:?}");
    };
    assert_eq!(
        tested_step.status,
        PlanStatus::Tested,
        "{:?} {:?} {:?}",
        record.cause,
        record.counts,
        record.discarded_by
    );
    assert_eq!(tested_step.evidence.as_deref(), Some("tested"));
    assert_eq!(record.max_cases, 500);
    assert_eq!(record.seed, 7);
    assert_eq!(record.max_trace_length, 8);
    assert_eq!(
        (
            timely.as_str(),
            timely_step.status,
            timely_step.blocked_by.as_deref()
        ),
        ("timely", PlanStatus::Blocked, Some("safe"))
    );
    assert!(timely_step.result.is_none());
}

/// FSpec FR-192: a `model_based_test` step with no `bound` asks for an
/// unbounded extent FR-190 does not have, so it runs no case.
#[trace("FR-753-AC-5", "TC-3028")]
#[test]
fn an_unbounded_model_based_test_step_runs_no_case() {
    let world = holding_world();
    let mut plan = plan(&world, &[("tested", "model_based_test")], &[]);
    plan.nodes[0].bound = None;
    plan.nodes[0].method =
        fsl_package::VerificationPlanMethod::named("model_based_test", false).unwrap();
    let mut inputs = inputs(&world, &plan);
    inputs.max_trace_length = Some(8);
    let outcome = execute_plan(
        &world.package,
        &plan,
        &inputs,
        &Engines::default(),
        &mut Recording::default(),
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("the plan runs")
    .into_value();
    let (_, step) = &outcome.dispositions[0];
    assert_eq!(step.status, PlanStatus::Unsupported);
    assert!(matches!(
        step.result,
        Some(PlanResult::NotRun {
            code: "unsupported_projection",
            cause: "unbounded-extent",
            ..
        })
    ));
}

/// Point `node` at the world's `AtMostThree` state invariant.
fn select_invariant(
    world: &World,
    node: &mut fsl_package::verification_plan::VerificationPlanNode,
) {
    let clause = world
        .package
        .checked()
        .state_clause("AtMostThree")
        .expect("the invariant");
    node.claim.node = serde_json::from_value(
        serde_json::to_value(fsl_package::wire_id::structural_id(&clause.identity()))
            .expect("structural identity"),
    )
    .expect("plan identity");
    node.claim.occurrence.ordinal = clause.claim().ordinal();
}

/// A state step with no snapshot ranges the finite domain; the counter
/// starts in a violating state and the native replay retains its refutation.
#[trace("FR-752-AC-12", "TC-3018")]
#[test]
fn a_model_based_test_step_with_no_initial_runs_the_domain() {
    let world = world();
    let plan = plan(&world, &[("tested", "model_based_test")], &[]);
    let mut inputs = inputs(&world, &plan);
    inputs.max_trace_length = Some(8);
    for binding in inputs.bindings.values_mut() {
        binding.initial.clear();
    }
    let outcome = execute_plan(
        &world.package,
        &plan,
        &inputs,
        &Engines::default(),
        &mut Recording::default(),
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("the plan runs")
    .into_value();
    let (_, step) = &outcome.dispositions[0];
    assert_eq!(step.status, PlanStatus::Refuted);
    let Some(PlanResult::ModelBasedTest(record)) = &step.result else {
        panic!("the step ran: {step:?}");
    };
    assert_eq!(
        record.result,
        fsl_eval::simulation::model::ModelBasedTestEvidence::Refuted
    );
    assert!(record.counterexample.is_some(), "the refutation replays");
}

/// FSpec FR-824: a step that runs no engine settles by itself; a method
/// whose kind does not apply to its claim never stops a sibling.
#[trace("FR-753-AC-4", "TC-2103")]
#[test]
fn an_inapplicable_method_settles_its_step_and_siblings_still_run() {
    let world = world();
    let plan = plan(
        &world,
        &[("bad", "schedulability"), ("good", "model_check")],
        &[],
    );
    let mut negotiate = Recording::default();
    let outcome = execute_plan(
        &world.package,
        &plan,
        &inputs(&world, &plan),
        &Engines::default(),
        &mut negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("one step's refusal never aborts the run")
    .into_value();
    let (_, bad) = &outcome.dispositions[0];
    assert_eq!(bad.status, PlanStatus::Unsupported);
    assert!(matches!(
        bad.result,
        Some(PlanResult::NotRun {
            code: "invalid_capability",
            cause: "inapplicable-kind",
            ..
        })
    ));
    assert_eq!(*negotiate.calls.borrow(), [1]);
}

/// FSpec FR-824: a stop by the run's deadline or cancellation settles the
/// step `incomplete`, as an analyze item's stop does.
#[trace("FR-753-AC-4", "TC-2103")]
#[test]
fn a_cancelled_run_settles_the_model_based_test_step_incomplete() {
    let world = world();
    let plan = plan(&world, &[("tested", "model_based_test")], &[]);
    let mut inputs = inputs(&world, &plan);
    inputs.max_trace_length = Some(8);
    let cancel = Cancel::new();
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let resolved =
        ResolvedPlan::admit(PlanPackage::Source(&world.package), &plan, &limits, &cancel)
            .expect("the healthy plan is admitted before the selected step is cancelled");
    cancel.cancel(filament_exact::CancelCause::Requested);
    let outcome = execute_resolved_plan(
        &resolved,
        &inputs,
        &Engines::default(),
        &mut Recording::default(),
        &limits,
        &cancel,
    )
    .expect("the plan runs")
    .into_value();
    let (_, step) = &outcome.dispositions[0];
    assert_eq!(step.status, PlanStatus::Incomplete);
    assert!(matches!(
        step.result,
        Some(PlanResult::NotRun {
            code: "cancelled",
            cause: "cancelled",
            ..
        })
    ));
}

#[trace("FR-753-AC-11")]
#[test]
fn a_cancelled_source_plan_admission_retains_its_original_cause() {
    let world = holding_world();
    let document = plan(&world, &[("tested", "model_based_test")], &[]);
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    for original in [
        filament_exact::CancelCause::Requested,
        filament_exact::CancelCause::Deadline,
    ] {
        let fixture = match original {
            filament_exact::CancelCause::Requested => {
                let cancel = Cancel::new();
                cancel.cancel(original);
                FixtureContext::new().with_cancel(cancel)
            }
            filament_exact::CancelCause::Deadline => FixtureContext::new().with_deadline(),
        };
        let result = ResolvedPlan::admit(
            PlanPackage::Source(&world.package),
            &document,
            &limits,
            fixture.bounds().cancel(),
        );
        assert!(matches!(result, Err(StageFailure::Cancelled(actual)) if actual == original));
    }
}
