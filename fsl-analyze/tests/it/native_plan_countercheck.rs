// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native plan reading followed by coordinator preflight on the emitted fixture.

use std::cell::RefCell;
use std::collections::BTreeMap;

use filament_exact::Cancel;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{
    AnalyzeLimits, ClaimItem, DeadlineSupply, DispositionDiagnostic, Engines, SourceProvision,
    SubjectBinding,
};
use fsl_analyze::plan::{execute_plan as execute_resolved_plan, PlanInputs, PlanRefusal, PlanResult, PlanStatus, PlanPackage, ResolvedPlan, PlanOutcome};
use fsl_foundation::diagnostic::StageFailure;
use fsl_package::{
    emit_verification_plans, read_verification_plan, CheckedPackage, VerificationPlan,
    VerificationPlanEdge, VerificationPlanNodeIdentity, VerificationPlanRefusal,
};
use fsl_route::{routing::RouteDisposition, CandidateOutcome};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::trace;

fn execute_plan(
    package: &CheckedPackage, document: &VerificationPlan,
    inputs: &PlanInputs<'_>, engines: &Engines, negotiate: &dyn Negotiate,
    limits: &AnalyzeLimits, cancel: &Cancel,
) -> Result<fsl_foundation::diagnostic::Staged<PlanOutcome>, StageFailure<PlanRefusal>> {
    let plan = ResolvedPlan::admit(PlanPackage::Source(package), document, limits, cancel)?;
    execute_resolved_plan(&plan, inputs, engines, negotiate, limits, cancel)
}

// Identical source/model/identity fixture to the package-native reader proof.
const SOURCE_WITH_PLAN: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile p = \"filament.temporal.infinite-trace/v1\";\n\
    model Config = \"acme/orders\";\n\
    temporal Reaches using p over (c: Config::Widget) clock \"model-steps\" on origin { eventually holds(c.code > 0) }\n\
    verify Release using p {\n\
      check safe claim Reaches method model_check domain Config::Widget bound 20;\n\
      check tested claim Reaches method model_based_test domain Config::Widget bound 500;\n\
      check timely claim Reaches method model_check domain Config::Widget depends [safe];\n\
    }\n";

fn checked() -> CheckedPackage {
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:qsl-2509"),
        "unit.native",
        SOURCE_WITH_PLAN.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("same real plan source parses");
    assert!(parsed.is_admissible());
    let unit = fsl_forms::build_unit(&parsed).expect("same source forms");
    let packages = fsl_model_intake::package_input([include_bytes!(
        "../../../tests/fixtures/package-facade/verification-plan-model.semantic-ir.json"
    )
    .as_slice()])
    .expect("same selected model admits");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .expect("same model selection resolves");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "test/package".into(),
        unit,
        models,
        Vec::new(),
    )
    .expect("same unit assembles");
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("same source checks"),
    )
}

fn deep_document(plan: &mut VerificationPlan, depth: usize) -> String {
    let marker = VerificationPlanNodeIdentity {
        package: "unique-native-stack-marker".into(),
        path: Vec::new(),
        ordinal: 0,
    };
    plan.nodes[0].claim.node = marker.clone();
    let marker = serde_json::to_string(&marker).expect("shallow identity writes");
    let document = serde_json::to_string(plan).expect("shallow plan writes");
    let mut identity = String::new();
    for _ in 0..depth {
        identity.push_str("{\"package\":\"p\",\"path\":[\"position\",");
    }
    identity.push_str("{\"package\":\"leaf\",\"path\":[],\"ordinal\":18446744073709551615}");
    for _ in 0..depth {
        identity.push_str("],\"ordinal\":0}");
    }
    document.replacen(&marker, &identity, 1)
}

#[derive(Default)]
struct SingleCandidate {
    calls: RefCell<Vec<usize>>,
}
impl Negotiate for SingleCandidate {
    fn negotiate(
        &self,
        item: &ClaimItem,
        candidates: &CandidateOutcome,
    ) -> (RouteDisposition, Option<DispositionDiagnostic>) {
        self.calls.borrow_mut().push(item.request_index.get());
        match candidates {
            CandidateOutcome::Candidates(set) => match set.candidates() {
                [candidate] => (RouteDisposition::Supported(candidate.clone()), None),
                _ => (RouteDisposition::Unsupported, None),
            },
            CandidateOutcome::UnknownBackend(_) => (RouteDisposition::Unsupported, None),
        }
    }
}

fn inputs(binding: SubjectBinding<'_>) -> PlanInputs<'_> {
    PlanInputs {
        backend: None,
        backend_options: BTreeMap::new(),
        bindings: ["safe", "tested", "timely"]
            .into_iter()
            .map(|name| (name.into(), binding.clone()))
            .collect(),
        provision: SourceProvision::default(),
        seed: Some(7),
        max_trace_length: Some(8),
        max_value_bits: Some(8),
        certification: fsl_replay::CertificationPolicy::AdmitAny,
    }
}

fn assert_unknown_claim(failure: StageFailure<PlanRefusal>) {
    let StageFailure::Fault(fault) = failure else {
        panic!("an unmatched claim retains its internal fault: {failure:?}");
    };
    assert_eq!(fault.stage(), "verification-plan");
    assert_eq!(fault.invariant(), "unknown-plan-claim");
}

#[test]
#[trace("FR-753-AC-5")]
fn emitted_native_plan_executes_and_keeps_dispatch_and_source_order() {
    let package = checked();
    let plans = emit_verification_plans(&package).expect("checked plan emits");
    let bytes = fsl_package::write_verification_plan(&plans[0]).expect("emitted plan writes");
    let plan = read_verification_plan(&package, &bytes).expect("emitted plan reads");
    let packages = fsl_model_intake::package_input([include_bytes!(
        "../../../tests/fixtures/package-facade/verification-plan-model.semantic-ir.json"
    )
    .as_slice()])
    .expect("selected model admits");
    let snapshots = DocumentProvision::new();
    let mut inputs = inputs(SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &packages,
        snapshots: &snapshots,
        initial: Vec::new(),
        universes: Vec::new(),
    });
    inputs.provision.insert(
        package.checker_record().source(),
        SOURCE_WITH_PLAN.as_bytes().to_vec(),
    );
    let negotiate = SingleCandidate::default();
    inputs.max_trace_length = None;
    inputs.max_value_bits = None;
    let failure = execute_plan(
        &package,
        &plan,
        &inputs,
        &Engines::default(),
        &negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect_err("the first state tester needs its trace bound before any negotiation");
    assert!(matches!(
        failure,
        StageFailure::Refused(PlanRefusal::MissingMember {
            member: "max_trace_length",
            step,
        }) if step == "tested"
    ));
    assert!(negotiate.calls.borrow().is_empty());
    inputs.max_trace_length = Some(8);
    let failure = execute_plan(
        &package,
        &plan,
        &inputs,
        &Engines::default(),
        &negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect_err("value size follows the trace bound before any negotiation");
    assert!(matches!(
        failure,
        StageFailure::Refused(PlanRefusal::MissingMember {
            member: "max_value_bits",
            step,
        }) if step == "tested"
    ));
    assert!(negotiate.calls.borrow().is_empty());
    inputs.max_value_bits = Some(8);
    // Empty registered engines make safe unsupported (or declined at
    // subject admission); tested still takes the native FR-752 entry.
    let outcome = execute_plan(
        &package,
        &plan,
        &inputs,
        &Engines::default(),
        &negotiate,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect("valid emitted plan completes coordinator execution")
    .into_value();
    let [(safe, safe_step), (tested, tested_step), (timely, timely_step)] =
        outcome.dispositions.as_slice()
    else {
        panic!(
            "one disposition per emitted node: {:?}",
            outcome.dispositions
        );
    };
    assert_eq!(
        (safe.as_str(), tested.as_str(), timely.as_str()),
        ("safe", "tested", "timely")
    );
    assert_eq!(safe_step.method, "model_check");
    assert!(matches!(
        safe_step.status,
        PlanStatus::Unsupported | PlanStatus::Declined
    ));
    assert_eq!(tested_step.method, "model_based_test");
    assert!(matches!(
        &tested_step.result,
        Some(PlanResult::ModelBasedTest(_) | PlanResult::NotRun { .. })
    ));
    assert_eq!(timely_step.status, PlanStatus::Blocked);
    assert_eq!(timely_step.blocked_by.as_deref(), Some("safe"));
    assert!(timely_step.result.is_none());
    assert_eq!(*negotiate.calls.borrow(), [0]);
}

#[test]
#[trace("FR-753-AC-5", "FR-356-AC-14")]
fn native_read_then_execute_preserves_shallow_and_deep_unknown_claim_faults() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let package = checked();
            let packages = fsl_model_intake::package_input([include_bytes!(
                "../../../tests/fixtures/package-facade/verification-plan-model.semantic-ir.json"
            )
            .as_slice()])
            .expect("the actual selected model admits");
            let snapshots = DocumentProvision::new();
            let engines = Engines::fsl().expect("real engine registry admits");
            let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
            for depth in [0, 100_000] {
                let mut plans = emit_verification_plans(&package).expect("checked plan emits");
                let document = deep_document(&mut plans[0], depth);
                let mut plan = read_verification_plan(&package, document.as_bytes())
                    .expect("native reader admits the unknown identity");
                let binding = SubjectBinding {
                    universe_selectors: Vec::new(),
                    packages: &packages,
                    snapshots: &snapshots,
                    initial: Vec::new(),
                    universes: Vec::new(),
                };
                let inputs = inputs(binding);
                let negotiate = SingleCandidate::default();
                let failure = execute_plan(
                    &package,
                    &plan,
                    &inputs,
                    &engines,
                    &negotiate,
                    &limits,
                    &Cancel::new(),
                )
                .expect_err("an admitted plan with an unknown claim cannot execute");
                assert_unknown_claim(failure);
                assert!(negotiate.calls.borrow().is_empty());

                // An unknown model-based-test claim fails consumer discovery
                // before step negotiation, with all required bounds supplied.
                plan.nodes[0].method.name = "model_based_test".into();

                // Keep every later defect present while exposing each earlier
                // validator in turn, including the coordinator's cycle check.
                plan.format = "invalid".into();
                plan.package = "different-package".into();
                plan.nodes[1].name = "safe".into();
                plan.edges.push(VerificationPlanEdge {
                    from: "safe".into(),
                    to: "timely".into(),
                    edge_type: "requires".into(),
                });
                for phase in 0..4 {
                    let failure = execute_plan(
                        &package,
                        &plan,
                        &inputs,
                        &engines,
                        &negotiate,
                        &limits,
                        &Cancel::new(),
                    )
                    .expect_err("earlier validation owns the refusal");
                    match (phase, failure) {
                        (
                            0,
                            StageFailure::Refused(PlanRefusal::Reader(
                                VerificationPlanRefusal::InvalidDocument { reason },
                            )),
                        ) => {
                            assert_eq!(reason, "unsupported format \"invalid\"");
                            plan.format = "filament.verification-plan/v1".into();
                        }
                        (
                            1,
                            StageFailure::Refused(PlanRefusal::Reader(
                                VerificationPlanRefusal::PackageIdentityMismatch {
                                    expected,
                                    actual,
                                },
                            )),
                        ) => {
                            assert_eq!(expected, package.checked().package_name());
                            assert_eq!(actual, "different-package");
                            plan.package = expected;
                        }
                        (
                            2,
                            StageFailure::Refused(PlanRefusal::Reader(
                                VerificationPlanRefusal::InvalidDocument { reason },
                            )),
                        ) => {
                            assert_eq!(reason, "empty or duplicate node name \"safe\"");
                            plan.nodes[1].name = "tested".into();
                        }
                        (
                            3,
                            StageFailure::Refused(PlanRefusal::Reader(
                                VerificationPlanRefusal::InvalidDocument { reason },
                            )),
                        ) => {
                            assert_eq!(reason, "requires cycle");
                            plan.edges.pop();
                        }
                        (phase, failure) => panic!("unexpected phase {phase} refusal: {failure:?}"),
                    }
                    assert!(negotiate.calls.borrow().is_empty());
                }
                let failure = execute_plan(
                    &package,
                    &plan,
                    &inputs,
                    &engines,
                    &negotiate,
                    &limits,
                    &Cancel::new(),
                )
                .expect_err("consumer discovery keeps the unknown-claim fault");
                assert_unknown_claim(failure);
                assert!(negotiate.calls.borrow().is_empty());
            }
        })
        .expect("small-stack worker starts")
        .join()
        .expect("native read, coordinator and normal owner cleanup complete");
}
