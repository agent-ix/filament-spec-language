// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native plan reading followed by coordinator preflight on the emitted fixture.

use std::cell::RefCell;
use std::collections::BTreeMap;

use filament_exact::Cancel;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{
    AnalyzeLimits, ClaimItem, DeadlineSupply, DispositionDiagnostic, Engines, SourceProvision,
    SubjectBinding,
};
use fsl_analyze::plan::{
    execute_plan as execute_resolved_plan, plan_consumers, PlanInputs, PlanOutcome, PlanPackage,
    PlanRefusal, PlanResult, PlanStatus, ResolvedPlan,
};
use fsl_foundation::diagnostic::StageFailure;
use fsl_package::{
    emit_verification_plans, read_verification_plan, CheckedPackage, VerificationPlan,
    VerificationPlanEdge, VerificationPlanMethod, VerificationPlanNodeIdentity,
    VerificationPlanRefusal,
};
use fsl_route::{routing::RouteDisposition, CandidateOutcome};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::shared_world::ModelDocuments;

fn execute_plan(
    package: &CheckedPackage,
    document: &VerificationPlan,
    inputs: &PlanInputs<'_>,
    engines: &Engines,
    negotiate: &dyn Negotiate,
    limits: &AnalyzeLimits,
    cancel: &Cancel,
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

const MODEL: &[u8] = include_bytes!(
    "../../../tests/fixtures/package-facade/verification-plan-model.semantic-ir.json"
);
const MODEL_ID: &str = "acme/orders";
const WIDGET: &str = "ix://acme/orders/Widget";
const WIDGETS: &str = "ix://acme/orders/widgets";

fn checked(source: &str, packages: &ModelPackageInput) -> CheckedPackage {
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        fsl_foundation::SourceIdentity::new("agent-ix", "test:qsl-2509"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("same real plan source parses");
    assert!(parsed.is_admissible());
    let unit = fsl_forms::build_unit(&parsed).expect("same source forms");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        packages,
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

fn widget_documents(inspect: bool) -> (ModelDocuments, DocumentRef) {
    let mut model: Value = serde_json::from_slice(MODEL).expect("the selected model is JSON");
    model["constructs"].as_array_mut().unwrap().push(json!({
        "kind": {"module": MODEL_ID, "name": "population"},
        "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "record", "members": {},
            "meaning": fsl_semantics::model::intake::meaning::POPULATION},
    }));
    model["populations"] = json!([{
        "identity": WIDGETS, "displayName": WIDGETS,
        "kind": {"module": MODEL_ID, "name": "population"},
        "members": [WIDGET], "extent": "closed",
        "origin": {"generated": {"generatorIdentity": WIDGETS,
            "generatorVersion": "1.0.0", "inputIdentities": [WIDGETS]}},
    }]);
    if inspect {
        let widget = model["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|node| node["identity"] == WIDGET)
            .expect("the selected model declares Widget");
        widget["operations"].as_array_mut().unwrap().push(json!({
            "identity": "ix://acme/orders/Widget/inspect", "name": "inspect",
            "params": [{
                "identity": "ix://acme/orders/Widget/inspect/candidate", "name": "candidate",
                "typeRef": "ix://filament/native/Integer", "presence": "required",
                "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": {"generated": {"generatorIdentity": "ix://acme/orders/Widget/inspect",
                    "generatorVersion": "1.0.0", "inputIdentities": [WIDGET]}},
            }],
            "pre": [], "post": [],
            "origin": {"source": {"sourceIdentity": "ix://acme/orders/spec", "path": "spec.fspec",
                "startLine": 1, "startColumn": 1}},
            "frame": {"modifies": [], "creates": [], "deletes": []},
        }));
    }
    let mut documents = ModelDocuments::new(serde_json::to_vec(&model).unwrap());
    let initial = documents.write(
        "widget-start",
        MODEL_ID,
        vec![json!({
            "population": WIDGETS, "complete": true,
            "objects": [{"key": "widget", "type": WIDGET, "fields": {"code": {"integer": "1"}}}],
        })],
    );
    (documents, initial)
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

fn widget_inputs<'a>(
    documents: &'a ModelDocuments,
    initial: DocumentRef,
    package: &CheckedPackage,
    source: &str,
) -> PlanInputs<'a> {
    let mut inputs = inputs(SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &documents.packages,
        snapshots: &documents.snapshots,
        initial: vec![initial],
        universes: vec![fsl_eval::simulation::model::PopulationUniverse {
            population: filament_checked::key::DeclarationKey {
                package: MODEL_ID.to_owned(),
                node: WIDGETS.to_owned(),
            },
            keys: vec!["widget".to_owned()],
        }],
    });
    inputs.provision.insert(
        package.checker_record().source(),
        source.as_bytes().to_vec(),
    );
    inputs
}

fn assert_unknown_claim_refusal(failure: StageFailure<PlanRefusal>) {
    let StageFailure::Refused(refusal @ PlanRefusal::InvalidMember { .. }) = failure else {
        panic!("an unmatched claim is a preflight document refusal: {failure:?}");
    };
    assert_eq!(
        refusal.catalog_code(),
        CatalogCode::new("invalid_runtime_input", "invalid-value")
    );
    let PlanRefusal::InvalidMember { pointer, .. } = refusal else {
        unreachable!()
    };
    assert_eq!(pointer, "/nodes/0/claim/node/package");
}

#[test]
#[trace("FR-753-AC-5")]
fn emitted_native_plan_executes_and_keeps_dispatch_and_source_order() {
    let (documents, initial) = widget_documents(true);
    // The operation supplies a real unbounded argument root. Its guard keeps
    // the admitted Widget's positive-code state terminal.
    let source = SOURCE_WITH_PLAN.replacen(
        "profile p =",
        "profile v = \"filament.value.complete/v1\";\nprofile p =",
        1,
    ) + "pre DisabledInspect using v on Config::Widget::inspect { false }\n";
    let package = checked(&source, &documents.packages);
    let plans = emit_verification_plans(&package).expect("checked plan emits");
    let bytes = fsl_package::write_verification_plan(&plans[0]).expect("emitted plan writes");
    let plan = read_verification_plan(&package, &bytes).expect("emitted plan reads");
    let mut inputs = widget_inputs(&documents, initial, &package, &source);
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
    // With no registered engines, only the native tester can run.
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
    assert_eq!(safe_step.status, PlanStatus::Unsupported);
    assert_eq!(tested_step.method, "model_based_test");
    let Some(PlanResult::ModelBasedTest(record)) = &tested_step.result else {
        panic!("tested's FR-190 record: {tested_step:?}");
    };
    assert_eq!(tested_step.status, PlanStatus::Tested, "{record:?}");
    assert_eq!(tested_step.evidence.as_deref(), Some("tested"));
    assert_eq!(record.max_cases, 500);
    assert_eq!(record.seed, 7);
    assert_eq!(record.max_trace_length, 8);
    assert_eq!(record.max_value_bits, Some(8));
    assert!(record.counts.passing > 0);
    assert_eq!(timely_step.status, PlanStatus::Blocked);
    assert_eq!(timely_step.blocked_by.as_deref(), Some("safe"));
    assert!(timely_step.result.is_none());
    assert_eq!(*negotiate.calls.borrow(), [0]);
}

#[test]
#[trace("FR-753-AC-5")]
fn a_passive_integer_in_a_supplied_snapshot_consumes_no_plan_value_bound() {
    let (documents, initial) = widget_documents(false);
    let package = checked(SOURCE_WITH_PLAN, &documents.packages);
    let plans = emit_verification_plans(&package).expect("checked plan emits");
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let cancel = Cancel::new();
    let plan = ResolvedPlan::admit(PlanPackage::Source(&package), &plans[0], &limits, &cancel)
        .expect("the plan's references are admitted");
    let mut inputs = widget_inputs(&documents, initial, &package, SOURCE_WITH_PLAN);
    inputs.max_value_bits = None;
    let consumers = plan_consumers(&plan, &inputs, &limits).expect("the subject is admitted");
    assert_eq!(consumers.max_trace_length, ["tested"]);
    assert!(consumers.max_value_bits.is_empty());
    let negotiate = SingleCandidate::default();
    let outcome = execute_resolved_plan(
        &plan,
        &inputs,
        &Engines::default(),
        &negotiate,
        &limits,
        &cancel,
    )
    .expect("the tester needs no size bound for stored values")
    .into_value();
    let (name, tested) = &outcome.dispositions[1];
    assert_eq!(name, "tested");
    let Some(PlanResult::ModelBasedTest(record)) = &tested.result else {
        panic!("tested's FR-190 record: {tested:?}");
    };
    assert_eq!(tested.status, PlanStatus::Tested, "{record:?}");
    assert_eq!(record.max_value_bits, None);
    assert!(record.counts.passing > 0);

    for binding in inputs.bindings.values_mut() {
        binding.initial.clear();
    }
    let consumers =
        plan_consumers(&plan, &inputs, &limits).expect("the initial domain is admitted");
    assert_eq!(consumers.max_value_bits, ["tested"]);
}

#[test]
#[trace("FR-753-AC-5", "FR-356-AC-14")]
fn native_read_then_execute_refuses_shallow_and_deep_unknown_claims_before_dispatch() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let packages =
                fsl_model_intake::package_input([MODEL]).expect("the actual selected model admits");
            let package = checked(SOURCE_WITH_PLAN, &packages);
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
                assert_unknown_claim_refusal(failure);
                assert!(negotiate.calls.borrow().is_empty());

                // An unknown model-based-test claim fails document preflight
                // before step negotiation, with all required bounds supplied.
                plan.nodes[0].method = VerificationPlanMethod::named(
                    "model_based_test",
                    plan.nodes[0].bound.is_some(),
                )
                .expect("the bounded tester method is defined");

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
                .expect_err("preflight still owns the unknown-claim refusal");
                assert_unknown_claim_refusal(failure);
                assert!(negotiate.calls.borrow().is_empty());
            }
        })
        .expect("small-stack worker starts")
        .join()
        .expect("native read, coordinator and normal owner cleanup complete");
}
