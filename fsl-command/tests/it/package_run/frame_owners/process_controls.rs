// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public source/handoff controls for the populated Flow process.

use std::path::Path;

use filament_contract_model::{
    CheckedNodeKind, CheckedNodeOwner, ModelForm, RequirementExtent, RequirementRecord,
};
use fsl_package::V2ReadLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{append_attempt, append_clause, compile_config_version_with_model, edit_json};
use super::{from_source_then_package, run, Case};

const MODEL: &str = "example/config-version";
const OWNER: &str = "ix://example/config-version/Flow";
const POPULATION: &str = "ix://example/config-version/flows";
const OPERATION: &str = "Config::Flow::go";
const MAXIMUM: u64 = 3;

#[derive(Clone, Copy, Debug)]
enum FlowCase {
    AttemptOnly,
    ContractsPass,
    ReceiverReference,
    ContractViolation,
    FrameViolation,
    WrongContext,
    MissingReceiver,
}

fn origin(identity: &str) -> Value {
    json!({"generated": {
        "generatorIdentity": identity, "generatorVersion": "1.0.0", "inputIdentities": [identity]
    }})
}

fn install_flow(model: &mut Value, case: Option<FlowCase>) {
    let constructs = model["constructs"].as_array_mut().unwrap();
    let mut construct = constructs
        .iter()
        .find(|item| item["kind"]["name"] == "object_type")
        .unwrap()
        .clone();
    construct["kind"]["name"] = json!("process");
    construct["construct"]["meaning"] = json!("filament.meaning.model.process/v1");
    construct["construct"]["members"] = json!({"identityFields": "required", "steps": "required"});
    constructs.push(construct);

    let field = |name| {
        let identity = format!("{OWNER}/{name}");
        json!({"identity": identity, "name": name, "typeRef": "ix://filament/native/Boolean",
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin(&identity)})
    };
    let operation = format!("{OWNER}/go");
    let step = format!("{OWNER}/receive");
    let mut clauses = Vec::new();
    let (requires, ensures): (&[&str], &[&str]) = match case {
        None => (&["true", "true"], &["true", "true"]),
        // One metered Boolean connective per clause. A bare literal does
        // not demonstrate that the caller actually evaluated the clause.
        Some(FlowCase::ContractsPass) => (&["not false", "not false"], &["not false", "not false"]),
        Some(FlowCase::ReceiverReference) => (&["not (self = self)"], &[]),
        Some(FlowCase::ContractViolation) => (&["not false", "not true"], &["not true", "not false"]),
        _ => (&[], &[]),
    };
    let mut names = |kind, bodies: &[&str]| -> Vec<String> {
        bodies
            .iter()
            .enumerate()
            .map(|(position, body)| {
                let name = format!("{kind}{position}");
                let identity = format!("{OWNER}/{name}");
                clauses.push(json!({"identity": identity, "clauseId": name,
                "language": "filament", "text": body, "origin": origin(&identity)}));
                name
            })
            .collect()
    };
    let (requires, ensures) = (names("pre", requires), names("post", ensures));
    model["types"].as_array_mut().unwrap().push(json!({
        "identity": OWNER, "displayName": "Flow",
        "kind": {"module": MODEL, "name": "process"},
        "roles": [], "origin": origin(OWNER), "constraints": [], "extensions": [], "unknownPolicy": "reject",
        "identityFields": [format!("{OWNER}/flag")],
        "fields": [field("flag"), field("running")],
        "operations": [{"identity": operation, "name": "go", "params": [], "pre": requires, "post": ensures,
            "frame": {"modifies": [], "creates": [], "deletes": []}, "origin": origin(&operation)}],
        "clauses": clauses,
        "steps": [{"identity": step, "name": "receive", "stepKind": "command",
            "consumes": [], "emits": [], "origin": origin(&step)}],
    }));
    if case.is_some() {
        let populations = model["populations"].as_array_mut().unwrap();
        let mut population = populations[0].clone();
        population["identity"] = json!(POPULATION);
        population["displayName"] = json!("Flows");
        population["members"] = json!([OWNER]);
        population["origin"] = origin(POPULATION);
        populations.push(population);
    }
}

fn compile_flow(dir: &Path, case: Option<FlowCase>) -> Value {
    compile_config_version_with_model(dir, Case::Unchanged, |path| {
        edit_json(path, |document| install_flow(document, case));
        if case.is_some() {
            append_clause(
                dir,
                &format!("bound FlowCount on Config::flows [{MAXIMUM}]"),
            );
        }
        if matches!(case, Some(FlowCase::AttemptOnly)) {
            append_attempt(dir, OPERATION);
        } else {
            // The named clauses require the inventory to read self: Reference<Flow>.
            append_clause(dir, "pre FrameGo using v on Config::Flow::go { true }");
            append_clause(dir, "post AfterGo using v on Config::Flow::go { true }");
        }
    })
}

fn observations(dir: &Path, case: FlowCase) {
    for (name, post) in [
        ("spine-pre-snapshot.json", false),
        ("spine-post-snapshot.json", true),
    ] {
        edit_json(&dir.join(name), |snapshot| {
            let objects = if !post && matches!(case, FlowCase::MissingReceiver) {
                json!([])
            } else {
                let running = !(post && matches!(case, FlowCase::FrameViolation));
                json!([{"key": "flow", "type": OWNER,
                    "fields": {"flag": {"boolean": true}, "running": {"boolean": running}}}])
            };
            snapshot["populations"].as_array_mut().unwrap().push(json!({
                "population": POPULATION, "complete": true, "objects": objects,
            }));
        });
    }
    edit_json(&dir.join("spine-invocation.json"), |invocation| {
        invocation["context"] = if matches!(case, FlowCase::WrongContext) {
            json!("ix://example/config-version/ConfigVersion")
        } else {
            json!(OWNER)
        };
        invocation["operation"] = json!("go");
        invocation["self"] = json!({"population": POPULATION, "key": "flow"});
        invocation["result"] = Value::Null;
    });
}

fn admit_flow(
    dir: &Path,
) -> (filament_contract_model::CheckedPackageV2, fsl_semantics::model::intake::ModelPackageInput) {
    let bytes = std::fs::read(dir.join("handoff/checked-package.json")).unwrap();
    let model = std::fs::read(dir.join("spine-model.semantic-ir.json")).unwrap();
    let documents = fsl_model_intake::package_input([model.as_slice()]).unwrap();
    let evidence = fsl_package::checked_package_evidence(&documents, &Default::default()).unwrap();
    let limits = V2ReadLimits::fixture();
    let package = fsl_package::admit_checked_package_with_catalog(
        &bytes,
        &evidence,
        &Default::default(),
        limits,
        &mut limits.native_join_budget(),
    )
    .expect("strict package admission retains the process population");
    (package, documents)
}

fn assert_population_record(dir: &Path) {
    let (package, _) = admit_flow(dir);
    let process = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            matches!(&node.owner, Some(CheckedNodeOwner::Model {identity, node})
            if identity.as_ref() == MODEL && node.as_ref() == OWNER)
        })
        .expect("canonical process node");
    assert_eq!(
        package.node_kind(&process.node_id),
        Some(CheckedNodeKind::Model(ModelForm::Process))
    );
    let mut matched = false;
    for row in package.requirement_items() {
        let Some(RequirementRecord::OperationContract(record)) = &row.record else {
            continue;
        };
        for population in &record.populations {
            if population.member_type != process.node_id {
                continue;
            }
            matched = true;
            // ConfigVersion's config_history sorts before flows in the same model.
            assert_eq!(population.ordinal, 1);
            assert_eq!(population.maximum, Some(MAXIMUM));
            assert!(record.model_objects.is_empty());
            assert_eq!(row.extent, RequirementExtent::Bounded);
        }
    }
    assert!(
        matched,
        "the operation contract must retain the Flow population"
    );
}

fn selection(operation: &str) -> Value {
    json!({"selection": {"frame": {"operation": operation, "invocation": "call"}},
        "observations": {"call": "spine-invocation.json",
            "pre": "spine-pre-snapshot.json", "post": "spine-post-snapshot.json"}})
}

#[test]
#[trace("FR-1039-AC-19")]
fn an_object_frame_prepares_authored_and_imported_process_clauses() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    let models = compile_flow(dir, None);
    let (source, package) = from_source_then_package(
        dir,
        &models,
        json!({"clause": selection("Config::ConfigVersion::attemptUpdate")}),
    );
    assert_eq!(source.0, 0, "{source:?}");
    assert_eq!(package, source);
}

#[test]
#[trace("FR-104-AC-5", "FSpec-FR-208-AC-9")]
fn a_populated_process_has_an_exact_admitted_operation_population() {
    let directory = tempfile::tempdir().unwrap();
    compile_flow(directory.path(), Some(FlowCase::AttemptOnly));
    assert_population_record(directory.path());
}

#[test]
#[trace("FR-1039-AC-19")]
fn an_admitted_process_receiver_stops_at_its_first_unpaid_lookup() {
    use std::sync::{atomic::{AtomicU32, Ordering}, Arc, Mutex};

    use filament_contract_model::{
        CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus,
        NativeJoinLocusSource,
    };
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_package::input_preparation::{InputPreparation, InputPreparationStop};
    use fsl_package::{BarePackage, BareSupply, ImportedClauseFailure, ReadEqualityRows, ReadIdentityRows};

    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    compile_config_version_with_model(dir, Case::Unchanged, |path| {
        edit_json(path, |model| install_flow(model, Some(FlowCase::AttemptOnly)));
        std::fs::write(
            dir.join("program.fsl"),
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             model Config = \"example/config-version\";\n\
             bound FlowCount on Config::flows [3]\n\
             pre ReceiverProbe using v on Config::Flow::go { true }\n\
             post AfterProbe using v on Config::Flow::go { true }\n",
        ).unwrap();
    });
    let (admitted, documents) = admit_flow(dir);
    let mut setup = V2ReadLimits::fixture().native_join_budget();
    let identities = ReadIdentityRows::read(
        &std::fs::read(dir.join("handoff/identities.json")).unwrap(), &admitted, &mut setup,
    ).unwrap();
    let equality = ReadEqualityRows::read(
        &std::fs::read(dir.join("handoff/equality.json")).unwrap(), &admitted,
    ).unwrap();
    let bare = BarePackage::new(&admitted).with_supply(
        BareSupply { identities: &identities, equality: Some(&equality) }, &mut setup,
    ).unwrap();
    let model = PackageModelInput::of(&bare, &documents, Default::default()).unwrap();
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "model-state-clause-declarations",
    };
    let read = |budget: &mut NativeJoinBudget, cancel: &Cancel| {
        let mut input = InputPreparation::new(Some(budget), cancel, locus);
        bare.state_clause_declarations_in_model(model.refinement_model(), model.timed_model_keys(), &mut input)
    };
    let cancel = Cancel::new();
    let mut complete = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let rows = read(&mut complete, &cancel).unwrap();
    let [before, after] = rows.as_slice() else { panic!("two authentic process clauses") };
    assert_eq!([before.name.as_str(), after.name.as_str()], ["ReceiverProbe", "AfterProbe"]);
    assert!(rows.iter().all(|row| row.context.original().node() == OWNER));

    let mut allowance = 0;
    let mut name_boundary = None;
    let receiver_prefix = loop {
        assert!(allowance < complete.consumed().work, "receiver boundary was never reached");
        let mut limited = NativeJoinBudget::new(allowance, u64::MAX);
        let _charges = cancel.count_charges();
        let Err(ImportedClauseFailure::Preparation(failure)) = read(&mut limited, &cancel) else {
            panic!("the first stop must precede receiver publication");
        };
        let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
            denied, locus: stopped_at, paid, bound,
        })) = failure.stop() else { panic!("original work denial: {failure:?}") };
        assert_eq!(paid, limited.consumed());
        assert_eq!(bound, allowance);
        assert_eq!(denied.kind, NativeJoinChargeKind::Work);
        if stopped_at.form == "model-state-clause-claim-inventory"
            && denied.amount == 1 + "AfterProbe".len() as u128
            && name_boundary.is_none()
        {
            assert_eq!(stopped_at.source, NativeJoinLocusSource::Package);
            assert_eq!(paid.work, allowance);
            name_boundary = Some((stopped_at, paid, cancel.charges()));
        }
        if stopped_at.form == "model-state-clause-receiver" {
            assert_eq!(stopped_at.source, NativeJoinLocusSource::Package);
            assert_eq!(paid.work, allowance);
            assert_eq!(denied.amount, 1);
            break paid.work;
        }
        allowance = u64::try_from(u128::from(paid.work) + denied.amount).unwrap();
    };
    let (name_locus, before_name, name_poll) =
        name_boundary.expect("the funded name comparison stops before any receiver lookup");
    assert!(before_name.work < receiver_prefix);
    assert!(before_name.storage > 0, "the caller already holds the funded name index");

    let armed: Arc<Mutex<Option<Cancel>>> = Arc::new(Mutex::new(None));
    let trigger = Arc::downgrade(&armed);
    let polls = AtomicU32::new(0);
    let during_inventory = Cancel::observing(move || {
        if polls.fetch_add(1, Ordering::Relaxed) + 1 == name_poll {
            let arm = trigger.upgrade().expect("the test retains the cancellation handle");
            let handle = arm.lock().unwrap().take().expect("the cancellation handle is armed");
            handle.cancel(CancelCause::Requested);
        }
    });
    *armed.lock().unwrap() = Some(during_inventory.clone());
    let mut cancelled_inventory = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let Err(ImportedClauseFailure::Preparation(failure)) =
        read(&mut cancelled_inventory, &during_inventory)
    else {
        panic!("cancellation at the name comparison must stop the original inventory");
    };
    assert!(matches!(
        failure.stop(),
        Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
            cause: CancelCause::Requested, locus: stopped_at, paid, ..
        })) if stopped_at == name_locus && paid == before_name
    ));
    assert_eq!(cancelled_inventory.consumed(), before_name);

    let mut interrupted = NativeJoinBudget::new(u64::MAX, u64::MAX);
    interrupted.accounted_charge(NativeJoinChargeKind::Work, receiver_prefix.into(), locus).unwrap();
    let prefix = interrupted.consumed();
    cancel.cancel(CancelCause::Requested);
    let Err(ImportedClauseFailure::Preparation(failure)) = read(&mut interrupted, &cancel) else {
        panic!("cancelled preparation must not start the lookup");
    };
    assert!(matches!(
        failure.stop(),
        Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
            cause: CancelCause::Requested, locus: stopped_at, paid, ..
        })) if stopped_at == locus && paid == prefix
    ));
    assert_eq!(interrupted.consumed(), prefix);
}

#[test]
#[trace(
    "FR-1039-AC-19",
    "FR-104-AC-5",
    "FSpec-FR-208-AC-9",
    "FR-702-AC-1",
    "FR-702-AC-2"
)]
fn populated_process_frames_return_the_same_complete_result_and_exit() {
    for (case, exit) in [
        (FlowCase::AttemptOnly, 0),
        (FlowCase::ContractsPass, 0),
        (FlowCase::ContractViolation, 10),
        (FlowCase::FrameViolation, 10),
        (FlowCase::WrongContext, 20),
        (FlowCase::MissingReceiver, 20),
        (FlowCase::ReceiverReference, 10),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let dir = directory.path();
        let models = compile_flow(dir, Some(case));
        observations(dir, case);
        let clause = selection(OPERATION);
        let (source, package) = from_source_then_package(dir, &models, json!({"clause": clause}));
        assert_eq!(source.0, exit, "{case:?}: {source:?}");
        assert_eq!(package, source, "{case:?}");
        let disposition = &package.1["disposition"];
        match case {
            FlowCase::AttemptOnly => {
                let (exit, result) = run(
                    dir,
                    json!({"models": models, "clause": clause,
                    "package": {"file": "package.json", "equality": "handoff/equality.json"}}),
                );
                assert_eq!(exit, 21, "{result}");
                let message = result["message"].as_str().unwrap();
                assert!(
                    message.contains("frame-model-alias") && message.contains(OPERATION),
                    "{message}"
                );
            }
            FlowCase::ContractsPass => {
                assert_eq!(package.1["usage"]["evaluation_admissions"], 4, "{package:?}");
            }
            FlowCase::ReceiverReference => {
                let contract = &disposition["operation_contract"];
                assert_eq!(contract["operation"]["node"], format!("{OWNER}/go"));
                assert_eq!(contract["position"], 0);
                assert_eq!(contract["member"], "Operation.pre[0]");
            }
            FlowCase::ContractViolation => {
                let contract = &disposition["operation_contract"];
                assert_eq!(contract["operation"]["node"], format!("{OWNER}/go"));
                assert_eq!(contract["position"], 1);
                assert_eq!(contract["member"], "Operation.pre[1]");
                assert_eq!(package.1["usage"]["evaluation_admissions"], 2, "{package:?}");
            }
            FlowCase::FrameViolation => {
                let witness = &disposition["refusal"]["frame_witness"];
                assert_eq!(witness["cause"], "unauthorized-change");
                assert_eq!(witness["population"], POPULATION);
                assert_eq!(witness["change"]["field"], "running");
                assert_eq!(witness["change"]["object"], "flow");
            }
            FlowCase::WrongContext | FlowCase::MissingReceiver => {
                assert_eq!(disposition["stage"], "admit");
                let cause = if matches!(case, FlowCase::WrongContext) {
                    "wrong-invocation"
                } else {
                    "wrong-role-mapping"
                };
                assert_eq!(disposition["refusal"]["cause"], cause);
            }
        }
    }
}
