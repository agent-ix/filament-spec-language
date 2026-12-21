// SPDX-License-Identifier: AGPL-3.0-or-later
//! Root-only consumer route for the FR-404 call replay facade.

use fsl_replay::{
    run_with_replay_context, BackendId, Call, CallArgument, CallValue, CallerLimits, Cancel,
    CanonicalAssignment, DependencyInput, DomainKey, DomainKind, FiniteBound, Integer,
    InvocationDocumentRef, NodeKey, ObjectEnvironment, PathSegment, ProofBound, RequestIndex,
    SourceIdentity, SuppliedLimits, TerminalValue, Value, WitnessValue,
};
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_replay_base::test_support::scalar_limits;
use fsl_replay_spine::route::{route_bounds, route_exec};
use ix_trace_rs::trace;

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
profile v = \"filament.value.complete/v1\";\n\
function p using v(x: Int[0, 9]): Boolean pure { x > 3 }\n\
function q using v(x: Int[0, 9]): Integer pure { x + 1 }\n\
function r using v(x: Int[0, 9]): Integer pure { 10 mod (x + 1) }\n";

#[trace("TC-1173", "FR-404-AC-4")]
#[test]
fn public_root_consumer_runs_builds_and_settles() {
    let source_invocation = invocation_ref("source");
    let invocation = invocation_ref("product");
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "fixture".to_owned(),
        identity: "selected-observation".to_owned(),
    };
    let source_documents =
        crate::replay_source_documents::function_source_documents(&source_invocation, &observation);
    let call = Call {
        clocks: Default::default(),
        wire_arguments: Vec::new(),
        canonical_values: false,
        snapshot: None,
        function: "q".to_owned(),
        arguments: vec![CallArgument {
            parameter: "x".to_owned(),
            value: Value::Integer(Integer::from(3_i64)),
        }],
        accounting: scalar_limits(),
        storage: filament_eval::StorageLimits::default(),
        supplied: SuppliedLimits::default(),
        backend: fsl_replay::ExecutionBackendChoice::Interpreter,
        live_occurrences: 1_048_576,
    };
    let cancel = Cancel::new();
    let bounds = route_bounds(scalar_limits(), &cancel);
    let exec = route_exec(&bounds);
    let result = run_with_replay_context(fsl_replay::ReplayContextRun {
        unit: fsl_replay::CompileUnit {
            source: SourceIdentity::new("agent-ix", "fr404:root-consumer"),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: SOURCE.as_bytes(),
        },
        packages: &ModelPackageInput::new(),
        dependencies: &DependencyInput::default(),
        limits: CallerLimits::default(),
        source_invocation,
        invocation,
        observation,
        source_documents,
        call: &call,
        objects: &ObjectEnvironment::default(),
        exec: &exec,
    })
    .expect("the call runs");
    assert!(matches!(
        result.outcome(),
        fsl_replay::CallOutcome::Completed(CallValue::Integer(value)) if *value == Integer::from(4_i64)
    ));
    assert_eq!(result.requirements().members().len(), 1);

    let member = &result.requirements().members()[0];
    let parameter = NodeKey::construct(
        "fixture".to_owned(),
        vec![PathSegment::Text("fixture-parameter".to_owned())],
        7,
        exec.bounds(),
        exec.storage().budget(),
    )
    .expect("a fixture parameter key");
    let bound = ProofBound::new(
        DomainKey::Node {
            node: parameter.clone(),
            path: Vec::new(),
        },
        Some(DomainKind::Integer),
        FiniteBound::integer_range(
            Integer::from(0_i64),
            Integer::from(9_i64),
            exec.bounds(),
            exec.storage().budget(),
        )
        .expect("integer range"),
    )
    .expect("proof bound");
    let plugin = BackendId::new("acme");
    let request = result
        .context()
        .request(
            result.context().run_token(),
            member.request_index(),
            std::slice::from_ref(&bound),
            &plugin,
            vec![CanonicalAssignment {
                parameter,
                value: WitnessValue::Integer(9),
            }],
            &exec,
        )
        .expect("the consumer builds a member request");
    assert_eq!(request.package_id().unwrap(), result.package_id());
    assert_eq!(
        request.replay_target.occurrence_key.as_ref(),
        Some(member.occurrence())
    );

    let foreign_index = RequestIndex::new(99);
    let refusal = result
        .context()
        .request(
            result.context().run_token(),
            foreign_index,
            &[bound],
            &plugin,
            Vec::new(),
            &exec,
        )
        .err()
        .expect("foreign request index refuses");
    assert!(matches!(
        &refusal,
        fsl_replay::PluginReplayRefusal::NotACallItem { request_index }
            if *request_index == foreign_index
    ));
    let record = refusal.record(foreign_index, plugin.clone());
    assert!(matches!(record.value(), TerminalValue::Failed));
    assert_eq!(record.backend(), Some(&plugin));
}

fn invocation_ref(identity: &str) -> InvocationDocumentRef {
    InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: identity.to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "1".to_owned(),
    }
}
