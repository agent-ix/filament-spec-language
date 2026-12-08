// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1173 step 9, the root-path half of FR-404-AC-9, which is not tagged: a
//! consumer runs a call, builds the member's request (FR-404-AC-2), and
//! settles a refused one (an index that is no member's) through the
//! `fsl_replay` root alone. The parameter node of the call is not reachable
//! from the root, so the built request is not replayed here (FR-060's T12-A
//! rule is unmet, see QSL-1006). This file names
//! no `fsl_replay::spine`, `fsl_semantics`, `fsl_foundation` or `filament_exact`
//! item, so it stops compiling if the facade needs one. The ten
//! non-constructible cases are `compile_fail` doctests on `CallReplayContext`.

fn fixture_node(fill: u8) -> NodeKey {
    NodeKey::new(
        "fixture",
        vec![filament_exact::PathSegment::Text(fill.to_string())],
        0,
    )
    .expect("fixture node")
}

use filament_semantic_value::supplied_stop::SuppliedLimits;
use fsl_replay::CanonicalAssignment;
use fsl_replay::ScalarLimits;
use fsl_replay::{
    run_with_replay_context, BackendId, Call, CallArgument, CallerLimits, Cancel, DependencyInput,
    DomainKey, DomainKind, FiniteBound, Integer, InvocationDocumentRef, NodeKey, ObjectEnvironment,
    PluginReplayRefusal, ProofBound, ReplayRequestWire, RequestIndex, SourceIdentity,
    TerminalValue, Value, WitnessValue,
};

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     function inc using v(x: Int[0, 9]): Int[0, 10] pure { x + 1 }\n";

#[test]
fn a_consumer_runs_builds_and_settles_through_the_crate_root() {
    let call = Call {
        clocks: Default::default(),
        wire_arguments: Vec::new(),
        canonical_values: false,
        snapshot: None,
        function: "inc".to_owned(),
        arguments: vec![CallArgument {
            parameter: "x".to_owned(),
            value: Value::Integer(Integer::from(3_i64)),
        }],
        accounting: ScalarLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
            work_units: 1_000_000,
            result_units: u64::MAX,
            projection_bytes: u64::MAX,
        },
        supplied: SuppliedLimits::default(),
        backend: filament_eval::ExecutionBackendChoice::Interpreter,
        live_occurrences: fsl_replay::spine::DEFAULT_LIVE_OCCURRENCES,
    };
    let source_invocation = invocation_ref("source");
    let invocation = invocation_ref("product");
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "selected-observation".to_owned(),
    };
    let source_documents =
        fsl_replay::test_support::function_source_documents(&source_invocation, &observation);
    let result = run_with_replay_context(fsl_replay::ReplayContextRun {
        unit: fsl_replay::CompileUnit {
            source: SourceIdentity::new("a", "u"),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: SOURCE.as_bytes(),
        },
        packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
        dependencies: &DependencyInput::default(),
        limits: CallerLimits::default(),
        source_invocation: source_invocation,
        invocation: invocation,
        observation: observation,
        source_documents: source_documents,
        call: &call,
        objects: &ObjectEnvironment::default(),
        cancel: &Cancel::new(),
    })
    .expect("the call runs");
    let package_name = result.package_name().clone();
    let package_id = result.package_id();
    let (_, requirements, context) = result.into_parts();
    assert_eq!(context.package_id(), package_id);
    assert_eq!(requirements.members().len(), 1);
    let plugin = BackendId::new("acme");
    let node = fixture_node(7);
    let bounds = [ProofBound::new(
        DomainKey::Node {
            node: node.clone(),
            path: vec![],
        },
        Some(DomainKind::Integer),
        FiniteBound::integer_range(Integer::from(0_i64), Integer::from(9_i64)).unwrap(),
    )
    .unwrap()];
    let assignments = vec![CanonicalAssignment {
        parameter: node,
        value: WitnessValue::Integer(9),
    }];
    let member = &requirements.members()[0];
    let request: ReplayRequestWire = context
        .request(
            context.run_token(),
            member.request_index(),
            &bounds,
            &plugin,
            assignments.clone(),
        )
        .expect("a member is an application item");
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(request.package.bytes()).unwrap()["name"],
        package_name.as_str()
    );
    assert_eq!(
        request.replay_target.occurrence_key.as_ref(),
        Some(member.occurrence())
    );

    let index = RequestIndex::new(99);
    let built: Result<ReplayRequestWire, PluginReplayRefusal> =
        context.request(context.run_token(), index, &bounds, &plugin, assignments);
    let refusal = built.err().expect("no such item");
    assert_eq!(
        refusal,
        PluginReplayRefusal::NotACallItem {
            request_index: index
        }
    );
    let record = refusal.record(index, plugin.clone());
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Failed
    ));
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
