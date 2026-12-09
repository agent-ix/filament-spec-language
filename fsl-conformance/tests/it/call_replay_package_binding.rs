// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public consumer coverage for the call replay package pairing key.

use fsl_qualification::conformance_support::fsl_replay::{
    run_with_replay_context, BackendId, Call, CallArgument, CallerLimits, Cancel,
    CanonicalAssignment, DependencyInput, DomainKey, DomainKind, FiniteBound, Integer,
    InvocationDocumentRef, NodeKey, ObjectEnvironment, PluginReplayRefusal, ProofBound,
    ScalarLimits, SourceIdentity, TerminalValue, Value, WitnessValue,
};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::trace;

const R: &str = "language \"ix:native\" edition \"1-draft\";\n\
profile v = \"filament.value.complete/v1\";\n\
function p using v(x: Int[0, 9]): Boolean pure { x > 3 }\n\
function q using v(x: Int[0, 9]): Integer pure { x + 1 }\n\
function r using v(x: Int[0, 9]): Integer pure { 10 mod (x + 1) }\n";

const R2: &str = "language \"ix:native\" edition \"1-draft\";\n\
profile v = \"filament.value.complete/v1\";\n\
function p using v(x: Int[0, 9]): Boolean pure { x > 3 }\n\
function q using v(x: Int[0, 9]): Integer pure { x + 1 }\n\
function r using v(x: Int[0, 9]): Integer pure { 10 mod (x + 1) }\n\
function s using v(x: Int[0, 9]): Integer pure { x + 2 }\n";

fn call() -> Call {
    Call {
        clocks: Default::default(),
        wire_arguments: Vec::new(),
        canonical_values: false,
        snapshot: None,
        function: "q".to_owned(),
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
        supplied: fsl_qualification::conformance_support::filament_semantic_value::supplied_stop::SuppliedLimits::default(),
        backend: fsl_qualification::conformance_support::filament_eval::ExecutionBackendChoice::Interpreter,
        live_occurrences: 1_048_576,
    }
}

fn run(source: &str) -> fsl_qualification::conformance_support::fsl_replay::RunWithReplayContext {
    let source_invocation = invocation_ref("source");
    let invocation = invocation_ref("product");
    let observation = fsl_qualification::conformance_support::filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "selected-observation".to_owned(),
    };
    let source_documents =
        crate::replay_source_documents::function_source_documents(&source_invocation, &observation);
    run_with_replay_context(
        fsl_qualification::conformance_support::fsl_replay::ReplayContextRun {
            unit: fsl_qualification::conformance_support::fsl_replay::CompileUnit {
                source: SourceIdentity::new("agent-ix", "fr404:fixture"),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: source.as_bytes(),
            },
            packages: &ModelPackageInput::new(),
            dependencies: &DependencyInput::default(),
            limits: CallerLimits::default(),
            source_invocation,
            invocation,
            observation,
            source_documents,
            call: &call(),
            objects: &ObjectEnvironment::default(),
            cancel: &Cancel::new(),
        },
    )
    .expect("fixture call compiles and runs")
}

fn invocation_ref(identity: &str) -> InvocationDocumentRef {
    InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: identity.to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "1".to_owned(),
    }
}

fn bound_and_assignment() -> (Vec<ProofBound>, Vec<CanonicalAssignment>) {
    let parameter = NodeKey::new(
        "fixture",
        vec![
            fsl_qualification::conformance_support::filament_exact::PathSegment::Text(
                "7".to_owned(),
            ),
        ],
        7,
    )
    .expect("parameter fixture key");
    let bounds = vec![ProofBound::new(
        DomainKey::Node {
            node: parameter.clone(),
            path: vec![],
        },
        Some(DomainKind::Integer),
        FiniteBound::integer_range(Integer::from(0_i64), Integer::from(9_i64)).unwrap(),
    )
    .unwrap()];
    let assignments = vec![CanonicalAssignment {
        parameter,
        value: WitnessValue::Integer(3),
    }];
    (bounds, assignments)
}

/// FR-404-AC-5: content edits preserve the package identity pair, while
/// equal occurrence keys remain bound to their own run tokens.
#[trace("TC-1173", "FR-404-AC-5")]
#[test]
fn run_tokens_bind_call_members_independently_of_package_identity() {
    let first = run(R);
    let second = run(R2);
    assert_eq!(first.package_id(), second.package_id());
    assert_ne!(first.context().run_token(), second.context().run_token());
    let first_member = &first.requirements().members()[0];
    let second_member = &second.requirements().members()[0];
    assert_eq!(first_member.occurrence(), second_member.occurrence());

    let (bounds, assignments) = bound_and_assignment();
    let first_wire = first
        .context()
        .request(
            first.context().run_token(),
            first_member.request_index(),
            &bounds,
            &BackendId::new("acme"),
            assignments.clone(),
        )
        .expect("first run owns its item");
    let second_wire = second
        .context()
        .request(
            second.context().run_token(),
            second_member.request_index(),
            &bounds,
            &BackendId::new("acme"),
            assignments.clone(),
        )
        .expect("second run owns its item");
    assert_eq!(first_wire.package_id().unwrap(), first.package_id());
    assert_eq!(second_wire.package_id().unwrap(), second.package_id());
    assert_eq!(first_wire.byte_provision[0].2, R.as_bytes());
    assert_eq!(second_wire.byte_provision[0].2, R2.as_bytes());

    let refusal = first
        .context()
        .request(
            second.context().run_token(),
            second_member.request_index(),
            &bounds,
            &BackendId::new("acme"),
            assignments,
        )
        .err()
        .expect("foreign package pairing key refuses before request construction");
    assert!(matches!(
        &refusal,
        PluginReplayRefusal::ForeignRun { received, run }
            if *received == second.context().run_token()
                && *run == first.context().run_token()
    ));
    let diagnostic = refusal.diagnostic(second_member.request_index().get());
    assert_eq!(diagnostic.code(), "invalid-request");
    assert_eq!(diagnostic.cause(), None);
    let record = refusal.record(second_member.request_index(), BackendId::new("acme"));
    assert!(matches!(record.value(), TerminalValue::Failed));
    assert_eq!(record.backend(), Some(&BackendId::new("acme")));
}
