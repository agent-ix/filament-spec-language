// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::BTreeMap;

use super::{identity, source};
use filament_semantic_value::call::InputRefusal;
use fsl_replay::{
    call_site, CallSiteInputs, CanonicalAssignment, DependencyInput, EnvelopeSource, EvaluatedValue,
    InputSettlement, QualifiedName, ReplayLimits, ReplayPackage, ReplayRefusal, ReplayRequestWire,
    ReplayResult, RequestTargetWire, StateEnvironment, WitnessValue,
};
use fsl_replay_base::test_support::prelude::FixtureCheckedCopy;
use ix_trace_rs::trace;

const PROGRAM: &str = "function positive using v(x: Int[0, 9]): Boolean pure { x > 0 }\nfunction compareInputs using v(left: Int[0, 9], right: Int[0, 9]): Boolean pure { left > right }\nfunction flag using v(x: Boolean): Boolean pure { not x }\nfunction foreign using v(y: Int[0, 9]): Boolean pure { y = 0 }";

fn qualified(name: &str) -> QualifiedName {
    QualifiedName::new(vec![fsl_replay_base::test_support::fixture_identifier(name)]).unwrap()
}

fn request(function: &str, supplied: &[(&str, WitnessValue)]) -> ReplayRequestWire {
    let text = source(PROGRAM);
    let selected = qualified(function);
    let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new();
    let exec = fixture.exec();
    let located = call_site(
        &fsl_cst::ParserContext::new(),
        identity(),
        fsl_replay::CallSiteUnit::new(
            "replay-boundaries".to_owned(),
            "bindings.native",
            text.as_bytes(),
        ),
        CallSiteInputs {
            packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies: &DependencyInput::default(),
            clocks: &fsl_replay::RequestClocks::default(),
        },
        &selected,
        &exec,
    )
    .unwrap();
    let invocation = filament_semantic_value::value_path::InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    };
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "agent-ix".to_owned(),
        identity: "test:lowering-intake-boundaries/observation".to_owned(),
    };
    let documents = crate::support::replay_source_documents::function_source_documents(
        &invocation,
        &observation,
    );
    let assignments = supplied
        .iter()
        .map(|(name, value)| CanonicalAssignment {
            parameter: located
                .site
                .parameters
                .iter()
                .find(|(parameter, _)| parameter.as_str() == *name)
                .unwrap()
                .1
                .clone(),
            value: value.fixture_copy(),
        })
        .collect();
    ReplayRequestWire {
        certificate: None,
        profile_selections: Vec::new(),
        package: ReplayPackage::read(&located.package, ReplayLimits::default().input_bytes)
            .unwrap(),
        dependencies: Vec::new(),
        replay_target: RequestTargetWire::function(selected, located.site.declaration.clone()),
        source: std::sync::Arc::new(EnvelopeSource::Input(assignments).into()),
        invocation: Some(invocation.clone()),
        observation: Some(observation),
        source_invocation: Some(invocation),
        obligation_identity: located.site.obligation_identity().clone(),
        backend: "boundary-producer".to_owned(),
        state_environment: StateEnvironment::new(Vec::new()),
        value_limits: fsl_replay_base::limits::default_value_limits(),
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![(
            "agent-ix".to_owned(),
            "test:lowering-intake-boundaries".to_owned(),
            text.into_bytes(),
        )],
        documents,
    }
}

fn assert_value(request: ReplayRequestWire, expected: bool) {
    let result = crate::support::replay_with_model_input(request, ReplayLimits::default())
        .expect("the source and actual parameter ids recompile and bind");
    let ReplayResult::Input(result) = result else {
        panic!("the input arm must stay input: {result:?}");
    };
    assert_eq!(result.value(), Some(EvaluatedValue::Boolean(expected)));
    if !expected {
        assert_eq!(
            result.settlement(),
            InputSettlement::ReproducedWithoutWitness
        );
        assert_eq!(result.category().exit_code(), 10);
        assert!(result.disagreement().is_none());
    } else {
        assert_eq!(result.settlement(), InputSettlement::Inconclusive);
        assert_eq!(result.category().exit_code(), 0);
        assert!(
            result.disagreement().is_some(),
            "a true predicate does not reproduce a refutation"
        );
    }
}

#[test]
#[trace("FR-121-AC-1", "FR-098-AC-1", "FR-098-AC-2")]
fn located_parameter_ids_bind_the_actual_predicate_in_a_source_only_provision() {
    assert_value(
        request("positive", &[("x", WitnessValue::Integer(0))]),
        false,
    );
    assert_value(
        request("positive", &[("x", WitnessValue::Integer(1))]),
        true,
    );
}

#[test]
#[trace("FR-098-AC-2")]
fn input_assignments_bind_by_node_identity_in_either_request_order() {
    assert_value(
        request(
            "compareInputs",
            &[
                ("right", WitnessValue::Integer(3)),
                ("left", WitnessValue::Integer(8)),
            ],
        ),
        true,
    );
    assert_value(
        request(
            "compareInputs",
            &[
                ("left", WitnessValue::Integer(3)),
                ("right", WitnessValue::Integer(8)),
            ],
        ),
        false,
    );
}

#[test]
#[trace("FR-098-AC-2")]
fn boolean_input_assignments_require_boolean_values_instead_of_integer_aliases() {
    assert_value(
        request("flag", &[("x", WitnessValue::Boolean(true))]),
        false,
    );
    assert_value(
        request("flag", &[("x", WitnessValue::Boolean(false))]),
        true,
    );
    let refusal = crate::support::replay_with_model_input(
        request("flag", &[("x", WitnessValue::Integer(1))]),
        ReplayLimits::default(),
    )
    .unwrap_err();
    assert!(
        matches!(
            refusal.input_refusal(),
            Some(InputRefusal::WrongValueKind { parameter: 0 })
        ),
        "{refusal:?}"
    );
}

#[test]
#[trace("FR-121-AC-1", "FR-098-AC-2")]
fn omitting_a_located_parameter_is_a_typed_unbound_refusal() {
    let refusal =
        crate::support::replay_with_model_input(request("positive", &[]), ReplayLimits::default())
            .unwrap_err();
    assert!(
        matches!(refusal, ReplayRefusal::UnboundParameter(_)),
        "{refusal:?}"
    );
}

#[test]
#[trace("FR-098-AC-2")]
fn another_declared_functions_parameter_cannot_bind_the_selected_predicate() {
    let text = source(PROGRAM);
    let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new();
    let exec = fixture.exec();
    let foreign = call_site(
        &fsl_cst::ParserContext::new(),
        identity(),
        fsl_replay::CallSiteUnit::new(
            "replay-boundaries".to_owned(),
            "bindings.native",
            text.as_bytes(),
        ),
        CallSiteInputs {
            packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies: &DependencyInput::default(),
            clocks: &fsl_replay::RequestClocks::default(),
        },
        &qualified("foreign"),
        &exec,
    )
    .unwrap();
    let foreign_parameter = foreign.site.parameters[0].1.clone();
    let mut wire = request("positive", &[("x", WitnessValue::Integer(0))]);
    wire.source = std::sync::Arc::new(EnvelopeSource::Input(vec![CanonicalAssignment {
        parameter: foreign_parameter.clone(),
        value: WitnessValue::Integer(0),
    }]).into());
    let refusal =
        crate::support::replay_with_model_input(wire, ReplayLimits::default()).unwrap_err();
    assert!(
        matches!(refusal, ReplayRefusal::UnknownParameter(ref parameter) if parameter == &foreign_parameter),
        "{refusal:?}"
    );
}
