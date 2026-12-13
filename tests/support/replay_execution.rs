// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private source-unit inputs shared by executor and facade integration tests.
#![cfg(test)]

use crate::composition_fixture::{compose, ComposedUnit};
use filament_exact::{Identifier, NodeKey, ScalarLimits};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{QualifiedName, SourceIdentity};
use fsl_replay_base::request::StateEnvironment;
use fsl_replay_base::result::ReplaySource;
use fsl_replay_base::witness::{CanonicalAssignment, WitnessValue};
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_spine::spine::SpineLimits;
use std::collections::BTreeMap;
pub(crate) const PROFILE: &str = "profile v = \"filament.value.complete/v1\";\n";
/// The model profile, for units that dereference or write model queries.
pub(crate) const MODEL_PROFILE: &str = "profile v = \"filament.model.complete/v1\";\n";

/// The proved unit: `small` is the predicate a counterexample refutes.
///
/// `f`/`p` (the QSL-22 Layer 3 exemplar's shape): `p` is a Boolean
/// predicate whose body calls another declared function, `f`, rather than
/// applying an operator directly to its own parameters -- the one case
/// `small`, `flag`, `id`, `lt` and `maybe` never exercise.
pub(crate) fn proved() -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n{PROFILE}\
         function small using v(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n\
         function flag using v(b: Boolean): Boolean pure {{ b }}\n\
         function id using v(x: Int[0, 9]): Int[0, 9] pure {{ x }}\n\
         function lt using v(a: Int[0, 9], b: Int[0, 9]): Boolean pure {{ a < b }}\n\
         function maybe using v(t: Option<Boolean>): Boolean pure {{ true }}\n\
         function f using v(x: Int[0, 9]): Integer pure {{ x + 1 }}\n\
         function p using v(x: Int[0, 9]): Boolean pure {{ f(x) > 3 }}\n"
    )
}

pub(crate) const AUTHORITY: &str = "agent-ix";
pub(crate) const IDENTITY: &str = "test:replay";

pub(crate) const UNLIMITED: ScalarLimits = ScalarLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
    work_units: u64::MAX,
    result_units: u64::MAX,
    projection_bytes: u64::MAX,
};

pub(crate) fn spine(
    source: &str,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
) -> ComposedUnit {
    compose(
        SourceIdentity::new(AUTHORITY, IDENTITY),
        IDENTITY,
        source.as_bytes(),
        packages,
        &fsl_replay_spine::spine::DependencyInput::default(),
        SpineLimits::default(),
    )
    .expect("the unit compiles")
}

/// The wire node id of `function`'s parameter `index` in `compiled`.
pub(crate) fn parameter(compiled: &ComposedUnit, function: &str, index: usize) -> NodeKey {
    let graph = compiled.package.checker_record();
    let identity = graph
        .checked()
        .functions()
        .callable(function)
        .expect("declared")
        .identity();
    let key = &graph
        .semantic_graph()
        .node(identity.clone())
        .and_then(|node| node.function_parameters())
        .expect("a function node")[index];
    key.clone()
}

/// The `declaration` occurrence of `function` in the unit `compiled`: the
/// key of the predicate claim. A unit composed on this thread must hold the
/// function; a lookup that finds nothing there panics instead of carrying a
/// placeholder key that would fail with a puzzling `ClaimOccurrence`.
pub(crate) fn declaration_key(compiled: &ComposedUnit, function: &QualifiedName) -> OccurrenceKey {
    let [segment] = function.segments() else {
        panic!("declaration_key: `{function:?}` is not a single-segment function name");
    };
    let Some(callable) = compiled
        .package
        .checked()
        .functions()
        .callable(segment.as_str())
    else {
        return fsl_replay_base::target::test_key();
    };
    let node = callable.identity().clone();
    crate::composition_fixture::composed_declaration(&node).unwrap_or_else(|| {
        panic!(
            "declaration_key: no function `{}` in the unit composed on this thread",
            segment.as_str()
        )
    })
}

pub(crate) fn name(segments: &[&str]) -> QualifiedName {
    QualifiedName::new(
        segments
            .iter()
            .map(|segment| Identifier::new(*segment).unwrap())
            .collect(),
    )
    .unwrap()
}

/// A request replaying `function` against `compiled`, whose package
/// reference names `bytes` as its one source and whose byte provision
/// carries exactly `bytes`.
pub(crate) fn request(
    bytes: &[u8],
    compiled: &ComposedUnit,
    function: QualifiedName,
    source: ReplaySource,
) -> ReplayRequestWire {
    let source_invocation = matches!(&source, ReplaySource::Witness(_) | ReplaySource::Input(_))
        .then(fsl_replay_base::test_support::test_invocation_ref);
    let invocation = fsl_replay_base::test_support::test_invocation_ref();
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "execute-test-observation".to_owned(),
    };
    let documents = source_invocation
        .as_ref()
        .map(|source_invocation| {
            fsl_replay_base::test_support::function_source_documents(
                source_invocation,
                &observation,
            )
        })
        .unwrap_or_default();
    ReplayRequestWire {
        certificate: None,
        profile_selections: vec![],
        package: fsl_replay_base::request::package::ReplayPackage::read(
            compiled.emitted.bytes(),
            1 << 30,
        )
        .expect("actual emitted replay package"),
        dependencies: Vec::new(),
        replay_target: fsl_replay_base::target::RequestTargetWire::function(
            function.clone(),
            declaration_key(compiled, &function),
        ),
        source,
        invocation: Some(invocation),
        observation: Some(observation),
        source_invocation,
        obligation_identity: fsl_package_base::ObligationIdentity::new(
            fsl_replay_base::test_support::fixture_node(2),
            None,
            0,
        ),
        backend: "kani-backend-1".to_owned(),
        state_environment: StateEnvironment::new(vec![]),
        accounting_limits: UNLIMITED,
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![(AUTHORITY.to_owned(), IDENTITY.to_owned(), bytes.to_vec())],
        documents,
    }
}

pub(crate) fn input(parameter: NodeKey, value: i64) -> ReplaySource {
    typed_input(parameter, WitnessValue::Integer(i128::from(value)))
}

pub(crate) fn typed_input(parameter: NodeKey, value: WitnessValue) -> ReplaySource {
    ReplaySource::Input(vec![CanonicalAssignment { parameter, value }])
}

/// A request replaying `small(x)` against the proved unit.
pub(crate) fn small(x: i64) -> ReplayRequestWire {
    let source = proved();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    request(
        source.as_bytes(),
        &compiled,
        name(&["small"]),
        input(parameter(&compiled, "small", 0), x),
    )
}
