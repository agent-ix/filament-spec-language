// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private composite request inputs shared by replay and wire integration tests.
#![cfg(test)]

use crate::composition_fixture::{compose, ComposedUnit};
use crate::replay_execution::{
    declaration_key, name, parameter, request, spine, typed_input, AUTHORITY, IDENTITY,
    MODEL_PROFILE, PROFILE,
};
use crate::replay_jobs::replay;
use filament_exact::{Integer, NodeKey, ValueType};
use fsl_foundation::SourceIdentity;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::result::ReplayResult;
use fsl_replay_base::result::ReplaySource;
use fsl_replay_base::witness::{Witness, WitnessValue};
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_spine::spine::SpineLimits;
/// A compiled unit under test.
pub(crate) struct Fixture {
    pub(crate) source: String,
    pub(crate) compiled: ComposedUnit,
    /// Documents beyond the source: the model package.
    pub(crate) provision: Vec<Vec<u8>>,
}

pub(crate) fn fixture(body: &str) -> Fixture {
    let source = format!("language \"ix:native\" edition \"1-draft\";\n{PROFILE}{body}");
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    Fixture {
        source,
        compiled,
        provision: Vec::new(),
    }
}

/// A fixture compiled under the raised S1 and S3 limits a very large source
/// needs, as the proving run would have run it.
pub(crate) fn fixture_with_raised_limits(body: &str) -> Fixture {
    let source = format!("language \"ix:native\" edition \"1-draft\";\n{PROFILE}{body}");
    let raised = SpineLimits {
        source: fsl_cst::SyntaxLimits {
            source_bytes: 1 << 28,
            tokens: 1 << 28,
            nodes: 1 << 28,
            work_units: 1 << 20,
            ..fsl_cst::SyntaxLimits::default()
        },
        checking: SpineLimits::default()
            .checking
            .with_nodes(1 << 40)
            .with_input_bytes(1 << 40)
            .with_work_budget(1 << 40),
        package: fsl_replay_spine::spine::PackageEmissionLimits::default()
            .with_output_bytes(1 << 40),
        ..SpineLimits::default()
    };
    let compiled = compose(
        SourceIdentity::new(AUTHORITY, IDENTITY),
        IDENTITY,
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &fsl_replay_spine::spine::DependencyInput::default(),
        raised,
    )
    .expect("the unit compiles under the raised limits");
    Fixture {
        source,
        compiled,
        provision: Vec::new(),
    }
}

/// A fixture over the `acme/orders` model package (`M::Widget`,
/// `M::Rock`), which the request's byte provision carries.
pub(crate) fn model_fixture(body: &str) -> Fixture {
    let document = std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .unwrap();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n{MODEL_PROFILE}\
         model M = \"acme/orders\";\n{body}"
    );
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
    let compiled = spine(&source, &packages);
    Fixture {
        source,
        compiled,
        provision: vec![document],
    }
}

impl Fixture {
    pub(crate) fn parameter(&self, function: &str) -> NodeKey {
        parameter(&self.compiled, function, 0)
    }

    /// The declared type of `function`'s one parameter.
    pub(crate) fn declared(&self, function: &str) -> ValueType {
        let graph = self.compiled.package.checker_record();
        let callable = graph
            .checked()
            .functions()
            .callable(function)
            .expect("declared");
        callable.parameters()[0].1.clone()
    }

    pub(crate) fn record_id(&self, name: &str) -> NodeKey {
        let types = self.compiled.package.checked().scope().types();
        let record = types
            .composites()
            .find(|declaration| declaration.name() == name)
            .expect("a declared record");
        record.key().clone()
    }

    pub(crate) fn enum_id(&self, name: &str) -> NodeKey {
        let graph = self.compiled.package.checker_record().semantic_graph();
        let node = graph
            .nodes()
            .find(|node| {
                matches!(
                    node.nominal_payload(),
                    Some(fsl_semantics::value::nominal_payload::NominalPayload::Enum(
                        _
                    ))
                ) && node
                    .declaration()
                    .and_then(<[_]>::last)
                    .is_some_and(|last| last.as_str() == name)
            })
            .expect("a declared enum");
        node.key().clone()
    }

    pub(crate) fn request(&self, function: &str, source: ReplaySource) -> ReplayRequestWire {
        let mut wire = request(
            self.source.as_bytes(),
            &self.compiled,
            name(&[function]),
            source,
        );
        wire.documents.extend(self.provision.iter().cloned());
        wire
    }

    pub(crate) fn input(&self, function: &str, value: WitnessValue) -> ReplayRequestWire {
        self.request(function, typed_input(self.parameter(function), value))
    }

    pub(crate) fn witness(&self, function: &str, value: &WitnessValue) -> ReplayRequestWire {
        let parameter = self.parameter(function);
        let text = value.to_value_text().unwrap();
        let transcript = format!(
            "<<<assertion|{function}|c|{}={text}>>>",
            fsl_replay_base::test_support::pn(&parameter)
        );
        self.request(
            function,
            ReplaySource::Witness(Witness::parse(transcript).unwrap()),
        )
    }

    /// `value` replayed on both arms.
    pub(crate) fn both(
        &self,
        function: &str,
        value: WitnessValue,
    ) -> [Result<ReplayResult, ReplayRefusal>; 2] {
        [
            replay(self.witness(function, &value), ReplayLimits::default()),
            replay(self.input(function, value), ReplayLimits::default()),
        ]
    }
}

pub(crate) fn int(value: i64) -> WitnessValue {
    WitnessValue::ExactInteger(Integer::from(value))
}
