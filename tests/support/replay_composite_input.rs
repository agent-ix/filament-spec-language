// SPDX-License-Identifier: AGPL-3.0-or-later
// Composite replay input shared by the executor and Replay wire controls.

use crate::composition_fixture::ComposedUnit;
use crate::replay_execution::{name, parameter, request, spine, typed_input, PROFILE};
use filament_exact::NodeKey;
use fsl_replay_base::result::ReplaySource;
use fsl_replay_base::test_support::prelude::fixture_integer_value;
use fsl_replay_base::witness::WitnessValue;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;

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

impl Fixture {
    pub(crate) fn parameter(&self, function: &str) -> NodeKey {
        parameter(&self.compiled, function, 0)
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
}

pub(crate) fn int(value: i64) -> WitnessValue {
    WitnessValue::ExactInteger(fixture_integer_value(i128::from(value)))
}
