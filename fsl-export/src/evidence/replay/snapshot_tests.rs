// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reference conversion stays behind the private native replay boundary.

use super::*;
use ix_trace_rs::trace;

#[test]
#[trace("FR-1022-AC-18")]
fn reference_snapshot_values_reuse_the_source_population_identity() {
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, PopulationUniverse,
        SubjectRunLimits,
    };
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let packages = fsl_model_intake::package_input([include_bytes!(
        "../../../../fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json"
    )
    .as_slice()])
    .expect("the same counter model document admits");
    let source = b"language \"ix:native\" edition \"1-draft\";
profile v = \"filament.value.complete/v1\";
profile m = \"filament.model.complete/v1\";
model Queue = \"test/counter\";
pre SpaceAvailable using v on Queue::Counter::inc { self.value < 2 }
post AppendOne using v on Queue::Counter::inc { pre(self.value) < 2 and self.value = pre(self.value) + 1 }
invariant Bounded using m on Queue::Counter at current { self.value <= 2 }
";
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("export-contracts", "reference-conversion"),
        "reference-conversion.native",
        source,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the original counter program parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).unwrap();
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .unwrap();
    let graph = fsl_semantics::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "reference-conversion".to_owned(),
        unit,
        models,
        Vec::new(),
    )
    .unwrap()
    .check(
        filament_semantic_value::checking::CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("the same counter contracts check");
    let package = fsl_package::CheckedPackage::link(graph);
    let original = json!({"format": "filament.state.snapshot/v1",
        "identity": {"authority": "contracts", "identity": "queue-start"},
        "observation": "current", "model": {"identity": "test/counter"},
        "anchor": {"kind": "initialization", "name": "queue-start"},
        "populations": [{"population": "ix://test/counter/counters", "complete": true,
            "objects": [{"key": "queue-east", "type": "ix://test/counter/Counter",
                "fields": {"value": {"integer": "0"}}}]}]});
    let reference = fsl_semantics::model::observation::DocumentRef {
        authority: "contracts".to_owned(),
        identity: "queue-start".to_owned(),
    };
    let snapshots = std::collections::BTreeMap::from([(
        reference.clone(),
        serde_json::to_vec(&original).unwrap(),
    )]);
    let system = ModelSystem::new(ModelSimulationRequest {
        input: ModelCheckInput::source(&package),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![reference],
        universes: vec![PopulationUniverse {
            population: filament_checked::key::DeclarationKey {
                package: "test/counter".to_owned(),
                node: "ix://test/counter/counters".to_owned(),
            },
            keys: vec!["queue-east".to_owned()],
        }],
        limits: SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            meter: fsl_semantics::check::SCALAR_LIMITS_UNLIMITED,
            emit: fsl_package::EmitLimits::fixture(),
        },
    })
    .expect("the checked counter model admits");
    let target_key = system
        .populations()
        .first()
        .and_then(|p| p.member_types.first())
        .unwrap();
    let target = system.reference_model().type_identity(target_key).unwrap();
    let converted = snapshot_value(
        &json!("queue-east"),
        &ValueType::Reference(target),
        false,
        "unused-owner",
        &system,
        &[],
    )
    .unwrap();
    assert_eq!(
        converted["present"]["reference"]["population"],
        original["populations"][0]["population"]
    );
    assert_eq!(converted["present"]["reference"]["key"], "queue-east");
}
