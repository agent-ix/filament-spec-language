// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked native optional-Clock declaration plus genuine initial references.

use super::*;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_package::{BarePackage, BareSupply, CheckedPackage, V2ReadLimits};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};

pub(super) fn with_models(mut run: impl FnMut(&str, ModelSystem<'_>)) {
    let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("original native model document");
    let declaration = document["types"]
        .as_array_mut()
        .expect("native declarations")
        .iter_mut()
        .find(|node| node["identity"] == "ix://example/config-version/ConfigVersion")
        .expect("actual object declaration");
    // SAME authored declaration recipe as timed_subject::option_clock_document.
    // The checked time model, not this test, constructs its native initial stage.
    declaration["fields"]
        .as_array_mut()
        .expect("fields")
        .push(serde_json::json!({
            "identity": "ix://example/config-version/ConfigVersion/armed",
            "name": "armed", "typeRef": "ix://filament/native/Clock",
            "presence": "optional", "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
            "origin": {"generated": {
                "generatorIdentity": "ix://example/config-version/ConfigVersion/armed",
                "generatorVersion": "1.0.0",
                "inputIdentities": ["ix://example/config-version/ConfigVersion/armed"]
            }}
        }));
    let bytes = serde_json::to_vec(&document).expect("native fixture declaration");
    let packages =
        crate::simulation::protocol::history::test_kit::package_input([bytes.as_slice()])
            .expect("original model intake");
    let parser = fsl_cst::ParserContext::new();
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile t = "filament.temporal.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
dimension Time;
unit s : Time = rational(1, 1);
unit ms : Time = rational(1, 1000) * s;
time M dense unit ms;
protocol Flow using p over (input: Reference<M::ConfigVersion>) on origin {
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#;
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "staged-first-custody"),
        "staged-first-custody.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("original native source parser");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("native forms");
    let selected = crate::simulation::protocol::history::test_kit::admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("original selected native model");
    let source = CheckedPackage::link(
        crate::simulation::protocol::history::test_kit::assemble(
            parsed.source().reference().clone(),
            "staged-first-custody".to_owned(),
            unit,
            selected,
            Vec::new(),
        )
        .expect("original checked declarations")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .expect("native timed model and protocol check"),
    );
    let initial = DocumentRef {
        authority: "test".to_owned(),
        identity: "staged-first-custody".to_owned(),
    };
    let snapshot = serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "staged-first-custody"},
        "observation": "current", "model": {"identity": "example/config-version"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://example/config-version/config_history",
            "complete": true, "objects": [
                {"key": "c1", "type": "ix://example/config-version/ConfigVersion", "fields": {
                    "versionNumber": {"integer": "1"},
                    "parent": {"present": {"reference": {"population": "ix://example/config-version/config_history", "key": "c2"}}}
                }},
                {"key": "c2", "type": "ix://example/config-version/ConfigVersion", "fields": {
                    "versionNumber": {"integer": "2"}, "parent": {"absent": {}}
                }}
            ]}]
    })).expect("authentic original initial document");
    let snapshots = BTreeMap::from([(initial.clone(), snapshot)]);
    let request = ModelSimulationRequest {
        input: crate::simulation::model::ModelCheckInput::source(&source),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![initial],
        universes: vec![PopulationUniverse {
            population: DeclarationKey {
                package: "example/config-version".to_owned(),
                node: "ix://example/config-version/config_history".to_owned(),
            },
            keys: vec!["c1".to_owned(), "c2".to_owned()],
        }],
        limits: crate::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 10_000,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let bounds = crate::simulation::test_route::bounds();
    let mut ctx = crate::simulation::test_route::root(&bounds);
    let model =
        ModelSystem::new(request.clone(), &mut ctx).expect("original Source initial reader");
    run("source", model);
    let read = fsl_package::read_evaluation_package(
        &source,
        fsl_semantics::library::LibraryName::new(source.checked().package_name())
            .expect("native library name"),
        &packages,
        V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("same checked package emits and strictly reads");
    let identities = fsl_package::identity_rows(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("native identities");
    let equality = fsl_package::equality_witness(
        read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("native equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
        )
        .expect("strict native Bare supply");
    let (kit_bounds, kit_storage) = crate::simulation::protocol::history::test_kit::kit();
    let bare = bare
        .with_call_model(
            &packages,
            ModelNormalizationLimits::default(),
            &kit_bounds,
            &kit_storage,
        )
        .expect("the call model fits the fixture bounds");
    let input = crate::simulation::model::PackageModelInput::of(
        &bare,
        &packages,
        ModelNormalizationLimits::default(),
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("actual Bare simulation model context");
    let mut request = request;
    request.input = input.input();
    assert!(request.source_package().is_none());
    run(
        "bare",
        ModelSystem::new(request, &mut ctx).expect("original Bare initial reader"),
    );
}
