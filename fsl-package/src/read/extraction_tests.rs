// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::BTreeMap;

use filament_contract_model::{
    CheckedArtifactRef, CheckedExtensionDefinition, CheckedPackageEvidence,
};
use ix_trace_rs::trace;
use serde_json::Value;

/// ADR-030: gathering a 100,000-long dependency closure runs on a 128 KiB
/// stack and holds every package of it once. A recursive walk would use one
/// frame per link.
#[trace("FR-099-AC-7", "TC-446")]
#[test]
fn a_dependency_closure_of_any_length_is_held_on_a_small_stack() {
    const LINKS: usize = 100_000;
    let chain = crate::checked::dependency_chain(LINKS);
    let held = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn_scoped(scope, || {
                let mut held = BTreeMap::new();
                super::hold_closure(&chain, &mut held);
                held.len()
            })
            .expect("spawn a 128 KiB thread")
            .join()
            .expect("holding the closure must not overflow a 128 KiB stack")
    });
    assert_eq!(held, LINKS);
}

/// FSpec FR-447-AC-13: the facade's admitted `positive-all-families.json`
/// reads `Tank`'s bare-variable rate and reset through its hybrid reader.
#[trace("TC-1187", "FR-447-AC-13")]
#[test]
fn conformance_tank_reads_back_with_a_bare_variable_rate_and_reset() {
    use fsl_semantics::check::{
        CheckedHybridModel, CheckedMode, CheckedTransition, CompareOp, ContinuousVariable,
        HybridTerm, InitialEntry, ModeIndex, ResetConstraint, VariableClass, VariableIndex,
    };

    let envelope =
        published_json("proposals/checked-package-v2/fixtures/positive-all-families.json");
    let evidence = fixture_evidence(&envelope);
    let identity = fsl_semantics::library::LibraryName::new(
        envelope["name"].as_str().expect("fixture package name"),
    )
    .expect("fixture library identity");
    let bytes = serde_json::to_vec(&envelope).expect("fixture serializes");
    let artifact = fsl_foundation::source::provenance::RawSourceRef::new(
        "fsl-package-test",
        "positive-all-families",
    )
    .expect("static artifact identity");
    let admitted = super::read_checked_package_v2_at(
        &bytes,
        identity,
        artifact,
        fsl_package_base::V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the published fixture is admitted: {failure:?}"))
    .into_value();
    let read = super::read_hybrids(&admitted, 10_000).expect("the fixture reads back");
    let name = |text: &str| filament_exact::Identifier::new(text).expect("an identifier");
    let [tank] = read.models.as_slice() else {
        panic!("one model: {:?}", read.models);
    };
    assert_eq!(
        tank.model,
        CheckedHybridModel {
            name: name("Tank"),
            variables: vec![
                ContinuousVariable {
                    name: name("x"),
                    class: VariableClass::Hybrid,
                },
                ContinuousVariable {
                    name: name("y"),
                    class: VariableClass::Hybrid,
                },
            ],
            initial: vec![InitialEntry {
                mode: ModeIndex::new(0),
                condition: HybridTerm::Boolean(true),
            }],
            modes: vec![CheckedMode {
                name: name("Filling"),
                invariant: HybridTerm::Boolean(true),
                rates: vec![
                    HybridTerm::Variable(VariableIndex::new(1)),
                    HybridTerm::Constant(filament_exact::Rational::from_integer(1_i64.into())),
                ],
                transitions: vec![CheckedTransition {
                    target: ModeIndex::new(0),
                    guard: HybridTerm::Boolean(true),
                    resets: vec![ResetConstraint {
                        variable: VariableIndex::new(0),
                        relation: CompareOp::Eq,
                        value: HybridTerm::Variable(VariableIndex::new(1)),
                    }],
                }],
            }],
        }
    );
    assert!(read.claims.is_empty());
}

fn published_json(path: &str) -> Value {
    let bytes = filament_specification::published_files("proposals/")
        .find_map(|(published_path, bytes)| {
            (std::path::Path::new(published_path.as_ref()) == std::path::Path::new(path))
                .then_some(bytes)
        })
        .unwrap_or_else(|| panic!("published FSpec file {path} exists"));
    serde_json::from_slice(&bytes).unwrap_or_else(|error| panic!("{path} is JSON: {error}"))
}

fn fixture_evidence(envelope: &Value) -> CheckedPackageEvidence {
    let mut evidence = CheckedPackageEvidence::new();
    for feature in envelope["lock"]["required_features"]
        .as_array()
        .expect("fixture features")
    {
        evidence.support_feature(feature.as_str().expect("feature name"));
    }

    #[derive(serde::Deserialize)]
    struct PublishedDefinition {
        reference: CheckedArtifactRef,
        definition: CheckedExtensionDefinition,
    }
    #[derive(serde::Deserialize)]
    struct Definitions {
        definitions: Vec<PublishedDefinition>,
    }

    let definitions: Definitions = serde_json::from_slice(&published_bytes(
        "proposals/checked-package-v2/extension-definitions.json",
    ))
    .expect("published extension definitions parse");
    let selections = envelope["lock"]["definition_selections"]
        .as_array()
        .expect("fixture definition selections");
    for published in definitions.definitions {
        let selected = selections.iter().any(|selection| {
            selection["authority"].as_str() == Some(&published.reference.authority)
                && selection["identity"].as_str() == Some(&published.reference.identity)
        });
        if selected {
            evidence
                .insert_extension_definition(published.reference, published.definition)
                .expect("a fresh extension definition key");
        }
    }
    evidence
}

fn published_bytes(path: &str) -> Vec<u8> {
    filament_specification::published_files("proposals/")
        .find_map(|(published_path, bytes)| {
            (std::path::Path::new(published_path.as_ref()) == std::path::Path::new(path))
                .then_some(bytes)
        })
        .unwrap_or_else(|| panic!("published FSpec file {path} exists"))
}
