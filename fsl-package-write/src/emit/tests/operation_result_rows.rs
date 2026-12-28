// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source operation signatures in the existing handoff identities file.

use super::*;
use filament_contract_model::{CapabilityKind, CheckedSourceOperationReadErrorCode, OperationBody};
use fsl_package_read::proof::{Occurrence, ProofJob, ProofSelectionRefusal, ReadOperationResult};
use fsl_package_read::BareSupply;
use ix_trace_rs::trace;
use serde_json::{json, Value};

/// The emitted wire, the strictly read package and the `identities.json` bytes
/// S4 writes for `unit`.
pub(super) fn admitted_identity_file(unit: &str) -> (Value, CheckedPackageV2, Vec<u8>) {
    let (emission, package, bytes) = admitted_identity_emission(unit, false);
    (wire(&emission), package, bytes)
}

fn admitted_identity_emission(
    unit: &str,
    link_operation_bodies: bool,
) -> (Emission, CheckedPackageV2, Vec<u8>) {
    let (bounds, storage) = crate::emit::tests::execution();
    let text = format!("{HEADER}{unit}");
    let packages = crate::emit::tests::model_input(std::iter::empty::<&[u8]>()).unwrap();
    let mut declarations =
        assemble_with_models(text.as_bytes(), &packages).expect("the unit assembles");
    if link_operation_bodies {
        declarations
            .link_dispatch(Default::default(), &bounds, &storage)
            .unwrap_or_else(|refusals| panic!("the authored bodies link: {refusals:?}"));
    }
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("S4 emits the unit");
    assert_published_checked_package_schema(emission.package().bytes());
    let wire = raw_wire(&emission);
    let package = strict_read(emission.package().bytes(), &wire);
    let rows = crate::emit::identity_rows::identity_rows(&emission, &package, &bounds, &storage)
        .expect("source identity rows join");
    let bytes = rows
        .to_bytes(&package, &bounds, &storage)
        .expect("identity rows encode");
    (emission, package, bytes)
}

#[test]
#[trace("FSpec-FR-610-AC-10", "FSpec-FR-610-AC-11", "FSpec-FR-322-AC-687")]
fn source_result_rows_distinguish_null_data_clock_and_historical_omission() {
    let (_, package, bytes) = admitted_identity_emission(
        "profile T = \"filament.temporal.complete/v1\";
         object O {
             balance: Int[0, 9];
             operation observe(): Integer;
             operation update(): Boolean modifies self.balance;
             operation reset() modifies self.balance;
             operation clock_value(): Sequence<Option<Clock>>[0, 3];
         }",
        false,
    );
    let mut file: Value = serde_json::from_slice(&bytes).unwrap();
    let operations = identity_row(&file, "source_objects", "O")["operations"]
        .as_array()
        .unwrap();
    let find = |name: &str| {
        operations
            .iter()
            .position(|row| row["identity"] == name)
            .unwrap()
    };
    let observe = find("O::observe");
    let update = find("O::update");
    let reset = find("O::reset");
    let clock = find("O::clock_value");
    for pos in [observe, update] {
        assert_eq!(operations[pos]["result"]["name"], "result");
        assert!(operations[pos]["result"]["type_node"].is_object());
    }
    assert_eq!(operations[observe]["query"], true);
    assert_eq!(operations[update]["query"], false);
    assert_eq!(operations[reset].get("result"), Some(&Value::Null));
    assert_eq!(
        operations[clock]["result"]["member_type"],
        "Sequence<Option<ix://filament/native/Clock>>"
    );
    assert_eq!(
        operations[clock]["result"]["collections"],
        json!([{"kind":"sequence","minimum":"0","maximum":"3"}])
    );
    assert!(operations[clock]["result"]["type_node"].is_null());
    assert_eq!(operations[clock]["clock_parameters"], json!([]));

    file["source_objects"][0]["operations"][observe]
        .as_object_mut()
        .unwrap()
        .remove("result");
    let rows = read_identity_file(&file, &package).expect("historical omission still reads");
    let (bounds, storage) = crate::emit::tests::execution();
    let encoded = rows.to_bytes(&package, &bounds, &storage).unwrap();
    let encoded: Value = serde_json::from_slice(&encoded).unwrap();
    let operations = &identity_row(&encoded, "source_objects", "O")["operations"];
    assert!(operations[observe].get("result").is_none());
    assert_eq!(operations[reset].get("result"), Some(&Value::Null));
}

#[test]
#[trace("FSpec-FR-610-AC-10", "FSpec-FR-610-AC-11", "FSpec-FR-610-AC-12")]
fn bare_result_recovery_keeps_the_effective_operation_census_without_fr790() {
    let (emission, package, bytes) = admitted_identity_emission(
        "object Order {
            balance: Int[0, 9];
            operation measure(n: Integer): Integer;
            operation reset() modifies self.balance;
            operation tally(): Integer;
         }
         object Sub extends Order {
             operation measure(m: Integer): Integer redefines Order::measure;
         }
         body B using P on Sub::measure(m) { m }
         body C using P on Order::measure(n) { n }
         invariant J using P on Sub at current { self.balance >= 0 }",
        true,
    );
    let identities: Value = serde_json::from_slice(&bytes).unwrap();
    let mut historical = identities.clone();
    for row in historical["source_objects"].as_array_mut().unwrap() {
        for operation in row["operations"].as_array_mut().unwrap() {
            if operation["identity"] == "Sub::measure" {
                operation.as_object_mut().unwrap().remove("result");
            }
        }
    }
    let mut without_body_rows = raw_wire(&emission);
    assert!(without_body_rows
        .as_object_mut()
        .unwrap()
        .remove("operation_bodies")
        .is_some());
    let without_body_rows = strict_read(
        &filament_canonical::to_vec(
            &without_body_rows,
            filament_canonical::Limits::new(1_000_000),
        )
        .unwrap(),
        &without_body_rows,
    );

    let (bounds, storage) = crate::emit::tests::execution();
    for (case, package, file, body_rows) in [
        ("current result row", &package, &identities, true),
        ("historical result with FR-790", &package, &historical, true),
        (
            "historical result without FR-790",
            &without_body_rows,
            &historical,
            false,
        ),
    ] {
        let rows = read_identity_file(file, package).unwrap();
        let subject = package
            .requirement_items()
            .iter()
            .enumerate()
            .find_map(|(index, row)| {
                if row.kind != CapabilityKind::OperationContract {
                    return None;
                }
                let occurrence = Occurrence::from_checked(package, &row.claim, &row.occurrence)?;
                ProofJob::select(package, occurrence, index, row.kind, &bounds)
                    .ok()?
                    .source_invariant(&bounds)
                    .unwrap()
            })
            .unwrap();
        let members = subject
            .bare_members(
                BareSupply {
                    identities: &rows,
                    equality: None,
                },
                &bounds,
                &storage,
            )
            .unwrap();
        let [measure, reset, tally] = members.operations() else {
            panic!("both inherited operations and the redefinition must be retained")
        };
        assert_eq!(
            [measure.ordinal(), reset.ordinal(), tally.ordinal()],
            [1, 2, 3]
        );
        assert_eq!(
            [measure.name(), reset.name(), tally.name()],
            ["measure", "reset", "tally"]
        );
        assert_ne!(measure.declaring(), tally.declaring());
        assert!(tally.anchor().is_none());
        assert!(matches!(reset.result(), ReadOperationResult::NoResult));
        assert!(matches!(tally.result(), ReadOperationResult::Declared(_)));
        if file == &identities {
            assert!(matches!(measure.result(), ReadOperationResult::Declared(_)));
        } else {
            let graph = &package.resolved_graph().nodes;
            let declaring = graph
                .iter()
                .find(|node| package.structural_key(&node.node_id) == Some(measure.declaring()))
                .expect("measure retains the checked declaring object");
            let body = graph
                .iter()
                .find(|node| {
                    node.declaration.as_ref().is_some_and(|declaration| {
                        declaration
                            .qualified_name
                            .iter()
                            .map(AsRef::as_ref)
                            .eq(["Sub", "measure", "body"])
                    })
                })
                .unwrap_or_else(|| panic!("{case} lacks the original checked body function"));
            assert_eq!(body.owner, declaring.owner, "{case}");
            let expected = package
                .structural_key(&body.semantic_type)
                .expect("the admitted body has a checked result node");
            assert!(
                matches!(measure.result(), ReadOperationResult::CheckedData(node) if node == expected),
                "{case}: {:?}",
                measure.result()
            );
        }
        if body_rows {
            assert!(matches!(tally.body(), Some(OperationBody::NoBody)));
        } else {
            assert!(members
                .operations()
                .iter()
                .all(|operation| operation.body().is_none()));
            for (operation, query) in [(reset, false), (tally, true)] {
                let mut legacy = historical.clone();
                let entry = legacy["source_objects"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .flat_map(|row| row["operations"].as_array_mut().unwrap())
                    .find(|entry| entry["identity"] == operation.declaration().identity.as_ref())
                    .unwrap();
                assert_eq!(entry["query"], query);
                assert!(entry.as_object_mut().unwrap().remove("result").is_some());
                let rows = read_identity_file(&legacy, package).unwrap();
                let refusal = subject.bare_members(
                    BareSupply {
                        identities: &rows,
                        equality: None,
                    },
                    &bounds,
                    &storage,
                );
                let Err(ProofSelectionRefusal::MissingOperationResult(missing)) = refusal else {
                    panic!("omitting the result of {} must refuse", operation.name());
                };
                assert_eq!(
                    missing.code(),
                    CheckedSourceOperationReadErrorCode::UnavailableSignature
                );
                assert_eq!(missing.declaring.as_ref(), operation.declaring());
                assert_eq!(missing.ordinal, operation.ordinal());
            }
        }
    }
}
