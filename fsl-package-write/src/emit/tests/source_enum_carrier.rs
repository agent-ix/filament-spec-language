// SPDX-License-Identifier: AGPL-3.0-or-later
//! Identities/6 preserves source enum producer identities through byte admission.

use filament_contract_model::ExactTypeProjectionErrorCode;

use super::source_union_rows::admit_bytes;
use super::*;

const ENUMS: &str = "enum Status { READY, DONE }\n\
    ordered enum Level { LOW, MID, HIGH }\n\
    function ready using v(): Status pure { Status::READY }\n\
    function low using v(): Level pure { Level::LOW }\n";

fn fixture() -> (
    CheckedPackage,
    Emission,
    filament_contract_model::CheckedPackageV2,
) {
    let (_, source) = package_from_text(ENUMS);
    let emission = emit_checked(&source).expect("genuine enum emission");
    let admitted = admit_bytes(&emission, &wire(&emission));
    (source, emission, admitted)
}
#[trace("FR-531-AC-50", "FR-531-AC-8")]
#[test]
fn source_enum_carrier_preserves_original_rows_shapes_order_and_unused_case() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (source, emission, admitted) = fixture();
    let mut ledger = fsl_package_base::NativeLedger::new(&bounds, &storage)
        .expect("the request owner admits an empty reservation");
    let original = crate::emit::selected_rows::selected_source_enum_rows(&emission, &mut ledger)
        .expect("original stage claims");
    drop(ledger);
    let rows = crate::emit::identity_rows::identity_rows(&emission, &admitted, &bounds, &storage)
        .expect("paid producer rows");
    assert_eq!(rows.source_enums(), original);
    let bytes = rows
        .to_bytes(&admitted, &bounds, &storage)
        .expect("identities/8");
    let json: Value = serde_json::from_slice(&bytes).expect("identity object");
    assert_eq!(json["format"], "filament.checked-handoff.identities/8");
    assert_eq!(json["model_enum_declarations"], json!([]));
    assert_eq!(json["model_enum_members"], json!([]));
    assert_eq!(json["model_enum_shapes"], json!([]));
    let reread = crate::ReadIdentityRows::read(&bytes, &admitted, &bounds, &storage)
        .expect("strict byte reader");
    assert_eq!(reread, rows);
    let selected = reread
        .selected(&admitted, &bounds, &storage)
        .expect("bounded complete source join");
    for (name, ordered, cases) in [
        ("Status", false, ["DONE", "READY"].as_slice()),
        ("Level", true, ["LOW", "MID", "HIGH"].as_slice()),
    ] {
        let binding = source
            .checker_record()
            .scope()
            .enums()
            .iter()
            .find(|binding| binding.name == name)
            .expect("original checked binding");
        let row = reread
            .source_enums()
            .iter()
            .find(|row| row.declaration.node_key == binding.declaration.key())
            .expect("original declaration identity");
        assert_eq!(row.declaration.shape, binding.shape());
        assert_eq!(row.declaration.shape.is_ordered(), ordered);
        assert_eq!(
            row.members
                .iter()
                .map(|member| member.case.as_ref())
                .collect::<Vec<_>>(),
            cases
        );
        let projected = admitted
            .project_exact_type_bounded(
                &row.declaration.structural_node,
                &selected,
                &bounds,
                &storage,
            )
            .expect("original enum projects");
        assert_eq!(projected.value_type(), &ValueType::Enum(binding.shape()));
        assert_eq!(projected.source_enum_view(), Some(row));
        for (case, member) in row.members.iter().zip(&binding.members) {
            assert_eq!(case.member_key, member.member());
            assert_eq!(case.variant, member.variant());
        }
    }
    assert_eq!(
        bytes,
        crate::emit::identity_rows::identity_rows(&emission, &admitted, &bounds, &storage)
            .expect("second producer materialization")
            .to_bytes(&admitted, &bounds, &storage)
            .expect("deterministic encoding")
    );
    let text = std::str::from_utf8(&bytes).expect("UTF8");
    assert!(
        text.find("\n  \"source_unions\":").expect("unions")
            < text.find("\n  \"source_enums\":").expect("enums")
    );
    assert!(
        text.find("\n  \"source_enums\":").expect("enums")
            < text.find("\n  \"source_objects\":").expect("objects")
    );
}

#[trace("FR-531-AC-50", "FR-531-AC-44")]
#[test]
fn source_enum_carrier_builds_the_original_runtime_world_from_persisted_rows() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (source, emission, admitted) = fixture();
    let bytes = crate::emit::identity_rows::identity_rows(&emission, &admitted, &bounds, &storage)
        .expect("producer rows")
        .to_bytes(&admitted, &bounds, &storage)
        .expect("closed carrier");
    let rows = crate::ReadIdentityRows::read(&bytes, &admitted, &bounds, &storage)
        .expect("persisted rows without producer fallback");
    let bare = crate::BarePackage::new(&admitted)
        .with_supply(
            crate::BareSupply {
                identities: &rows,
                equality: None,
            },
            &bounds,
            &storage,
        )
        .expect("the original storage owner builds the runtime catalog");
    assert_eq!(bare.first_unread_node_form(), None);
    let world = bare.world(&bounds, &storage).expect("source enum world");
    let retained = world.clone();
    for binding in source.checker_record().scope().enums() {
        let crate::EnumScope::NamedSource { name } = world
            .source_enums()
            .classify_shape(
                &binding.shape(),
                &mut fsl_package_base::NativeLedger::new(&bounds, &storage)
                    .expect("an empty reservation"),
            )
            .expect("paid original shape lookup")
        else {
            panic!("ordinary authored source enum")
        };
        assert_eq!(name, binding.name);
        for (rank, member) in binding.members.iter().enumerate() {
            let actual = world
                .enum_members()
                .resolve(&member.variant(), &bounds, &storage)
                .expect("an uncancelled lookup")
                .expect("including the unused DONE member");
            assert_eq!(actual.member(), member.member());
            assert_eq!(actual.variant(), member.variant());
            assert_eq!(actual.position(), rank);
            assert_eq!(actual.is_ordered(), binding.shape().is_ordered());
            assert!(std::ptr::eq(
                actual,
                retained
                    .enum_members()
                    .resolve(&member.variant(), &bounds, &storage)
                    .expect("an uncancelled lookup")
                    .expect("shared member index")
            ));
        }
    }
}

#[trace("FR-531-AC-43")]
#[test]
fn source_enum_carrier_refuses_closed_schema_corruption_and_missing_population() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (_, emission, admitted) = fixture();
    let rows = crate::emit::identity_rows::identity_rows(&emission, &admitted, &bounds, &storage)
        .expect("stage rows");
    let bytes = rows
        .to_bytes(&admitted, &bounds, &storage)
        .expect("identity bytes");
    let original: Value = serde_json::from_slice(&bytes).expect("JSON");
    let mut missing = original.clone();
    missing
        .as_object_mut()
        .expect("object")
        .remove("source_enums");
    assert!(matches!(
        crate::ReadIdentityRows::read(
            &serde_json::to_vec(&missing).expect("negative bytes"),
            &admitted,
            &bounds,
            &storage
        ),
        Err(crate::IdentityFileRefusal::Malformed {
            member: crate::IdentityMember::SourceEnums
        })
    ));
    let mut old = original.clone();
    old["format"] = json!("filament.checked-handoff.identities/5");
    assert!(matches!(
        crate::ReadIdentityRows::read(
            &serde_json::to_vec(&old).expect("old format"),
            &admitted,
            &bounds,
            &storage
        ),
        Err(crate::IdentityFileRefusal::Format(_))
    ));
    for mutate in [0, 1, 2, 3, 4] {
        let mut invalid = original.clone();
        let entry = &mut invalid["source_enums"][0];
        match mutate {
            0 => {
                entry["members"].as_array_mut().expect("members").reverse();
            }
            1 => {
                entry["members"].as_array_mut().expect("members").pop();
            }
            2 => {
                entry["declaration"]["source_authority"] = json!("foreign");
            }
            3 => {
                let member = entry["members"][0].clone();
                entry["members"]
                    .as_array_mut()
                    .expect("members")
                    .push(member);
            }
            4 => {
                entry["declaration"]["shape"]["ordered"] = json!(!entry["declaration"]["shape"]
                    ["ordered"]
                    .as_bool()
                    .expect("ordered flag"));
            }
            _ => unreachable!(),
        }
        assert!(
            matches!(
                crate::ReadIdentityRows::read(
                    &serde_json::to_vec(&invalid).expect("corrupted witness"),
                    &admitted,
                    &bounds,
                    &storage
                ),
                Err(crate::IdentityFileRefusal::Native(_))
            ),
            "corruption {mutate}"
        );
    }
    for mutate in 0..3 {
        let mut malformed = original.clone();
        let entry = &mut malformed["source_enums"][0];
        match mutate {
            0 => {
                entry["declaration"]["extra"] = json!(true);
            }
            1 => {
                entry["declaration"]["node_key"] = json!("not-a-structural-key");
            }
            2 => {
                entry["declaration"]["shape"] = json!({"kind":"boolean"});
            }
            _ => unreachable!(),
        }
        assert!(
            matches!(
                crate::ReadIdentityRows::read(
                    &serde_json::to_vec(&malformed).expect("malformed nested field"),
                    &admitted,
                    &bounds,
                    &storage
                ),
                Err(crate::IdentityFileRefusal::Malformed {
                    member: crate::IdentityMember::SourceEnums
                })
            ),
            "malformed case {mutate}"
        );
    }
    let mut absent = original.clone();
    absent["source_enums"] = json!([]);
    let read = crate::ReadIdentityRows::read(
        &serde_json::to_vec(&absent).expect("empty channel"),
        &admitted,
        &bounds,
        &storage,
    )
    .expect("empty join itself supplies no enum witness");
    assert!(matches!(
        read.selected(&admitted, &bounds, &storage),
        Err(crate::IdentityJoinFailure::Witness(
            crate::IdentityWitnessRefusal::Unknown
        ))
    ));
    let error = admitted
        .project_exact_type_bounded(
            &rows.source_enums()[0].declaration.structural_node,
            &filament_contract_model::SelectedExactIdentities::empty(),
            &bounds,
            &storage,
        )
        .expect_err("missing demanded enum identity");
    assert!(matches!(
        error,
        filament_contract_model::ExactTypeProjectionBoundedError::Refused(refusal)
            if refusal.code == ExactTypeProjectionErrorCode::UnavailableIdentityWitness
    ));
}

#[trace("FR-531-AC-44", "FR-531-AC-30")]
#[test]
fn source_enum_carrier_selection_refuses_without_storage() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (_, emission, admitted) = fixture();
    let rows = crate::emit::identity_rows::identity_rows(&emission, &admitted, &bounds, &storage)
        .expect("original rows");
    rows.selected(&admitted, &bounds, &storage)
        .expect("complete bounded join");
    let empty = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
    assert!(matches!(
        rows.selected(&admitted, &bounds, &empty),
        Err(crate::IdentityJoinFailure::Rows(error)) if error.stop().is_some()
    ));
    assert_eq!(empty.live(), 0);
}
