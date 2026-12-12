// SPDX-License-Identifier: AGPL-3.0-or-later
//! The abstract join bundle is admitted against the checked package before
//! the checker constructs its model input.

use super::AbstractModelJoinSupply;
use fsl_package::V2ReadLimits;
use ix_trace_rs::trace;
use serde_json::json;

#[path = "../../../../fsl-semantics/tests/support/child_composite.rs"]
#[allow(
    clippy::duplicate_mod,
    reason = "use the checked model fixture for selected exact rows"
)]
mod child_composite_fixture;

struct Fixture {
    package: filament_contract_model::CheckedPackageV2,
    supply: AbstractModelJoinSupply,
}

fn fixture() -> Fixture {
    let id = |node: &str| format!("ix://{}/{node}", child_composite_fixture::PACKAGE);
    let origin = |node: &str| {
        let identity = id(node);
        json!({"generated": {
            "generatorIdentity": identity,
            "generatorVersion": "1.0.0",
            "inputIdentities": [identity],
        }})
    };
    let mut model = child_composite_fixture::document();
    model["types"].as_array_mut().expect("model types").extend([
        json!({"identity": id("ModelPair"), "displayName": "ModelPair",
            "kind": {"module": "test/business", "name": "tuple_type"},
            "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "positions": [
                {"identity": id("ModelPair/p0"), "typeRef": "ix://filament/native/Integer",
                 "origin": origin("ModelPair/p0")},
                {"identity": id("ModelPair/p1"), "typeRef": "ix://filament/native/Integer",
                 "origin": origin("ModelPair/p1")},
            ], "origin": origin("ModelPair")}),
        json!({"identity": id("ModelChoice"), "displayName": "ModelChoice",
            "kind": {"module": "test/business", "name": "variant_type"},
            "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "variants": [
                {"identity": id("variant/ModelChoice-Ready"),
                 "name": "Ready",
                 "origin": {"source": {"sourceIdentity": id("spec"), "path": "spec.fspec",
                    "startLine": 10, "startColumn": 3}},
                 "payloadType": "ix://filament/native/Integer"},
                {"identity": id("variant/ModelChoice-None"),
                 "name": "None",
                 "origin": {"source": {"sourceIdentity": id("spec"), "path": "spec.fspec",
                    "startLine": 11, "startColumn": 3}}},
            ], "origin": origin("ModelChoice")}),
    ]);
    model["constructs"]
        .as_array_mut()
        .expect("model constructs")
        .extend([
            json!({
                "kind": {"module": "test/business", "name": "tuple_type"},
                "moduleVersion": "1.0.0",
                "construct": {"identity": "none", "shape": "tuple",
                    "members": {"positions": "required"},
                    "meaning": fsl_semantics::model::intake::meaning::TUPLE_VALUE_TYPE},
            }),
            json!({
                "kind": {"module": "test/business", "name": "variant_type"},
                "moduleVersion": "1.0.0",
                "construct": {"identity": "none", "shape": "enumeration",
                    "members": {"variants": "required"},
                    "meaning": fsl_semantics::model::intake::meaning::VARIANT_TYPE},
            }),
        ]);
    let model_document = serde_json::to_vec(&model).expect("model fixture serializes");
    let packages =
        fsl_model_intake::package_input([model_document.as_slice()]).expect("model fixture admits");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = {package:?};\n\
         record Money {{ amount_minor: Integer; }}\n\
         record MoneyAlt {{ amount_minor: Integer; }}\n\
         tuple Pair(Integer, Integer);\n\
         union Shape {{ Empty, Circle(Integer), Rect(Integer, Integer) }}\n\
         function shape using v(): Shape pure {{ Shape::Empty }}\n\
         function occurredAt using v(e: M::OrderPlaced): Integer pure {{ e.occurred_at }}\n\
         function fromExpress using v(e: M::ExpressOrderPlaced): Integer pure {{ occurredAt(e) }}\n\
         function fromRush using v(e: M::RushOrderPlaced): Integer pure {{ occurredAt(e) }}\n",
        package = child_composite_fixture::PACKAGE,
    );
    let dependencies = crate::DependencyInput::default();
    let compiled = crate::compile_package(crate::CompileRequest::new(
        crate::CompileUnit {
            source: fsl_foundation::SourceIdentity::new("fixture", "identity"),
            package_name: "fixture".to_owned(),
            path: "identity.native",
            bytes: source.as_bytes(),
        },
        &packages,
        &dependencies,
        crate::StageLimits::default(),
        crate::ReplayLimits::default(),
    ))
    .expect("the identity source compiles");
    let package = fsl_package::admit_checked_package(
        compiled.package().bytes(),
        &packages,
        V2ReadLimits::fixture(),
    )
    .expect("the checked package admits");
    let mut join_budget = V2ReadLimits::fixture().native_join_budget();
    let identities = fsl_package::identity_rows(compiled.emission(), &package, &mut join_budget)
        .expect("identity rows");
    let equality = fsl_package::equality_witness(compiled.emission(), &package, &mut join_budget)
        .expect("equality rows");
    Fixture {
        package,
        supply: AbstractModelJoinSupply {
            identities,
            equality,
        },
    }
}

fn identity_file(fixture: &Fixture) -> serde_json::Value {
    let bytes = fixture
        .supply
        .identities
        .to_bytes(&fixture.package)
        .expect("fixture identity rows serialize");
    serde_json::from_slice(&bytes).expect("fixture identity rows are JSON")
}

fn read_identity_file(
    fixture: &Fixture,
    file: &serde_json::Value,
) -> Result<fsl_package::ReadIdentityRows, fsl_package::IdentityFileRefusal> {
    let bytes = serde_json::to_vec(file).expect("mutated identity rows serialize");
    let mut budget = V2ReadLimits::fixture().native_join_budget();
    fsl_package::ReadIdentityRows::read(&bytes, &fixture.package, &mut budget)
}

#[trace("FR-531-AC-51")]
#[test]
fn missing_model_tuple_row_refuses_before_projection() {
    let fixture = fixture();
    let mut file: serde_json::Value = serde_json::from_slice(
        &fixture
            .supply
            .identities
            .to_bytes(&fixture.package)
            .expect("identity fixture encodes"),
    )
    .expect("identity JSON parses");
    let tuples = file["model_tuples"]
        .as_array_mut()
        .expect("model tuple array");
    assert!(!tuples.is_empty(), "fixture has a selected model tuple");
    tuples.pop();
    let bytes = serde_json::to_vec(&file).expect("identity fixture reserializes");
    let mut budget = V2ReadLimits::fixture().native_join_budget();
    let refusal = fsl_package::ReadIdentityRows::read(&bytes, &fixture.package, &mut budget)
        .expect_err("the checked package requires its model tuple row");
    assert!(matches!(
        refusal,
        fsl_package::IdentityFileRefusal::Native(error)
            if error.code == filament_contract_model::ExactTypeProjectionErrorCode::IncompleteIdentityWitness
    ));
}

#[trace("FR-531-AC-51")]
#[test]
fn missing_model_union_row_refuses_before_projection() {
    let fixture = fixture();
    let mut file: serde_json::Value = serde_json::from_slice(
        &fixture
            .supply
            .identities
            .to_bytes(&fixture.package)
            .expect("identity fixture encodes"),
    )
    .expect("identity JSON parses");
    let unions = file["model_unions"]
        .as_array_mut()
        .expect("model union array");
    assert!(!unions.is_empty(), "fixture has a selected model union");
    unions.pop();
    let bytes = serde_json::to_vec(&file).expect("identity fixture reserializes");
    let mut budget = V2ReadLimits::fixture().native_join_budget();
    let refusal = fsl_package::ReadIdentityRows::read(&bytes, &fixture.package, &mut budget)
        .expect_err("the checked package requires its union row");
    assert!(matches!(
        refusal,
        fsl_package::IdentityFileRefusal::Native(error)
            if error.code == filament_contract_model::ExactTypeProjectionErrorCode::IncompleteIdentityWitness
    ));
}

#[trace("FR-531-AC-13")]
#[test]
fn a_well_formed_alternate_source_record_key_changes_the_admitted_mapping() {
    let fixture = fixture();
    let selected_model_records = fixture
        .package
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| fixture.package.model_record_fields(&node.node_id).is_ok())
        .count();
    let selected_model_objects = fixture
        .package
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| fixture.package.model_object_fields(&node.node_id).is_ok())
        .count();
    assert_eq!(selected_model_records, 20);
    assert_eq!(selected_model_objects, 2);
    assert_eq!(
        fixture.supply.identities.declarations().len(),
        selected_model_records + selected_model_objects,
        "all selected model record and object declarations are carried"
    );
    let mut declaration_file = identity_file(&fixture);
    let declarations = declaration_file["declarations"]
        .as_array_mut()
        .expect("identity declarations");
    let first_record = declarations
        .iter()
        .position(|row| row["exact_identity"]["kind"] == "record")
        .expect("fixture has a held model record declaration");
    let original_identity = declarations[first_record]["original_identity"]
        .as_str()
        .expect("declaration original identity")
        .to_owned();
    let alternate_identity = declarations
        .iter()
        .enumerate()
        .find(|(index, row)| {
            *index != first_record
                && row["original_identity"].as_str() != Some(original_identity.as_str())
        })
        .and_then(|(_, row)| row["original_identity"].as_str())
        .expect("fixture has another admitted declaration identity")
        .to_owned();
    declarations[first_record]["original_identity"] = alternate_identity.into();
    assert!(matches!(
        read_identity_file(&fixture, &declaration_file),
        Err(fsl_package::IdentityFileRefusal::Native(ref refusal))
            if refusal.code == filament_contract_model::ExactTypeProjectionErrorCode::MismatchedIdentityWitness
    ));

    let mut record_file = identity_file(&fixture);
    let source_records = record_file["source_records"]
        .as_array_mut()
        .expect("identity source records");
    assert_eq!(
        source_records.len(),
        2,
        "fixture has two held source records"
    );
    let source_rows = fixture.supply.identities.source_records();
    let first_name = source_rows[0].qualified_declaration[0].clone();
    let second_name = source_rows[1].qualified_declaration[0].clone();
    let first_key = source_records[0]["record_key"].clone();
    let second_key = source_records[1]["record_key"].clone();
    let first_record_key = source_rows[0].record_key.clone();
    let second_record_key = source_rows[1].record_key.clone();
    source_records[0]["record_key"] = second_key;
    source_records[1]["record_key"] = first_key;
    let identities = read_identity_file(&fixture, &record_file)
        .expect("the package-native join accepts swapped held source-record keys");
    let supply = AbstractModelJoinSupply {
        identities,
        equality: fixture.supply.equality.clone(),
    };
    let mut budget = V2ReadLimits::fixture().native_join_budget();
    let bare = fsl_package::BarePackage::new(&fixture.package)
        .with_supply(
            fsl_package::BareSupply {
                identities: &supply.identities,
                equality: Some(&supply.equality),
            },
            &mut budget,
        )
        .expect("the swapped supply stays within the native join budget");
    let world = bare
        .world()
        .expect("the accepted swapped join builds a model world");
    assert!(world.types().composites().any(|record| {
        record.name() == first_name.as_ref() && record.key() == second_record_key
    }));
    assert!(world.types().composites().any(|record| {
        record.name() == second_name.as_ref() && record.key() == first_record_key
    }));
}
