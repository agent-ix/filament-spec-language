// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;

/// The published Semantic IR identity form for a relationship member is
/// `ix://<pkg>/relationship/<Owner>-<verb>-<Other>`, distinct from the
/// owner/name form used by fields and operations.
#[trace("TC-145", "FR-056-AC-5")]
#[test]
fn reads_a_relationship_member_with_the_canonical_identity_form() {
    let type_value = serde_json::json!({
        "identity": "ix://acme/orders/Flow2",
        "supertypes": [],
        "fields": [],
        "operations": [],
        "relationships": [{
            "identity": "ix://acme/orders/relationship/Flow2-specializes-Flow",
            "category": "structural",
            "composite": false,
            "direction": "source-to-target",
            "origin": {"source": {"sourceIdentity": "ix://acme/orders/spec", "startLine": 1, "startColumn": 1}},
            "sourceEnd": {
                "role": "specializes",
                "type": "ix://acme/orders/Flow2",
                "multiplicity": {"lower": 0, "ordered": false, "unique": false},
            },
            "targetEnd": {
                "type": "ix://acme/orders/Flow",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
            },
        }],
    });
    let mut records = Vec::new();
    read_object_type(
        "acme/orders",
        &type_value,
        "ix://acme/orders/Flow2",
        "$.types[0]",
        ObjectShape::Object,
        &mut records,
        &mut Vec::new(),
    )
    .expect("the canonical relationship identity is admitted");
    let relationship = records
        .iter()
        .find_map(|record| match record {
            DomainPackageRecord::Relationship(relationship) => Some(relationship),
            _ => None,
        })
        .expect("the relationship is appended to the record list");
    assert_eq!(
        relationship.key,
        declaration_key(
            "acme/orders",
            "ix://acme/orders/relationship/Flow2-specializes-Flow"
        )
    );
}

#[test]
#[trace("TC-145", "FR-056-AC-5")]
fn refuses_a_relationship_member_with_a_single_segment_identity() {
    let mut document = reader_base_document();
    document["types"][0]["relationships"] = serde_json::json!([{
        "identity": "ix://acme/orders/relationship/Widget-owns-Widget",
        "category": "structural",
        "composite": false,
        "direction": "source-to-target",
        "origin": {"source": {
            "sourceIdentity": "ix://acme/orders/spec",
            "startLine": 1, "startColumn": 1,
        }},
        "sourceEnd": {
            "type": "ix://acme/orders/Widget", "role": "owner",
            "multiplicity": {"lower": 0, "upper": 1, "ordered": false, "unique": true},
        },
        "targetEnd": {
            "type": "ix://acme/orders/Widget", "role": "owned",
            "multiplicity": {"lower": 0, "upper": 1, "ordered": false, "unique": true},
        },
    }]);
    let canonical = parse_document(document.to_string().as_bytes());
    let records = read_records("acme/orders", &canonical)
        .expect("the complete canonical declaration is admitted");
    assert!(records.iter().any(|record| matches!(
        record,
        DomainPackageRecord::Relationship(relationship)
            if relationship.key.node == "ix://acme/orders/relationship/Widget-owns-Widget"
    )));

    document["types"][0]["relationships"][0]["identity"] =
        serde_json::json!("ix://acme/orders/relationship/owns");
    let malformed = parse_document(document.to_string().as_bytes());
    let refusals = read_records("acme/orders", &malformed)
        .expect_err("a single-segment declaration yields no admitted records");
    assert_eq!(refusals.len(), 1);
    let refusal = &refusals[0];
    assert_eq!(refusal.code, Code::InvalidModelBinding);
    assert_eq!(refusal.cause.as_str(), "malformed-declaration");
    assert!(
        matches!(
            &refusal.cause,
            ModelRefusalCause::IntakeMalformedDeclaration { node, member, .. }
                if node == "ix://acme/orders/relationship/owns"
                    && *member == MemberPath::type_definition()
                        .name("relationships").index(0).name("identity")
        ),
        "{refusal:?}"
    );
}

/// FR-154's owner/name member identity remains valid for fields and
/// operations, but a relationship uses the package-rooted relationship
/// slot and refuses an owner/name identity.
#[trace("TC-145", "FR-056-AC-5")]
#[test]
fn refuses_a_relationship_member_with_an_owner_name_identity() {
    let type_value = serde_json::json!({
        "identity": "ix://acme/orders/Flow2",
        "supertypes": [],
        "fields": [],
        "operations": [],
        "relationships": [{
            "identity": "ix://acme/orders/Flow2/specializes",
            "category": "structural",
            "composite": false,
            "direction": "source-to-target",
            "origin": {"source": {"sourceIdentity": "ix://acme/orders/spec", "startLine": 1, "startColumn": 1}},
            "sourceEnd": {
                "role": "specializes",
                "type": "ix://acme/orders/Flow2",
                "multiplicity": {"lower": 0, "ordered": false, "unique": false},
            },
            "targetEnd": {
                "type": "ix://acme/orders/Flow",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
            },
        }],
    });
    let mut records = Vec::new();
    let refusal = read_object_type(
        "acme/orders",
        &type_value,
        "ix://acme/orders/Flow2",
        "$.types[0]",
        ObjectShape::Object,
        &mut records,
        &mut Vec::new(),
    )
    .expect_err("owner/name is not the relationship slot identity");
    assert!(
        refusal
            .detail
            .contains("is not ix://acme/orders/relationship/<Name>-<verb>-<TargetName>"),
        "{}",
        refusal.detail
    );
}
