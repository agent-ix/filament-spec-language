// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the admitted law, operand descriptors and actual evaluation together.

use super::{
    bounds, built, operations::both, storage, string, with_routes, Outcome, TextPayload,
    TextProfile, TextType, Value,
};
use filament_checked::node::NodeKind;
use filament_contract_model::{CheckedTerm, LawRole, OperationModeKind};
use filament_exact::ValueType;
use filament_semantic_value::declaration::{EqualityOperator, EqualitySchedule};
use fsl_semantics::value::DefinitionRole;
use ix_trace_rs::trace;

fn operand(profile: TextProfile, text: &str) -> Value {
    let ty = TextType::new(0, 8, profile).expect("declared Text type");
    let payload = built(TextPayload::construct(text, None, &bounds(), &storage()));
    let Outcome::Completed(value) =
        filament_exact::admit_text(&payload, &ty, &bounds(), &storage())
    else {
        panic!("expected admitted Text");
    };
    Value::Text(value)
}

fn check_decision(
    bare: &fsl_package::BarePackage<'_>,
    entry: &str,
    operator: EqualityOperator,
    profile: TextProfile,
) {
    let projection = bare
        .project_function(entry, &bounds(), &storage())
        .expect("checked Text equality projects")
        .expect("function");
    let Some(NodeKind::Equality(actual, decision, left, right)) =
        projection.kind(projection.root())
    else {
        panic!("native checked equality");
    };
    assert_eq!(*actual, operator);
    assert_eq!(decision.schedule(), EqualitySchedule::Text);
    for child in [*left, *right] {
        let Some(ValueType::Text(ty)) = projection.value_type(child) else {
            panic!("Text operand")
        };
        assert_eq!(ty.profile(), profile);
    }
    let root = projection.nodes[projection.root()]
        .term
        .as_ref()
        .expect("original equality");
    let node = bare
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &node.node_id == root)
        .expect("admitted application");
    let CheckedTerm::Application { operation, .. } = &node.body else {
        panic!("Text application")
    };
    let read = operation.read().expect("admitted law");
    assert_eq!(read.laws.len(), 1);
    let law = &read.laws[0];
    let expected = DefinitionRole::TextProfile.reference();
    assert_eq!(law.role, LawRole::TextProfile);
    assert_eq!(&*law.definition.authority, expected.authority.as_str());
    assert_eq!(&*law.definition.identity, expected.identity.as_str());
    let mode = operation.mode().unwrap().expect("Text mode");
    assert_eq!(mode.kind, OperationModeKind::TextProfile);
    assert_eq!(mode.value, profile.as_str());
}

#[trace(
    "FR-093-AC-6",
    "FR-093-AC-50",
    "FR-056-AC-34",
    "FR-940-AC-86",
    "FR-390-AC-11"
)]
#[test]
fn checked_text_and_string_use_their_own_equality_laws() {
    for profile in [TextProfile::Nfc, TextProfile::BinaryUtf8] {
        let functions = format!(
            r#"
function same using v(x: Text[0, 8; {0}]): Boolean pure {{ x = Text("é") }}
function different using v(x: Text[0, 8; {0}]): Boolean pure {{ x != Text("é") }}
function sameString using v(x: String): Boolean pure {{ x = "é" }}
"#,
            profile.as_str()
        );
        with_routes(&functions, |source, bare| {
            check_decision(bare, "same", EqualityOperator::Equal, profile);
            check_decision(bare, "different", EqualityOperator::NotEqual, profile);
            for (text, equal) in [
                ("é", true),
                ("e\u{301}", profile == TextProfile::Nfc),
                ("e", false),
            ] {
                for (name, answer) in [("same", equal), ("different", !equal)] {
                    both(
                        source,
                        bare,
                        name,
                        vec![operand(profile, text)],
                        |result| matches!(result, Value::Boolean(value) if *value == answer),
                    );
                }
            }
            both(
                source,
                bare,
                "sameString",
                vec![string("e\u{301}")],
                |value| matches!(value, Value::Boolean(false)),
            );
        });
    }
}
