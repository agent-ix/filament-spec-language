// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_checked::key::DeclarationKey;
use filament_exact::{
    Bounds, Cancel, NodeKey, PathSegment, StorageBudget, StorageClass, VariantId,
};
use fsl_eval::simulation::{NativeExpressionNode, NativeIrNodeIdentity, NativeSourceLocus};
use fsl_foundation::setting::default_value_limits;
use ix_trace_rs::trace;

fn enumeration(name: &str) -> Domain {
    let bounds = Bounds::new(default_value_limits(), Cancel::new());
    let storage = StorageBudget::new(StorageClass::Builder, 1 << 20);
    let declaration = NodeKey::construct(
        "test".into(),
        vec![PathSegment::Text(name.into())],
        0,
        &bounds,
        &storage,
    )
    .unwrap();
    let variants = ["Z", "Middle", "A"]
        .into_iter()
        .map(|case| {
            VariantId::construct(declaration.clone(), case.to_owned(), &bounds, &storage).unwrap()
        })
        .collect();
    Domain::Enumeration {
        declaration,
        variants,
        ordered: true,
    }
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-3")]
fn enum_assignments_require_exact_ordinals_and_declarations() {
    let domain = enumeration("Color");
    let Domain::Enumeration {
        declaration: identity,
        ..
    } = &domain
    else {
        unreachable!()
    };
    let declaration = DeclarationKey {
        package: "test".into(),
        node: "ix://test/Cell".into(),
    };
    let locus = NativeSourceLocus {
        declaration: declaration.clone(),
        node: NativeIrNodeIdentity::Declaration(declaration.clone()),
        artifact_id: None,
        coordinates: None,
    };
    let field = |index, bit_offset| NativeFieldLayout {
        index,
        bit_offset,
        bit_width: 2,
        domain: domain.clone(),
        declaration: declaration.clone(),
        name: format!("field{index}"),
        owner: None,
        optional: false,
    };
    let mut fields = [field(0, 2), field(1, 40)];
    let node = |expression, domain| NativeExpressionNode {
        expression,
        domain,
        locus: locus.clone(),
    };
    let mut clause = NativeClause {
        name: "Change".into(),
        identity: identity.clone(),
        locus: locus.clone(),
        parameters: Vec::new(),
        nodes: vec![
            node(
                Expr::Field {
                    object: None,
                    field: 1,
                    observation: NativeObservation::Post,
                },
                domain.clone(),
            ),
            node(Expr::Literal(NativeLiteral::EnumMember(2)), domain.clone()),
            node(Expr::Equal(0, 1), Domain::Boolean),
        ],
        root: 2,
    };
    let lower_one = |c: &NativeClause, slots: &[NativeFieldLayout]| {
        let mut action = Action::default();
        lower(&mut action, c, slots, &mut Vec::new())?;
        Some(action)
    };
    assert_eq!(lower_one(&clause, &fields).unwrap().write.value, 2 << 40);
    clause.nodes[0].expression = Expr::Field {
        object: None,
        field: 1,
        observation: NativeObservation::Pre,
    };
    assert_eq!(lower_one(&clause, &fields).unwrap().guard.value, 2 << 40);
    clause.nodes[1].expression = Expr::Literal(NativeLiteral::EnumMember(3));
    assert!(lower_one(&clause, &fields).is_none());
    clause.nodes[1].expression = Expr::Literal(NativeLiteral::EnumMember(2));
    clause.nodes[1].domain = enumeration("Other");
    assert!(lower_one(&clause, &fields).is_none());
    clause.nodes[1].domain = domain.clone();
    clause.nodes[1].expression = Expr::Field {
        object: None,
        field: 0,
        observation: NativeObservation::Post,
    };
    let action = lower_one(&clause, &fields).unwrap();
    assert_eq!(action.copies[0].source_mask, 3 << 40);
    assert_eq!(action.copies[0].destination_shift, 2);
    let Domain::Enumeration { variants, .. } = &mut fields[0].domain else {
        unreachable!()
    };
    variants.swap(0, 1);
    assert!(lower_one(&clause, &fields).is_none());
}
