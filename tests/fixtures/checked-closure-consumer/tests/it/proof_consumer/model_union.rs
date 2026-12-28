// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_contract_model::SelectedModelUnionPayload;
use fsl_package::{EvaluationWitnessSupplier, SourceWitnessSupplier};
use fsl_proof_ir::shape::{DeclaredArm, SumDeclaration};

const SOURCE: &str = r#"
language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
model M = "example/config-version";
function inspect using v(input: M::Outcome): Boolean pure { true }
"#;

const MODEL: &[u8] = br#"{
  "contractVersion": "2.0.0",
  "canonicalization": {"algorithm": "rfc8785-v1"},
  "source": {"identity": "ix://example/config-version/spec", "version": "1.0.0",
             "dialect": "spec-bundle"},
  "package": {"identity": "example/config-version", "version": "1.0.0",
              "mappingVersions": [], "profileVersions": []},
  "constructs": [{
    "kind": {"module": "example/config-version", "name": "variant_type"},
    "moduleVersion": "1.0.0",
    "construct": {"identity": "none", "shape": "enumeration",
                  "members": {"variants": "required"},
                  "meaning": "filament.meaning.model.variant-type/v1"}
  }],
  "types": [{
    "identity": "ix://example/config-version/Outcome",
    "displayName": "Outcome",
    "kind": {"module": "example/config-version", "name": "variant_type"},
    "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
    "origin": {"generated": {"generatorIdentity": "ix://example/config-version/Outcome",
                            "generatorVersion": "1.0.0",
                            "inputIdentities": ["ix://example/config-version/Outcome"]}},
    "variants": [
      {"identity": "ix://example/config-version/variant/Outcome-Zulu", "name": "Zulu",
       "payloadType": "ix://filament/native/Integer",
       "origin": {"source": {"sourceIdentity": "ix://example/config-version/spec",
                            "path": "spec.fspec", "startLine": 10, "startColumn": 3}}},
      {"identity": "ix://example/config-version/variant/Outcome-Empty", "name": "Empty",
       "origin": {"source": {"sourceIdentity": "ix://example/config-version/spec",
                            "path": "spec.fspec", "startLine": 11, "startColumn": 3}}},
      {"identity": "ix://example/config-version/variant/Outcome-Alarm", "name": "Alarm",
       "payloadType": "ix://filament/native/Clock",
       "origin": {"source": {"sourceIdentity": "ix://example/config-version/spec",
                            "path": "spec.fspec", "startLine": 12, "startColumn": 3}}}
    ]
  }],
  "occurrences": [], "extensions": []
}"#;

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn selected_model_union_preserves_authored_arm_order_and_payload_owners() {
    let (bounds, storage) = execution();
    let compilation = compile_fixture(SOURCE, Some(MODEL), &bounds, &storage);
    let package = read_fixture(&compilation, Some(MODEL));
    let witness = SourceWitnessSupplier::new(compilation.package().shared_emission())
        .supply(&package, &bounds, &storage)
        .expect("admit the original model declarations and cases");
    let identities = witness.identities.unwrap();
    let row = identities.model_union_rows().next().unwrap();
    let [clock, empty, data] = row.cases.as_slice() else {
        panic!("the three admitted cases in witness rank order");
    };
    assert_eq!([clock.position, empty.position, data.position], [2, 1, 0]);
    assert!(matches!(
        clock.payload,
        SelectedModelUnionPayload::Clock { .. }
    ));
    assert!(matches!(empty.payload, SelectedModelUnionPayload::None));
    let SelectedModelUnionPayload::Data { original_type, .. } = &data.payload else {
        panic!("Zulu carries the original checked data type");
    };

    let function = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            package.node_kind(&node.node_id)
                == Some(CheckedNodeKind::Function(FunctionForm::PureFunction))
        })
        .unwrap();
    let occurrence =
        Occurrence::from_checked(&package, &function.node_id, &function.occurrences[0]).unwrap();
    let origin = MemberOrigin::Function(occurrence);
    let invocation = Invocation::<&str, Abi>::InputsOnly;
    let census = original_reads(
        origin,
        RuleKind::Function,
        occurrence,
        &invocation,
        &bounds,
        &storage,
    )
    .unwrap();
    let input = census.bindings().next().unwrap();
    let domain = package
        .project_exact_type_bounded(input.target(), &identities, &bounds, &storage)
        .unwrap();

    let alternate = read_fixture(&compilation, Some(MODEL));
    for (owner, payload_type) in [
        (&*package, original_type.as_ref()),
        (&*package, &ValueType::Boolean),
        (&*alternate, original_type.as_ref()),
    ] {
        let node = owner
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.node_id == row.structural_node)
            .unwrap();
        let site = node
            .occurrences
            .iter()
            .find(|site| site.role == CheckedOccurrenceRole::Generated)
            .unwrap();
        let declaration = Occurrence::from_checked(owner, &node.node_id, site).unwrap();
        let payload = [DeclaredField {
            identity: FieldInput::Position {
                declaration,
                position: 0,
            },
            ty: payload_type,
            presence: Presence::Required,
        }];
        let arms = [
            DeclaredArm {
                fields: std::borrow::Cow::Borrowed(&payload),
            },
            DeclaredArm {
                fields: std::borrow::Cow::Borrowed(&[]),
            },
            DeclaredArm {
                fields: std::borrow::Cow::Borrowed(&[]),
            },
        ];
        let types = OriginalTypes {
            identities: &identities,
            nominal: Some((
                &row.type_handle,
                Nominal::Sum(SumDeclaration::Union(declaration), &arms),
                None,
            )),
            quantity_scope: None,
        };
        let result_domain = ValueType::Boolean;
        let member = OriginalMember {
            occurrence,
            rule: RuleKind::Function,
            selected: origin,
            types: &types,
            bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
            reads: vec![
                input.project(domain.value_type()).unwrap(),
                ReadSite::project(
                    occurrence,
                    Phase::Entry,
                    0,
                    census.condition().path(),
                    &result_domain,
                ),
            ],
            invocation: Invocation::InputsOnly,
        };
        let prepared = prepare_member(&member, &bounds, &storage);
        if !std::ptr::eq(owner, &*package) {
            assert!(matches!(prepared, Err(ProofRefusal::Admission(error))
                if error.code() == DiagnosticCode::ForeignOwner));
            continue;
        }
        if matches!(payload_type, ValueType::Boolean) {
            assert!(matches!(prepared, Err(ProofRefusal::Admission(error))
                if error.code() == DiagnosticCode::InvalidProgram));
            continue;
        }
        let prepared =
            prepared.expect("the selected value type projects through its checked union");
        let program = prepared.program();
        let shape = program.reads().next().unwrap().shape();
        let Some(Shape::Sum {
            declaration: SumDeclaration::Union(actual),
            arms,
        }) = program.shape(shape)
        else {
            panic!("projected model union");
        };
        assert!(std::ptr::eq(actual.original(), declaration.original()));
        for (position, (arm, case)) in arms.iter().zip([data, empty, clock]).enumerate() {
            assert_eq!(arm.tag().position() as usize, position);
            assert_eq!(arm.member(), Some(&case.member));
        }
        assert_eq!(arms[0].payload().len(), 1);
        assert_eq!(arms[1].payload().len(), 0);
        assert_eq!(arms[2].payload().len(), 0);
        assert!(arms[0].clock_places().is_empty());
        assert!(arms[1].clock_places().is_empty());
        assert_eq!(arms[2].clock_places(), [0]);
    }
}
