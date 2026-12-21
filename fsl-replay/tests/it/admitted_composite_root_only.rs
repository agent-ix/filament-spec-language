// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1090 (FR-396-AC-1, FR-396-AC-6): a downstream generator compiles
//! authentic FSL source with a record, a tuple and a union through `compile_admitted`, looks both
//! declarations' keys up through the `fsl_replay` root, and builds the
//! kernel composite declarations, `ValueType::Composite` types and values
//! from those keys alone. This file names no `fsl_replay::spine` or
//! `fsl_semantics` item, and builds no key: it decodes no digest, hashes
//! nothing and calls no `NodeKey` constructor. The kernel calls run under the
//! fixture bounds and storage of `fsl_replay_base::test_support`.

use filament_exact::{FieldValue, Presence, Value, ValueType};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
    TypeEnvironmentLimits, UnionMemberDeclaration,
};
use fsl_replay::{
    compile_admitted, AdmittedCompositeForm, AdmittedContext, DependencyInput, NodeKey,
    ReplayLimits, SourceIdentity, StageLimits,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_identifier, fixture_storage};
use ix_trace_rs::trace;

fn closed(declarations: Vec<CompositeDeclaration>) -> TypeEnvironment {
    TypeEnvironment::bounded(
        declarations,
        [],
        TypeEnvironmentLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the admitted keys form one closed environment")
}

fn copy_types(types: &[ValueType]) -> Vec<ValueType> {
    types
        .iter()
        .map(|value_type| {
            value_type
                .checked_copy(fixture_bounds(), fixture_storage())
                .expect("a payload type copies")
        })
        .collect()
}

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     tuple Pair(Boolean, Boolean);\n\
     record Holder { flag: Boolean; pair: Pair; }\n\
     union Shape { Empty, Circle(Integer), Rect(Pair, Boolean) }\n\
     union Wrap { Plain, Boxed(Shape) }\n";

fn context() -> AdmittedContext {
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let exec = fixture.exec();
    compile_admitted(
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: SourceIdentity::new("a", "u"),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: SOURCE.as_bytes(),
            },
            &Default::default(),
            &DependencyInput::default(),
            StageLimits::default(),
            ReplayLimits::default(),
        ),
        &exec,
    )
    .expect("the unit compiles")
    .into_parts()
    .1
}

/// The wire node id of the one admitted composite named `name`, as a
/// consumer reads it from the emitted package or a Contract IR document.
fn wire_id_of(context: &AdmittedContext, name: &str) -> NodeKey {
    let found = context
        .composites()
        .find(|composite| composite.qualified_name().last().map(String::as_str) == Some(name))
        .expect("the declaration is admitted");
    found.node().clone()
}

#[trace("TC-1090", "FR-396-AC-1")]
#[test]
fn a_consumer_builds_composite_declarations_from_admitted_keys() {
    let context = context();
    let pair = context
        .composite_declaration(&wire_id_of(&context, "Pair"))
        .expect("the tuple is found");
    let holder = context
        .composite_declaration(&wire_id_of(&context, "Holder"))
        .expect("the record is found");
    assert_eq!(pair.form(), AdmittedCompositeForm::Tuple);
    assert_eq!(holder.form(), AdmittedCompositeForm::Record);
    assert_ne!(pair.key(), holder.key());

    let types = closed(vec![
        CompositeDeclaration::new(
            pair.key().clone(),
            "Pair",
            CompositeShape::Tuple(vec![ValueType::Boolean, ValueType::Boolean]),
        ),
        CompositeDeclaration::new(
            holder.key().clone(),
            "Holder",
            CompositeShape::Record(vec![
                FieldDeclaration::new("flag", ValueType::Boolean, Presence::Required),
                FieldDeclaration::new(
                    "pair",
                    ValueType::Composite(pair.key().clone()),
                    Presence::Required,
                ),
            ]),
        ),
    ]);

    let pair_value = types
        .tuple(
            pair.key().clone(),
            vec![Value::Boolean(true), Value::Boolean(false)],
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("a Pair value");
    let holder_value = types
        .record(
            holder.key().clone(),
            vec![
                ("flag", FieldValue::Present(Value::Boolean(true))),
                ("pair", FieldValue::Present(pair_value)),
            ],
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("a Holder value");
    assert!(types
        .admits(
            &ValueType::Composite(holder.key().clone()),
            &holder_value,
            fixture_bounds(),
            fixture_storage()
        )
        .expect("admission runs"));
}

/// FR-396-AC-6 and AC-7: a union's key, member identifiers, `VariantId`s,
/// sealed bindings and payload types come from the `compile_admitted` result
/// through the replay root alone. The consumer declares the unions, seals them
/// with the admitted bindings and admits a value of every member, a union
/// payload included, building no key.
#[trace("TC-1090", "FR-396-AC-6", "FR-396-AC-7")]
#[test]
fn a_consumer_seals_a_union_and_admits_a_value_of_each_member() {
    let context = context();
    let find = |name: &str| {
        context
            .composite_declaration(&wire_id_of(&context, name))
            .expect("found")
    };
    let (pair, shape, wrap) = (find("Pair"), find("Shape"), find("Wrap"));
    assert_eq!(shape.form(), AdmittedCompositeForm::Union);
    let members = shape.union_members().expect("a union has members");
    let names: Vec<_> = members.iter().map(|m| m.identifier()).collect();
    assert_eq!(names, ["Empty", "Circle", "Rect"]);
    let variants: std::collections::BTreeSet<_> = members.iter().map(|m| m.variant()).collect();
    assert_eq!(variants.len(), 3, "each member has its own id");
    assert_eq!(
        members[2].payload(),
        [ValueType::Composite(pair.key().clone()), ValueType::Boolean]
    );
    let wrap_members = wrap.union_members().expect("members");
    assert_eq!(
        wrap_members[1].payload(),
        [ValueType::Composite(shape.key().clone())]
    );

    let declare = |composite: &fsl_replay::AdmittedComposite, name: &str| {
        CompositeDeclaration::new(
            composite.key().clone(),
            name,
            CompositeShape::Union(
                composite
                    .union_members()
                    .expect("members")
                    .iter()
                    .map(|member| {
                        UnionMemberDeclaration::resolved(
                            fixture_identifier(member.identifier()),
                            copy_types(member.payload()),
                        )
                    })
                    .collect(),
            ),
        )
    };
    let mut types = closed(vec![
        CompositeDeclaration::new(
            pair.key().clone(),
            "Pair",
            CompositeShape::Tuple(vec![ValueType::Boolean, ValueType::Boolean]),
        ),
        declare(shape, "Shape"),
        declare(wrap, "Wrap"),
    ]);
    for union in [shape, wrap] {
        let bindings = union
            .union_members()
            .expect("members")
            .iter()
            .map(|member| member.member().clone())
            .collect();
        types
            .seal_union_verified(
                union.key().clone(),
                union.node().clone(),
                bindings,
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the admitted bindings seal the union");
    }

    let pair_value = types
        .tuple(
            pair.key().clone(),
            vec![Value::Boolean(true), Value::Boolean(false)],
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("a Pair value");
    let payloads = [
        vec![],
        vec![Value::Integer(3_i64.into())],
        vec![pair_value, Value::Boolean(true)],
    ];
    let mut circle = None;
    for (member, payload) in members.iter().zip(payloads) {
        let value = types
            .union(
                shape.key().clone(),
                member.variant(),
                payload,
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("a value of the member");
        assert!(types
            .admits(
                &ValueType::Composite(shape.key().clone()),
                &value,
                fixture_bounds(),
                fixture_storage()
            )
            .expect("admission runs"));
        circle = Some(value);
    }
    let boxed = types
        .union(
            wrap.key().clone(),
            wrap_members[1].variant(),
            vec![circle.expect("a Shape value")],
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("a Wrap holding a Shape");
    assert!(types
        .admits(
            &ValueType::Composite(wrap.key().clone()),
            &boxed,
            fixture_bounds(),
            fixture_storage()
        )
        .expect("admission runs"));
    let plain = types
        .union(
            wrap.key().clone(),
            wrap_members[0].variant(),
            vec![],
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("a payload-free member");
    assert!(types
        .admits(
            &ValueType::Composite(wrap.key().clone()),
            &plain,
            fixture_bounds(),
            fixture_storage()
        )
        .expect("admission runs"));
    // A member id of another union is not a member of this one.
    assert!(types
        .union(
            wrap.key().clone(),
            members[1].variant(),
            vec![Value::Integer(3_i64.into())],
            fixture_bounds(),
            fixture_storage(),
        )
        .is_err());
}
