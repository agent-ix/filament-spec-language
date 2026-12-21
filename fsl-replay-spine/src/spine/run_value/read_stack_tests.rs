// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded prior-reader oracle controls; deep conversion lives beside canonical.

use super::*;
use ix_trace_rs::trace;

pub(super) fn fixtures() -> (TypeEnvironment, Vec<(ValueType, Json, Json)>) {
    use filament_semantic_value::declaration::{
        CompositeDeclaration, FieldDeclaration, UnionMemberDeclaration,
    };
    let [record, tuple, union] = [201, 202, 203].map(crate::fixture_node);
    let bounds = crate::route::test_bounds();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    let sequence = ValueType::collection(
        CollectionType::new(CollectionKind::Sequence, ValueType::Integer, None),
        &bounds,
        &storage,
    )
    .expect("sequence descriptor is admitted");
    let sequence_copy = || {
        sequence
            .checked_copy(&bounds, &storage)
            .expect("sequence copy")
    };
    let types = TypeEnvironment::bounded(
        [
            CompositeDeclaration::new(
                record.clone(),
                "ReadRecord",
                CompositeShape::Record(vec![
                    FieldDeclaration::new("first", sequence_copy(), Presence::Required),
                    FieldDeclaration::new("optional", ValueType::Boolean, Presence::Optional),
                ]),
            ),
            CompositeDeclaration::new(
                tuple.clone(),
                "ReadTuple",
                CompositeShape::Tuple(vec![
                    ValueType::Boolean,
                    ValueType::option(sequence_copy(), &bounds, &storage)
                        .expect("option descriptor is admitted"),
                ]),
            ),
            CompositeDeclaration::new(
                union.clone(),
                "ReadUnion",
                CompositeShape::Union(vec![
                    UnionMemberDeclaration::from_verified(
                        filament_exact::UnionMember::construct(
                            union.clone(),
                            "Payload".to_owned(),
                            &bounds,
                            &storage,
                        )
                        .unwrap(),
                        vec![ValueType::Boolean, sequence_copy()],
                    ),
                    UnionMemberDeclaration::from_verified(
                        filament_exact::UnionMember::construct(
                            union.clone(),
                            "Empty".to_owned(),
                            &bounds,
                            &storage,
                        )
                        .unwrap(),
                        vec![],
                    ),
                ]),
            ),
        ],
        [],
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        &bounds,
        &storage,
    )
    .expect("the bounded native declarations admit");
    let name = |key: &NodeKey| {
        Json::String(fsl_eval::simulation::model::run_declaration_name(key).unwrap())
    };
    let integer = || json!({"type":"integer","value":"7"});
    let mut cases = vec![
        (
            ValueType::Composite(record.clone()),
            json!({"record":{"type":"ReadRecord","fields":{"first":{"sequence":[{"integer":"7"}]},"optional":{"present":{"boolean":true}}}}}),
            json!({"type":"record","name":name(&record),"fields":[{"name":"first","value":{"type":"sequence","elements":[integer()]}},{"name":"optional","value":{"type":"boolean","value":true}}]}),
        ),
        (
            ValueType::Composite(record.clone()),
            json!({"record":{"type":"ReadRecord","fields":{"first":{"sequence":[]},"optional":{"absent":{}}}}}),
            json!({"type":"record","name":name(&record),"fields":[{"name":"first","value":{"type":"sequence","elements":[]}},{"name":"optional","value":null}]}),
        ),
        (
            ValueType::Composite(tuple.clone()),
            json!({"tuple":{"type":"ReadTuple","components":[{"boolean":false},{"present":{"sequence":[{"integer":"7"}]}}]}}),
            json!({"type":"tuple","name":name(&tuple),"components":[{"type":"boolean","value":false},{"type":"option","value":{"type":"sequence","elements":[integer()]}}]}),
        ),
        (
            ValueType::Composite(union.clone()),
            json!({"variant":{"type":"ReadUnion","case":"Payload","components":[{"boolean":true},{"sequence":[{"integer":"7"}]}]}}),
            json!({"type":"union","name":name(&union),"member":"Payload","components":[{"type":"boolean","value":true},{"type":"sequence","elements":[integer()]}]}),
        ),
        (
            ValueType::Composite(union.clone()),
            json!({"variant":{"type":"ReadUnion","case":"Empty"}}),
            json!({"type":"union","name":name(&union),"member":"Empty","components":[]}),
        ),
    ];
    for kind in [
        CollectionKind::Sequence,
        CollectionKind::Set,
        CollectionKind::Bag,
        CollectionKind::OrderedSet,
    ] {
        let tag = collection_tag(kind);
        cases.push((ValueType::collection(CollectionType::new(kind, ValueType::Integer, None), &bounds, &storage).expect("collection descriptor is admitted"), single(tag, json!([{"integer":"2"},{"integer":"1"}])), json!({"type":tag,"elements":[{"type":"integer","value":"2"},{"type":"integer","value":"1"}]})));
    }
    let map = ValueType::map(
        MapType::new(
            ValueType::String,
            ValueType::option(ValueType::Integer, &bounds, &storage)
                .expect("option descriptor is admitted"),
            None,
        )
        .unwrap(),
        &bounds,
        &storage,
    )
    .expect("map descriptor is admitted");
    cases.push((map, json!({"map":[{"key":{"kind":"string","text":"b"},"value":{"present":{"integer":"7"}}},{"key":{"kind":"string","text":"a"},"value":{"absent":{}}}]}), json!({"type":"map","entries":[{"key":{"type":"string","value":"b"},"value":{"type":"option","value":integer()}},{"key":{"type":"string","value":"a"},"value":{"type":"option","value":null}}]})));
    (types, cases)
}

fn outcome(forms: &Forms<'_>, result: Result<Value, ReadStop>) -> Result<Json, String> {
    let value = result.map_err(|stop| format!("{stop:?}"))?;
    forms.write(&value).map_err(|stop| format!("{stop:?}"))
}

#[test]
#[trace("FR-650-AC-11", "FR-650-AC-13")]
fn typed_reader_matches_prior_body_for_mixed_shapes_and_first_errors() {
    let (types, cases) = fixtures();
    let bounds = crate::route::test_bounds();
    let exec = crate::route::route_exec(&bounds);
    let forms = Forms::new(&types, &[], &exec);
    for (ty, native, _) in cases {
        assert_eq!(
            outcome(&forms, forms.read(&native, &ty)),
            outcome(&forms, forms.oracle_read_at(&native, &ty, &mut Path::new()))
        );
        // Every member position is visited by this bounded malformed-form family.
        let mut pending = vec![Vec::<String>::new()];
        let mut paths = Vec::new();
        while let Some(path) = pending.pop() {
            let mut node = &native;
            for step in &path {
                node = if let Ok(index) = step.parse::<usize>() {
                    &node[index]
                } else {
                    &node[step]
                };
            }
            paths.push(path.clone());
            match node {
                Json::Array(items) => {
                    for index in 0..items.len() {
                        let mut next = path.clone();
                        next.push(index.to_string());
                        pending.push(next);
                    }
                }
                Json::Object(members) => {
                    for name in members.keys() {
                        let mut next = path.clone();
                        next.push(name.clone());
                        pending.push(next);
                    }
                }
                _ => {}
            }
        }
        for path in paths {
            let mut changed = native.clone();
            let mut node = &mut changed;
            for step in &path {
                node = if let Ok(index) = step.parse::<usize>() {
                    &mut node[index]
                } else {
                    &mut node[step]
                };
            }
            *node = Json::Null;
            assert_eq!(
                outcome(&forms, forms.read(&changed, &ty)),
                outcome(
                    &forms,
                    forms.oracle_read_at(&changed, &ty, &mut Path::new())
                ),
                "{path:?}"
            );
        }
    }
}
