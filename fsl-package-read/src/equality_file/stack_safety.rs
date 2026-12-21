// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::term_scan::deep::{on_small_stack, DEPTH};
use ix_trace_rs::trace;

/// The derived-trait form `Json` had before its walks became iterative.
mod derived {
    #[derive(Clone, Debug, PartialEq)]
    pub(super) enum Json {
        Null,
        Bool(bool),
        Int(u64),
        Text(String),
        Array(Vec<Json>),
        Object(Vec<(String, Json)>),
    }
}

fn mirror(json: &Json) -> derived::Json {
    match json {
        Json::Null => derived::Json::Null,
        Json::Bool(value) => derived::Json::Bool(*value),
        Json::Int(value) => derived::Json::Int(*value),
        Json::Text(value) => derived::Json::Text(value.clone()),
        Json::Array(items) => derived::Json::Array(items.iter().map(mirror).collect()),
        Json::Object(members) => derived::Json::Object(
            members
                .iter()
                .map(|(name, value)| (name.clone(), mirror(value)))
                .collect(),
        ),
    }
}

fn sample() -> Json {
    Json::Object(vec![
        ("a".to_owned(), Json::Array(vec![])),
        (
            "b".to_owned(),
            Json::Array(vec![
                Json::Null,
                Json::Bool(true),
                Json::Int(7),
                Json::Text("q\"x".to_owned()),
                Json::Object(vec![]),
                Json::Object(vec![("k".to_owned(), Json::Array(vec![Json::Int(1)]))]),
            ]),
        ),
        ("c".to_owned(), Json::Text(String::new())),
    ])
}

/// An ordinary value clones, compares and formats as the derives did.
#[test]
fn json_traits_match_the_derived_forms() {
    let json = sample();
    let copy = json.clone();
    assert_eq!(copy, json);
    assert_eq!(format!("{json:?}"), format!("{:?}", mirror(&json)));
    assert_eq!(format!("{copy:?}"), format!("{:?}", mirror(&json)));
    for other in [
        Json::Null,
        Json::Array(vec![]),
        Json::Object(vec![("a".to_owned(), Json::Array(vec![Json::Null]))]),
        Json::Object(vec![
            ("a".to_owned(), Json::Array(vec![])),
            ("b".to_owned(), Json::Null),
            ("c".to_owned(), Json::Text(String::new())),
        ]),
        Json::Object(vec![
            ("a".to_owned(), Json::Array(vec![])),
            ("b".to_owned(), Json::Array(vec![])),
            ("z".to_owned(), Json::Text(String::new())),
        ]),
    ] {
        assert_eq!(json == other, mirror(&json) == mirror(&other), "{other:?}");
        assert_eq!(format!("{other:?}"), format!("{:?}", mirror(&other)));
    }
}

fn deep_json(depth: usize) -> Json {
    (0..depth).fold(Json::Null, |inner, level| {
        if level % 2 == 0 {
            Json::Array(vec![inner])
        } else {
            Json::Object(vec![("n".to_owned(), inner)])
        }
    })
}

/// FR-356-AC-8: a 1,000,000-deep value drops on a 512 KiB stack.
#[trace("FR-356-AC-8")]
#[test]
fn json_drops_a_deep_value_on_a_small_stack() {
    on_small_stack(|| drop(deep_json(1_000_000)));
}

/// Clone, compare and format take a 100,000-deep value on a 512 KiB stack.
#[test]
fn json_clones_compares_and_formats_a_deep_value_on_a_small_stack() {
    on_small_stack(|| {
        let json = deep_json(DEPTH);
        let copy = json.clone();
        assert_eq!(copy, json);
        assert_ne!(deep_json(DEPTH + 1), json);
        let text = format!("{json:?}");
        assert!(text.starts_with("Object([(\"n\", Array([") || text.starts_with("Array(["));
        assert!(text.ends_with(")])"));
        assert_eq!(text.matches("Null").count(), 1);
    });
}

/// Reading a document nested past serde_json's own recursion limit is
/// refused with an error, on a 512 KiB stack.
#[test]
fn json_deserialize_refuses_depth_past_the_parser_limit() {
    on_small_stack(|| {
        let text = format!("{}1{}", "[".repeat(DEPTH), "]".repeat(DEPTH));
        assert!(serde_json::from_str::<Json>(&text).is_err());
    });
}

fn typed(kind: &str, members: Vec<(&str, Json)>) -> Json {
    let mut all = vec![("kind".to_owned(), Json::Text(kind.to_owned()))];
    all.extend(
        members
            .into_iter()
            .map(|(name, json)| (name.to_owned(), json)),
    );
    Json::Object(all)
}

/// `depth` option, sequence and map types around a boolean.
fn nested_type(depth: usize) -> Json {
    (0..depth).fold(typed("boolean", vec![]), |inner, level| match level % 3 {
        0 => typed("option", vec![("element", inner)]),
        1 => typed(
            "collection",
            vec![
                ("collection", Json::Text("sequence".to_owned())),
                ("element", inner),
                ("bound", Json::Null),
            ],
        ),
        _ => typed(
            "map",
            vec![
                ("key", typed("string", vec![])),
                ("values", inner),
                ("bound", Json::Null),
            ],
        ),
    })
}

/// The recursive form of `value_type_from` this module replaced: its
/// three nesting tags recurse, every other tag is the shared reader.
fn recursive_value_type_from(joins: &impl TypeKeys, json: &Json) -> Result<ValueType, Bad> {
    let (bounds, storage) = (joins.bounds(), joins.storage());
    let (tag, m) = json.tagged(VALUE_TYPES)?;
    Ok(match tag {
        "option" => ValueType::option(recursive_value_type_from(joins, m[0])?, bounds, storage)?,
        "collection" => {
            let bound = cardinality_from(m[2])?;
            ValueType::collection(
                CollectionType::new(
                    unspelled(&KINDS, m[0])?,
                    recursive_value_type_from(joins, m[1])?,
                    bound,
                ),
                bounds,
                storage,
            )?
        }
        "map" => ValueType::map(
            MapType::new(
                recursive_value_type_from(joins, m[0])?,
                recursive_value_type_from(joins, m[1])?,
                cardinality_from(m[2])?,
            )
            .or_else(|_| malformed("a map key that nests another type"))?,
            bounds,
            storage,
        )?,
        _ => flat_value_type_from(joins, tag, &m)?,
    })
}

/// The former writer's three recursive branches; leaf encodings are
/// unchanged and shared with the iterative writer.
fn recursive_value_type(joins: &impl TypeKeys, value: &ValueType) -> Result<Json, Bad> {
    match value {
        ValueType::Option(element) => Ok(object(vec![
            ("kind", text("option")),
            ("element", recursive_value_type(joins, element)?),
        ])),
        ValueType::Collection(collection) => Ok(object(vec![
            ("kind", text("collection")),
            ("collection", spelled(&KINDS, collection.kind())?),
            (
                "element",
                recursive_value_type(joins, collection.element())?,
            ),
            ("bound", cardinality(collection.bound())),
        ])),
        ValueType::Map(map) => Ok(object(vec![
            ("kind", text("map")),
            ("key", recursive_value_type(joins, map.key())?),
            ("values", recursive_value_type(joins, map.values())?),
            ("bound", cardinality(map.bound())),
        ])),
        leaf => flat_value_type(joins, leaf),
    }
}

#[trace("FR-531-AC-17", "FR-531-AC-18", "TC-1331")]
#[test]
fn value_type_writer_matches_recursive_bytes_and_ordered_members() {
    let (bounds, storage) = super::tests::limits();
    let kit = super::tests::Kit::of(&bounds, &storage);
    let keys = OriginalKeys {
        bounds: &bounds,
        storage: &storage,
    };
    let mut cases = (0..12)
        .map(|depth| value_type_from(&keys, &nested_type(depth)).expect("the generated type"))
        .collect::<Vec<_>>();
    for (_, kind) in KINDS {
        for bound in [None, Some(CardinalityBound::new(1, 4).unwrap())] {
            cases.push(kit.collection(CollectionType::new(
                kind,
                kit.option(ValueType::Boolean),
                bound,
            )));
            cases.push(
                kit.map(
                    MapType::new(
                        ValueType::String,
                        kit.collection(CollectionType::new(kind, ValueType::Integer, bound)),
                        bound,
                    )
                    .unwrap(),
                ),
            );
        }
    }
    for value in cases {
        let encoded = value_type(&keys, &value).unwrap();
        let prior = recursive_value_type(&keys, &value).unwrap();
        assert_eq!(encoded, prior);
        assert_eq!(
            serde_json::to_vec(&encoded).unwrap(),
            serde_json::to_vec(&prior).unwrap()
        );
    }
}

#[trace("FR-531-AC-17", "FR-531-AC-18", "TC-1331")]
#[test]
fn value_type_writer_preserves_key_visit_and_first_refusal_order() {
    let (bounds, storage) = super::tests::limits();
    let kit = super::tests::Kit::of(&bounds, &storage);
    struct RecordingKeys<'b> {
        calls: std::cell::RefCell<Vec<String>>,
        denied: Option<&'static str>,
        inner: OriginalKeys<'b>,
    }
    impl TypeKeys for RecordingKeys<'_> {
        fn write_key(&self, key: &NodeKey) -> Result<Json, Bad> {
            self.calls.borrow_mut().push(key.package().to_owned());
            if self.denied == Some(key.package()) {
                return malformed(format!("denied {}", key.package()));
            }
            self.inner.write_key(key)
        }

        fn read_key(&self, json: &Json) -> Result<NodeKey, Bad> {
            self.inner.read_key(json)
        }

        fn bounds(&self) -> &Bounds {
            self.inner.bounds
        }

        fn storage(&self) -> &StorageBudget {
            self.inner.storage
        }
    }
    let key = |name| kit.node_key(name, vec![filament_exact::PathSegment::Text("T".into())], 0);
    let value = kit.map(
        MapType::new(
            ValueType::Composite(key("first")),
            kit.collection(CollectionType::new(
                CollectionKind::Sequence,
                kit.option(ValueType::Composite(key("second"))),
                None,
            )),
            None,
        )
        .unwrap(),
    );
    for denied in [None, Some("first"), Some("second")] {
        let current = RecordingKeys {
            calls: std::cell::RefCell::new(Vec::new()),
            denied,
            inner: OriginalKeys {
                bounds: &bounds,
                storage: &storage,
            },
        };
        let prior = RecordingKeys {
            calls: std::cell::RefCell::new(Vec::new()),
            denied,
            inner: OriginalKeys {
                bounds: &bounds,
                storage: &storage,
            },
        };
        let actual = value_type(&current, &value);
        let expected = recursive_value_type(&prior, &value);
        match (actual, expected) {
            (Ok(actual), Ok(expected)) => assert_eq!(actual, expected),
            (Err(actual), Err(expected)) => {
                assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
            }
            _ => panic!("the writer and prior form must return the same outcome"),
        }
        let expected_calls = if denied == Some("first") {
            vec!["first"]
        } else {
            vec!["first", "second"]
        };
        assert_eq!(*current.calls.borrow(), expected_calls);
        assert_eq!(*current.calls.borrow(), *prior.calls.borrow());
    }
}

/// The walk reads ordinary nested types, and refuses a malformed one at
/// the same place, as the recursive form did.
#[test]
fn value_type_from_matches_the_recursive_form() {
    let (bounds, storage) = super::tests::limits();
    let keys = OriginalKeys {
        bounds: &bounds,
        storage: &storage,
    };
    for depth in 0..8 {
        let json = nested_type(depth);
        assert_eq!(
            value_type_from(&keys, &json).unwrap(),
            recursive_value_type_from(&keys, &json).unwrap(),
            "depth {depth}"
        );
    }
    let bad_kind = typed(
        "option",
        vec![(
            "element",
            typed(
                "collection",
                vec![
                    ("collection", Json::Text("heap".to_owned())),
                    ("element", typed("boolean", vec![])),
                    ("bound", Json::Null),
                ],
            ),
        )],
    );
    let bad_key = typed(
        "map",
        vec![
            (
                "key",
                typed("option", vec![("element", typed("boolean", vec![]))]),
            ),
            ("values", typed("boolean", vec![])),
            ("bound", Json::Null),
        ],
    );
    let bad_bound = typed(
        "map",
        vec![
            ("key", typed("string", vec![])),
            ("values", typed("boolean", vec![])),
            ("bound", Json::Int(3)),
        ],
    );
    for json in [bad_kind, bad_key, bad_bound] {
        let new = value_type_from(&keys, &json).unwrap_err();
        let old = recursive_value_type_from(&keys, &json).unwrap_err();
        assert_eq!(format!("{new:?}"), format!("{old:?}"));
    }
}

/// Only the original-type writer runs on the measured stack: construction,
/// output inspection and both owners' destruction stay on this thread.
#[trace("FR-531-AC-17", "TC-1331")]
#[test]
fn original_value_type_encodes_a_100000_deep_option_on_a_two_mib_stack() {
    const LEVELS: usize = 100_000;
    let (bounds, storage) = super::tests::limits();
    let kit = super::tests::Kit::of(&bounds, &storage);
    let input = (0..LEVELS).fold(ValueType::Boolean, |inner, _| kit.option(inner));
    let encoded = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("original-value-type-writer".to_owned())
            .stack_size(2 * 1024 * 1024)
            .spawn_scoped(scope, || OriginalValueType::of(&input, &bounds, &storage))
            .expect("the writer thread starts")
            .join()
            .expect("the original-type writer returns without overflowing")
    })
    .expect("the complete nested Exact type writes");

    let mut current = &encoded.0;
    for _ in 0..LEVELS {
        let (tag, members) = current
            .tagged(VALUE_TYPES)
            .expect("the complete type grammar");
        assert_eq!(tag, "option");
        current = members[0];
    }
    let (tag, members) = current.tagged(VALUE_TYPES).expect("the leaf type grammar");
    assert_eq!(tag, "boolean");
    assert!(members.is_empty());
}

#[trace("FR-531-AC-17", "FR-531-AC-18", "TC-1331")]
#[test]
fn original_value_type_encodes_100000_mixed_type_layers_on_a_two_mib_stack() {
    const LEVELS: usize = 100_000;
    let (bounds, storage) = super::tests::limits();
    let kit = super::tests::Kit::of(&bounds, &storage);
    let input = (0..LEVELS).fold(ValueType::Boolean, |inner, level| match level % 3 {
        0 => kit.option(inner),
        1 => kit.collection(CollectionType::new(CollectionKind::Sequence, inner, None)),
        _ => kit.map(MapType::new(ValueType::String, inner, None).unwrap()),
    });
    let encoded = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("mixed-original-value-type-writer".to_owned())
            .stack_size(2 * 1024 * 1024)
            .spawn_scoped(scope, || OriginalValueType::of(&input, &bounds, &storage))
            .expect("the writer thread starts")
            .join()
            .expect("the mixed-type writer returns without overflowing")
    })
    .expect("the complete mixed Exact type writes");
    let mut current = &encoded.0;
    for level in (0..LEVELS).rev() {
        let (tag, members) = current
            .tagged(VALUE_TYPES)
            .expect("the complete type grammar");
        current = match level % 3 {
            0 => {
                assert_eq!(tag, "option");
                members[0]
            }
            1 => {
                assert_eq!(tag, "collection");
                assert_eq!(members[0].text().unwrap(), "sequence");
                assert!(matches!(members[2], Json::Null));
                members[1]
            }
            _ => {
                assert_eq!(tag, "map");
                assert_eq!(members[0].tagged(VALUE_TYPES).unwrap().0, "string");
                assert!(matches!(members[2], Json::Null));
                members[1]
            }
        };
    }
    assert_eq!(current.tagged(VALUE_TYPES).unwrap().0, "boolean");
}

/// A value type nested 100,000 levels deep through options, sequences
/// and map values reads on a 512 KiB stack. Exact's `ValueType` and the
/// local JSON tree both release their children iteratively.
#[test]
fn value_type_from_reads_a_deep_type_on_a_small_stack() {
    on_small_stack(|| {
        let (bounds, storage) = super::tests::limits();
        let keys = OriginalKeys {
            bounds: &bounds,
            storage: &storage,
        };
        let json = nested_type(DEPTH);
        let value_type = value_type_from(&keys, &json).expect("a nested type");
        let mut levels = 0_usize;
        let mut current = &value_type;
        loop {
            current = match current {
                ValueType::Option(inner) => inner,
                ValueType::Collection(collection) => collection.element(),
                ValueType::Map(map) => map.values(),
                _ => break,
            };
            levels += 1;
        }
        assert_eq!(levels, DEPTH);
    });
}
