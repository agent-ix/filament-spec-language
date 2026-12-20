// SPDX-License-Identifier: AGPL-3.0-or-later
//! This fixture uses only the original native reader API, including in the
//! scoped production-parent comparison. JSON input disposal is explicit.

use super::*;
use ix_trace_rs::trace;

struct Input(Json);

impl Drop for Input {
    fn drop(&mut self) {
        fsl_foundation::node_wire::discard_node_json(self.0.take());
    }
}

#[test]
#[trace("FR-650-AC-13")]
fn actual_native_reader_reaches_a_mixed_deep_leaf_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let bounds = crate::route::test_bounds();
            let exec = crate::route::route_exec(&bounds);
            let types = TypeEnvironment::bounded(
                [],
                [],
                filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
                &bounds,
                exec.storage().budget(),
            )
            .unwrap();
            let forms = Forms::new(&types, &[], &exec);
            let mut ty = ValueType::Boolean;
            let mut input = Input(single("boolean", Json::Bool(true)));
            for level in 0..100_000 {
                match level % 3 {
                    0 => {
                        ty = ValueType::option(ty, &bounds, exec.storage().budget()).unwrap();
                        input.0 = single("present", input.0.take());
                    }
                    1 => {
                        ty = ValueType::collection(
                            CollectionType::new(CollectionKind::Sequence, ty, None),
                            &bounds,
                            exec.storage().budget(),
                        )
                        .unwrap();
                        input.0 = single("sequence", Json::Array(vec![input.0.take()]));
                    }
                    _ => {
                        ty = ValueType::map(
                            MapType::new(ValueType::String, ty, None).unwrap(),
                            &bounds,
                            exec.storage().budget(),
                        )
                        .unwrap();
                        input.0 = single(
                            "map",
                            Json::Array(vec![pair([
                                (
                                    "key",
                                    pair([
                                        ("kind", Json::String("string".into())),
                                        ("text", Json::String("k".into())),
                                    ]),
                                ),
                                ("value", input.0.take()),
                            ])]),
                        );
                    }
                }
            }
            let read = forms
                .read(&input.0, &ty)
                .expect("the actual native conversion completes");
            let mut at = &read;
            for _ in 0..100_000 {
                at = match at {
                    Value::Option(option) => option.payload().expect("present child"),
                    Value::Collection(collection) => &collection.elements()[0],
                    Value::Map(map) => &map.entries()[0].1,
                    _ => panic!("every independently constructed child is retained"),
                };
            }
            assert!(matches!(at, Value::Boolean(true)));
        })
        .expect("small-stack worker starts")
        .join()
        .expect("actual conversion and normal disposal complete");
}
