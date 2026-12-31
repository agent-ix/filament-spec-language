// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use crate::simulation::{
    model::RowKeyExpansionError,
    runtime_contract::{ActionKernel, RetainedObservation},
    sampled::world::{initial, Model, Operation, World, BOOLEAN},
};
use filament_checked::key::DeclarationKey;
use filament_semantic_value::admission::PathStep;
use fsl_semantics::model::intake::meaning;
use ix_trace_rs::trace;
use serde_json::json;

fn bounded_map(identity: &str, keys: &str, values: &str, upper: u64) -> serde_json::Value {
    json!({
        "identity": identity, "displayName": identity, "kind": "map",
        "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
        "keys": keys, "values": values, "bound": {"lower": 0, "upper": upper},
        "origin": {"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
            "inputIdentities": [identity]}}
    })
}

#[test]
#[trace("FR-120-AC-3", "FR-1070-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
fn lowered_action_deletion_checks_references_inside_record_sequences_and_maps() {
    let package = "test/lowered-nested-reference";
    let cell = format!("ix://{package}/Cell");
    let record = format!("ix://{package}/Record");
    let map = format!("ix://{package}/Index");
    let population = format!("ix://{package}/cells");
    let model = Model {
        package,
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![("record", record.clone())],
        operations: vec![Operation {
            name: "prune",
            parameters: Vec::new(),
            modifies: Vec::new(),
        }],
        body: "invariant Live using v on M::Cell at current { true }".to_owned(),
        initial: json!({"record": {"record": {"type": record, "fields": {
            "targets": {"sequence": [{"reference": {"population": population, "key": "b"}}]},
            "flags": {"set": [{"boolean": false}]},
            "index": {"map": [{"key": {"boolean": false},
                "value": {"reference": {"population": population, "key": "c"}}}]}
        }}}}),
    };
    let unlinked_fields = json!({"record": {"record": {"type": record, "fields": {
        "targets": {"sequence": []}, "flags": {"set": [{"boolean": true}]}, "index": {"map": []}
    }}}});
    let fixture = World::with_population(
        &model,
        &[("b", unlinked_fields.clone()), ("c", unlinked_fields)],
        |document| {
            document["types"][0]["operations"][0]["frame"]["deletes"] = json!([cell]);
            document["constructs"].as_array_mut().unwrap().push(json!({
                "kind": {"module": package, "name": "record"},
                "moduleVersion": "1.0.0",
                "construct": {"identity": "none", "shape": "record",
                    "members": {"identityFields": "optional"},
                    "meaning": meaning::RECORD_VALUE_TYPE}
            }));
            let origin = |identity: &str| {
                json!({"generated": {
                    "generatorIdentity": identity, "generatorVersion": "1.0.0",
                    "inputIdentities": [identity]
                }})
            };
            let member = |name: &str, type_ref: &str, lower, upper, ordered, unique| {
                let identity = format!("{record}/{name}");
                json!({"identity": identity, "name": name, "typeRef": type_ref,
                    "presence": "required", "nullable": false, "defaultKind": "none",
                    "multiplicity": {"lower": lower, "upper": upper,
                        "ordered": ordered, "unique": unique},
                    "origin": origin(&identity)})
            };
            document["types"].as_array_mut().unwrap().push(json!({
                "identity": record, "displayName": "Record",
                "kind": {"module": package, "name": "record"},
                "roles": [], "origin": origin(&record), "constraints": [],
                "extensions": [], "unknownPolicy": "reject", "supertypes": [],
                "fields": [
                    member("targets", &cell, 0, 2, true, false),
                    member("flags", BOOLEAN, 0, 2, false, true),
                    member("index", &map, 1, 1, false, true)
                ]
            }));
            document["types"]
                .as_array_mut()
                .unwrap()
                .push(bounded_map(&map, BOOLEAN, &cell, 2));
        },
    );

    #[derive(Default)]
    struct MembershipSink {
        edge_deletions: Vec<(String, Vec<String>)>,
        unchanged: Option<RetainedObservation>,
        empty: Option<RetainedObservation>,
    }

    impl SuccessorSink for MembershipSink {
        type Error = RowKeyExpansionError;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::EnabledSelfLoop(step) | ExpansionEvent::Enabled(step) => step,
                ExpansionEvent::Disabled { .. } => return Ok(()),
                other => panic!("a total deletion frame has no finding: {other:?}"),
            };
            let mut removed = Vec::new();
            step.visit_effects(|effect| {
                let RowUpdate::Remove { object, .. } = effect else {
                    panic!("a deletion frame has only remove effects");
                };
                removed.push(object.object().as_str().to_owned());
                Ok(())
            })?;
            if removed.is_empty() && self.unchanged.is_none() {
                self.unchanged = Some(step.retain_observation()?);
            }
            if removed.len() == 3 && self.empty.is_none() {
                self.empty = Some(step.retain_observation()?);
            }
            self.edge_deletions.push((
                step.receiver().unwrap().object().as_str().to_owned(),
                removed,
            ));
            Ok(())
        }
    }

    let check = |system: ModelSystem<'_>| {
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let relation = system
                .borrowed_relation_with_lowered_actions(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let admitted = relation
                .with_admitted_root(&root, eval, |event, _| Ok(event.retain_observation()?))
                .unwrap();
            let initial_context = relation
                .retained_context(NativeParentOrdinal(0), &admitted)
                .unwrap();
            let mut scratch = ExpansionScratch::new(&mut []);
            let mut sink = MembershipSink::default();
            let summary = relation
                .expand(
                    admitted.row().unwrap(),
                    &initial_context,
                    eval,
                    &mut scratch,
                    &mut sink,
                )
                .unwrap();
            assert!(summary.enabled);
            assert!(!summary.finding);
            sink.edge_deletions.sort();
            let expected: Vec<_> = ["a", "b", "c"]
                .into_iter()
                .flat_map(|receiver| {
                    [
                        vec![],
                        vec!["a"],
                        vec!["a", "b"],
                        vec!["a", "b", "c"],
                        vec!["a", "c"],
                    ]
                    .into_iter()
                    .map(move |deletions| {
                        (
                            receiver.to_owned(),
                            deletions.into_iter().map(str::to_owned).collect::<Vec<_>>(),
                        )
                    })
                })
                .collect();
            assert_eq!(sink.edge_deletions, expected);

            let population = DeclarationKey {
                package: package.to_owned(),
                node: population.clone(),
            };
            let object = &root.state().populations[&population]["a"];
            let fields = system
                .reference_model()
                .fields_shared(&object.type_identity, eval.bounds(), eval.builder())
                .unwrap()
                .unwrap();
            let field = fields.iter().find(|field| field.name == "record").unwrap();
            let field = system.reference_model().field_identity(field).unwrap();
            let path = [PathStep::Field("targets".into()), PathStep::Index(0)];
            let before = initial_context.parent_origins.unwrap();
            let population_node = before
                .population_node_with_work(&population, &mut |_| {
                    Ok::<_, std::convert::Infallible>(())
                })
                .unwrap()
                .unwrap();
            let original = before
                .field_reference_origins(population_node, "a", &field)
                .unwrap();
            let origin = original.population_at_path(&path);
            assert!(
                origin.is_some(),
                "the admitted nested reference has a population origin"
            );
            let unchanged = sink.unchanged.unwrap();
            let unchanged_context = relation
                .retained_context(NativeParentOrdinal(1), &unchanged)
                .unwrap();
            assert_eq!(
                unchanged_context
                    .parent_origins
                    .unwrap()
                    .field_reference_origins(population_node, "a", &field)
                    .unwrap()
                    .population_at_path(&path),
                origin,
            );

            let empty = sink.empty.unwrap();
            let next = relation
                .retained_context(NativeParentOrdinal(2), &empty)
                .unwrap();
            let mut empty_sink = MembershipSink::default();
            let empty_summary = relation
                .expand(
                    empty.row().unwrap(),
                    &next,
                    eval,
                    &mut scratch,
                    &mut empty_sink,
                )
                .unwrap();
            assert_eq!(empty_summary, ExpansionSummary::default());
            assert!(empty_sink.edge_deletions.is_empty());
        });
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

#[test]
#[trace(
    "FR-056-AC-60",
    "FR-1070-AC-1",
    "FR-1070-AC-13",
    "FR-1097-AC-9",
    "FSpec-FR-804-AC-7"
)]
fn lowered_action_preserves_binary64_bits_and_orders_satisfying_results() {
    let float64 = "ix://filament/native/Float64";
    let model = Model {
        package: "test/lowered-binary64",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![
            ("readings", float64.to_owned()),
            ("unused", float64.to_owned()),
        ],
        operations: vec![
            Operation {
                name: "refresh",
                parameters: Vec::new(),
                modifies: vec!["readings"],
            },
            Operation {
                name: "pick",
                parameters: Vec::new(),
                modifies: Vec::new(),
            },
        ],
        body: concat!(
            "invariant Live using v on M::Cell at current { true }\n",
            "post Copy using v on M::Cell::refresh { self.readings = pre(self.readings) }\n",
            "post Zeros using v on M::Cell::pick { ",
            "filament::value::ieee::bitIdentical(result, float64(bits: 0x0000000000000000)) or ",
            "filament::value::ieee::bitIdentical(result, float64(bits: 0x8000000000000000)) }"
        )
        .to_owned(),
        initial: json!({
            "readings": {"sequence": [{"kind": "float64", "bits": "3ff0000000000000"}]},
            "unused": {"absent": {}},
        }),
    };
    let fixture = World::with_population(&model, &[], |document| {
        let object = &mut document["types"][0];
        object["fields"][0]["multiplicity"] =
            json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
        object["fields"][1]["presence"] = json!("optional");
        object["operations"][1]["returns"] = json!({
            "typeRef": float64, "nullable": false,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}
        });
    });

    #[derive(Default)]
    struct FloatSink {
        copies: Vec<Vec<u64>>,
        results: Vec<u64>,
    }

    impl SuccessorSink for FloatSink {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                ExpansionEvent::Disabled { .. } => return Ok(()),
                other => panic!("total Binary64 equations must not produce a finding: {other:?}"),
            };
            if step.operation().node.ends_with("/pick") {
                let Some(ValueRef::Binary64Bits(bits)) = step.result() else {
                    panic!("the selected result has exact Binary64 bits");
                };
                self.results.push(bits);
            } else {
                assert!(step.operation().node.ends_with("/refresh"));
                assert_eq!(
                    step.post_state().bytes(),
                    step.parent.bytes(),
                    "an equal write leaves the packed row and inactive slots canonical",
                );
                let mut writes = 0;
                step.visit_effects(|effect| {
                    let RowUpdate::Field {
                        field,
                        value: FieldValue::Present(Value::Collection(values)),
                        ..
                    } = effect
                    else {
                        panic!("the frame writes one packed sequence");
                    };
                    assert!(field.node.ends_with("/readings"));
                    writes += 1;
                    self.copies.push(
                        values
                            .elements()
                            .iter()
                            .map(|element| {
                                let Value::Float(value) = element else {
                                    panic!("the sequence contains only Binary64 values");
                                };
                                value.bits()
                            })
                            .collect(),
                    );
                    Ok(())
                })?;
                assert_eq!(writes, 1);
            }
            Ok(())
        }
    }

    let check = |system: ModelSystem<'_>| {
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let relation = system
                .borrowed_relation_with_lowered_actions(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let row = relation.root().row_view().unwrap();
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            let mut sink = FloatSink::default();
            let summary = relation
                .expand(
                    row,
                    &context,
                    eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut sink,
                )
                .unwrap();
            assert!(summary.enabled);
            assert!(!summary.finding);
            assert_eq!(sink.copies, [vec![0x3ff0_0000_0000_0000]]);
            assert_eq!(sink.results, [0x8000_0000_0000_0000]);
        });
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

#[test]
#[trace("FR-1070-AC-2", "FR-1070-AC-5")]
fn lowered_action_refuses_an_unbounded_write_at_its_checked_declaration() {
    use crate::simulation::{NativeIrNodeIdentity, NativeIrUnsupported};

    let model = Model {
        package: "test/lowered-unbounded",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![("counter", "ix://filament/native/Integer".to_owned())],
        operations: vec![Operation {
            name: "advance",
            parameters: Vec::new(),
            modifies: vec!["counter"],
        }],
        body: "invariant Live using v on M::Cell at current { true }".to_owned(),
        initial: json!({"counter": {"integer": "0"}}),
    };
    let fixture = World::new(&model);
    let check = |system: ModelSystem<'_>| {
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let refused = system.borrowed_relation_with_lowered_actions(&root, "Live", eval);
            let Err(NativeIrExportError::Unsupported {
                kind: NativeIrUnsupported::RequiresExplicitBound,
                locus,
            }) = refused
            else {
                panic!("an unconstrained Integer write must be refused before expansion");
            };
            assert_eq!(locus.declaration.package, model.package);
            assert!(
                matches!(locus.node, NativeIrNodeIdentity::Declaration(ref declaration)
                    if declaration.node == model.ident("Cell/counter")
                        || declaration.node == model.ident("Cell/advance")),
                "refusal must name the checked write or the operation that grants it: {locus:?}",
            );
        });
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

#[test]
#[trace("FR-120-AC-28", "FR-1070-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
fn lowered_action_enumerates_bounded_map_fields_in_the_same_packed_sink() {
    let model = Model {
        package: "test/lowered-map",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![("flags", "ix://test/lowered-map/Flags".to_owned())],
        operations: vec![Operation {
            name: "assign",
            parameters: Vec::new(),
            modifies: vec!["flags"],
        }],
        body: "invariant Live using v on M::Cell at current { true }".to_owned(),
        initial: json!({"flags": {"map": []}}),
    };
    let fixture = World::with_population(&model, &[], |document| {
        document["types"].as_array_mut().unwrap().push(bounded_map(
            &model.ident("Flags"),
            BOOLEAN,
            BOOLEAN,
            1,
        ));
    });

    struct MapSink<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        maps: Vec<Vec<(bool, bool)>>,
        keys: Vec<Vec<u8>>,
        loops: usize,
    }

    impl SuccessorSink for MapSink<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::EnabledSelfLoop(step) => {
                    self.loops += 1;
                    step
                }
                ExpansionEvent::Enabled(step) => step,
                other => panic!("each bounded map assignment must be enabled: {other:?}"),
            };
            let mut writes = 0;
            step.visit_effects(|effect| {
                let RowUpdate::Field {
                    field,
                    value: FieldValue::Present(Value::Map(map)),
                    ..
                } = effect
                else {
                    panic!("a map assignment writes a complete Exact Map");
                };
                assert!(field.node.ends_with("/flags"));
                writes += 1;
                self.maps.push(
                    map.entries()
                        .iter()
                        .map(|(key, value)| {
                            let (Value::Boolean(key), Value::Boolean(value)) = (key, value) else {
                                panic!("the declared map is Boolean to Boolean");
                            };
                            (*key, *value)
                        })
                        .collect(),
                );
                Ok(())
            })?;
            assert_eq!(writes, 1);
            self.keys.push(
                self.relation
                    .canonical_key_bytes(step.post_state(), eval)
                    .unwrap(),
            );
            Ok(())
        }
    }

    let check = |system: ModelSystem<'_>| {
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let relation = system
                .borrowed_relation_with_lowered_actions(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let row = relation.root().row_view().unwrap();
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            let mut sink = MapSink {
                relation: &relation,
                maps: Vec::new(),
                keys: Vec::new(),
                loops: 0,
            };
            let summary = relation
                .expand(
                    row,
                    &context,
                    eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut sink,
                )
                .unwrap();
            assert!(summary.enabled);
            assert!(!summary.finding);
            assert_eq!(sink.loops, 1);
            assert_eq!(sink.keys.len(), 5);
            assert!(sink.keys.windows(2).all(|pair| pair[0] < pair[1]));
            sink.maps.sort();
            assert_eq!(
                sink.maps,
                [
                    vec![],
                    vec![(false, false)],
                    vec![(false, true)],
                    vec![(true, false)],
                    vec![(true, true)]
                ]
            );
        });
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

#[test]
#[trace("FR-101-AC-1", "FR-1070-AC-14", "FR-1070-AC-15", "FR-1097-AC-9")]
fn lowered_action_windows_preserve_adjacent_fanout_and_route_local_cancellation() {
    use filament_exact::{Bounds, Cancel, CancelCause};
    use fsl_foundation::stop_record::StopCause;

    struct WindowSink<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        cancel: Option<&'a Cancel>,
        keys: Vec<Vec<u8>>,
        ordinals: Vec<u128>,
        preflight_complete: bool,
    }

    impl SuccessorSink for WindowSink<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn preflight_complete(&mut self, _: &mut EvalContext<'_>) -> Result<(), Self::Error> {
            assert!(!self.preflight_complete);
            self.preflight_complete = true;
            Ok(())
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            assert!(self.preflight_complete);
            let step = match event {
                ExpansionEvent::EnabledSelfLoop(step) | ExpansionEvent::Enabled(step) => step,
                other => panic!("the finite unguarded frame has only enabled edges: {other:?}"),
            };
            self.keys.push(
                self.relation
                    .canonical_key_bytes(step.post_state(), eval)
                    .unwrap(),
            );
            self.ordinals.push(step.occurrence().ordinal().0);
            if let Some(cancel) = self.cancel {
                cancel.cancel(CancelCause::Deadline);
            }
            Ok(())
        }
    }

    let window = super::super::order::WINDOW_EDGES;
    for count in [window - 1, window, window + 1] {
        let fixture = World::new(&Model {
            package: "test/lowered-window-limits",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![("Digit", 0, i64::try_from(count - 1).unwrap())],
            fields: vec![("digit", "ix://test/lowered-window-limits/Digit".to_owned())],
            operations: vec![Operation {
                name: "assign",
                parameters: Vec::new(),
                modifies: vec!["digit"],
            }],
            body: "invariant Live using v on M::Cell at current { true }".to_owned(),
            initial: json!({"digit": {"integer": "0"}}),
        });
        let system = fixture.system();
        let root = initial(&system);
        let relation = crate::simulation::test_route::with_ctx(|eval| {
            system
                .borrowed_relation_with_lowered_actions(&root, "Live", eval)
                .unwrap()
                .unwrap()
        });
        let row = relation.root().row_view().unwrap();
        let mut scratch = ExpansionScratch::new(&mut []);
        if count == window + 1 {
            let cancel = Cancel::new();
            let bounds = Bounds::new(
                *crate::simulation::test_route::bounds().limits(),
                cancel.clone(),
            );
            let mut eval = crate::simulation::test_route::root(&bounds);
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            let mut sink = WindowSink {
                relation: &relation,
                cancel: Some(&cancel),
                keys: Vec::new(),
                ordinals: Vec::new(),
                preflight_complete: false,
            };
            let stopped = relation
                .expand(row, &context, &mut eval, &mut scratch, &mut sink)
                .unwrap_err();
            assert!(matches!(
                stopped,
                ExpansionFailure::Stopped(record) if record.cause == StopCause::Deadline
            ));
            assert!(!sink.ordinals.is_empty());
            assert!(sink.ordinals.len() < count);
        }
        crate::simulation::test_route::with_ctx(|eval| {
            let context = relation.context(NativeParentOrdinal(1), row).unwrap();
            let mut sink = WindowSink {
                relation: &relation,
                cancel: None,
                keys: Vec::new(),
                ordinals: Vec::new(),
                preflight_complete: false,
            };
            let summary = relation
                .expand(row, &context, eval, &mut scratch, &mut sink)
                .unwrap();
            assert!(summary.enabled);
            assert!(!summary.finding);
            assert_eq!(sink.keys.len(), count);
            assert!(sink.keys.windows(2).all(|pair| pair[0] < pair[1]));
            sink.ordinals.sort_unstable();
            assert_eq!(sink.ordinals, (0..count as u128).collect::<Vec<_>>());
        });
    }
}

#[test]
#[trace("FR-1070-AC-1", "FR-1097-AC-9", "FR-120-AC-29")]
fn lowered_action_executes_a_compiled_simultaneous_assignment_across_post_clauses() {
    use crate::simulation::model::{ModelCheckInput, NativeExecutionProbe};
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Debug, Default)]
    struct Probe(AtomicUsize);

    impl NativeExecutionProbe for Probe {
        fn preparing(&self) {}
        fn prepared(&self, _: &str, _: u64, _: u64) {}
        fn expanded(&self, _: u64, _: usize) {}

        fn borrowed_operation(&self, compiled: bool) {
            if compiled {
                self.0.fetch_add(1, Ordering::Relaxed);
            }
        }
    }

    let digit = "ix://test/lowered-several-posts/Digit";
    let fixture = World::new(&Model {
        package: "test/lowered-several-posts",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Digit", 0, 7)],
        fields: vec![("left", digit.to_owned()), ("right", digit.to_owned())],
        operations: vec![Operation {
            name: "exchange",
            parameters: Vec::new(),
            modifies: vec!["left", "right"],
        }],
        body: concat!(
            "invariant Live using v on M::Cell at current { true }\n",
            "pre Allows using v on M::Cell::exchange { self.left < self.right }\n",
            "post Left using v on M::Cell::exchange { self.left = pre(self.right) }\n",
            "post Right using v on M::Cell::exchange { self.right = pre(self.left) }",
        )
        .to_owned(),
        initial: json!({"left": {"integer": "3"}, "right": {"integer": "5"}}),
    });

    #[derive(Default)]
    struct AssignmentSink {
        writes: Vec<(String, i128)>,
        enabled: usize,
    }

    impl SuccessorSink for AssignmentSink {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            match event {
                ExpansionEvent::Enabled(step) => {
                    self.enabled += 1;
                    step.visit_effects(|effect| {
                        let RowUpdate::Field {
                            field,
                            value: FieldValue::Present(Value::Integer(value)),
                            ..
                        } = effect
                        else {
                            panic!("the swap writes only the checked integer fields");
                        };
                        self.writes
                            .push((field.node.clone(), value.to_i128().unwrap()));
                        Ok(())
                    })
                }
                ExpansionEvent::Disabled { .. } => Ok(()),
                other => {
                    panic!("the exchange may enable a changed row and has no finding: {other:?}")
                }
            }
        }
    }

    let check = |system: ModelSystem<'_>, probe: &Probe| {
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let relation = system
                .borrowed_relation_with_lowered_actions(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let row = relation.root().row_view().unwrap();
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            let mut sink = AssignmentSink::default();
            let summary = relation
                .expand(
                    row,
                    &context,
                    eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut sink,
                )
                .unwrap();
            assert!(summary.enabled);
            assert!(!summary.finding);
            assert_eq!(sink.enabled, 1);
            assert_eq!(
                sink.writes,
                [
                    ("ix://test/lowered-several-posts/Cell/left".to_owned(), 5),
                    ("ix://test/lowered-several-posts/Cell/right".to_owned(), 3)
                ]
            );
            assert!(
                probe.0.load(Ordering::Relaxed) > 0,
                "the reusable action program must execute"
            );
        });
    };

    let probe = Arc::new(Probe::default());
    let input = ModelCheckInput::source(&fixture.package).with_native_probe(probe.clone());
    check(fixture.admit_input(input, 100).unwrap(), &probe);
    fixture.with_package_system(|bare| {
        let probe = Arc::new(Probe::default());
        let input = bare.input().clone().with_native_probe(probe.clone());
        check(fixture.admit_input(input, 100).unwrap(), &probe);
    });
}
