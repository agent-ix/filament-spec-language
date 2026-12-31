// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use crate::simulation::{
    model::{ModelFinding, RowKeyExpansionError},
    runtime_contract::{ActionKernel, RetainedObservation},
    sampled::world::{initial, Model, Operation, World, BOOLEAN},
};
use filament_checked::key::DeclarationKey;
use filament_semantic_value::admission::PathStep;
use fsl_semantics::model::intake::meaning;
use ix_trace_rs::trace;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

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
fn lowered_action_deletion_checks_references_inside_record_sequences() {
    let package = "test/lowered-nested-reference";
    let cell = format!("ix://{package}/Cell");
    let record = format!("ix://{package}/Record");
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
            "flags": {"set": [{"boolean": false}]}
        }}}}),
    };
    let unlinked_fields = json!({"record": {"record": {"type": record, "fields": {
        "targets": {"sequence": []}, "flags": {"set": [{"boolean": true}]}
    }}}});
    let fixture = World::with_population(&model, &[("b", unlinked_fields)], |document| {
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
                member("flags", BOOLEAN, 0, 2, false, true)
            ]
        }));
    });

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
            if removed.len() == 2 && self.empty.is_none() {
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
            let expected: Vec<_> = ["a", "b"]
                .into_iter()
                .flat_map(|receiver| {
                    [vec![], vec!["a"], vec!["a", "b"]]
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
        initial: json!({"flags": {"absent": {}}}),
    };
    let fixture = World::with_population(&model, &[], |document| {
        document["types"][0]["fields"][0]["presence"] = json!("optional");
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
                let RowUpdate::Field { field, value, .. } = effect else {
                    panic!("a map assignment writes a complete Exact Map");
                };
                assert!(field.node.ends_with("/flags"));
                writes += 1;
                let map = match value {
                    FieldValue::Absent => return Ok(()),
                    FieldValue::Present(Value::Map(map)) => map,
                    other => panic!("unexpected map field value: {other:?}"),
                };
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
            assert_eq!(sink.keys.len(), 6);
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

#[test]
#[trace("FR-851-AC-5", "FR-1070-AC-1", "FR-1097-AC-9")]
fn lowered_action_keeps_leading_undefined_and_overflow_before_frame_guards() {
    use crate::simulation::{model::ClauseOutcome, TransitionSystem};
    use crate::temporal::UndefinedCause;
    use filament_exact::{IeeeFlag, Refusal, Undefined};
    use filament_semantic_value::checking::CheckMode;

    #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
    enum Fault {
        DivisionByZero,
        Binary64Overflow,
    }

    fn classify(outcome: &ClauseOutcome) -> Fault {
        match outcome {
            ClauseOutcome::KernelUndefined(Undefined::DivisionByZero) => Fault::DivisionByZero,
            ClauseOutcome::KernelRefused(Refusal::IeeeNotExact { would_be, .. })
                if would_be.iter().any(|flag| flag == IeeeFlag::Overflow) =>
            {
                Fault::Binary64Overflow
            }
            other => panic!("expected original division or overflow failure: {other:?}"),
        }
    }

    struct PrecedenceSink<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        findings: Vec<Fault>,
        refused: Vec<Fault>,
        edges: Vec<(Arc<[u8]>, Vec<u8>)>,
        preflight_complete: bool,
    }

    impl SuccessorSink for PrecedenceSink<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn preflight_complete(&mut self, _: &mut EvalContext<'_>) -> Result<(), Self::Error> {
            self.preflight_complete = true;
            Ok(())
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            match event {
                ExpansionEvent::Finding {
                    finding: ModelFinding::ContractUndetermined { evaluation, .. },
                    ..
                } => {
                    assert!(!self.preflight_complete);
                    self.findings.push(classify(evaluation));
                }
                ExpansionEvent::Refused { reason, .. } => {
                    assert!(self.preflight_complete);
                    self.refused.push(classify(reason));
                }
                ExpansionEvent::Undefined {
                    cause: UndefinedCause::Kernel(Undefined::DivisionByZero),
                    ..
                } => {
                    assert!(self.preflight_complete);
                    self.refused.push(Fault::DivisionByZero);
                }
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                    assert!(self.preflight_complete);
                    self.edges.push((
                        step.encode_transition(eval).unwrap(),
                        self.relation
                            .canonical_key_bytes(step.post_state(), eval)
                            .unwrap(),
                    ));
                }
                ExpansionEvent::Disabled { .. } => {}
                other => panic!("unexpected precedence event: {other:?}"),
            }
            Ok(())
        }
    }

    for leading in [true, false] {
        let guard = "self.digit = 1";
        let partial_first = |partial: &str| {
            if leading {
                format!("({guard} or {partial}) and {guard}")
            } else {
                format!("{guard} and ({guard} or {partial})")
            }
        };
        let division = partial_first("quotient(self.digit) = 0");
        let overflow = partial_first("pre(self.high) * pre(self.factor) = pre(self.high)");
        let fixture = World::with_check_mode(
            &Model {
                package: "test/lowered-precedence",
                object: "Cell",
                population: "cells",
                key: "a",
                integers: vec![("Digit", 0, 1)],
                fields: vec![
                    ("digit", "ix://test/lowered-precedence/Digit".to_owned()),
                    ("high", "ix://filament/native/Float64".to_owned()),
                    ("factor", "ix://filament/native/Float64".to_owned()),
                ],
                operations: ["divide", "multiply"]
                    .into_iter()
                    .map(|name| Operation { name, parameters: Vec::new(), modifies: vec!["digit"] })
                    .collect(),
                body: format!(concat!(
                    "function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n",
                    "invariant Live using v on M::Cell at current {{ true }}\n",
                    "post Divided using v on M::Cell::divide {{ {division} }}\n",
                    "post Multiplied using v on M::Cell::multiply {{ {overflow} }}"
                ), division = division, overflow = overflow),
                initial: json!({
                    "digit": {"integer": "0"},
                    "high": {"kind": "float64", "bits": "7fefffffffffffff"},
                    "factor": {"kind": "float64", "bits": "4000000000000000"}
                }),
            },
            &[("d", "filament.value.integer-division.truncating/v1")],
            CheckMode::Kernel,
        );

        let check = |system: ModelSystem<'_>| {
            let initial = initial(&system);
            crate::simulation::test_route::with_ctx(|eval| {
                let ordinary = system.successors(&initial, eval).unwrap();
                let mut expected_findings: Vec<_> = ordinary
                    .findings
                    .iter()
                    .map(|finding| {
                        let ModelFinding::ContractUndetermined { evaluation, .. } = finding else {
                            panic!("unexpected finding from the exact evaluator: {finding:?}");
                        };
                        classify(evaluation)
                    })
                    .collect();
                expected_findings.sort();
                let mut expected_edges: Vec<_> = ordinary
                    .successors
                    .iter()
                    .map(|(edge, post)| {
                        (
                            system.shared_transition_key(edge).unwrap(),
                            system
                                .state_key_bytes_with_budget(post, Default::default(), eval)
                                .unwrap(),
                        )
                    })
                    .collect();
                expected_edges.sort();

                let relation = system
                    .borrowed_relation_with_lowered_actions(&initial, "Live", eval)
                    .unwrap()
                    .unwrap();
                let row = relation.root().row_view().unwrap();
                let context = relation.context(NativeParentOrdinal(0), row).unwrap();
                let mut sink = PrecedenceSink {
                    relation: &relation,
                    findings: Vec::new(),
                    refused: Vec::new(),
                    edges: Vec::new(),
                    preflight_complete: false,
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
                let expected = if leading {
                    &[Fault::DivisionByZero, Fault::Binary64Overflow][..]
                } else {
                    &[][..]
                };
                assert_eq!(expected_findings, expected);
                sink.findings.sort();
                sink.refused.sort();
                assert_eq!(sink.findings, expected);
                assert_eq!(sink.refused, expected);
                assert_eq!(sink.edges.len(), 2);
                assert_eq!(sink.edges, expected_edges);
                assert_eq!(summary.finding, leading);
            });
        };
        check(fixture.system());
        fixture.with_package_system(check);
    }
}

struct ActionCase {
    name: &'static str,
    guard: &'static str,
    writes: &'static [(&'static str, i64)],
}

fn concurrent_action_fixture(
    package: &'static str,
    fields: [&'static str; 3],
    integers: Vec<(&'static str, i64, i64)>,
    cases: &[ActionCase],
    full_frame: bool,
) -> World {
    let clause = |case: &ActionCase| {
        let mut terms = vec![format!("({})", case.guard)];
        terms.extend(
            case.writes
                .iter()
                .map(|(field, value)| format!("self.{field} = {value}")),
        );
        if full_frame {
            terms.extend(
                fields
                    .iter()
                    .filter(|field| !case.writes.iter().any(|(written, _)| written == *field))
                    .map(|field| format!("self.{field} = pre(self.{field})")),
            );
        }
        format!("({})", terms.join(" and "))
    };
    let mut body = "invariant Live using v on M::System at current { true }\n".to_owned();
    let operations = if full_frame {
        let relation = cases.iter().map(clause).collect::<Vec<_>>().join(" or ");
        body.push_str(&format!(
            "post Step using v on M::System::step {{ {relation} }}\n"
        ));
        vec![Operation {
            name: "step",
            parameters: Vec::new(),
            modifies: fields.to_vec(),
        }]
    } else {
        cases
            .iter()
            .enumerate()
            .map(|(index, case)| {
                let operation = case.name;
                body.push_str(&format!(
                    "post Step{index} using v on M::System::{operation} {{ {} }}\n",
                    clause(case)
                ));
                Operation {
                    name: operation,
                    parameters: Vec::new(),
                    modifies: case.writes.iter().map(|(field, _)| *field).collect(),
                }
            })
            .collect()
    };
    let first_type = integers.first().unwrap().0;
    let phase_type = integers.last().unwrap().0;
    let initial = fields
        .iter()
        .map(|&name| (name.to_owned(), json!({"integer": "0"})))
        .collect::<serde_json::Map<_, _>>();
    World::new(&Model {
        package,
        object: "System",
        population: "systems",
        key: "s",
        integers,
        fields: [
            (fields[0], format!("ix://{package}/{first_type}")),
            (fields[1], format!("ix://{package}/{phase_type}")),
            (fields[2], format!("ix://{package}/{phase_type}")),
        ]
        .into(),
        operations,
        body,
        initial: serde_json::Value::Object(initial),
    })
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
fn lowered_action_commit_and_mutex_agree_for_guarded_and_full_frames() {
    // These size-two checked controls use the corresponding guards and
    // updates from the benchmark. The benchmark generator depends on
    // fsl-eval, so this crate cannot use it as a producer-test dependency.
    let commit = [
        ActionCase {
            name: "begin",
            guard: "pre(self.coordinator) = 0",
            writes: &[("coordinator", 1)],
        },
        ActionCase {
            name: "decideCommit",
            guard: "pre(self.coordinator) = 1 and pre(self.p0) = 1 and pre(self.p1) = 1",
            writes: &[("coordinator", 2)],
        },
        ActionCase {
            name: "decideAbort",
            guard: "pre(self.coordinator) = 1",
            writes: &[("coordinator", 3)],
        },
        ActionCase {
            name: "prepareFirst",
            guard: "pre(self.coordinator) = 1 and pre(self.p0) = 0",
            writes: &[("p0", 1)],
        },
        ActionCase {
            name: "commitFirst",
            guard: "pre(self.coordinator) = 2 and pre(self.p0) = 1",
            writes: &[("p0", 2)],
        },
        ActionCase {
            name: "abortFirst",
            guard: "pre(self.coordinator) = 3 and (pre(self.p0) = 0 or pre(self.p0) = 1)",
            writes: &[("p0", 3)],
        },
        ActionCase {
            name: "prepareSecond",
            guard: "pre(self.coordinator) = 1 and pre(self.p1) = 0",
            writes: &[("p1", 1)],
        },
        ActionCase {
            name: "commitSecond",
            guard: "pre(self.coordinator) = 2 and pre(self.p1) = 1",
            writes: &[("p1", 2)],
        },
        ActionCase {
            name: "abortSecond",
            guard: "pre(self.coordinator) = 3 and (pre(self.p1) = 0 or pre(self.p1) = 1)",
            writes: &[("p1", 3)],
        },
    ];
    let mutex = [
        ActionCase {
            name: "requestFirst",
            guard: "pre(self.p0) = 0",
            writes: &[("p0", 1)],
        },
        ActionCase {
            name: "acquireFirst",
            guard: "pre(self.owner) = 0 and pre(self.p0) = 1",
            writes: &[("owner", 1), ("p0", 2)],
        },
        ActionCase {
            name: "releaseFirst",
            guard: "pre(self.owner) = 1 and pre(self.p0) = 2",
            writes: &[("owner", 0), ("p0", 0)],
        },
        ActionCase {
            name: "requestSecond",
            guard: "pre(self.p1) = 0",
            writes: &[("p1", 1)],
        },
        ActionCase {
            name: "acquireSecond",
            guard: "pre(self.owner) = 0 and pre(self.p1) = 1",
            writes: &[("owner", 2), ("p1", 2)],
        },
        ActionCase {
            name: "releaseSecond",
            guard: "pre(self.owner) = 2 and pre(self.p1) = 2",
            writes: &[("owner", 0), ("p1", 0)],
        },
    ];

    for (package, fields, integers, cases, state_count) in [
        (
            "test/lowered-commit",
            ["coordinator", "p0", "p1"],
            vec![("Phase", 0, 3)],
            commit.as_slice(),
            18,
        ),
        (
            "test/lowered-mutex",
            ["owner", "p0", "p1"],
            vec![("Owner", 0, 2), ("Phase", 0, 2)],
            mutex.as_slice(),
            8,
        ),
    ] {
        let split = concurrent_action_fixture(package, fields, integers.clone(), cases, false);
        let full = concurrent_action_fixture(package, fields, integers, cases, true);
        let split_graph = compare_recorded_graph(split.system());
        let full_graph = compare_recorded_graph(full.system());
        assert_eq!(split_graph.len(), state_count);
        assert_eq!(
            full_graph, split_graph,
            "{package} full and guarded frame reachability"
        );
        assert_eq!(
            split.with_package_system(compare_recorded_graph),
            split_graph
        );
        assert_eq!(full.with_package_system(compare_recorded_graph), full_graph);
    }
}

type RecordedGraph = BTreeMap<Vec<u8>, BTreeSet<Vec<u8>>>;

fn compare_recorded_graph(system: ModelSystem<'_>) -> RecordedGraph {
    use crate::simulation::TransitionSystem;

    struct GraphSink<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        parent: RowRef<'a>,
        parent_position: NativeParentOrdinal,
        edges: Vec<(Arc<[u8]>, Vec<u8>, RetainedObservation)>,
    }

    impl SuccessorSink for GraphSink<'_, '_, '_> {
        type Error = RowKeyExpansionError;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                    assert!(step.is_successor_of(
                        self.relation.discovery_key(),
                        self.parent,
                        self.parent_position
                    ));
                    self.edges.push((
                        step.encode_transition(eval)?,
                        self.relation.canonical_key_bytes(step.post_state(), eval)?,
                        step.retain_observation()?,
                    ));
                }
                ExpansionEvent::Disabled { .. } => {}
                other => panic!("the checked total action has no finding: {other:?}"),
            }
            Ok(())
        }
    }

    let initial = initial(&system);
    crate::simulation::test_route::with_ctx(|eval| {
        let relation = system
            .borrowed_relation_with_lowered_actions(&initial, "Live", eval)
            .unwrap()
            .unwrap();
        let admitted = relation
            .with_admitted_root(&initial, eval, |event, _| Ok(event.retain_observation()?))
            .unwrap();
        let key = system
            .state_key_bytes_with_budget(&initial, Default::default(), eval)
            .unwrap();
        assert_eq!(
            relation
                .canonical_key_bytes(admitted.row().unwrap(), eval)
                .unwrap(),
            key
        );
        let mut seen = BTreeSet::from([key.clone()]);
        let mut queue = VecDeque::from([(key, initial, admitted)]);
        let mut graph = BTreeMap::new();
        let mut scratch = ExpansionScratch::new(&mut []);
        while let Some((key, ordinary_parent, packed_parent)) = queue.pop_front() {
            let ordinary = system.successors(&ordinary_parent, eval).unwrap();
            assert!(ordinary.findings.is_empty());
            let mut expected: Vec<_> = ordinary
                .successors
                .into_iter()
                .map(|(transition, post)| {
                    (
                        system.shared_transition_key(&transition).unwrap(),
                        system
                            .state_key_bytes_with_budget(&post, Default::default(), eval)
                            .unwrap(),
                        post,
                    )
                })
                .collect();
            expected.sort_by(|left, right| (&left.0, &left.1).cmp(&(&right.0, &right.1)));

            let parent_position = NativeParentOrdinal(graph.len() as u128);
            let row = packed_parent.row().unwrap();
            let context = relation
                .retained_context(parent_position, &packed_parent)
                .unwrap();
            let mut sink = GraphSink {
                relation: &relation,
                parent: row,
                parent_position,
                edges: Vec::new(),
            };
            let summary = relation
                .expand(row, &context, eval, &mut scratch, &mut sink)
                .unwrap();
            assert!(!summary.finding);
            assert_eq!(summary.enabled, !expected.is_empty());
            assert_eq!(sink.edges.len(), expected.len());
            let mut successors = BTreeSet::new();
            for ((actual_label, actual_state, packed), (label, state, ordinary)) in
                sink.edges.into_iter().zip(expected)
            {
                assert_eq!((&actual_label, &actual_state), (&label, &state));
                successors.insert(state.clone());
                if seen.insert(state.clone()) {
                    queue.push_back((state, ordinary, packed));
                }
            }
            graph.insert(key, successors);
        }
        graph
    })
}

#[test]
#[trace("FR-120-AC-3", "FR-1070-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
fn lowered_action_keeps_a_producer_generated_map_reference_live_on_a_retained_parent() {
    let model = Model {
        package: "test/lowered-map-reference",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![("index", "ix://test/lowered-map-reference/Index".to_owned())],
        operations: vec![
            Operation {
                name: "bindPeer",
                parameters: Vec::new(),
                modifies: Vec::new(),
            },
            Operation {
                name: "prune",
                parameters: Vec::new(),
                modifies: Vec::new(),
            },
        ],
        body: "invariant Live using v on M::Cell at current { true }".to_owned(),
        initial: json!({"index": {"absent": {}}}),
    };
    let fixture = World::with_population(&model, &[("b", model.initial.clone())], |document| {
        let cell = &mut document["types"][0];
        cell["fields"][0]["presence"] = json!("optional");
        cell["operations"][0]["frame"]["modifies_receiver"] = json!([model.ident("Cell/index")]);
        cell["operations"][1]["frame"]["deletes"] = json!([model.ident("Cell")]);
        document["types"].as_array_mut().unwrap().push(bounded_map(
            &model.ident("Index"),
            BOOLEAN,
            &model.ident("Cell"),
            1,
        ));
    });

    #[derive(Default)]
    struct LinkedMapSink {
        linked: Option<RetainedObservation>,
        deletions: Vec<Vec<String>>,
    }

    impl SuccessorSink for LinkedMapSink {
        type Error = RowKeyExpansionError;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                ExpansionEvent::Disabled { .. } => return Ok(()),
                other => panic!("the checked map and deletion actions are total: {other:?}"),
            };
            if step.operation().node.ends_with("/prune") {
                let mut deletion = Vec::new();
                step.visit_effects(|effect| {
                    let RowUpdate::Remove { object, .. } = effect else {
                        panic!("the prune action only removes objects");
                    };
                    deletion.push(object.object().as_str().to_owned());
                    Ok(())
                })?;
                self.deletions.push(deletion);
            } else if step.receiver().unwrap().object().as_str() == "a" {
                assert!(step.operation().node.ends_with("/bindPeer"));
                let mut links_b = false;
                step.visit_effects(|effect| {
                    if let RowUpdate::Field {
                        value: FieldValue::Present(Value::Map(map)),
                        ..
                    } = effect
                    {
                        links_b = matches!(
                            map.entries(),
                            [(Value::Boolean(false), Value::Reference(reference))]
                                if reference.object().as_str() == "b"
                        );
                    }
                    Ok(())
                })?;
                if links_b {
                    assert!(self.linked.is_none());
                    self.linked = Some(step.retain_observation()?);
                }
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
            let mut scratch = ExpansionScratch::new(&mut []);
            let mut sink = LinkedMapSink::default();
            relation
                .expand(row, &context, eval, &mut scratch, &mut sink)
                .unwrap();
            assert!(sink.deletions.contains(&vec!["b".to_owned()]));
            let linked = sink.linked.unwrap();
            let context = relation
                .retained_context(NativeParentOrdinal(1), &linked)
                .unwrap();
            let mut sink = LinkedMapSink::default();
            relation
                .expand(
                    linked.row().unwrap(),
                    &context,
                    eval,
                    &mut scratch,
                    &mut sink,
                )
                .unwrap();
            sink.deletions.sort();
            assert_eq!(
                sink.deletions,
                [
                    vec![],
                    vec![],
                    vec!["a"],
                    vec!["a"],
                    vec!["a", "b"],
                    vec!["a", "b"]
                ],
                "deleting b alone would leave a dangling reference inside a's map",
            );
        });
    };
    check(fixture.system());
    fixture.with_package_system(check);
}
