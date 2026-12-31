// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use crate::simulation::{
    runtime_contract::{ActionKernel, BorrowedRelationKey},
    sampled::world::{initial, Model, Operation, World, BOOLEAN},
};
use ix_trace_rs::trace;
use serde_json::json;

#[derive(Debug, PartialEq, Eq)]
enum Recorded {
    Disabled(NativeRowOrdinal),
    Enabled {
        ordinal: NativeRowOrdinal,
        operation: String,
        ranks: Vec<NativeRank>,
        choice: NativeRank,
        effects: Vec<(String, i128)>,
        post: Vec<u8>,
        label: Vec<u8>,
        self_loop: bool,
    },
}

struct RecordingSink<'a, 's, 'm> {
    relation: &'a BorrowedRelation<'s, 'm>,
    foreign: BorrowedRelationKey,
    parent: RowRef<'a>,
    context: *const (),
    preflight: bool,
    events: Vec<Recorded>,
}

impl SuccessorSink for RecordingSink<'_, '_, '_> {
    type Error = ExpansionFailure;

    fn preflight_complete(&mut self, eval: &mut EvalContext<'_>) -> Result<(), Self::Error> {
        assert_eq!(self.context, std::ptr::from_ref(eval).cast());
        assert!(!self.preflight);
        self.preflight = true;
        Ok(())
    }

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        assert_eq!(self.context, std::ptr::from_ref(eval).cast());
        assert!(self.preflight);
        let self_loop = matches!(event, ExpansionEvent::EnabledSelfLoop(_));
        let event = match event {
            ExpansionEvent::Disabled { occurrence } => Recorded::Disabled(occurrence.ordinal()),
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                let parent = NativeParentOrdinal(19);
                assert!(step.is_successor_of(self.relation.discovery_key(), self.parent, parent));
                assert!(!step.is_successor_of(self.foreign, self.parent, parent));
                assert!(!step.is_successor_of(
                    self.relation.discovery_key(),
                    self.parent,
                    NativeParentOrdinal(20),
                ));
                let mut effects = Vec::new();
                step.visit_effects(|effect| {
                    let RowUpdate::Field {
                        field,
                        value: FieldValue::Present(Value::Integer(value)),
                        ..
                    } = effect
                    else {
                        panic!("expected integer field writes");
                    };
                    effects.push((field.node.clone(), value.to_i128().unwrap()));
                    Ok(())
                })?;
                Recorded::Enabled {
                    ordinal: step.occurrence().ordinal(),
                    operation: step.operation().node.clone(),
                    ranks: step.argument_ranks().to_vec(),
                    choice: step.choice(),
                    effects,
                    post: self
                        .relation
                        .canonical_key_bytes(step.post_state(), eval)
                        .unwrap(),
                    label: step.encode_transition(eval).unwrap().to_vec(),
                    self_loop,
                }
            }
            other => panic!("unexpected event: {other:?}"),
        };
        self.events.push(event);
        Ok(())
    }
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-13", "FR-1097-AC-9", "FR-120-AC-44")]
fn lowered_action_records_direct_and_full_frames_in_occurrence_order() {
    let package = "test/lowered-frame";
    let digit = format!("ix://{package}/Digit");
    let fixture = World::new(&Model {
        package,
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Digit", 0, 2)],
        fields: vec![("x", digit.clone()), ("y", digit)],
        operations: vec![
            Operation {
                name: "exchange",
                parameters: vec![("active", BOOLEAN.to_owned())],
                modifies: vec!["x", "y"],
            },
            Operation {
                name: "unconstrained",
                parameters: Vec::new(),
                modifies: vec!["x"],
            },
            Operation {
                name: "stay",
                parameters: Vec::new(),
                modifies: Vec::new(),
            },
            Operation {
                name: "stayAgain",
                parameters: Vec::new(),
                modifies: Vec::new(),
            },
        ],
        body: "invariant Live using v on M::Cell at current { self.x = self.x }
            pre Active using v on M::Cell::exchange { active }
            post Swapped using v on M::Cell::exchange {
              (pre(self.x) != 1 or self.x = pre(self.y)) and self.y = pre(self.x)
            }"
        .to_owned(),
        initial: json!({"x": {"integer": "1"}, "y": {"integer": "2"}}),
    });
    let check = |system: ModelSystem<'_>| {
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let mut interpreted = system
                .borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            interpreted.prepare_general_for_test("Live", eval).unwrap();
            let lowered = system
                .borrowed_relation_with_lowered_actions(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let run = |relation: &BorrowedRelation<'_, '_>, foreign, eval: &mut EvalContext<'_>| {
                let row = relation.root().row_view().unwrap();
                let context = relation.context(NativeParentOrdinal(19), row).unwrap();
                let mut sink = RecordingSink {
                    relation,
                    foreign,
                    parent: row,
                    context: std::ptr::from_ref(eval).cast(),
                    preflight: false,
                    events: Vec::new(),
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
                assert!(sink.preflight);
                sink.events
            };
            let reference = run(&interpreted, lowered.discovery_key(), eval);
            let compiled = run(&lowered, interpreted.discovery_key(), eval);
            assert_eq!(compiled, reference);
            assert_eq!(compiled.len(), 7);
            let mut ordinals = Vec::new();
            let mut self_loops = Vec::new();
            let mut full_frame = Vec::new();
            let mut exchanged = false;
            for event in &compiled {
                match event {
                    Recorded::Disabled(ordinal) => ordinals.push(ordinal.0),
                    Recorded::Enabled {
                        ordinal,
                        operation,
                        ranks,
                        choice,
                        effects,
                        post,
                        self_loop,
                        ..
                    } => {
                        ordinals.push(ordinal.0);
                        if *self_loop {
                            self_loops.push(post);
                        }
                        if operation.ends_with("/exchange") {
                            assert!(!exchanged);
                            exchanged = true;
                            assert_eq!(ranks, &[NativeRank::Present(1)]);
                            assert_eq!(*choice, NativeRank::Present(0));
                            assert_eq!(effects.len(), 2);
                            assert!(effects[0].0.ends_with("/x"));
                            assert_eq!(effects[0].1, 2);
                            assert!(effects[1].0.ends_with("/y"));
                            assert_eq!(effects[1].1, 1);
                        }
                        if operation.ends_with("/unconstrained") {
                            assert_eq!(effects.len(), 1);
                            assert!(effects[0].0.ends_with("/x"));
                            full_frame.push(effects[0].1);
                        }
                    }
                }
            }
            assert!(exchanged);
            assert!(ordinals.windows(2).all(|pair| pair[0] < pair[1]));
            assert_eq!(full_frame, [0, 1, 2]);
            assert_eq!(self_loops.len(), 3);
            assert!(self_loops.windows(2).all(|pair| pair[0] == pair[1]));
        });
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
fn lowered_action_creation_and_deletion_keep_optional_sequence_rows() {
    let model = Model {
        package: "test/lowered-membership",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![("history", BOOLEAN.to_owned())],
        operations: vec![
            Operation {
                name: "grow",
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
        initial: json!({"history": {"absent": {}}}),
    };
    let fixture = World::with_population(&model, &[], |document| {
        let cell = &mut document["types"][0];
        cell["fields"][0]["presence"] = json!("optional");
        cell["fields"][0]["multiplicity"] =
            json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
        cell["operations"][0]["frame"]["creates"] = json!([model.ident("Cell")]);
        cell["operations"][1]["frame"]["deletes"] = json!([model.ident("Cell")]);
    })
    .with_universe_keys(&["a", "b"]);

    #[derive(Debug, Eq, PartialEq)]
    enum Effect {
        Create(String),
        Remove(String),
        History(Option<Vec<bool>>),
    }

    struct MembershipSink<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        events: Vec<(NativeRowOrdinal, Vec<u8>, Vec<Effect>)>,
    }

    impl SuccessorSink for MembershipSink<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                other => panic!("all membership choices should be enabled: {other:?}"),
            };
            let mut effects = Vec::new();
            step.visit_effects(|update| {
                effects.push(match update {
                    RowUpdate::Create { object, .. } => {
                        Effect::Create(object.object().as_str().to_owned())
                    }
                    RowUpdate::Remove { object, .. } => {
                        Effect::Remove(object.object().as_str().to_owned())
                    }
                    RowUpdate::Field { value, object, .. } => {
                        assert_eq!(object.object().as_str(), "b");
                        let history = match value {
                            FieldValue::Absent => None,
                            FieldValue::Present(Value::Collection(collection)) => Some(
                                collection
                                    .elements()
                                    .iter()
                                    .map(|member| match member {
                                        Value::Boolean(value) => *value,
                                        _ => panic!("history has only Boolean members"),
                                    })
                                    .collect(),
                            ),
                            _ => panic!("expected an optional history"),
                        };
                        Effect::History(history)
                    }
                });
                Ok(())
            })?;
            self.events.push((
                step.occurrence().ordinal(),
                self.relation
                    .canonical_key_bytes(step.post_state(), eval)
                    .unwrap(),
                effects,
            ));
            Ok(())
        }
    }

    let check = |system: ModelSystem<'_>| {
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let interpreted = system
                .borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let lowered = system
                .borrowed_relation_with_lowered_actions(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let run = |relation: &BorrowedRelation<'_, '_>, eval: &mut EvalContext<'_>| {
                let row = relation.root().row_view().unwrap();
                let context = relation.context(NativeParentOrdinal(0), row).unwrap();
                let mut sink = MembershipSink {
                    relation,
                    events: Vec::new(),
                };
                relation
                    .expand(
                        row,
                        &context,
                        eval,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )
                    .unwrap();
                sink.events
            };
            let compiled = run(&lowered, eval);
            assert_eq!(compiled, run(&interpreted, eval));
            assert_eq!(compiled.len(), 11);
            let effects: Vec<_> = compiled
                .iter()
                .map(|(_, _, effects)| effects.as_slice())
                .collect();
            assert!(effects.contains(&[Effect::Remove("a".to_owned())].as_slice()));
            assert!(effects
                .contains(&[Effect::Create("b".to_owned()), Effect::History(None)].as_slice()));
            assert!(effects.contains(
                &[
                    Effect::Create("b".to_owned()),
                    Effect::History(Some(vec![false, true])),
                ]
                .as_slice()
            ));
        });
    };
    check(fixture.system());
    fixture.with_package_system(check);
}
