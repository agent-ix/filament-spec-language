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

impl Recorded {
    fn edge_key(&self) -> Option<(&[u8], &[u8], NativeRowOrdinal)> {
        match self {
            Self::Disabled(_) => None,
            Self::Enabled {
                ordinal,
                label,
                post,
                ..
            } => Some((label, post, *ordinal)),
        }
    }
}

fn ordered_reference(mut events: Vec<Recorded>) -> Vec<Recorded> {
    events.sort_by(|left, right| left.edge_key().cmp(&right.edge_key()));
    events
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
#[trace("FR-1070-AC-1", "FR-1070-AC-13", "FR-1097-AC-9", "FR-120-AC-29")]
fn lowered_action_records_direct_and_full_frames_with_original_occurrences() {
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
            let interpreted = system
                .interpreted_borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let lowered = system
                .borrowed_relation(&root, "Live", eval)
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
            assert_eq!(compiled, ordered_reference(reference));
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
            ordinals.sort_unstable();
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
#[trace(
    "FR-101-AC-1",
    "FR-1070-AC-1",
    "FR-1070-AC-13",
    "FR-1097-AC-9",
    "FR-120-AC-3"
)]
fn lowered_action_creation_and_deletion_keep_optional_sequence_rows() {
    use crate::simulation::model::NativeExecutionProbe;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Debug, Default)]
    struct Routes([AtomicUsize; 2]);

    impl NativeExecutionProbe for Routes {
        fn preparing(&self) {}
        fn prepared(&self, _: &str, _: u64, _: u64) {}
        fn expanded(&self, _: u64, _: usize) {}
        fn borrowed_operation(&self, compiled: bool) {
            self.0[usize::from(compiled)].fetch_add(1, Ordering::Relaxed);
        }
    }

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

    #[derive(Debug, Eq, PartialEq)]
    struct MembershipEvent {
        transition: Arc<[u8]>,
        post: Vec<u8>,
        ordinal: NativeRowOrdinal,
        operation: DeclarationKey,
        receiver: ObjectReference,
        choice: NativeRank,
        self_loop: bool,
        effects: Vec<Effect>,
    }

    struct MembershipSink<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        parent: RowRef<'a>,
        events: Vec<MembershipEvent>,
    }

    impl SuccessorSink for MembershipSink<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let self_loop = matches!(event, ExpansionEvent::EnabledSelfLoop(_));
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                other => panic!("all membership choices should be enabled: {other:?}"),
            };
            assert!(step.is_successor_of(
                self.relation.discovery_key(),
                self.parent,
                NativeParentOrdinal(0),
            ));
            assert!(step.arguments().is_empty());
            assert!(step.argument_ranks().is_empty());
            assert!(step.result().is_none());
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
            self.events.push(MembershipEvent {
                transition: step.encode_transition(eval).map_err(construction_stop)?,
                post: self
                    .relation
                    .canonical_key_bytes(step.post_state(), eval)
                    .unwrap(),
                ordinal: step.occurrence().ordinal(),
                operation: step.operation().clone(),
                receiver: step.receiver().unwrap().clone(),
                choice: step.choice(),
                self_loop,
                effects,
            });
            Ok(())
        }
    }

    let check = |mut system: ModelSystem<'_>| {
        let routes = Arc::new(Routes::default());
        system.input = system.input.clone().with_native_probe(routes.clone());
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let interpreted = system
                .interpreted_borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let lowered = system
                .borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let run = |relation: &BorrowedRelation<'_, '_>,
                       compiled: bool,
                       eval: &mut EvalContext<'_>| {
                let row = relation.root().row_view().unwrap();
                let context = relation.context(NativeParentOrdinal(0), row).unwrap();
                let mut sink = MembershipSink {
                    relation,
                    parent: row,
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
                let expected = routes.0[usize::from(compiled)].swap(0, Ordering::Relaxed);
                let unexpected = routes.0[usize::from(!compiled)].swap(0, Ordering::Relaxed);
                assert!(expected > 0, "the membership frame did not execute");
                assert_eq!(unexpected, 0, "the wrong membership frame executed");
                sink.events
            };
            let compiled = run(&lowered, true, eval);
            let reference = run(&interpreted, false, eval);
            assert_eq!(compiled, reference);
            assert_eq!(compiled.len(), 11);
            assert!(compiled.windows(2).all(|pair| {
                let [left, right] = pair else { unreachable!() };
                (&left.transition, &left.post, left.ordinal)
                    < (&right.transition, &right.post, right.ordinal)
            }));
            let effects: Vec<_> = compiled
                .iter()
                .map(|event| event.effects.as_slice())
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

fn integer_frame_fixture(bound: i64, post: &str) -> World {
    let package = "test/lowered-integer";
    World::new(&Model {
        package,
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Digit", 0, bound)],
        fields: vec![("x", format!("ix://{package}/Digit"))],
        operations: vec![Operation {
            name: "advance",
            parameters: Vec::new(),
            modifies: vec!["x"],
        }],
        body: format!("invariant Live using v on M::Cell at current {{ true }}\n{post}"),
        initial: json!({"x": {"integer": bound.to_string()}}),
    })
}

#[test]
#[trace("FR-101-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
fn lowered_action_orders_canonical_keys_across_windows_and_selects_a_staged_choice() {
    use fsl_foundation::native_execution_limits::{
        NativeExecutionBudget, NativeExecutionLimitsV1, ResidentLease,
    };
    let package = "test/lowered-edge-order";
    let digit = format!("ix://{package}/Digit");
    let fixture = World::new(&Model {
        package,
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Digit", 0, 300)],
        fields: vec![("x", digit.clone())],
        operations: vec![
            Operation {
                name: "offer",
                parameters: vec![("amount", digit)],
                modifies: Vec::new(),
            },
            Operation {
                name: "write",
                parameters: Vec::new(),
                modifies: vec!["x"],
            },
        ],
        body: "invariant Live using v on M::Cell at current { true }".to_owned(),
        initial: json!({"x": {"integer": "0"}}),
    });

    struct ReplayCheck<'a, 's, 'm> {
        capture: RecordingSink<'a, 's, 'm>,
        context: &'a ObservationContext<'a>,
        replayed: bool,
    }

    struct SelectedBudget<'a> {
        budget: &'a NativeExecutionBudget,
        lease: ResidentLease<'a>,
        prepared: bool,
        seen: bool,
        label: Option<Arc<[u8]>>,
        peak_merge: u64,
    }

    impl SuccessorSink for SelectedBudget<'_> {
        type Error = ExpansionFailure;

        fn resize_producer(&mut self, usage: ResidentUsage) -> Result<(), Self::Error> {
            self.peak_merge = self
                .peak_merge
                .max(u64::try_from(usage.merge_workspace_bytes).unwrap());
            self.lease
                .resize(usage)
                .map_err(|record| ExpansionFailure::Stopped(*record))
        }

        fn with_label_reservation<R>(
            &mut self,
            visit: impl FnOnce(&mut Self, Option<ResidentLease<'_>>) -> R,
        ) -> R {
            let lease = self.budget.reserve(ResidentUsage::default()).unwrap();
            visit(self, Some(lease))
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::Enabled(step) = event else {
                panic!("expected a selected write");
            };
            assert_ne!(step.post_state().bytes(), step.parent.bytes());
            let available = self.lease.available();
            if let Some(label) = &self.label {
                let encoded = step.encode_transition(eval).unwrap();
                let after_label = self.lease.available();
                assert_eq!(&encoded, label);
                assert!(Arc::ptr_eq(
                    &encoded,
                    &step.encode_transition(eval).unwrap()
                ));
                assert!(
                    after_label.merge_workspace_bytes
                        <= available.merge_workspace_bytes - label.len() as u128
                );
            }
            if self.prepared {
                assert_eq!(available.staged_output_slots, 0);
                assert_eq!(available.staged_output_bytes, 0);
            } else {
                assert_eq!(available.candidate_tile_rows, 0);
                assert_eq!(available.candidate_tile_bytes, 0);
            }
            self.seen = true;
            Ok(())
        }
    }

    impl SuccessorSink for ReplayCheck<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn preflight_complete(&mut self, eval: &mut EvalContext<'_>) -> Result<(), Self::Error> {
            self.capture.preflight_complete(eval)
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            self.capture.observe(event.clone(), eval)?;
            let ExpansionEvent::Enabled(step) = event else {
                return Ok(());
            };
            if step.choice() != NativeRank::Present(10)
                || !step.operation().node.ends_with("/write")
            {
                return Ok(());
            }
            assert!(!self.replayed);
            assert!(step.prepared.is_some());
            let relation = self.capture.relation;
            let mut selected = RecordingSink {
                relation,
                foreign: self.capture.foreign,
                parent: self.capture.parent,
                context: std::ptr::from_ref(eval).cast(),
                preflight: false,
                events: Vec::new(),
            };
            let mut scratch = ExpansionScratch::new(&mut []);
            let stale = relation.context(NativeParentOrdinal(19), self.capture.parent)?;
            assert!(relation
                .execute_choice(
                    step.bound_choice(),
                    &stale,
                    eval,
                    &mut scratch,
                    &mut selected
                )
                .is_err());
            assert!(!selected.preflight);
            let summary = relation.execute_choice(
                step.bound_choice(),
                self.context,
                eval,
                &mut scratch,
                &mut selected,
            )?;
            assert!(summary.enabled);
            assert_eq!(summary.candidates, 1);
            let original = step.occurrence().ordinal();
            assert!(original.0 > 0);
            assert!(matches!(
                selected.events.as_slice(),
                [Recorded::Enabled { ordinal, choice: NativeRank::Present(10), .. }]
                    if *ordinal == original
            ));
            assert_eq!(
                selected.events.as_slice(),
                &self.capture.events[self.capture.events.len() - 1..]
            );
            let retained = step.prepared.unwrap().resident_usage();
            let label = step.encode_transition(eval).unwrap();
            for prepared in [false, true] {
                let mut workspace = 1024 * 1024;
                for demand in [true, false] {
                    let limits = NativeExecutionLimitsV1 {
                        candidate_tile_rows: 1,
                        candidate_tile_bytes: step.post_state().bytes().len() as u64,
                        staged_output_slots: 1,
                        staged_output_bytes: retained.staged_output_bytes as u64,
                        merge_workspace_bytes: workspace,
                        ..NativeExecutionLimitsV1::default()
                    };
                    let budget = NativeExecutionBudget::new(limits);
                    let mut sink = SelectedBudget {
                        budget: &budget,
                        lease: budget.reserve(ResidentUsage::default()).unwrap(),
                        prepared,
                        seen: false,
                        label: demand.then(|| label.clone()),
                        peak_merge: 0,
                    };
                    let mut choice = step.bound_choice();
                    if !prepared {
                        choice.prepared = None;
                    }
                    let summary = relation.execute_choice(
                        choice,
                        self.context,
                        eval,
                        &mut scratch,
                        &mut sink,
                    )?;
                    assert!(summary.enabled && sink.seen);
                    workspace = sink.peak_merge;
                }
            }
            self.replayed = true;
            Ok(())
        }
    }

    let system = fixture.system();
    let root = initial(&system);
    crate::simulation::test_route::with_ctx(|eval| {
        let original = system
            .borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap();
        let relation = system
            .borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap();
        let row = relation.root().row_view().unwrap();
        let context = relation.context(NativeParentOrdinal(19), row).unwrap();
        let mut sink = ReplayCheck {
            capture: RecordingSink {
                relation: &relation,
                foreign: original.discovery_key(),
                parent: row,
                context: std::ptr::from_ref(eval).cast(),
                preflight: false,
                events: Vec::new(),
            },
            context: &context,
            replayed: false,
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
        assert!(sink.replayed);
        let events = sink.capture.events;
        assert_eq!(summary.candidates, 602);
        assert_eq!(events.len(), 602);
        assert!(events
            .windows(2)
            .all(|pair| pair[0].edge_key() < pair[1].edge_key()));
        let mut offer_ranks = Vec::new();
        let mut writes = Vec::new();
        let mut duplicate_post = None;
        for event in events {
            let Recorded::Enabled {
                operation,
                ranks,
                effects,
                self_loop,
                post,
                ..
            } = event
            else {
                panic!("each declared rank is enabled");
            };
            if operation.ends_with("/offer") {
                let [NativeRank::Present(rank)] = ranks.as_slice() else {
                    panic!("one bound integer")
                };
                assert!(self_loop);
                assert!(effects.is_empty());
                assert_eq!(
                    duplicate_post
                        .get_or_insert_with(|| post.clone())
                        .as_slice(),
                    post.as_slice(),
                );
                offer_ranks.push(*rank);
            } else {
                assert_eq!(effects.len(), 1);
                writes.push(effects[0].1 as u128);
            }
        }
        let numeric: Vec<_> = (0_u128..=300).collect();
        assert_ne!(offer_ranks, numeric);
        assert_ne!(writes, numeric);
        offer_ranks.sort_unstable();
        writes.sort_unstable();
        assert_eq!(offer_ranks, numeric);
        assert_eq!(writes, numeric);
    });
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn candidate_refusal_precedes_exact_workspace_and_publication() {
    use fsl_foundation::native_execution_limits::{
        NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1, ResidentLease,
        ResidentUsage,
    };
    struct Denied<'a>(ResidentLease<'a>);
    impl SuccessorSink for Denied<'_> {
        type Error = ExpansionFailure;

        fn resize_producer(&mut self, usage: ResidentUsage) -> Result<(), ExpansionFailure> {
            self.0
                .resize(usage)
                .map_err(|record| ExpansionFailure::Stopped(*record))
        }

        fn observe(
            &mut self,
            _: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            panic!("the coordinator refused the first candidate")
        }
    }
    let fixture = integer_frame_fixture(5, "");
    let system = fixture.system();
    let root = initial(&system);
    crate::simulation::test_route::with_ctx(|eval| {
        let relation = system
            .interpreted_borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap();
        let row = relation.root().row_view().unwrap();
        let context = relation.context(NativeParentOrdinal(0), row).unwrap();
        let limits = NativeExecutionLimitsV1 {
            candidate_tile_rows: 0,
            candidate_tile_bytes: 0,
            ..NativeExecutionLimitsV1::default()
        };
        let budget = NativeExecutionBudget::new(limits);
        let mut owner = Denied(budget.reserve(ResidentUsage::default()).unwrap());
        let mut scratch = ExpansionScratch::new(&mut []);
        let before = eval.builder().live();
        let Err(ExpansionFailure::Stopped(record)) =
            relation.expand(row, &context, eval, &mut scratch, &mut owner)
        else {
            panic!("the checked frame must admit its candidate before traversal");
        };
        assert_eq!(
            NativeExecutionLimit::from_stop(&record),
            Some(NativeExecutionLimit::CandidateTileRows)
        );
        assert_eq!(eval.builder().live(), before);
        assert!(relation.entered_delivery().unwrap().staged);
        assert_eq!(relation.completed_delivery(), None);
    });
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn lowered_action_lends_the_first_edge_under_a_small_builder() {
    let fixture = integer_frame_fixture(2_048, "");
    let system = fixture.system();
    let root = initial(&system);
    let relation = crate::simulation::test_route::with_ctx(|eval| {
        system
            .borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap()
    });
    let bounds = crate::simulation::test_route::bounds();
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 256 * 1024);
    let mut eval = EvalContext::route_root_with_owner(&bounds, storage);
    let row = relation.root().row_view().unwrap();
    let context = relation.context(NativeParentOrdinal(11), row).unwrap();

    struct DenyFirst(bool);
    impl SuccessorSink for DenyFirst {
        type Error = crate::simulation::model::RowKeyExpansionError;

        fn preflight_complete(&mut self, _: &mut EvalContext<'_>) -> Result<(), Self::Error> {
            assert!(!self.0);
            self.0 = true;
            Ok(())
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            assert!(self.0);
            let ExpansionEvent::Enabled(step) = event else {
                panic!("{event:?}")
            };
            assert_eq!(step.occurrence().ordinal(), NativeRowOrdinal(0));
            Err(crate::simulation::runtime_contract::RowLayoutError::new(
                crate::simulation::runtime_contract::RowLayoutErrorCode::WrongSchema,
            )
            .into())
        }
    }
    let failure = relation
        .expand(
            row,
            &context,
            &mut eval,
            &mut ExpansionScratch::new(&mut []),
            &mut DenyFirst(false),
        )
        .unwrap_err();
    assert!(
        matches!(
            &failure,
            crate::simulation::model::RowKeyExpansionError::Expansion(
                crate::simulation::model::RowExpansionFailure::Layout(error)
            ) if error.code == crate::simulation::runtime_contract::RowLayoutErrorCode::WrongSchema
        ),
        "the first enabled edge must reach the sink: {failure:?}"
    );
    assert_eq!(relation.completed_delivery(), None);
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn checked_scalar_run_advances_across_pages_without_reentering_the_action() {
    use crate::simulation::model::{ModelCheckInput, NativeExecutionProbe};
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Default, Debug)]
    struct Probe(AtomicUsize);

    impl NativeExecutionProbe for Probe {
        fn preparing(&self) {}
        fn prepared(&self, _: &str, _: u64, _: u64) {}
        fn expanded(&self, _: u64, _: usize) {}
        fn borrowed_operation(&self, _: bool) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    let bound = (2 * super::super::order::WINDOW_EDGES) as i64;
    let fixture = integer_frame_fixture(bound, "");
    let probe = Arc::new(Probe::default());
    let input = ModelCheckInput::source(&fixture.package).with_native_probe(probe.clone());
    let system = fixture.admit_input(input, bound as u64 + 2).unwrap();
    let root = initial(&system);
    let (relation, foreign) = crate::simulation::test_route::with_ctx(|eval| {
        let other = system
            .borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap();
        (
            system
                .borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap(),
            other.discovery_key(),
        )
    });
    let bounds = crate::simulation::test_route::bounds();
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 256 * 1024);
    let mut eval = EvalContext::route_root_with_owner(&bounds, storage);
    let row = relation.root().row_view().unwrap();
    let context = relation.context(NativeParentOrdinal(19), row).unwrap();
    let mut sink = RecordingSink {
        relation: &relation,
        foreign,
        parent: row,
        context: std::ptr::from_ref(&eval).cast(),
        preflight: false,
        events: Vec::new(),
    };
    let summary = relation
        .expand(
            row,
            &context,
            &mut eval,
            &mut ExpansionScratch::new(&mut []),
            &mut sink,
        )
        .unwrap();
    assert!(summary.enabled);
    assert!(!summary.finding);
    assert_eq!(summary.candidates, bound as u64 + 1);
    assert_eq!(probe.0.load(Ordering::Relaxed), 1);
    let mut choices = Vec::new();
    for event in &sink.events {
        let Recorded::Enabled {
            ordinal,
            choice: NativeRank::Present(choice),
            effects,
            ..
        } = event
        else {
            panic!("only the unconditional frame's enabled rows are expected")
        };
        assert_eq!(ordinal.0, *choice);
        assert_eq!(effects[0].1, *choice as i128);
        choices.push(*choice);
    }
    assert!(sink
        .events
        .windows(2)
        .all(|pair| pair[0].edge_key() < pair[1].edge_key()));
    choices.sort_unstable();
    assert_eq!(choices, (0..=bound as u128).collect::<Vec<_>>());
}

#[test]
#[trace("FR-1070-AC-1", "FR-1097-AC-9")]
fn lowered_action_solves_overlapping_disjunctions_at_original_ranks() {
    use crate::simulation::model::{ModelCheckInput, NativeExecutionProbe};
    use std::sync::atomic::{AtomicUsize, Ordering};
    #[derive(Default, Debug)]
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
    let fixture = integer_frame_fixture(
        10,
        "post Ends using v on M::Cell::advance { self.x = 0 or self.x = pre(self.x) or self.x = 0 }",
    );
    let probe = Arc::new(Probe::default());
    let input = ModelCheckInput::source(&fixture.package).with_native_probe(probe.clone());
    let system = fixture.admit_input(input, 20).unwrap();
    let root = initial(&system);
    crate::simulation::test_route::with_ctx(|eval| {
        let interpreted = system
            .interpreted_borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap();
        let lowered = system
            .borrowed_relation(&root, "Live", eval)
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
        let reference = run(&interpreted, lowered.discovery_key(), eval);
        assert_eq!(probe.0.load(Ordering::Relaxed), 0);
        let compiled = run(&lowered, interpreted.discovery_key(), eval);
        assert!(probe.0.load(Ordering::Relaxed) > 0);
        assert_eq!(compiled, ordered_reference(reference));
        assert_eq!(compiled.len(), 11);
        assert!(matches!(
            compiled[9],
            Recorded::Enabled {
                ordinal: NativeRowOrdinal(0),
                ..
            }
        ));
        assert!(compiled[..9].iter().enumerate().all(|(index, event)| {
            matches!(event, Recorded::Disabled(ordinal) if ordinal.0 == (index + 1) as u128)
        }));
        assert!(matches!(
            compiled[10],
            Recorded::Enabled {
                ordinal: NativeRowOrdinal(10),
                self_loop: true,
                ..
            }
        ));
    });
}

#[test]
#[trace("FR-1070-AC-1", "FR-1097-AC-9")]
fn lowered_frame_evaluates_an_unsupported_post_expression_exactly() {
    let fixture = integer_frame_fixture(
        2,
        "post Branch using v on M::Cell::advance { if self.x = 0 then true else false }",
    );
    let check = |system: ModelSystem<'_>| {
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let relation = system
                .borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let reference = system
                .interpreted_borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let row = relation.root().row_view().unwrap();
            let context = relation.context(NativeParentOrdinal(19), row).unwrap();
            let mut sink = RecordingSink {
                relation: &relation,
                foreign: reference.discovery_key(),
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
            let enabled = sink.events.iter().filter_map(Recorded::edge_key).count();
            assert_eq!(enabled, 1);
            assert!(sink.events.iter().any(|event| {
                matches!(event, Recorded::Enabled { effects, .. } if effects.len() == 1 && effects[0].1 == 0)
            }));
        });
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

fn mixed_frame_fixture(invariant: &str) -> World {
    let model = Model {
        package: "test/lowered-mixed",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![
            ("history", BOOLEAN.to_owned()),
            ("peer", "ix://test/lowered-mixed/Cell".to_owned()),
        ],
        operations: vec![Operation {
            name: "refresh",
            parameters: Vec::new(),
            modifies: vec!["history"],
        }],
        body: format!(
            "invariant Live using v on M::Cell at current {{ {invariant} }}\n\
             post Accepted using v on M::Cell::refresh {{ result }}"
        ),
        initial: json!({"history": {"absent": {}},
            "peer": {"reference": {"population": "ix://test/lowered-mixed/cells", "key": "a"}}}),
    };
    World::with_population(&model, &[], |document| {
        let cell = &mut document["types"][0];
        cell["fields"][0]["presence"] = json!("optional");
        cell["fields"][0]["multiplicity"] =
            json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
        cell["operations"][0]["returns"] = json!({
            "typeRef": BOOLEAN, "nullable": false,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}
        });
    })
    .with_universe_keys(&["a", "b"])
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-13", "FR-1070-AC-14", "FR-1097-AC-9")]
fn lowered_action_lends_a_composite_write_scalar_result_and_reference_custody() {
    use crate::simulation::runtime_contract::RetainedObservation;

    struct Results(Vec<RetainedObservation>);
    impl SuccessorSink for Results {
        type Error = crate::simulation::model::RowKeyExpansionError;
        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                _ => panic!("every history has a satisfying Boolean result: {event:?}"),
            };
            assert_eq!(step.result(), Some(ValueRef::Bool(true)));
            assert!(step.arguments().is_empty());
            let mut writes = 0;
            step.visit_effects(|update| {
                let RowUpdate::Field { field, .. } = update else {
                    panic!("one fixed-object write")
                };
                assert!(field.node.ends_with("/history"));
                writes += 1;
                Ok(())
            })?;
            assert_eq!(writes, 1);
            self.0.push(step.retain_observation()?);
            Ok(())
        }
    }

    let fixture = mixed_frame_fixture("true");
    let check = |system: ModelSystem<'_>| {
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let relation = system
                .borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let mut sink = Results(Vec::new());
            let admitted = relation
                .with_admitted_root(&root, eval, |root, _| Ok(root.retain_observation()?))
                .unwrap();
            let context = relation
                .retained_context(NativeParentOrdinal(0), &admitted)
                .unwrap();
            relation
                .expand(
                    admitted.row().unwrap(),
                    &context,
                    eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut sink,
                )
                .unwrap();
            assert_eq!(sink.0.len(), 8);
            let (population, objects) = root.state().populations.iter().next().unwrap();
            let object = &objects["a"];
            let fields = system
                .reference_model()
                .fields_shared(&object.type_identity, eval.bounds(), eval.builder())
                .unwrap()
                .unwrap();
            let field = fields.iter().find(|field| field.name == "peer").unwrap();
            let identity = system.reference_model().field_identity(field).unwrap();
            let before = context.parent_origins.unwrap();
            let node = before
                .population_node_with_work(population, &mut |_| {
                    Ok::<_, std::convert::Infallible>(())
                })
                .unwrap()
                .unwrap();
            assert!(before
                .field_reference_origins(node, "a", &identity)
                .unwrap()
                .population()
                .is_some());
            for (index, child) in sink.0.iter().enumerate() {
                let next = relation
                    .retained_context(NativeParentOrdinal(index as u128 + 1), child)
                    .unwrap();
                let after = next.parent_origins.unwrap();
                assert!(after.shares_storage_with(before));
                assert_eq!(
                    after
                        .field_reference_origins(node, "a", &identity)
                        .unwrap()
                        .population(),
                    before
                        .field_reference_origins(node, "a", &identity)
                        .unwrap()
                        .population(),
                );
            }
        });
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn a_mixed_layout_preserves_the_undefined_invariant_on_an_absent_literal() {
    use crate::simulation::model::ModelFinding;
    use filament_semantic_value::catalog::UndefinedReason;

    let fixture = mixed_frame_fixture("self = M::Cell#\"b\"");
    let check = |system: ModelSystem<'_>| {
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let relation = system
                .borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let finding = relation
                .with_admitted_root(&root, eval, |loan, eval| {
                    Ok(loan.first_finding("Live", eval)?)
                })
                .unwrap();
            assert!(matches!(
                finding,
                Some(ModelFinding::InvariantUndetermined { clause, evaluation, .. })
                    if clause == "Live"
                        && matches!(
                            evaluation.as_ref(),
                            ClauseOutcome::FamilyUndefined(UndefinedReason::AbsentKey)
                        )
            ));
        });
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

#[test]
#[trace("FR-1070-AC-1", "FR-1070-AC-13", "FR-1097-AC-9")]
fn lowered_action_lends_optional_reference_and_keeps_its_payload_origin() {
    use crate::simulation::NativeValueDomain;
    use filament_semantic_value::admission::PathStep;
    use fsl_semantics::model::observation::Observation;

    let model = Model {
        package: "test/lowered-option",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![("marker", BOOLEAN.to_owned())],
        operations: vec![
            Operation {
                name: "advance",
                parameters: vec![("peer", "ix://test/lowered-option/Cell".to_owned())],
                modifies: Vec::new(),
            },
            Operation {
                name: "grow",
                parameters: Vec::new(),
                modifies: Vec::new(),
            },
        ],
        body: "invariant Live using v on M::Cell at current { true }".to_owned(),
        initial: json!({"marker": {"boolean": true}}),
    };
    let fixture = World::with_population(&model, &[], |document| {
        let cell = &mut document["types"][0];
        cell["operations"][0]["params"][0]["presence"] = json!("optional");
        cell["operations"][0]["params"][0]["nullable"] = json!(true);
        cell["operations"][1]["frame"]["creates"] = json!([model.ident("Cell")]);
    })
    .with_universe_keys(&["a", "b"]);

    struct OptionalSink<'a> {
        parent: &'a Observation,
        types: &'a TypeEnvironment,
        arguments: Vec<Option<String>>,
        labels: Vec<Arc<[u8]>>,
    }

    impl SuccessorSink for OptionalSink<'_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                other => panic!("these actions have no refusing contracts: {other:?}"),
            };
            if !step.operation().node.ends_with("/advance") {
                return Ok(());
            }
            let [(name, exact)] = step.exact_arguments else {
                panic!("one exact optional argument");
            };
            let Value::Option(option) = exact else {
                panic!("the producer must retain the option wrapper");
            };
            assert_eq!(name, "peer");
            assert_eq!(
                step.arguments(),
                &[ValueRef::Optional {
                    has_value: option.payload().is_some(),
                }]
            );
            let origins = super::super::super::origins::value_origins(
                self.parent,
                self.parent,
                step.exact_arguments,
                None,
                self.types,
                eval,
            )?;
            let reference = match option.payload() {
                None => {
                    assert!(origins.parameters.is_empty());
                    None
                }
                Some(Value::Reference(reference)) => {
                    let population = self.parent.populations.keys().next().unwrap();
                    let selected = self.parent.environment.population_node(population);
                    assert!(selected.is_some());
                    assert_eq!(
                        origins.parameters["peer"].population_at_path(&[PathStep::OptionValue]),
                        selected,
                    );
                    Some(reference.object().as_str().to_owned())
                }
                Some(_) => panic!("the option payload must retain its reference type"),
            };
            self.arguments.push(reference);
            self.labels
                .push(step.encode_transition(eval).map_err(construction_stop)?);
            Ok(())
        }
    }

    let check = |system: ModelSystem<'_>| {
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let ir = system
                .native_model_ir(eval, &mut || Ok::<(), ExpansionFailure>(()))
                .unwrap()
                .unwrap();
            let action = ir
                .operations
                .iter()
                .find(|operation| operation.declaration.node.ends_with("/advance"))
                .unwrap();
            let NativeValueDomain::Optional { inner, .. } = &action.parameters[0].domain else {
                panic!("the existing native profile must admit the optional argument");
            };
            let NativeValueDomain::Reference { identities, .. } = &**inner else {
                panic!("the existing native profile must retain the reference domain");
            };
            assert!(identities
                .iter()
                .any(|identity| identity.reference.object().as_str() == "b"));

            let relation = system
                .borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let row = relation.root().row_view().unwrap();
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            let observation =
                crate::simulation::model::origin_custody_tests::observe(&system, &root);
            let mut sink = OptionalSink {
                types: system.types,
                parent: &observation,
                arguments: Vec::new(),
                labels: Vec::new(),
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
            sink.arguments.sort_unstable();
            assert_eq!(sink.arguments, [None, Some("a".to_owned())]);
            assert!(sink.labels[0] < sink.labels[1]);
        });
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn checked_frame_pages_preserve_conditional_results_across_bindings() {
    use crate::simulation::model::{ModelCheckInput, NativeExecutionProbe};
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Default, Debug)]
    struct Probe(AtomicUsize);

    impl NativeExecutionProbe for Probe {
        fn preparing(&self) {}
        fn prepared(&self, _: &str, _: u64, _: u64) {}
        fn expanded(&self, _: u64, _: usize) {}
        fn borrowed_operation(&self, _: bool) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    let bound = (2 * super::super::order::WINDOW_EDGES) as i64;
    let model = Model {
        package: "test/checked-pages-results",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Digit", 0, bound)],
        fields: vec![
            ("x", "ix://test/checked-pages-results/Digit".to_owned()),
            ("ready", BOOLEAN.to_owned()),
        ],
        operations: vec![
            Operation {
                name: "offer",
                parameters: Vec::new(),
                modifies: Vec::new(),
            },
            Operation {
                name: "write",
                parameters: Vec::new(),
                modifies: vec!["x", "ready"],
            },
        ],
        body: concat!(
            "invariant Live using v on M::Cell at current { true }\n",
            "post Pick using v on M::Cell::write { ",
            "self.ready = pre(self.ready) and (if self.x = 0 then not result else result) }",
        )
        .to_owned(),
        initial: json!({"x": {"integer": bound.to_string()}, "ready": {"boolean": false}}),
    };
    let fixture = World::with_queries(&model, &[("write", BOOLEAN)]);

    struct Sink<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        keys: Vec<(Vec<u8>, Vec<u8>, u128)>,
        writes: Vec<i128>,
        offers: usize,
    }

    impl SuccessorSink for Sink<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observes_disabled(&self) -> bool {
            false
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                other => panic!("total clauses yield only accepted rows here: {other:?}"),
            };
            self.keys.push((
                step.encode_transition(eval).unwrap().to_vec(),
                self.relation
                    .canonical_key_bytes(step.post_state(), eval)
                    .unwrap(),
                step.occurrence().ordinal().0,
            ));
            if step.operation().node.ends_with("/offer") {
                assert!(step.result().is_none());
                self.offers += 1;
                return Ok(());
            }
            assert!(step.operation().node.ends_with("/write"));
            let mut value = None;
            let mut writes = 0;
            step.visit_effects(|write| {
                let RowUpdate::Field {
                    value: FieldValue::Present(payload),
                    ..
                } = write
                else {
                    panic!("unexpected checked frame effect");
                };
                match payload {
                    Value::Integer(integer) => value = Some(integer.to_i128().unwrap()),
                    Value::Boolean(ready) => assert!(!ready),
                    _ => panic!("unexpected frame payload"),
                }
                writes += 1;
                Ok(())
            })?;
            assert_eq!(writes, 2);
            let value = value.unwrap();
            assert_eq!(step.result(), Some(ValueRef::Bool(value != 0)));
            self.writes.push(value);
            Ok(())
        }
    }

    let probe = Arc::new(Probe::default());
    let input = ModelCheckInput::source(&fixture.package).with_native_probe(probe.clone());
    let system = fixture.admit_input(input, 10_000).unwrap();
    let root = initial(&system);
    let relation = crate::simulation::test_route::with_ctx(|eval| {
        system
            .borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap()
    });
    let bounds = crate::simulation::test_route::bounds();
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 256 * 1024);
    let mut eval = EvalContext::route_root_with_owner(&bounds, storage);
    let row = relation.root().row_view().unwrap();
    let context = relation.context(NativeParentOrdinal(19), row).unwrap();
    let mut sink = Sink {
        relation: &relation,
        keys: Vec::new(),
        writes: Vec::new(),
        offers: 0,
    };
    relation
        .expand(
            row,
            &context,
            &mut eval,
            &mut ExpansionScratch::new(&mut []),
            &mut sink,
        )
        .unwrap();
    assert_eq!(probe.0.load(Ordering::Relaxed), 2);
    assert_eq!(sink.offers, 1);
    assert_eq!(sink.keys.len(), bound as usize + 2);
    assert!(sink.keys.windows(2).all(|keys| keys[0] < keys[1]));
    sink.writes.sort_unstable();
    assert_eq!(sink.writes, (0..=i128::from(bound)).collect::<Vec<_>>());
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn checked_composite_pages_keep_equal_reference_write_origins() {
    use crate::simulation::model::RowKeyExpansionError;

    let model = Model {
        package: "test/checked-composite-pages",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Digit", 0, 64)],
        fields: vec![
            ("x", "ix://test/checked-composite-pages/Digit".to_owned()),
            ("history", BOOLEAN.to_owned()),
            ("peer", "ix://test/checked-composite-pages/Cell".to_owned()),
        ],
        operations: vec![Operation {
            name: "assign",
            parameters: Vec::new(),
            modifies: vec!["x", "history", "peer"],
        }],
        body: "invariant Live using v on M::Cell at current { true }".to_owned(),
        initial: json!({
            "x": {"integer": "0"}, "history": {"absent": {}},
            "peer": {"reference": {"population": "ix://test/checked-composite-pages/cells", "key": "a"}},
        }),
    };
    let fixture = World::with_population(&model, &[], |document| {
        let fields = fixture_object(document, &model)["fields"]
            .as_array_mut()
            .unwrap();
        let history = fields
            .iter_mut()
            .find(|field| field["name"] == "history")
            .unwrap();
        history["presence"] = json!("optional");
        history["multiplicity"] = json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
    });

    struct Sink<F>(F);

    impl<F> SuccessorSink for Sink<F>
    where
        F: FnMut(StepRef<'_>, &mut EvalContext<'_>) -> Result<(), RowKeyExpansionError>,
    {
        type Error = RowKeyExpansionError;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                other => panic!("the fixed frame has only enabled edges: {other:?}"),
            };
            (self.0)(step, eval)
        }
    }

    let system = fixture.system();
    let root = initial(&system);
    let relation = crate::simulation::test_route::with_ctx(|eval| {
        system
            .borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap()
    });
    let bounds = crate::simulation::test_route::bounds();
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 256 * 1024);
    let mut eval = EvalContext::route_root_with_owner(&bounds, storage);
    let admitted = relation
        .with_admitted_root(&root, &mut eval, |root, _| Ok(root.retain_observation()?))
        .unwrap();
    let row = admitted.row().unwrap();
    let context = relation
        .retained_context(NativeParentOrdinal(0), &admitted)
        .unwrap();
    let (population, objects) = root.state().populations.iter().next().unwrap();
    let fields = system
        .reference_model()
        .fields_shared(&objects["a"].type_identity, eval.bounds(), eval.builder())
        .unwrap()
        .unwrap();
    let peer = fields.iter().find(|field| field.name == "peer").unwrap();
    let peer = system.reference_model().field_identity(peer).unwrap();
    let before = context.parent_origins.unwrap();
    let population_node = before
        .population_node_with_work(population, &mut |_| Ok::<_, std::convert::Infallible>(()))
        .unwrap()
        .unwrap();
    assert!(before
        .field_reference_origins(population_node, "a", &peer)
        .unwrap()
        .population()
        .is_some());
    let mut keys = Vec::new();
    let mut ordinals = Vec::new();
    let mut first_origins = None;
    let mut sink = Sink(|step: StepRef<'_>, eval: &mut EvalContext<'_>| {
        let after = step.origins.unwrap();
        assert!(!after.shares_storage_with(before));
        let first = first_origins.get_or_insert_with(|| after.clone());
        assert!(after.shares_storage_with(first));
        assert!(after
            .field_reference_origins(population_node, "a", &peer)
            .is_some_and(|origin| origin.is_empty()));
        let mut writes = 0;
        step.visit_effects(|effect| {
            let RowUpdate::Field { field, value, .. } = effect else {
                panic!("the frame has only field writes");
            };
            if field.node.ends_with("/peer") {
                let FieldValue::Present(Value::Reference(reference)) = value else {
                    panic!("the peer write retains its exact reference");
                };
                assert_eq!(reference.object().as_str(), "a");
            }
            writes += 1;
            Ok(())
        })?;
        assert_eq!(writes, 3);
        keys.push(relation.canonical_key_bytes(step.post_state(), eval)?);
        ordinals.push(step.occurrence().ordinal().0);
        Ok(())
    });
    let summary = relation
        .expand(
            row,
            &context,
            &mut eval,
            &mut ExpansionScratch::new(&mut []),
            &mut sink,
        )
        .unwrap();
    assert_eq!(summary.candidates, 520);
    assert_eq!(keys.len(), 520);
    assert!(keys.windows(2).all(|pair| pair[0] < pair[1]));
    ordinals.sort_unstable();
    assert_eq!(ordinals, (0..520).collect::<Vec<_>>());
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn checked_membership_pages_keep_absolute_choice_and_remove_effect() {
    use crate::simulation::model::{ModelCheckInput, NativeExecutionProbe};
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Default, Debug)]
    struct Probe(AtomicUsize);

    impl NativeExecutionProbe for Probe {
        fn preparing(&self) {}
        fn prepared(&self, _: &str, _: u64, _: u64) {}
        fn expanded(&self, _: u64, _: usize) {}
        fn borrowed_operation(&self, _: bool) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }

    let bound = (2 * super::super::order::WINDOW_EDGES) as i64;
    let model = Model {
        package: "test/checked-membership-pages",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Digit", 0, bound)],
        fields: vec![("x", "ix://test/checked-membership-pages/Digit".to_owned())],
        operations: vec![Operation {
            name: "advance",
            parameters: Vec::new(),
            modifies: vec!["x"],
        }],
        body: "invariant Live using v on M::Cell at current { true }".to_owned(),
        initial: json!({"x": {"integer": "0"}}),
    };
    let fixture = World::with_population(&model, &[], |document| {
        fixture_object(document, &model)["operations"][0]["frame"]["deletes"] =
            json!([model.ident("Cell")]);
    });

    struct Sink<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        keys: Vec<Vec<u8>>,
        writes: Vec<u128>,
        removed: Option<u128>,
    }

    impl SuccessorSink for Sink<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                other => panic!("the unconditional membership frame is enabled: {other:?}"),
            };
            let ordinal = step.occurrence().ordinal().0;
            assert_eq!(step.choice(), NativeRank::Present(ordinal));
            self.keys.push(
                self.relation
                    .canonical_key_bytes(step.post_state(), eval)
                    .unwrap(),
            );
            let mut count = 0;
            step.visit_effects(|effect| {
                match effect {
                    RowUpdate::Remove { object, .. } => {
                        assert_eq!(object.object().as_str(), "a");
                        assert!(self.removed.replace(ordinal).is_none());
                    }
                    RowUpdate::Field {
                        value: FieldValue::Present(Value::Integer(value)),
                        ..
                    } => {
                        assert_eq!(value.to_i128(), Some(ordinal as i128));
                        self.writes.push(ordinal);
                    }
                    _ => panic!("expected either a checked removal or one integer write"),
                }
                count += 1;
                Ok(())
            })?;
            assert_eq!(count, 1);
            Ok(())
        }
    }

    let probe = Arc::new(Probe::default());
    let input = ModelCheckInput::source(&fixture.package).with_native_probe(probe.clone());
    let system = fixture.admit_input(input, 10_000).unwrap();
    let root = initial(&system);
    let relation = crate::simulation::test_route::with_ctx(|eval| {
        system
            .borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap()
    });
    let bounds = crate::simulation::test_route::bounds();
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 256 * 1024);
    let mut eval = EvalContext::route_root_with_owner(&bounds, storage);
    let row = relation.root().row_view().unwrap();
    let context = relation.context(NativeParentOrdinal(19), row).unwrap();
    let mut sink = Sink {
        relation: &relation,
        keys: Vec::new(),
        writes: Vec::new(),
        removed: None,
    };
    let summary = relation
        .expand(
            row,
            &context,
            &mut eval,
            &mut ExpansionScratch::new(&mut []),
            &mut sink,
        )
        .unwrap();
    assert_eq!(summary.candidates, bound as u64 + 2);
    assert_eq!(probe.0.load(Ordering::Relaxed), 1);
    assert_eq!(sink.removed, Some(bound as u128 + 1));
    assert_eq!(sink.keys.len(), bound as usize + 2);
    assert!(sink.keys.windows(2).all(|keys| keys[0] < keys[1]));
    sink.writes.sort_unstable();
    assert_eq!(sink.writes, (0..=bound as u128).collect::<Vec<_>>());
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn checked_pages_reopen_the_selected_reference_result_rank() {
    use fsl_foundation::native_execution_limits::{
        NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1, ResidentLease,
    };
    let bound = super::super::order::WINDOW_EDGES as i64;
    let model = Model {
        package: "test/checked-result-rank",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Digit", 0, bound)],
        fields: vec![("x", "ix://test/checked-result-rank/Digit".to_owned())],
        operations: vec![Operation {
            name: "assign",
            parameters: Vec::new(),
            modifies: Vec::new(),
        }],
        body: concat!(
            "invariant Live using v on M::Cell at current { true }\n",
            "post Pick using v on M::Cell::assign { result = M::Cell#\"b\" }",
        )
        .to_owned(),
        initial: json!({"x": {"integer": "0"}}),
    };
    let fixture = World::with_population(&model, &[("b", model.initial.clone())], |document| {
        let assign = &mut fixture_object(document, &model)["operations"][0];
        assign["frame"]["modifies_receiver"] = json!([model.ident("Cell/x")]);
        assign["returns"] = json!({
            "typeRef": model.ident("Cell"), "nullable": false,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}
        });
    });

    struct Sink<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        records: Vec<(Vec<u8>, Vec<u8>, u128)>,
    }

    impl SuccessorSink for Sink<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                other => panic!("one live result always satisfies the postcondition: {other:?}"),
            };
            let Some(Value::Reference(result)) = step.exact_result else {
                panic!("the prepared result must be the selected reference");
            };
            assert_eq!(result.object().as_str(), "b");
            let NativeRank::Present(choice) = step.choice() else {
                panic!("the original frame choice must be present");
            };
            let ordinal = step.occurrence().ordinal().0;
            assert_eq!(choice, ordinal % self.relation.general.frame_stride);
            self.records.push((
                step.encode_transition(eval).unwrap().to_vec(),
                self.relation
                    .canonical_key_bytes(step.post_state(), eval)
                    .unwrap(),
                ordinal,
            ));
            Ok(())
        }
    }

    let system = fixture.system();
    let root = initial(&system);
    let relation = crate::simulation::test_route::with_ctx(|eval| {
        system
            .interpreted_borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap()
    });
    let bounds = crate::simulation::test_route::bounds();
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 256 * 1024);
    let mut eval = EvalContext::route_root_with_owner(&bounds, storage);
    let row = relation.root().row_view().unwrap();
    let context = relation.context(NativeParentOrdinal(19), row).unwrap();

    struct LoanBudget<'a> {
        lease: ResidentLease<'a>,
        peak: u128,
    }
    impl SuccessorSink for LoanBudget<'_> {
        type Error = ExpansionFailure;

        fn resize_producer(&mut self, usage: ResidentUsage) -> Result<(), Self::Error> {
            self.peak = self.peak.max(usage.merge_workspace_bytes);
            self.lease
                .resize(usage)
                .map_err(|stop| ExpansionFailure::Stopped(*stop))
        }

        fn observe(
            &mut self,
            _: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            panic!("the low-level loan test publishes through its callback")
        }
    }

    let action = relation.general.actions.last().unwrap();
    let retained_result = Value::Reference(action.receiver.clone());
    let mut budgeted_loan = |limit: u64, accepted: bool| {
        let limits = NativeExecutionLimitsV1 {
            merge_workspace_bytes: limit,
            ..NativeExecutionLimitsV1::default()
        };
        let budget = NativeExecutionBudget::new(limits);
        let base = ResidentUsage::default();
        let mut sink = LoanBudget {
            lease: budget.reserve(base).unwrap(),
            peak: 0,
        };
        let mut visited = false;
        let before = eval.builder().live();
        let result = with_step_loans(
            &relation.layout,
            relation.system.types,
            action,
            action.bindings.start,
            &[],
            Some(&retained_result),
            std::iter::empty(),
            0,
            base,
            &mut eval,
            &mut sink,
            |_, result, _, _, _, _| {
                assert!(matches!(result, Some(ValueRef::Reference(_))));
                visited = true;
                Ok(())
            },
        );
        if accepted {
            result.unwrap();
        } else {
            let Err(ExpansionFailure::Stopped(record)) = result else {
                panic!("expected the typed limit for reference loan workspace");
            };
            assert_eq!(
                NativeExecutionLimit::from_stop(&record),
                Some(NativeExecutionLimit::MergeWorkspaceBytes)
            );
        }
        assert_eq!(visited, accepted);
        assert_eq!(
            sink.lease.available().merge_workspace_bytes,
            u128::from(limit)
        );
        assert_eq!(eval.builder().live(), before);
        u64::try_from(sink.peak).unwrap()
    };
    let exact = budgeted_loan(64 * 1024, true);
    budgeted_loan(exact - 1, false);
    budgeted_loan(exact, true);

    let mut sink = Sink {
        relation: &relation,
        records: Vec::new(),
    };
    let summary = relation
        .expand(
            row,
            &context,
            &mut eval,
            &mut ExpansionScratch::new(&mut []),
            &mut sink,
        )
        .unwrap();
    assert_eq!(summary.candidates, 2 * (bound as u64 + 1));
    assert_eq!(sink.records.len(), 2 * (bound as usize + 1));
    assert!(sink.records.windows(2).all(|pair| pair[0] < pair[1]));
}

#[test]
#[trace("TC-1169", "FR-1070-AC-15", "FR-1097-AC-9")]
fn cold_wide_transition_label_admits_text_and_wire_before_retention() {
    use fsl_foundation::native_execution_limits::{
        NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1,
    };

    let fixture = integer_frame_fixture(5, "");
    let system = fixture.system();
    let initial = initial(&system);
    crate::simulation::test_route::with_ctx(|eval| {
        let relation = system
            .interpreted_borrowed_relation(&initial, "Live", eval)
            .unwrap()
            .unwrap();
        let action = &relation.general.actions[0];
        let narrow = [(
            "argument".to_owned(),
            Value::string("x", eval.bounds(), eval.builder()).unwrap(),
        )];
        let wide = [(
            "argument".to_owned(),
            Value::string(&"x".repeat(16 * 1024), eval.bounds(), eval.builder()).unwrap(),
        )];
        let measure = |arguments: &[(String, Value)], limit, admitted| {
            let label = ActionLabel {
                system: &system,
                action,
                arguments,
            };
            let budget = NativeExecutionBudget::new(NativeExecutionLimitsV1 {
                merge_workspace_bytes: limit,
                ..NativeExecutionLimitsV1::default()
            });
            let mut lease = budget.reserve(ResidentUsage::default()).unwrap();
            let mut usage = ResidentUsage::default();
            let mut peak = 0;
            let mut resize = |next: ResidentUsage| {
                peak = peak.max(next.merge_workspace_bytes);
                lease
                    .resize(next)
                    .map_err(|record| ExpansionFailure::Stopped(*record))
            };
            let mut capacity = StageCapacity {
                usage: &mut usage,
                resize: &mut resize,
            };
            let before = eval.builder().live();
            let result = capacity.with_transient_merge(|capacity| {
                label.funded_identity(eval, capacity).map(|key| {
                    // The funded codec must preserve the existing canonical bytes.
                    assert_eq!(key, label.encode(eval).unwrap());
                })
            });
            if admitted {
                result.unwrap();
            } else {
                let Err(ExpansionFailure::Stopped(record)) = result else {
                    panic!("expected the native merge workspace limit");
                };
                assert_eq!(
                    NativeExecutionLimit::from_stop(&record),
                    Some(NativeExecutionLimit::MergeWorkspaceBytes)
                );
                assert_eq!(eval.builder().live(), before);
            }
            assert_eq!(usage, ResidentUsage::default());
            assert_eq!(lease.available().merge_workspace_bytes, u128::from(limit));
            u64::try_from(peak).unwrap()
        };
        let narrow_peak = measure(&narrow, 16 * 1024 * 1024, true);
        measure(&wide, narrow_peak, false);
        let wide_peak = measure(&wide, 16 * 1024 * 1024, true);
        assert!(wide_peak > narrow_peak);
        measure(&wide, wide_peak - 1, false);
        measure(&wide, wide_peak, true);

        let many = (0..16)
            .map(|_| {
                (
                    "argument".to_owned(),
                    Value::string(&"x".repeat(16 * 1024), eval.bounds(), eval.builder()).unwrap(),
                )
            })
            .collect::<Vec<_>>();
        let transition_peak = |arguments: &[(String, Value)]| {
            let label = ActionLabel {
                system: &system,
                action,
                arguments,
            };
            let mut usage = ResidentUsage::default();
            let mut peak = 0;
            let transition = label
                .funded_transition(
                    eval,
                    &mut StageCapacity {
                        usage: &mut usage,
                        resize: &mut |next| {
                            peak = peak.max(next.merge_workspace_bytes);
                            Ok(())
                        },
                    },
                )
                .unwrap();
            (peak, transition.retained_bytes() as u128)
        };
        let (single_peak, _) = transition_peak(&wide);
        let (many_peak, many_retained) = transition_peak(&many);
        assert!(many_peak <= single_peak + many_retained);
    });
}

#[test]
#[trace("TC-1169", "FR-1070-AC-15", "FR-1097-AC-9")]
fn cold_wide_staged_finding_admits_label_before_publication() {
    use crate::simulation::model::ModelFinding;
    use fsl_foundation::native_execution_limits::{
        NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1, ResidentLease,
    };

    struct Findings<'a> {
        lease: ResidentLease<'a>,
        peak: u128,
        count: usize,
    }

    impl SuccessorSink for Findings<'_> {
        type Error = ExpansionFailure;

        fn resize_producer(&mut self, usage: ResidentUsage) -> Result<(), Self::Error> {
            self.peak = self.peak.max(usage.merge_workspace_bytes);
            self.lease
                .resize(usage)
                .map_err(|stop| ExpansionFailure::Stopped(*stop))
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            if let ExpansionEvent::Finding { finding, .. } = event {
                assert!(matches!(
                    finding,
                    ModelFinding::ContractUndetermined {
                        candidate: Some(_),
                        ..
                    }
                ));
                self.count += 1;
            }
            Ok(())
        }
    }

    let measure = |operation: &'static str, memo: &str, number: &str, limit, admitted| {
        let model = Model {
            package: "test/cold-finding",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![("Digit", 0, 1)],
            fields: vec![
                ("x", "ix://test/cold-finding/Digit".into()),
                ("memo", "ix://filament/native/String".into()),
                ("number", "ix://filament/native/Integer".into()),
            ],
            operations: vec![Operation {
                name: operation,
                parameters: Vec::new(),
                modifies: vec!["x"],
            }],
            body: format!(
                "invariant Live using vc on M::Cell at current {{ true }}\n\
                 post Partial using vc on M::Cell::{operation} {{ remainder(self.x - self.x) = 0 }}\n\
                 function remainder using vc(x: Integer): Integer pure {{ 1 mod x }}"
            ),
            initial: json!({
                "x": {"integer": "0"},
                "memo": {"kind": "string", "text": memo},
                "number": {"integer": number},
            }),
        };
        let fixture = World::with_check_mode(
            &model,
            &[("vc", "filament.value.complete/v1")],
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let system = fixture.system_within(3);
        let root = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let relation = system
                .interpreted_borrowed_relation(&root, "Live", eval)
                .unwrap()
                .unwrap();
            let parent = relation.root().row_view().unwrap();
            let context = relation.context(NativeParentOrdinal(0), parent).unwrap();
            let budget = NativeExecutionBudget::new(NativeExecutionLimitsV1 {
                merge_workspace_bytes: limit,
                ..NativeExecutionLimitsV1::default()
            });
            let mut sink = Findings {
                lease: budget.reserve(ResidentUsage::default()).unwrap(),
                peak: 0,
                count: 0,
            };
            let mut scratch = ExpansionScratch::new(&mut []);
            let result = relation.expand(parent, &context, eval, &mut scratch, &mut sink);
            if admitted {
                assert!(result.unwrap().finding);
                assert_eq!(sink.count, 2);
            } else {
                let Err(ExpansionFailure::Stopped(stop)) = result else {
                    panic!("expected a merge workspace refusal before publication");
                };
                assert_eq!(
                    NativeExecutionLimit::from_stop(&stop),
                    Some(NativeExecutionLimit::MergeWorkspaceBytes)
                );
                assert_eq!(sink.count, 0);
            }
            assert_eq!(
                sink.lease.available().merge_workspace_bytes,
                u128::from(limit) - scratch.frame_arms.inner.resident_bytes()
            );
            u64::try_from(sink.peak).unwrap()
        })
    };
    let wide_operation: &'static str = Box::leak("write".repeat(2048).into_boxed_str());
    let wide_post = "x".repeat(16 * 1024);
    let wide_integer = "9".repeat(16 * 1024);
    let narrow_peak = measure("write", "x", "1", 16 * 1024 * 1024, true);
    for (operation, memo, number) in [
        (wide_operation, "x", "1"),
        ("write", wide_post.as_str(), "1"),
        ("write", "x", wide_integer.as_str()),
    ] {
        measure(operation, memo, number, narrow_peak, false);
        let wide_peak = measure(operation, memo, number, 16 * 1024 * 1024, true);
        measure(operation, memo, number, wide_peak - 1, false);
        measure(operation, memo, number, wide_peak, true);
    }
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn funded_row_key_preserves_wide_numeric_bytes() {
    use fsl_foundation::native_execution_limits::{NativeExecutionBudget, NativeExecutionLimitsV1};

    let integer = format!("-{}", "9".repeat(256));
    let decimals = [
        json!({"kind": "decimal", "coefficient": "1200", "scale": "3"}),
        json!({"kind": "decimal", "coefficient": "0", "scale": "2"}),
        json!({"kind": "decimal", "coefficient": "100", "scale": "0"}),
    ];
    let model = Model {
        package: "test/funded-numeric-key",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![
            ("number", "ix://filament/native/Integer".into()),
            ("ratio", "ix://filament/native/Rational".into()),
            ("trailing", "ix://filament/native/Decimal".into()),
            ("zero", "ix://filament/native/Decimal".into()),
            ("unscaled", "ix://filament/native/Decimal".into()),
            ("ordered", "ix://filament/native/Decimal".into()),
        ],
        operations: Vec::new(),
        body: "invariant Live using v on M::Cell at current { true }".into(),
        initial: json!({
            "number": {"integer": integer},
            "ratio": {"kind": "rational", "numerator": "18446744073709551616", "denominator": "3"},
            "trailing": decimals[0],
            "zero": decimals[1],
            "unscaled": decimals[2],
            "ordered": {"set": decimals},
        }),
    };
    let fixture = World::with_population(&model, &[], |document| {
        let fields = fixture_object(document, &model)["fields"]
            .as_array_mut()
            .expect("fixture fields");
        fields[5]["multiplicity"] =
            json!({"lower": 0, "upper": 3, "ordered": false, "unique": true});
        for field in &mut fields[2..=5] {
            field["decimal"] = json!({"precision": 38, "scale": 3});
        }
    });
    let system = fixture.system();
    let root = initial(&system);
    crate::simulation::test_route::with_ctx(|eval| {
        let relation = system
            .interpreted_borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap();
        let row = relation.root().row_view().unwrap();
        let budget = NativeExecutionBudget::new(NativeExecutionLimitsV1::default());
        let mut lease = budget.reserve(ResidentUsage::default()).unwrap();
        let mut funded = Vec::new();
        relation
            .write_funded_canonical_key(row, eval, &mut lease, &mut funded)
            .unwrap();
        assert_eq!(
            funded,
            system
                .state_key_bytes_with_budget(&root, system.identity_limits(), eval)
                .unwrap()
        );
    });
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn wide_row_key_denies_one_byte_below_peak() {
    use fsl_foundation::native_execution_limits::{
        NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1,
    };

    let fixture = World::new(&Model {
        package: "test/wide-row-key",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: Vec::new(),
        fields: vec![("number", "ix://filament/native/Integer".into())],
        operations: Vec::new(),
        body: "invariant Live using v on M::Cell at current { true }".into(),
        initial: json!({"number": {"integer": format!("-{}", "9".repeat(16 * 1024))}}),
    });
    let system = fixture.system();
    let root = initial(&system);
    crate::simulation::test_route::with_ctx(|eval| {
        let relation = system
            .interpreted_borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap();
        let row = relation.root().row_view().unwrap();
        #[derive(Clone, Copy)]
        enum Path {
            Stage,
            Replay,
            Rank,
            Validate,
        }

        let run = |path, limit, eval: &EvalContext<'_>| {
            let budget = NativeExecutionBudget::new(NativeExecutionLimitsV1 {
                merge_workspace_bytes: limit,
                ..NativeExecutionLimitsV1::default()
            });
            let mut lease = budget.reserve(ResidentUsage::default()).unwrap();
            let mut peak = 0;
            let mut usage = ResidentUsage::default();
            let before = eval.builder().live();
            let result = StageCapacity {
                usage: &mut usage,
                resize: &mut |next| {
                    peak = peak.max(next.merge_workspace_bytes);
                    lease
                        .resize(next)
                        .map_err(|stop| ExpansionFailure::Stopped(*stop))
                },
            }
            .with_transient_merge(|capacity| match path {
                Path::Stage | Path::Replay => {
                    let (key, owner) = funded_post_key(&relation, row, capacity, eval)?;
                    assert_eq!(key.capacity() as u64, owner.bytes());
                    if matches!(path, Path::Stage) {
                        capacity.add(1, u128::from(owner.bytes()))?;
                        drop(key);
                        drop(owner);
                        capacity.release(1, capacity.usage.staged_output_bytes)?;
                    }
                    Ok(())
                }
                Path::Rank => {
                    let mut fragment = [0; 32];
                    fund_key_projection(
                        capacity,
                        |fund| {
                            relation.write_canonical_key_fragment(
                                row,
                                eval,
                                256,
                                &mut fragment,
                                fund,
                            )
                        },
                        super::super::super::canonical::expansion_failure,
                    )?;
                    Ok(())
                }
                Path::Validate => funded_validate_post(&relation, row, capacity, eval),
            });
            assert_eq!(usage, ResidentUsage::default());
            assert_eq!(eval.builder().live(), before);
            assert_eq!(lease.available().merge_workspace_bytes, u128::from(limit));
            (result, u64::try_from(peak).unwrap())
        };
        for path in [Path::Stage, Path::Replay, Path::Rank, Path::Validate] {
            let (result, peak) = run(path, 16 * 1024 * 1024, eval);
            result.unwrap();
            let (result, _) = run(path, peak, eval);
            result.unwrap();
            let (result, _) = run(path, peak - 1, eval);
            let Err(ExpansionFailure::Stopped(stop)) = result else {
                panic!("the projection exceeded its native merge budget");
            };
            assert_eq!(
                NativeExecutionLimit::from_stop(&stop),
                Some(NativeExecutionLimit::MergeWorkspaceBytes)
            );
        }
        let bounds = crate::simulation::test_route::bounds();
        let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1);
        let limited = EvalContext::route_root_with_owner(&bounds, storage);
        let (result, _) = run(Path::Replay, 16 * 1024 * 1024, &limited);
        assert!(reselection::builder_pressure(&result.unwrap_err()));
    });
}

#[test]
#[trace("TC-1169", "FR-1070-AC-15", "FR-1097-AC-9")]
fn residual_candidate_admits_indirect_payload_before_publication() {
    use fsl_foundation::native_execution_limits::{
        NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1, ResidentLease,
    };

    struct Sink<'a> {
        lease: ResidentLease<'a>,
        observed: Vec<usize>,
        peak_request: u128,
    }

    impl SuccessorSink for Sink<'_> {
        type Error = ExpansionFailure;

        fn observes_disabled(&self) -> bool {
            false
        }

        fn producer_room(&self) -> Option<ResidentUsage> {
            Some(self.lease.available())
        }

        fn resize_producer(&mut self, usage: ResidentUsage) -> Result<(), Self::Error> {
            self.peak_request = self.peak_request.max(usage.candidate_tile_bytes);
            self.lease
                .resize(usage)
                .map_err(|record| ExpansionFailure::Stopped(*record))
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::Enabled(step) = event else {
                panic!("expected the checked write as a successor");
            };
            let post = step.post_state();
            self.observed.push(post.payload_at(0).unwrap().len());
            Ok(())
        }
    }

    let run = |value: i64, limit: u64, refusal: Option<NativeExecutionLimit>| {
        let package = "test/residual-candidate-payload";
        let world = World::new(&Model {
            package,
            object: "Cell",
            population: "cells",
            key: "a",
            // A domain of 2^64 values uses an indirect slot in the row schema.
            integers: vec![("Level", i64::MIN, i64::MAX)],
            fields: vec![("value", format!("ix://{package}/Level"))],
            operations: vec![Operation {
                name: "widen",
                parameters: Vec::new(),
                modifies: vec!["value"],
            }],
            body: format!(
                "invariant TypeOK using v on M::Cell at current {{ self.value >= 0 }}
               post Widen using v on M::Cell::widen {{ self.value = {value} }}"
            ),
            initial: json!({"value": {"integer": "0"}}),
        });
        let system = world.system();
        let initial = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let relation = system
                .residual_borrowed_relation(&initial, "TypeOK", eval)
                .unwrap();
            let root = relation.root().row_view().unwrap();
            let context = relation.context(NativeParentOrdinal(0), root).unwrap();
            let fixed_bytes = root.bytes().len() as u64;
            let small_payload = root.payload_at(0).unwrap().len();
            let mut scratch = ExpansionScratch::new(&mut []);
            if value == 1 && limit == 4096 {
                let budget = NativeExecutionBudget::new(NativeExecutionLimitsV1 {
                    merge_workspace_bytes: 0,
                    ..NativeExecutionLimitsV1::default()
                });
                let base = ResidentUsage {
                    candidate_tile_rows: 1,
                    candidate_tile_bytes: u128::from(fixed_bytes),
                    ..ResidentUsage::default()
                };
                let mut lease = budget.reserve(base).unwrap();
                let action = &relation.general.actions[0];
                let receiver_type = system.type_key_of(&action.receiver).unwrap();
                let field = &system.fields.get(receiver_type).unwrap()[0].key;
                let update_value = FieldValue::Present(Value::Integer(1_i64.into()));
                let update = RowUpdate::Field {
                    population: &action.population,
                    object: &action.receiver,
                    field,
                    value: &update_value,
                };
                let before = eval.builder().live();
                let result = checked_write_sequence(
                    &relation.layout,
                    root,
                    std::iter::once(update),
                    1,
                    &mut scratch.successor,
                    eval,
                    |payload, temporary| {
                        lease
                            .resize(ResidentUsage {
                                candidate_tile_bytes: base.candidate_tile_bytes + payload as u128,
                                merge_workspace_bytes: temporary as u128,
                                ..base
                            })
                            .map_err(|record| ExpansionFailure::Stopped(*record))
                    },
                );
                let Err(ExpansionFailure::Stopped(record)) = result else {
                    panic!("the first assembly scratch allocation must require admission");
                };
                assert_eq!(
                    NativeExecutionLimit::from_stop(&record),
                    Some(NativeExecutionLimit::MergeWorkspaceBytes)
                );
                assert_eq!(eval.builder().live(), before);
                assert!(scratch.successor.as_slice().is_empty());
            }
            let mut limits = NativeExecutionLimitsV1 {
                candidate_tile_bytes: limit,
                ..NativeExecutionLimitsV1::default()
            };
            if refusal == Some(NativeExecutionLimit::StagedOutputBytes) {
                limits.staged_output_bytes = 0;
            }
            let budget = NativeExecutionBudget::new(limits);
            let mut sink = Sink {
                lease: budget.reserve(ResidentUsage::default()).unwrap(),
                observed: Vec::new(),
                peak_request: 0,
            };
            let result = relation.expand(root, &context, eval, &mut scratch, &mut sink);
            if refusal.is_none() {
                assert!(result.unwrap().enabled);
                let [actual] = sink.observed[..] else {
                    panic!("expected one successor");
                };
                assert_eq!(actual, small_payload + value.ilog10() as usize);
            } else {
                let Err(ExpansionFailure::Stopped(record)) = result else {
                    panic!("expected a native resident refusal");
                };
                assert_eq!(NativeExecutionLimit::from_stop(&record), refusal);
                assert!(sink.observed.is_empty());
                if refusal == Some(NativeExecutionLimit::CandidateTileBytes) {
                    assert!(sink.peak_request > u128::from(limit));
                }
                assert!(scratch
                    .successor
                    .try_row(relation.layout.row_schema())
                    .is_err());
            }
            assert_eq!(
                sink.lease.available().candidate_tile_bytes,
                u128::from(limit - fixed_bytes)
            );
            u64::try_from(sink.peak_request).unwrap()
        })
    };
    let narrow_peak = run(1, 4096, None);
    assert_eq!(run(1, narrow_peak, None), narrow_peak);
    let wide = 9_000_000_000_000_000_000;
    run(
        wide,
        narrow_peak,
        Some(NativeExecutionLimit::CandidateTileBytes),
    );
    run(wide, 4096, Some(NativeExecutionLimit::StagedOutputBytes));
    assert!(run(wide, 4096, None) > narrow_peak);
}

#[test]
#[trace("FR-1097-AC-9", "FSpec-FR-804-AC-7", "FSpec-FR-804-AC-8")]
fn residual_first_result_uses_checked_order_for_declared_and_inferred_domains() {
    use fsl_foundation::native_execution_limits::{
        NativeExecutionBudget, NativeExecutionLimitsV1, ResidentLease,
    };

    for declared in [false, true] {
        let model = Model {
            package: "test/residual-first-result",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![("Range", 2, 10)],
            fields: vec![("ready", BOOLEAN.to_owned())],
            operations: vec![Operation {
                name: "pick",
                parameters: Vec::new(),
                modifies: Vec::new(),
            }],
            body: "invariant TypeOK using v on M::Cell at current { true }
                   post Pick using v on M::Cell::pick { result = 10 or result = 2 }"
                .to_owned(),
            initial: json!({"ready": {"boolean": true}}),
        };
        let range = model.ident("Range");
        let result_type = if declared {
            range.as_str()
        } else {
            "ix://filament/native/Integer"
        };
        let world = World::with_queries(&model, &[("pick", result_type)]);
        let system = world.system();
        let initial = initial(&system);

        #[derive(Default)]
        struct Values<'a>(Vec<i128>, Option<ResidentLease<'a>>);
        impl SuccessorSink for Values<'_> {
            type Error = ExpansionFailure;
            fn observes_disabled(&self) -> bool {
                false
            }
            fn resize_producer(&mut self, usage: ResidentUsage) -> Result<(), Self::Error> {
                if let Some(lease) = &mut self.1 {
                    lease
                        .resize(usage)
                        .map_err(|stop| ExpansionFailure::Stopped(*stop))?;
                }
                Ok(())
            }
            fn producer_room(&self) -> Option<ResidentUsage> {
                self.1.as_ref().map(ResidentLease::available)
            }
            fn observe(
                &mut self,
                event: ExpansionEvent<'_>,
                _: &mut EvalContext<'_>,
            ) -> Result<(), Self::Error> {
                let (ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step)) = event
                else {
                    panic!("checked results should be defined");
                };
                let Some(Value::Integer(value)) = step.exact_result else {
                    panic!("expected the exact integer result");
                };
                self.0.push(value.to_i128().unwrap());
                Ok(())
            }
        }
        crate::simulation::test_route::with_ctx(|eval| {
            let relation = system
                .residual_borrowed_relation(&initial, "TypeOK", eval)
                .unwrap();
            let root = relation.root().row_view().unwrap();
            let context = relation.context(NativeParentOrdinal(0), root).unwrap();
            let budget = NativeExecutionBudget::new(NativeExecutionLimitsV1 {
                staged_output_slots: 1,
                ..NativeExecutionLimitsV1::default()
            });
            let mut first = Values(
                Vec::new(),
                Some(budget.reserve(ResidentUsage::default()).unwrap()),
            );
            relation
                .expand(
                    root,
                    &context,
                    eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut first,
                )
                .unwrap();
            let mut all = Values::default();
            relation
                .expand_all_results(
                    root,
                    &context,
                    eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut all,
                )
                .unwrap();
            assert_eq!(all.0.len(), 2);
            assert_eq!(first.0, all.0[..1]);
        });
    }
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn bounded_reselection_preserves_non_boolean_result_ranks() {
    const ROWS: u64 = 4096;
    let model = Model {
        package: "test/bounded-integer-result-drain",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Digit", 0, ROWS as i64 - 1), ("Bit", 0, 1)],
        fields: vec![(
            "x",
            "ix://test/bounded-integer-result-drain/Digit".to_owned(),
        )],
        operations: vec![Operation {
            name: "write",
            parameters: Vec::new(),
            modifies: vec!["x"],
        }],
        body: concat!(
            "invariant Live using v on M::Cell at current { true }\n",
            "post Pick using v on M::Cell::write { result = self.x mod 2 }",
        )
        .to_owned(),
        initial: json!({"x": {"integer": "0"}}),
    };
    let fixture = World::with_queries(&model, &[("write", &model.ident("Bit"))]);
    // One invocation, one frame attempt per row, and two integer result attempts per frame.
    let system = fixture.system_within(1 + 3 * ROWS);
    let root = initial(&system);
    let relation = crate::simulation::test_route::with_ctx(|eval| {
        system
            .interpreted_borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap()
    });

    #[derive(Debug, PartialEq, Eq)]
    struct Edge {
        key: Vec<u8>,
        choice: u128,
        value: i128,
        result: i128,
    }

    struct Capture<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        parent: ObservationContext<'a>,
        edges: Vec<Edge>,
    }

    impl SuccessorSink for Capture<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observes_disabled(&self) -> bool {
            false
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                other => panic!("expected a single accepted integer result per row: {other:?}"),
            };
            assert!(step.is_successor_of_context(&self.parent));
            let NativeRank::Present(choice) = step.choice() else {
                panic!("the original frame choice must be present");
            };
            assert_eq!(step.occurrence().ordinal().0, choice);
            let Some(Value::Integer(result)) = step.exact_result else {
                panic!("the selected result must remain an integer");
            };
            assert!(matches!(
                step.result(),
                Some(ValueRef::BoundedInteger { .. })
            ));
            let mut value = None;
            step.visit_effects(|effect| {
                let RowUpdate::Field {
                    value: FieldValue::Present(Value::Integer(write)),
                    ..
                } = effect
                else {
                    panic!("expected one checked integer write");
                };
                assert!(value.replace(write.to_i128().unwrap()).is_none());
                Ok(())
            })?;
            let value = value.unwrap();
            assert_eq!(choice, value as u128);
            let result = result.to_i128().unwrap();
            assert_eq!(result, value % 2);
            self.edges.push(Edge {
                key: self
                    .relation
                    .canonical_key_bytes(step.post_state(), eval)
                    .unwrap(),
                choice,
                value,
                result,
            });
            Ok(())
        }
    }

    let run = |budget| {
        let bounds = crate::simulation::test_route::bounds();
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, budget);
        let mut eval = EvalContext::route_root_with_owner(&bounds, storage);
        let row = relation.root().row_view().unwrap();
        let parent = relation.context(NativeParentOrdinal(19), row).unwrap();
        let mut sink = Capture {
            relation: &relation,
            parent,
            edges: Vec::new(),
        };
        let summary = relation
            .expand(
                row,
                &parent,
                &mut eval,
                &mut ExpansionScratch::new(&mut []),
                &mut sink,
            )
            .unwrap_or_else(|error| {
                panic!("integer result drain with {budget} builder bytes: {error:?}")
            });
        assert_eq!(summary.candidates, ROWS);
        assert!(summary.enabled && !summary.finding);
        assert_eq!(sink.edges.len(), ROWS as usize);
        assert!(sink.edges.windows(2).all(|pair| pair[0].key < pair[1].key));
        sink.edges
    };
    // Every consecutive frame changes the selected integer result. Even a 32-byte
    // descriptor per change exceeds the small budget, which can hold a bounded page.
    assert_eq!(run(96 * 1024), run(1024 * 1024));
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn bounded_reselection_preserves_ordered_findings_and_rejections() {
    use crate::simulation::model::ModelFinding;
    use crate::temporal::UndefinedCause;

    const ROWS: u64 = 128;
    let model = Model {
        package: "test/bounded-finding-drain",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Digit", 0, ROWS as i64 - 1)],
        fields: vec![("x", "ix://test/bounded-finding-drain/Digit".into())],
        operations: vec![Operation {
            name: "write",
            parameters: Vec::new(),
            modifies: vec!["x"],
        }],
        body: concat!(
            "invariant Live using vc on M::Cell at current { true }\n",
            "post Zulu using vc on M::Cell::write { if self.x <= 1 then self.x = 0 ",
            "else remainder(self.x - self.x) = 0 }\n",
            "post Alpha using vc on M::Cell::write { if self.x <= 1 then self.x = 0 ",
            "else remainder(self.x - self.x) = 0 }\n",
            "function remainder using vc(x: Integer): Integer pure { 1 mod x }",
        )
        .into(),
        initial: json!({"x": {"integer": "0"}}),
    };
    let fixture = World::with_check_mode(
        &model,
        &[("vc", "filament.value.complete/v1")],
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let system = fixture.system_within(1 + ROWS);
    let root = initial(&system);
    let relation = crate::simulation::test_route::with_ctx(|eval| {
        system
            .interpreted_borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap()
    });

    #[derive(Debug, PartialEq, Eq)]
    enum Event {
        Finding(Vec<u8>, String, NativeRowOrdinal, UndefinedCause),
        Barrier,
        Disabled(NativeRowOrdinal),
        Undefined(NativeRowOrdinal, UndefinedCause),
        Child(NativeRowOrdinal),
    }

    struct Capture(Vec<Event>);

    impl SuccessorSink for Capture {
        type Error = ExpansionFailure;

        fn preflight_complete(&mut self, _: &mut EvalContext<'_>) -> Result<(), Self::Error> {
            self.0.push(Event::Barrier);
            Ok(())
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let event = match event {
                ExpansionEvent::Finding {
                    occurrence,
                    finding,
                } => {
                    let ModelFinding::ContractUndetermined {
                        candidate: Some(candidate),
                        ..
                    } = finding
                    else {
                        panic!("expected a contract finding on the exact candidate");
                    };
                    let reading = finding.undefined_contract().unwrap();
                    Event::Finding(
                        candidate.as_bytes().to_vec(),
                        reading.clause,
                        occurrence.ordinal(),
                        reading.cause,
                    )
                }
                ExpansionEvent::Disabled { occurrence } => Event::Disabled(occurrence.ordinal()),
                ExpansionEvent::Undefined { occurrence, cause } => {
                    Event::Undefined(occurrence.ordinal(), cause.clone())
                }
                ExpansionEvent::EnabledSelfLoop(step) => Event::Child(step.occurrence().ordinal()),
                other => panic!("unexpected diagnostic drain emission {other:?}"),
            };
            self.0.push(event);
            Ok(())
        }
    }

    let run = |budget| {
        let bounds = crate::simulation::test_route::bounds();
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, budget);
        let mut eval = EvalContext::route_root_with_owner(&bounds, storage);
        let parent = relation.root().row_view().unwrap();
        let context = relation.context(NativeParentOrdinal(19), parent).unwrap();
        let mut sink = Capture(Vec::new());
        let summary = relation
            .expand(
                parent,
                &context,
                &mut eval,
                &mut ExpansionScratch::new(&mut []),
                &mut sink,
            )
            .unwrap_or_else(|error| {
                panic!("diagnostic drain with {budget} builder bytes: {error:?}")
            });
        assert_eq!(summary.candidates, ROWS);
        assert!(summary.finding && summary.enabled);
        sink.0
    };
    // Two full diagnostics and one rejection per undefined rank exceed the tight builder.
    let events = run(32 * 1024);
    assert_eq!(events, run(512 * 1024));
    let (findings, remaining) = events.split_at(2 * (ROWS as usize - 2));
    let (boundary, rejections) = remaining.split_at(2);
    assert_eq!(
        boundary,
        [Event::Barrier, Event::Disabled(NativeRowOrdinal(1))]
    );
    let (child, rejections) = rejections.split_last().unwrap();
    assert_eq!(*child, Event::Child(NativeRowOrdinal(0)));
    assert_eq!(rejections.len(), ROWS as usize - 2);
    for (rank, rejection) in (2..u128::from(ROWS)).zip(rejections) {
        assert!(
            matches!(rejection, Event::Undefined(NativeRowOrdinal(ordinal), _) if *ordinal == rank)
        );
    }
    let mut last = None;
    let mut seen = std::collections::BTreeSet::new();
    for pair in findings.chunks_exact(2) {
        let [Event::Finding(key, alpha, rank, first), Event::Finding(peer, zulu, other_rank, second)] =
            pair
        else {
            panic!("expected two source findings for each rejected rank: {pair:?}");
        };
        assert_eq!((alpha.as_str(), zulu.as_str()), ("Alpha", "Zulu"));
        assert_eq!((key, rank), (peer, other_rank));
        assert!(last.replace(key).is_none_or(|previous| previous < key));
        assert!(seen.insert(*rank));
        assert!((2..u128::from(ROWS)).contains(&rank.0));
        let Event::Undefined(_, rejection) = &rejections[rank.0 as usize - 2] else {
            unreachable!();
        };
        assert!(rejection == first || rejection == second);
    }
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn wide_canonical_keys_drain_at_rank_only_builder_pressure() {
    let model = Model {
        package: "test/wide-order-keys",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Digit", 0, 3)],
        fields: vec![
            ("x", "ix://test/wide-order-keys/Digit".into()),
            ("ready", BOOLEAN.into()),
        ],
        operations: ["first", "second"]
            .into_iter()
            .map(|name| Operation {
                name,
                parameters: Vec::new(),
                modifies: Vec::new(),
            })
            .collect(),
        body: concat!(
            "invariant Live using v on M::Cell at current { true }\n",
            "pre First using v on M::Cell::first { self.ready }\n",
            "pre Second using v on M::Cell::second { self.ready }",
        )
        .into(),
        initial: json!({"x": {"integer": "0"}, "ready": {"boolean": false}}),
    };
    let long_key = "z".repeat(16 * 1024);
    let fixture = World::with_population(
        &model,
        &[(
            &long_key,
            json!({"x": {"integer": "0"}, "ready": {"boolean": true}}),
        )],
        |document| {
            let operations = fixture_object(document, &model)["operations"]
                .as_array_mut()
                .unwrap();
            for operation in operations {
                operation["frame"]["modifies_receiver"] = json!([model.ident("Cell/x")]);
            }
        },
    );
    let system = fixture.system_within(12);
    let root = initial(&system);
    let relation = crate::simulation::test_route::with_ctx(|eval| {
        system
            .interpreted_borrowed_relation(&root, "Live", eval)
            .unwrap()
            .unwrap()
    });

    #[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
    struct Edge {
        transition: Vec<u8>,
        post: Vec<u8>,
        occurrence: NativeRowOrdinal,
        choice: u128,
    }

    struct Capture<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        context: ObservationContext<'a>,
        edges: Vec<Edge>,
    }

    impl SuccessorSink for Capture<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observes_disabled(&self) -> bool {
            false
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                other => panic!("unexpected wide-key edge: {other:?}"),
            };
            assert!(step.is_successor_of_context(&self.context));
            assert!(step.post_state().bytes().len() <= 8);
            let NativeRank::Present(choice) = step.choice() else {
                panic!("the emitted edge must preserve its original rank");
            };
            self.edges.push(Edge {
                transition: step.encode_transition(eval).unwrap().to_vec(),
                post: self
                    .relation
                    .canonical_key_bytes(step.post_state(), eval)
                    .unwrap(),
                occurrence: step.occurrence().ordinal(),
                choice,
            });
            Ok(())
        }
    }

    let run = |budget: usize| {
        let bounds = crate::simulation::test_route::bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            budget as u64,
        );
        let mut eval = EvalContext::route_root_with_owner(&bounds, storage);
        let row = relation.root().row_view().unwrap();
        let context = relation.context(NativeParentOrdinal(19), row).unwrap();
        let mut sink = Capture {
            relation: &relation,
            context,
            edges: Vec::new(),
        };
        let summary = relation
            .expand(
                row,
                &context,
                &mut eval,
                &mut ExpansionScratch::new(&mut []),
                &mut sink,
            )
            .unwrap_or_else(|error| {
                panic!("wide-key drain with {budget} builder bytes: {error:?}")
            });
        assert_eq!(summary.candidates, 10);
        assert!(summary.enabled && !summary.finding);
        assert_eq!(sink.edges.len(), 8);
        assert!(sink.edges.windows(2).all(|pair| pair[0] < pair[1]));
        sink.edges
    };
    let roomy = run(1024 * 1024);
    for group in roomy.chunks_exact(4) {
        assert!(group
            .iter()
            .all(|edge| edge.transition == group[0].transition));
        let mut choices: Vec<_> = group.iter().map(|edge| edge.choice).collect();
        choices.sort_unstable();
        assert_eq!(choices, [0, 1, 2, 3]);
    }
    assert_ne!(roomy[0].transition, roomy[4].transition);
    let (mut min_transition, mut min_post, mut max_key) = (usize::MAX, usize::MAX, 0);
    for edge in &roomy {
        min_transition = min_transition.min(edge.transition.len());
        min_post = min_post.min(edge.post.len());
        max_key = max_key.max(edge.transition.len() + edge.post.len());
    }
    let tight = max_key + 8 * 1024;
    // Both transition groups exceed bulk staging's half-budget. One full key
    // still fits with workspace, but the watermark plus a new post key cannot fit.
    assert!(2 * min_transition > tight / 2);
    assert!(min_transition + 2 * min_post > tight);
    assert_eq!(run(tight), roomy);
}

fn fixture_object<'a>(
    document: &'a mut serde_json::Value,
    model: &Model,
) -> &'a mut serde_json::Value {
    let identity = model.ident(model.object);
    document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|declaration| declaration["identity"] == identity)
        .expect("the fixture contains its checked object declaration")
}
