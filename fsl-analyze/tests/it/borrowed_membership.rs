// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dynamic membership under a fixed checked universe.

use std::collections::{BTreeSet, VecDeque};

use crate::graph_world::{Field, Model, Operation, World};
use crate::route::TestRoot;
use filament_semantic_value::checking::CheckMode;
use fsl_eval::simulation::model::{BorrowedRelation, ModelSystem};
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ActionOccurrence, ExpansionEvent, ExpansionScratch, RowUpdate, SuccessorSink,
};
use fsl_eval::simulation::{ExpansionFailure, NativeParentOrdinal, TransitionSystem};
use ix_trace_rs::trace;
use serde_json::json;

#[derive(Clone, Copy)]
enum Frame {
    WriteSelf,
    Replace,
    DeleteSelf,
    DeleteBase,
    ReplaceWithSubtype,
}

fn world(kind: Frame) -> World {
    world_with_predicate(kind, "self.v = 1")
}

fn world_with_predicate(kind: Frame, predicate: &str) -> World {
    let model = Model {
        package: "test/borrowed-membership",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "v",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "change",
            modifies: if matches!(kind, Frame::WriteSelf) {
                &["v"]
            } else {
                &[]
            },
        }],
    };
    let mut doc: serde_json::Value = serde_json::from_slice(&model.document()).unwrap();
    let frame = &mut doc["types"][1]["operations"][0]["frame"];
    let cell = "ix://test/borrowed-membership/Cell";
    let base = "ix://test/borrowed-membership/Base";
    match kind {
        Frame::WriteSelf => {}
        Frame::DeleteSelf => frame["deletes_receiver"] = json!(true),
        Frame::DeleteBase => {
            frame["deletes"] = json!([base]);
            doc["types"][1]["supertypes"] = json!([base]);
        }
        Frame::Replace | Frame::ReplaceWithSubtype => {
            frame["creates"] = json!([cell]);
            frame["deletes"] = json!([cell]);
        }
    }
    let extra = match kind {
        Frame::ReplaceWithSubtype => Some(("ix://test/borrowed-membership/Derived", json!([cell]))),
        Frame::DeleteBase => Some((base, json!([]))),
        _ => None,
    };
    if let Some((identity, supertypes)) = extra {
        doc["types"].as_array_mut().unwrap().push(json!({
            "identity": identity, "displayName":identity,
            "kind":{"module":model.package,"name":"object_type"},
            "roles":[], "constraints":[], "extensions":[], "unknownPolicy":"reject",
            "origin":{"generated":{"generatorIdentity":identity,"generatorVersion":"1.0.0","inputIdentities":[identity]}},
            "supertypes":supertypes, "fields":[], "operations":[], "relationships":[]
        }));
    }
    World::from_model_document(
        model,
        serde_json::to_vec(&doc).unwrap(),
        "profile m = \"filament.model.complete/v1\";\n",
        &format!("invariant Live using m on M::Cell at current {{ {predicate} }}\n"),
        if matches!(kind, Frame::DeleteSelf | Frame::DeleteBase) {
            &[&[("x", &[("v", 1)]), ("y", &[("v", 1)])]]
        } else {
            &[&[("x", &[("v", 1)])]]
        },
        CheckMode::Linked,
    )
}

#[derive(Debug, PartialEq, Eq)]
struct Edge {
    created: Vec<String>,
    occurrence: ActionOccurrence,
    row: Vec<u8>,
    violations: usize,
}

struct Capture<'a, 's, 'm> {
    relation: &'a BorrowedRelation<'s, 'm>,
    parent: NativeParentOrdinal,
    edges: Vec<Edge>,
}

impl SuccessorSink for Capture<'_, '_, '_> {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        _eval: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        match event {
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                let mut violations = 0;
                self.relation.visit_step_findings(self.parent, step, |_| {
                    violations += 1;
                    Ok(())
                })?;
                assert_eq!(self.relation.holds(step.post_state())?, violations == 0);
                let mut created = Vec::new();
                step.visit_effects(|update| {
                    if let RowUpdate::Create { object, .. } = update {
                        created.push(object.object().as_str().to_owned());
                    }
                    Ok(())
                })?;
                self.edges.push(Edge {
                    created,
                    occurrence: step.occurrence(),
                    row: step.post_state().bytes().to_vec(),
                    violations,
                });
            }
            other => panic!("unexpected membership event {other:?}"),
        }
        Ok(())
    }
}

fn compare(world: &World, expected: (usize, usize)) {
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(world.subject(&["x", "y"]).simulation, &mut ctx).unwrap();
    let start = &system.initial_states(&ctx).unwrap()[0];
    let relation = system
        .borrowed_relation(start, "Live", &mut ctx)
        .unwrap()
        .expect("checked membership");
    let mut queue = VecDeque::from([start.clone()]);
    let mut seen = BTreeSet::new();
    let mut edges = 0;
    let mut scratch = ExpansionScratch::new(&mut []);
    while let Some(state) = queue.pop_front() {
        let packed = system.pack_state(&state, &ctx).unwrap().unwrap();
        if !seen.insert(packed.with_row_bytes(<[u8]>::to_vec).unwrap()) {
            continue;
        }
        assert!(seen.len() <= expected.0);
        let parent = NativeParentOrdinal(seen.len() as u128);
        let mut capture = Capture {
            relation: &relation,
            parent,
            edges: Vec::new(),
        };
        packed
            .with_row_view(|row| {
                let context = relation.context(parent, row).unwrap();
                let mut choices = Vec::new();
                relation
                    .visit_choices(&context, &ctx, |_, choice| {
                        choices.push(choice);
                        Ok(())
                    })
                    .unwrap();
                let summary = relation
                    .expand(row, &context, &mut ctx, &mut scratch, &mut capture)
                    .unwrap();
                assert_eq!(summary.enabled, !choices.is_empty());
                let mut selected = Capture {
                    relation: &relation,
                    parent,
                    edges: Vec::new(),
                };
                for choice in choices {
                    relation
                        .execute_choice(choice, &context, &mut ctx, &mut scratch, &mut selected)
                        .unwrap();
                }
                assert_eq!(capture.edges, selected.edges);
            })
            .unwrap();
        let oracle = system.successors(&state, &mut ctx).unwrap();
        let mut remaining = Vec::new();
        for (transition, child) in oracle.successors {
            let label = system.shared_transition_key(&transition).unwrap();
            let row = system
                .pack_state(&child, &ctx)
                .unwrap()
                .unwrap()
                .with_row_bytes(<[u8]>::to_vec)
                .unwrap();
            remaining.push((label, row, child));
        }
        assert_eq!(remaining.len(), capture.edges.len());
        edges += capture.edges.len();
        for edge in capture.edges {
            let label = relation
                .retained_label(edge.occurrence, parent, &ctx)
                .unwrap();
            let i = remaining
                .iter()
                .position(|(key, row, _)| *key == label.key && *row == edge.row)
                .expect("same receiver and child");
            let (_, _, child) = remaining.swap_remove(i);
            let findings = system.successors(&child, &mut ctx).unwrap().findings;
            assert_eq!(edge.violations, findings.len());
            queue.push_back(child);
        }
    }
    assert_eq!((seen.len(), edges), expected);
}

#[test]
#[trace("FR-120-AC-3", "FR-1097-AC-9")]
fn fixed_sparse_population_enumerates_only_the_live_receiver() {
    compare(&world(Frame::WriteSelf), (2, 4));
}

#[test]
#[trace("FR-1000-AC-4", "FR-120-AC-5", "FR-1097-AC-10")]
fn a_vacant_reference_literal_cannot_be_folded_to_a_distinct_receiver() {
    use filament_semantic_value::catalog::UndefinedReason;
    use fsl_eval::simulation::model::{ClauseOutcome, ModelFinding};

    let source = world_with_predicate(Frame::WriteSelf, r#"self != M::Cell#"y""#);
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(source.subject(&["x", "y"]).simulation, &mut ctx).unwrap();
    let start = &system.initial_states(&ctx).unwrap()[0];
    let oracle = system.successors(start, &mut ctx).unwrap();
    assert!(
        matches!(
            oracle.findings.as_slice(),
            [ModelFinding::InvariantUndetermined { clause, self_object, evaluation, .. }]
                if clause == "Live" && self_object.object().as_str() == "x"
                    && matches!(evaluation.as_ref(), ClauseOutcome::FamilyUndefined(UndefinedReason::AbsentKey))
        ),
        "{:?}",
        oracle.findings
    );
    assert!(system
        .borrowed_relation(start, "Live", &mut ctx)
        .unwrap()
        .is_none());
}

#[test]
#[trace("FR-1097-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
fn fixed_sparse_population_rejects_presence_changes_and_full_population_compilation() {
    use fsl_eval::simulation::model::{
        NativeKernelPreparationMeter, NativeKernelPreparationStopped,
    };
    use fsl_eval::simulation::runtime_contract::RowRef;
    use std::sync::Arc;

    struct NeverCompile;
    impl NativeKernelPreparationMeter for NeverCompile {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            panic!("compiling a sparse receiver set")
        }
        fn retain_code(&mut self, _: u64) -> Result<(), NativeKernelPreparationStopped> {
            panic!("retaining code for a sparse receiver set")
        }
    }
    let source = world(Frame::WriteSelf);
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let mut request = source.subject(&["y", "x"]).simulation;
    request.input = request
        .input
        .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(request, &mut ctx).unwrap();
    let start = &system.initial_states(&ctx).unwrap()[0];
    let mut relation = system
        .borrowed_relation(start, "Live", &mut ctx)
        .unwrap()
        .unwrap();
    assert!(relation.compile(&mut NeverCompile).unwrap().is_none());
    let view = system.packed_layout(&ctx).unwrap().unwrap().view().unwrap();
    let bit = |key: &str| {
        view.objects
            .iter()
            .find(|o| o.key == key)
            .unwrap()
            .presence_bit_offset
    };
    relation
        .root()
        .with_row_view(|row| {
            let parent = NativeParentOrdinal(0);
            assert!(relation.context(parent, row).is_ok());
            // All payloads are canonical zero. Only the occupancy differs,
            // including a swap that preserves the number of objects.
            for members in [&[][..], &["y"][..], &["x", "y"][..]] {
                let mut bytes = vec![0u8; row.bytes().len()];
                for key in members {
                    let pos = bit(key);
                    bytes[pos / 8] |= 1 << (pos % 8);
                }
                let changed = RowRef::try_from_bytes(&bytes, row.schema()).unwrap();
                assert!(relation.context(parent, changed).is_err());
                assert!(relation.holds(changed).is_err());
            }
        })
        .unwrap();
}

#[test]
#[trace("FR-120-AC-3", "FR-1097-AC-9")]
fn creation_uses_predecessor_vacancies_and_initializes_every_field() {
    // Absent, v=0 or v=1 per slot. Four singletons each have six choices.
    // Four pairs have four deletion subsets for each receiver.
    compare(&world(Frame::Replace), (9, 56));
}

#[test]
#[trace("FR-120-AC-3", "FR-1097-AC-9")]
fn deleting_self_never_removes_another_member_or_runs_an_absent_receiver() {
    compare(&world(Frame::DeleteSelf), (4, 8));
}

#[test]
#[trace("FR-120-AC-3", "FR-1097-AC-9")]
fn deletion_grant_names_a_supertype_outside_the_population() {
    // The two receivers can each remove either, both or neither member.
    // Each remaining singleton admits keep and remove.
    compare(&world(Frame::DeleteBase), (4, 12));
}

#[test]
#[trace("FR-120-AC-3", "FR-1097-AC-9")]
fn decline_when_a_legal_subtype_has_no_packed_variant() {
    let source = world(Frame::ReplaceWithSubtype);
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(source.subject(&["x", "y"]).simulation, &mut ctx).unwrap();
    let start = &system.initial_states(&ctx).unwrap()[0];
    // Keep/delete x times absent, Base(0/1), Derived(0/1) for y.
    assert_eq!(
        system.successors(start, &mut ctx).unwrap().successors.len(),
        10
    );
    assert!(system
        .borrowed_relation(start, "Live", &mut ctx)
        .unwrap()
        .is_none());
}

#[test]
#[trace("FR-120-AC-3", "FR-1097-AC-9")]
fn creation_digits_use_the_supplied_universe_order() {
    let source = world(Frame::Replace);
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(source.subject(&["x", "z", "a"]).simulation, &mut ctx).unwrap();
    let start = &system.initial_states(&ctx).unwrap()[0];
    let relation = system
        .borrowed_relation(start, "Live", &mut ctx)
        .unwrap()
        .unwrap();
    let parent = NativeParentOrdinal(0);
    let mut capture = Capture {
        relation: &relation,
        parent,
        edges: Vec::new(),
    };
    relation
        .root()
        .with_row_view(|row| {
            let context = relation.context(parent, row).unwrap();
            let mut scratch = ExpansionScratch::new(&mut []);
            relation
                .expand(row, &context, &mut ctx, &mut scratch, &mut capture)
                .unwrap();
        })
        .unwrap();
    assert_eq!(capture.edges.len(), 18);
    assert!(capture.edges[0].created.is_empty());
    // The last vacant key varies fastest, independently of sorted field order.
    assert_eq!(capture.edges[1].created, ["a"]);
    assert_eq!(capture.edges[3].created, ["z"]);
    assert_eq!(capture.edges[5].created, ["a", "z"]);
}

#[test]
#[trace("FR-1097-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
fn reject_nonzero_payload_in_vacant_slot_before_observation() {
    use fsl_eval::simulation::runtime_contract::RowRef;

    let source = world(Frame::Replace);
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(source.subject(&["x", "y"]).simulation, &mut ctx).unwrap();
    let start = &system.initial_states(&ctx).unwrap()[0];
    let relation = system
        .borrowed_relation(start, "Live", &mut ctx)
        .unwrap()
        .unwrap();
    let view = system.packed_layout(&ctx).unwrap().unwrap().view().unwrap();
    let vacant = view
        .objects
        .iter()
        .find(|object| object.key == "y")
        .unwrap();
    assert_eq!(vacant.payload_bit_width, 1);
    let parent = NativeParentOrdinal(0);
    relation
        .root()
        .with_row_view(|row| {
            assert!(relation.holds(row).unwrap());
            assert!(relation.context(parent, row).is_ok());
            let mut bytes = row.bytes().to_vec();
            let presence = vacant.presence_bit_offset;
            assert_eq!(bytes[presence / 8] & (1 << (presence % 8)), 0);
            let bit = vacant.payload_bit_offset;
            bytes[bit / 8] |= 1 << (bit % 8);
            assert_ne!(bytes.as_slice(), row.bytes());
            // Byte length, schema, and trailing padding still agree.
            let malformed = RowRef::try_from_bytes(&bytes, row.schema()).unwrap();
            assert!(relation.context(parent, malformed).is_err());
            assert!(relation.holds(malformed).is_err());
        })
        .unwrap();
}
