// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dynamic membership under a fixed checked universe.

use std::collections::{BTreeSet, VecDeque};

use crate::graph_world::{Field, Model, Operation, World};
use crate::route::TestRoot;
use filament_semantic_value::checking::CheckMode;
use fsl_eval::simulation::model::{BorrowedRelation, ModelSystem, RowKeyExpansionError};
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
    world_with_clauses(kind, predicate, "")
}

fn world_with_clauses(kind: Frame, predicate: &str, clauses: &str) -> World {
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
        &format!("{clauses}invariant Live using m on M::Cell at current {{ {predicate} }}\n"),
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
    self_loop: bool,
    created: Vec<String>,
    occurrence: ActionOccurrence,
    row: Vec<u8>,
    canonical_key: Vec<u8>,
    violations: usize,
}

struct Capture<'a, 's, 'm> {
    relation: &'a BorrowedRelation<'s, 'm>,
    parent: NativeParentOrdinal,
    edges: Vec<Edge>,
}

impl SuccessorSink for Capture<'_, '_, '_> {
    type Error = RowKeyExpansionError;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        let self_loop = matches!(&event, ExpansionEvent::EnabledSelfLoop(_));
        match event {
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                let mut violations = 0;
                self.relation
                    .visit_step_findings(self.parent, step, eval, |_| {
                        violations += 1;
                        Ok(())
                    })?;
                assert_eq!(
                    self.relation.holds(step.post_state(), eval)?,
                    violations == 0
                );
                let mut created = Vec::new();
                step.visit_effects(|update| {
                    if let RowUpdate::Create { object, .. } = update {
                        created.push(object.object().as_str().to_owned());
                    }
                    Ok(())
                })?;
                let mut canonical_key = Vec::new();
                self.relation
                    .write_canonical_key(step.post_state(), eval, &mut canonical_key)?;
                self.edges.push(Edge {
                    self_loop,
                    created,
                    occurrence: step.occurrence(),
                    row: step.post_state().bytes().to_vec(),
                    canonical_key,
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
                    .visit_choices(&context, &mut ctx, |_, choice| {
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
                for edge in &capture.edges {
                    assert_eq!(edge.self_loop, edge.row.as_slice() == row.bytes());
                }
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
            assert_eq!(
                edge.canonical_key,
                system
                    .state_key_bytes_with_budget(&child, system.identity_limits(), &ctx,)
                    .unwrap()
            );
            let findings = system.successors(&child, &mut ctx).unwrap().findings;
            assert_eq!(edge.violations, findings.len());
            queue.push_back(child);
        }
    }
    assert_eq!((seen.len(), edges), expected);
}

#[test]
#[trace("FR-1097-AC-9")]
fn successor_loan_preserves_request_context_and_layout_failure() {
    use fsl_eval::simulation::model::{RowExpansionFailure, RowKeyExpansionError};
    use fsl_eval::simulation::runtime_contract::{RowLayoutError, RowLayoutErrorCode};

    struct RejectFirst {
        original: *const (),
        calls: usize,
    }
    impl SuccessorSink for RejectFirst {
        type Error = RowKeyExpansionError;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            assert_eq!(std::ptr::from_ref(&*eval).cast::<()>(), self.original);
            assert!(matches!(
                event,
                ExpansionEvent::Enabled(_) | ExpansionEvent::EnabledSelfLoop(_)
            ));
            self.calls += 1;
            Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath).into())
        }
    }

    let world = world(Frame::WriteSelf);
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(world.subject(&["x", "y"]).simulation, &mut ctx).unwrap();
    let start = &system.initial_states(&ctx).unwrap()[0];
    let relation = system
        .borrowed_relation(start, "Live", &mut ctx)
        .unwrap()
        .unwrap();
    let packed = system.pack_state(start, &ctx).unwrap().unwrap();
    let mut sink = RejectFirst {
        original: std::ptr::from_ref(&ctx).cast(),
        calls: 0,
    };
    packed
        .with_row_view(|row| {
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            let mut scratch = ExpansionScratch::new(&mut []);
            let result = relation.expand(row, &context, &mut ctx, &mut scratch, &mut sink);
            assert!(matches!(
                result,
                Err(RowKeyExpansionError::Expansion(RowExpansionFailure::Layout(error)))
                    if error == RowLayoutError::new(RowLayoutErrorCode::InvalidPath)
            ));
            assert_eq!(sink.calls, 1);
        })
        .unwrap();
}

#[test]
#[trace("FR-1097-AC-10")]
fn successor_predicates_evaluate_the_selected_historical_row() {
    use fsl_eval::simulation::model::PredicateReading;

    struct HistorySink<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        parent: NativeParentOrdinal,
        reads: usize,
        changes: usize,
    }

    impl SuccessorSink for HistorySink<'_, '_, '_> {
        type Error = RowKeyExpansionError;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            if let ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) = event {
                let mut observed = None;
                self.relation.visit_step_predicates(
                    self.parent,
                    step,
                    eval,
                    |context, observation, reading| {
                        assert!(observed.replace((*context, observation, reading)).is_none());
                        Ok(())
                    },
                )?;
                let (context, observation, current) = observed.expect("one bound predicate");
                let occurrence = observation.occurrence();
                let previous = context
                    .historical(occurrence, 0)
                    .expect("parent observation");
                assert_eq!(
                    context.binding().map(|bound| bound.occurrence()),
                    Some(step.occurrence())
                );
                assert_eq!(observation.arguments(), step.arguments());
                assert_eq!(observation.result(), step.result());
                assert!(matches!(
                    self.relation
                        .read_historical_predicate(&context, occurrence, 0, eval)?,
                    Some(PredicateReading::True)
                ));

                let history = [previous, observation.as_historical()];
                let updated = context.with_history(&history).expect("same relation");
                let selected = self
                    .relation
                    .read_historical_predicate(&updated, occurrence, 0, eval)?;
                match (current, selected) {
                    (PredicateReading::True, Some(PredicateReading::True)) => {}
                    (PredicateReading::False, Some(PredicateReading::False)) => {
                        self.changes += 1;
                    }
                    other => panic!("wrong evaluation at the selected history: {other:?}"),
                }
                assert!(matches!(
                    self.relation
                        .read_historical_predicate(&updated, occurrence, 1, eval)?,
                    Some(PredicateReading::True)
                ));
                assert!(self
                    .relation
                    .read_historical_predicate(&updated, occurrence, 2, eval)?
                    .is_none());
                self.reads += 1;
            }
            Ok(())
        }
    }

    let world = world(Frame::WriteSelf);
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(world.subject(&["x"]).simulation, &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let relation = system
        .borrowed_relation(initial, "Live", &mut ctx)
        .unwrap()
        .unwrap();
    let foreign_relation = system
        .borrowed_relation(initial, "Live", &mut ctx)
        .unwrap()
        .unwrap();
    let mut check = root.exec();
    let mut sink = HistorySink {
        relation: &relation,
        parent: NativeParentOrdinal(0),
        reads: 0,
        changes: 0,
    };
    relation
        .root()
        .with_row_view(|row| {
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            relation.visit_predicates(row, &context, &mut ctx, |_, observation, _| {
                let history = [observation.as_historical()];
                assert!(foreign_relation
                    .context(NativeParentOrdinal(0), row)
                    .unwrap()
                    .with_history(&history)
                    .is_none());
                let context = relation
                    .context(NativeParentOrdinal(0), row)
                    .unwrap()
                    .with_history(&history)
                    .unwrap();
                let mut scratch = ExpansionScratch::new(&mut []);
                relation
                    .expand(row, &context, &mut check, &mut scratch, &mut sink)
                    .expect("history-context expansion");
                Ok(())
            })
        })
        .unwrap()
        .unwrap();
    assert_eq!(sink.reads, 2);
    assert_eq!(sink.changes, 1);
}

#[test]
#[trace("FR-120-AC-3", "FR-1097-AC-9")]
fn fixed_sparse_population_enumerates_only_the_live_receiver() {
    compare(&world(Frame::WriteSelf), (2, 4));
}

#[test]
#[trace("FR-1000-AC-4", "FR-120-AC-5", "FR-1097-AC-10")]
fn a_vacant_reference_literal_cannot_be_folded_to_a_distinct_receiver() {
    let source = world_with_predicate(Frame::WriteSelf, r#"self != M::Cell#"y""#);
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(source.subject(&["x", "y"]).simulation, &mut ctx).unwrap();
    let start = &system.initial_states(&ctx).unwrap()[0];
    // Direct expansion propagates a failed clause call as a model fault.
    // A universe key alone cannot turn that failure into a true predicate.
    let Err(ExpansionFailure::Fault(code)) = system.successors(start, &mut ctx) else {
        panic!("expected the direct expansion fault for a vacant reference")
    };
    assert_eq!(code.code(), "runtime_invariant");
    assert_eq!(code.cause(), "established-invariant-broken");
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
                assert!(relation.holds(changed, &mut ctx).is_err());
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
            assert!(relation.holds(row, &mut ctx).unwrap());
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
            assert!(relation.holds(malformed, &mut ctx).is_err());
        })
        .unwrap();
}

#[test]
#[trace("FR-158-AC-1", "FR-380-AC-7", "FR-1097-AC-9")]
fn package_census_bounds_the_creatable_population_before_expansion() {
    use crate::model_settle_support::handoff_package;
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_eval::simulation::ConstraintValue;
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let world = world_with_clauses(
        Frame::Replace,
        "self.v = 1",
        "bound Small on M::Cells [2]\n\
         constraint Within using m on M::Cell at current { self.v = 1 }\n",
    );
    let handoff = handoff_package(&world.package, world.packages());
    let bare = handoff.bare();
    let data = bare.package().checked_term_data().unwrap();
    assert!(data.clause_population_domains.iter().any(|row| {
        row.domains.iter().any(|domain| {
            domain.model.as_ref() == "test/borrowed-membership"
                && domain.population.as_ref() == "ix://test/borrowed-membership/Cells"
                && domain.maximum.as_deref() == Some("2")
        })
    }));
    let input = PackageModelInput::of_bounded(
        &bare,
        world.packages(),
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();

    // Only x is present at the root. The checked package stays identical as
    // the request adds a second possible creation beyond its census maximum.
    for keys in [&["x", "y"][..], &["x", "y", "z"][..]] {
        let root = TestRoot::new();
        let mut ctx = root.exec();
        let mut request = world.subject(keys).simulation;
        request.input = input.input();
        assert!(request.source_package().is_none());
        assert!(request.input.package_owner().is_some());
        let system = ModelSystem::new(request, &mut ctx).unwrap();
        let start = &system.initial_states(&ctx).unwrap()[0];
        assert!(matches!(
            system.constraint_value(start, "Within", &mut ctx).unwrap(),
            ConstraintValue::Holds
        ));
        let relation = system.borrowed_relation(start, "Live", &mut ctx).unwrap();
        if keys.len() > 2 {
            assert!(relation.is_none(), "a third member can exceed the census");
            continue;
        }
        let relation = relation.expect("both slots fit the checked census");
        let parent = NativeParentOrdinal(0);
        let mut capture = Capture {
            relation: &relation,
            parent,
            edges: Vec::new(),
        };
        let mut scratch = ExpansionScratch::new(&mut []);
        relation
            .root()
            .with_row_view(|row| {
                let context = relation.context(parent, row).unwrap();
                relation
                    .expand(row, &context, &mut ctx, &mut scratch, &mut capture)
                    .unwrap();
            })
            .unwrap();
        // Keep/remove x crossed with no creation, y.v=0 or y.v=1.
        assert_eq!(capture.edges.len(), 6);
        assert_eq!(
            capture
                .edges
                .iter()
                .filter(|edge| edge.created == ["y"])
                .count(),
            4
        );
    }
}

#[test]
#[trace("FR-1097-AC-7", "FR-1097-AC-9", "FR-120-AC-4", "FR-120-AC-5")]
fn admitted_roots_keep_stream_order_lazy_findings_and_original_anchors() {
    use fsl_eval::simulation::model::{ModelFinding, RowExpansionFailure};
    use fsl_eval::simulation::runtime_contract::{RowLayoutError, RowLayoutErrorCode};

    let mut world = World::with_profiles(
        Model {
            package: "test/borrowed-roots",
            alias: "M",
            object: "Cell",
            population: "Cells",
            symmetric: false,
            fields: vec![Field {
                name: "v",
                range: Some((-1, 1)),
            }],
            operations: vec![Operation {
                name: "change",
                modifies: &["v"],
            }],
        },
        "profile m = \"filament.model.complete/v1\";\n",
        "invariant Live using m on M::Cell at current { self.v = 1 }\n",
        &[
            &[("x", &[("v", 1)])],
            &[("y", &[("v", 0)])],
            &[("x", &[("v", 1)])],
        ],
    );
    let second = world
        .documents
        .snapshots
        .get_mut(&world.initial[1])
        .unwrap();
    let mut snapshot: serde_json::Value = serde_json::from_slice(second).unwrap();
    snapshot["anchor"]["name"] = json!("other_start");
    *second = serde_json::to_vec(&snapshot).unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(world.subject(&["x", "y"]).simulation, &mut ctx).unwrap();
    let mut stream = system.generated_initial();
    let first = stream.pull(&ctx).unwrap().unwrap();
    assert_eq!(system.generated_initial_count(), 1);
    let relation = system
        .borrowed_relation(&first, "Live", &mut ctx)
        .unwrap()
        .unwrap();
    let mut rows = Vec::new();
    let mut publish = |initial: &fsl_eval::simulation::model::ModelSimState,
                       ctx: &mut fsl_eval::context::EvalContext<'_>| {
        let original = std::ptr::from_ref(&*ctx).cast::<()>();
        let expected = system
            .state_key_bytes_with_budget(initial, system.identity_limits(), ctx)
            .unwrap();
        relation
            .with_admitted_root(initial, ctx, |loan, ctx| {
                assert_eq!(std::ptr::from_ref(&*ctx).cast::<()>(), original);
                assert_eq!(loan.discovery_key(), relation.discovery_key());
                let row = loan.row();
                assert_eq!(relation.canonical_key_bytes(row, ctx).unwrap(), expected);
                rows.push(row.bytes().to_vec());
                match rows.len() {
                    1 => assert!(loan.first_finding("Live", ctx)?.is_none()),
                    2 => {
                        let Some(ModelFinding::InvariantViolated { anchor, .. }) =
                            loan.first_finding("Live", ctx)?
                        else {
                            panic!("second initialization must violate Live");
                        };
                        assert_ne!(&anchor, first.required_anchor()?);
                        assert_eq!(&anchor, initial.required_anchor()?);
                    }
                    3 => assert_eq!(rows[0], rows[2]), // Duplicate, skip finding traversal.
                    _ => panic!("unexpected root"),
                }
                Ok(())
            })
            .unwrap();
    };
    publish(&first, &mut ctx);
    assert_eq!(system.generated_initial_count(), 1);
    while let Some(next) = stream.pull(&ctx) {
        publish(&next.unwrap(), &mut ctx);
    }
    assert_eq!(system.generated_initial_count(), 3);
    assert_eq!(rows.len(), 3);
    assert_ne!(rows[0], rows[1]);

    // A cached version cannot bypass a tighter value limit on the loan.
    let tight = TestRoot::with_limits(
        filament_exact::ValueLimits {
            integer_bits: 1,
            ..crate::route::value_limits()
        },
        &filament_exact::Cancel::new(),
    );
    assert!(relation
        .with_admitted_root::<()>(&first, &mut tight.exec(), |_, _| panic!(
            "oversized root published"
        ))
        .is_err());

    let foreign = ModelSystem::new(world.subject(&["x", "y"]).simulation, &mut ctx).unwrap();
    let foreign_initial = &foreign.initial_states(&ctx).unwrap()[0];
    assert!(relation
        .with_admitted_root::<()>(foreign_initial, &mut ctx, |_, _| panic!(
            "foreign owner published"
        ))
        .is_err());

    let foreign_packed = foreign.pack_state(foreign_initial, &ctx).unwrap().unwrap();
    foreign_packed
        .with_row_view(|foreign_row| {
            let mut bytes = Vec::new();
            let mut calls = 0;
            assert!(matches!(
                relation.with_admitted_root(&first, &mut ctx, |_, ctx| {
                    calls += 1;
                    relation.write_canonical_key(foreign_row, ctx, &mut bytes)
                }),
                Err(RowKeyExpansionError::Expansion(RowExpansionFailure::Layout(error)))
                    if error.code == RowLayoutErrorCode::WrongSchema && error.stop.is_none()
            ));
            assert_eq!(calls, 1);
            assert!(bytes.is_empty());
        })
        .unwrap();

    let cancel = filament_exact::Cancel::new();
    let cancelled = TestRoot::with_cancel(&cancel);
    cancel.cancel(filament_exact::CancelCause::Deadline);
    let expected = RowLayoutError {
        code: RowLayoutErrorCode::Stopped,
        stop: Some(cancelled.exec().bounds().poll().unwrap_err()),
    };
    assert!(matches!(
        relation.with_admitted_root::<()>(&first, &mut ctx, |_, _| Err(expected.clone().into())),
        Err(RowKeyExpansionError::Expansion(RowExpansionFailure::Layout(error)))
            if error == expected
    ));

    let mut foreign_context = root.exec();
    assert!(relation
        .with_admitted_root(&first, &mut ctx, |loan, _| {
            loan.first_finding("Live", &mut foreign_context)
                .map_err(Into::into)
        })
        .is_err());
}

#[test]
#[trace("FR-1097-AC-7", "FR-1097-AC-9", "FR-120-AC-4")]
fn canonical_keys_include_owned_payloads_and_preserve_writer_stops() {
    use fsl_eval::simulation::model::ModelKeyError;

    let world = World::with_profiles(
        Model {
            package: "test/borrowed-payload-keys",
            alias: "M",
            object: "Cell",
            population: "Cells",
            symmetric: false,
            fields: vec![Field {
                name: "v",
                range: None,
            }],
            operations: vec![Operation {
                name: "observe",
                modifies: &[],
            }],
        },
        "profile m = \"filament.model.complete/v1\";\n",
        "invariant Live using m on M::Cell at current { self.v = self.v }\n",
        &[
            &[("x", &[("v", -1_048_576)])],
            &[("x", &[("v", 1_048_576)])],
        ],
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(world.subject(&["x"]).simulation, &mut ctx).unwrap();
    let mut stream = system.generated_initial();
    let first = stream.pull(&ctx).unwrap().unwrap();
    let second = stream.pull(&ctx).unwrap().unwrap();
    let relation = system
        .borrowed_relation(&first, "Live", &mut ctx)
        .unwrap()
        .unwrap();

    let cancel = filament_exact::Cancel::new();
    let cancelled = TestRoot::with_cancel(&cancel);
    cancel.cancel(filament_exact::CancelCause::Deadline);
    let mut stopped = cancelled.exec();

    let mut keys = Vec::new();
    let mut fixed_rows = Vec::new();
    let mut retained_rows = Vec::new();
    for initial in [&first, &second] {
        let expected = system
            .state_key_bytes_with_budget(initial, system.identity_limits(), &ctx)
            .unwrap();
        relation
            .with_admitted_root(initial, &mut ctx, |loan, ctx| {
                let row = loan.row();
                assert_eq!(row.payload_count(), 1);
                fixed_rows.push(row.bytes().to_vec());
                retained_rows.push(row.retain().unwrap());

                let mut bytes = Vec::new();
                assert!(matches!(
                    relation.write_canonical_key(row, &mut stopped, &mut bytes),
                    Err(RowKeyExpansionError::Key(ModelKeyError::Stopped(_)))
                ));
                assert!(bytes.is_empty());

                relation.write_canonical_key(row, ctx, &mut bytes).unwrap();
                assert_eq!(bytes, expected);
                keys.push(bytes);
                Ok(())
            })
            .unwrap();
    }
    assert_eq!(fixed_rows[0], fixed_rows[1]);
    assert_ne!(keys[0], keys[1]);
    for (retained, expected) in retained_rows.iter().zip(&keys) {
        assert_eq!(
            relation
                .canonical_key_bytes(retained.row().unwrap(), &ctx)
                .unwrap(),
            *expected,
            "retained rows must preserve distinct indirect payload keys"
        );
    }

    let identity = system
        .identity_limits()
        .with_input_bytes(u64::try_from(keys[0].len() - 1).unwrap());
    let tight_system = ModelSystem::new(world.subject(&["x"]).simulation, &mut ctx)
        .unwrap()
        .with_identity_limits(identity);
    let first = tight_system
        .generated_initial()
        .pull(&ctx)
        .unwrap()
        .unwrap();
    let tight_relation = tight_system
        .borrowed_relation(&first, "Live", &mut ctx)
        .unwrap()
        .unwrap();
    assert!(matches!(
        tight_relation
            .with_admitted_root::<()>(&first, &mut ctx, |_, _| panic!("key exceeds root budget")),
        Err(RowKeyExpansionError::Key(ModelKeyError::Encoding(_)))
    ));
}
