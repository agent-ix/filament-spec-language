// SPDX-License-Identifier: AGPL-3.0-or-later
//! A checked finite model must give the same EN-1 result through the JIT route.

use filament_checked::model::temporal::FormulaNodeId;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::{
    model::{ModelSimState, NativeKernelPreparationMeter, NativeKernelPreparationStopped},
    ExplorationLimits, NativeParentOrdinal, NativeRowOrdinal,
};
use fsl_eval::temporal::AtomReading;
use fsl_replay::{ModelCheckItem, ModelCheckLimits};
use fsl_route::reductions::Reductions;
use ix_trace_rs::trace;

use crate::graph_world::{Field, Model, Object, Operation, World};
use crate::route::TestRoot;

struct CounterZeroLetters<'a> {
    world: &'a crate::graph_world::World,
}

impl ModelLetters for CounterZeroLetters<'_> {
    crate::letters::unguarded!();

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(if self.world.value(state, &instance.key, "f0") == 0 {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::letters::Reads {
        crate::letters::unread()
    }
}

fn outcome(
    world: &World,
    compiled: bool,
    workers: usize,
    limits: ModelCheckLimits,
) -> fsl_replay::ModelCheckOutcome {
    let mut subject = world.subject(&["x"]);
    if compiled {
        subject.simulation.input = subject
            .simulation
            .input
            .clone()
            .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    }
    let letters = CounterZeroLetters { world };
    check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject,
            workers,
            temporal_clock_selections: &[],
            item: ModelCheckItem::Clause {
                clause: world.package.checked().temporal_clauses()[0].clause(),
                letters: &letters,
            },
            max_depth: None,
            limits,
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the checked finite model produces a model-check result")
}

#[test]
#[trace("FR-1070-AC-1")]
fn compiled_small_counter_grid_matches_reference_across_workers_and_budget_stop() {
    let model = Model {
        package: "test/native-compiled-toggle",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
        "temporal NativeOracle using t over (c: M::Cell) on origin { always holds(c.f0 = 0) }\n",
    );
    let profile = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
    let cell: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let world = World::with_profiles(model, profile, body, &[&cell]);
    let scenarios = [
        ("complete", ModelCheckLimits::default()),
        (
            "transition budget stop",
            ModelCheckLimits {
                limits: ExplorationLimits::default().with_max_transitions(0),
                ..ModelCheckLimits::default()
            },
        ),
    ];
    for (scenario, limits) in scenarios {
        let reference = outcome(&world, false, 1, limits);
        for workers in [1, 2, 4] {
            let compiled = outcome(&world, true, workers, limits);
            assert_eq!(
                format!("{compiled:?}"),
                format!("{reference:?}"),
                "compiled result, counterexample, and stops match EN-1 reference for {scenario} with {workers} worker(s)"
            );
        }
    }
}

struct PreparationMeter;

impl NativeKernelPreparationMeter for PreparationMeter {
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }

    fn retain_code(&mut self, _bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }
}

type CandidateIdentity = (
    u128,
    u32,
    u32,
    Vec<u128>,
    fsl_eval::simulation::NativeExpansionCandidateDisposition,
    Option<Vec<u8>>,
    Vec<(u32, u32)>,
);

fn candidate_identity(
    candidate: fsl_eval::simulation::NativeExpansionCandidate,
) -> CandidateIdentity {
    (
        candidate.ordinal.0,
        candidate.operation,
        candidate.receiver,
        candidate.argument_ranks,
        candidate.disposition,
        candidate.post_state,
        candidate
            .writes
            .into_iter()
            .map(|write| (write.object, write.field))
            .collect(),
    )
}

#[test]
#[trace("FR-1070-AC-1")]
fn prepared_cursor_matches_synchronous_provider_at_every_candidate_split() {
    let model = Model {
        package: "test/native-cursor-splits",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
    );
    let cells: [Object<'_>; 2] = [("x", &[("f0", 0)]), ("y", &[("f0", 0)])];
    let world = World::new(model, body, &[&cells]);
    let mut subject = world.subject(&["x", "y"]);
    subject.simulation.input = subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = fsl_eval::simulation::model::ModelSystem::new(subject.simulation, &mut ctx)
        .expect("the checked finite model admits");
    assert!(system
        .prepare_native_successors(&ctx, &mut PreparationMeter)
        .expect("the complete native provider prepares"));

    let layout = system
        .native_state_layout(&ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the native packed layout exports");
    let mut predecessor = vec![0; layout.bit_len.div_ceil(8)];
    let receiver = layout
        .objects
        .iter()
        .find(|object| object.identity.key == b"x")
        .expect("receiver x is in the model");
    predecessor[receiver.presence_bit / 8] |= 1 << (receiver.presence_bit % 8);
    let inactive = layout
        .objects
        .iter()
        .find(|object| object.identity.key == b"y")
        .expect("inactive object y is in the model");
    let inactive_field = &inactive.variants[0].fields[0];
    assert_ne!(
        inactive_field.bit_width, 0,
        "fixture has a packed field bit"
    );
    predecessor[inactive_field.bit_offset / 8] |= 1 << (inactive_field.bit_offset % 8);
    let inactive_field_bit = inactive_field.bit_offset;

    let mut sync_ctx = root.exec();
    let mut expected = Vec::new();
    let charged = system
        .native_expand_live(
            fsl_eval::simulation::model::NativeExpansionParent::Packed(&predecessor),
            &mut sync_ctx,
            &mut |candidate, _ctx| {
                expected.push(candidate_identity(candidate));
                Ok(())
            },
        )
        .expect("the actual prepared provider supports the synchronous path")
        .expect("the synchronous walk completes");
    assert_eq!(u64::try_from(expected.len()).unwrap(), charged);
    assert!(!expected.is_empty(), "the fixture has candidate events");
    assert_eq!(
        expected[0].4,
        fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted
    );
    assert!(expected.iter().any(|row| {
        row.4 == fsl_eval::simulation::NativeExpansionCandidateDisposition::PostconditionRejected
    }));
    assert!(expected.iter().any(|row| {
        row.4 == fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor
    }));
    assert!(expected
        .iter()
        .filter_map(|row| row.5.as_ref())
        .all(|post| { post[inactive_field_bit / 8] & (1 << (inactive_field_bit % 8)) == 0 }));

    for split in 0..=expected.len() {
        let mut cursor_ctx = root.exec();
        let mut cursor = system
            .native_expansion_cursor(
                NativeParentOrdinal(17),
                NativeRowOrdinal(0),
                fsl_eval::simulation::model::NativeExpansionParent::Packed(&predecessor),
                &mut cursor_ctx,
            )
            .expect("the actual prepared provider supports the retained cursor")
            .expect("the retained cursor starts");
        let mut actual = Vec::new();
        for _ in 0..split {
            let candidate = cursor
                .next_candidate()
                .expect("the prefix has no provider stop")
                .expect("the prefix candidate exists");
            assert_eq!(candidate.parent, NativeParentOrdinal(17));
            assert_eq!(
                candidate.global_ordinal,
                NativeRowOrdinal(candidate.ordinal.0)
            );
            actual.push(candidate_identity(candidate));
        }
        while let Some(candidate) = cursor
            .next_candidate()
            .expect("the suffix has no provider stop")
        {
            assert_eq!(candidate.parent, NativeParentOrdinal(17));
            assert_eq!(
                candidate.global_ordinal,
                NativeRowOrdinal(candidate.ordinal.0)
            );
            actual.push(candidate_identity(candidate));
        }
        assert_eq!(actual, expected, "cursor split after candidate {split}");
    }

    let mut limited_subject = world.subject(&["x", "y"]);
    limited_subject.simulation.input = limited_subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    limited_subject.simulation.limits.expansion.max_candidates = 1;
    let mut limited_ctx = root.exec();
    let limited_system =
        fsl_eval::simulation::model::ModelSystem::new(limited_subject.simulation, &mut limited_ctx)
            .expect("the limited checked model admits");
    assert!(limited_system
        .prepare_native_successors(&limited_ctx, &mut PreparationMeter)
        .expect("the limited native provider prepares"));

    let mut sync_budget_ctx = root.exec();
    let mut sync_emitted = Vec::new();
    let synchronous_budget_stop = match limited_system
        .native_expand_live(
            fsl_eval::simulation::model::NativeExpansionParent::Packed(&predecessor),
            &mut sync_budget_ctx,
            &mut |candidate, _ctx| {
                sync_emitted.push(candidate_identity(candidate));
                Ok(())
            },
        )
        .expect("the limited prepared provider supports the synchronous path")
    {
        Err(fsl_eval::simulation::NativeExpansionError::Semantic(stop)) => stop,
        other => panic!("the second charged candidate is budget-stopped: {other:?}"),
    };
    assert_eq!(sync_emitted.len(), 1, "one invocation was emitted first");
    assert_eq!(
        sync_emitted[0].4,
        fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted
    );
    assert_eq!(synchronous_budget_stop.ordinal.0, 1);
    assert_eq!(
        synchronous_budget_stop.failure.limit(),
        Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates)
    );

    let mut cursor_budget_ctx = root.exec();
    let mut limited_cursor = limited_system
        .native_expansion_cursor(
            NativeParentOrdinal(23),
            NativeRowOrdinal(100),
            fsl_eval::simulation::model::NativeExpansionParent::Packed(&predecessor),
            &mut cursor_budget_ctx,
        )
        .expect("the limited prepared provider supports the cursor")
        .expect("the limited cursor starts");
    let first = limited_cursor
        .next_candidate()
        .expect("first invocation charges within budget")
        .expect("first invocation row is emitted");
    assert_eq!(first.ordinal.0, 0);
    assert_eq!(first.disposition, sync_emitted[0].4);
    let cursor_budget_stop = match limited_cursor.next_candidate() {
        Err(stop) => stop,
        Ok(_) => panic!("the next frame candidate exceeds the one-row budget"),
    };
    let cursor_semantic_stop = match cursor_budget_stop.error {
        fsl_eval::simulation::NativeExpansionError::Semantic(stop) => stop,
        other => panic!("the candidate budget remains a semantic stop: {other:?}"),
    };
    assert_eq!(cursor_budget_stop.parent, NativeParentOrdinal(23));
    assert_eq!(cursor_budget_stop.ordinal, synchronous_budget_stop.ordinal);
    assert_eq!(
        cursor_budget_stop.global_ordinal,
        Some(NativeRowOrdinal(101))
    );
    assert_eq!(
        cursor_semantic_stop.failure,
        synchronous_budget_stop.failure
    );
    assert_eq!(
        cursor_semantic_stop.failure.limit(),
        Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates)
    );

    let cancel = filament_exact::Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let stopped_root = TestRoot::with_cancel(&cancel);
    let mut sync_stop_ctx = stopped_root.exec();
    let synchronous_stop = system
        .native_expand_live(
            fsl_eval::simulation::model::NativeExpansionParent::Packed(&predecessor),
            &mut sync_stop_ctx,
            &mut |_candidate, _ctx| Ok(()),
        )
        .expect("the prepared provider supports the synchronous path")
        .expect_err("the deterministic route cancellation stops the walk");
    let synchronous_ordinal = match synchronous_stop {
        fsl_eval::simulation::NativeExpansionError::Semantic(stop) => stop.ordinal,
        other => panic!("cancellation remains semantic: {other:?}"),
    };

    let mut cursor_stop_ctx = stopped_root.exec();
    let mut cursor = system
        .native_expansion_cursor(
            NativeParentOrdinal(17),
            NativeRowOrdinal(90),
            fsl_eval::simulation::model::NativeExpansionParent::Packed(&predecessor),
            &mut cursor_stop_ctx,
        )
        .expect("the prepared provider supports the retained cursor")
        .expect("cursor setup itself does not charge candidates");
    let cursor_stop = match cursor.next_candidate() {
        Err(stop) => stop,
        Ok(_) => panic!("the deterministic route cancellation stops the cursor"),
    };
    assert_eq!(
        synchronous_ordinal.0, 0,
        "first denied candidate is ordinal zero"
    );
    assert_eq!(cursor_stop.parent, NativeParentOrdinal(17));
    assert_eq!(cursor_stop.ordinal, synchronous_ordinal);
    assert_eq!(cursor_stop.global_ordinal, Some(NativeRowOrdinal(90)));
}

#[test]
#[trace("FR-1070-AC-1")]
fn prepared_cursor_preserves_multi_parent_order_across_empty_parent_and_limit() {
    let model = Model {
        package: "test/native-cursor-parent-range",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
    );
    let cells: [Object<'_>; 2] = [("x", &[("f0", 0)]), ("y", &[("f0", 0)])];
    let world = World::new(model, body, &[&cells]);
    let mut subject = world.subject(&["x", "y"]);
    subject.simulation.input = subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let root = TestRoot::new();
    let mut setup_ctx = root.exec();
    let system = fsl_eval::simulation::model::ModelSystem::new(subject.simulation, &mut setup_ctx)
        .expect("the checked finite model admits");
    assert!(system
        .prepare_native_successors(&setup_ctx, &mut PreparationMeter)
        .expect("the complete native provider prepares"));
    let layout = system
        .native_state_layout(&setup_ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the native packed layout exports");

    let packed_parent = |key: &[u8]| {
        let mut bytes = vec![0; layout.bit_len.div_ceil(8)];
        let object = layout
            .objects
            .iter()
            .find(|object| object.identity.key == key)
            .expect("the parent object is in the model");
        bytes[object.presence_bit / 8] |= 1 << (object.presence_bit % 8);
        bytes
    };
    let parents = [
        (NativeParentOrdinal(31), packed_parent(b"x")),
        (NativeParentOrdinal(32), vec![0; layout.bit_len.div_ceil(8)]),
        (NativeParentOrdinal(33), packed_parent(b"y")),
    ];
    let mut next_global = NativeRowOrdinal(500);
    let mut parent_counts = Vec::new();

    for (parent_ordinal, predecessor) in &parents {
        let mut synchronous_ctx = root.exec();
        let mut synchronous = Vec::new();
        let charged = system
            .native_expand_live(
                fsl_eval::simulation::model::NativeExpansionParent::Packed(predecessor),
                &mut synchronous_ctx,
                &mut |candidate, _ctx| {
                    let global = next_global
                        .0
                        .checked_add(candidate.ordinal.0)
                        .expect("the parent range global ordinal fits");
                    synchronous.push((NativeRowOrdinal(global), candidate_identity(candidate)));
                    Ok(())
                },
            )
            .expect("the actual prepared provider supports synchronous expansion")
            .expect("the synchronous parent expansion completes");
        assert_eq!(u64::try_from(synchronous.len()).unwrap(), charged);

        let mut cursor_ctx = root.exec();
        let mut cursor = system
            .native_expansion_cursor(
                *parent_ordinal,
                next_global,
                fsl_eval::simulation::model::NativeExpansionParent::Packed(predecessor),
                &mut cursor_ctx,
            )
            .expect("the actual prepared provider supports retained cursors")
            .expect("the parent cursor starts");
        let mut retained = Vec::new();
        while let Some(candidate) = cursor
            .next_candidate()
            .expect("the parent cursor has no provider stop")
        {
            assert_eq!(candidate.parent, *parent_ordinal);
            retained.push((candidate.global_ordinal, candidate_identity(candidate)));
        }
        assert_eq!(retained, synchronous, "parent {parent_ordinal:?} stream");
        parent_counts.push(retained.len());
        next_global = NativeRowOrdinal(
            next_global
                .0
                .checked_add(retained.len() as u128)
                .expect("the parent range global ordinal fits"),
        );
    }

    assert!(parent_counts[0] > 0, "the first parent emits candidates");
    assert_eq!(parent_counts[1], 0, "the absent parent emits no candidates");
    assert!(
        parent_counts[2] > 0,
        "the next present parent emits candidates"
    );
    assert_eq!(
        next_global.0,
        500 + parent_counts[0] as u128 + parent_counts[2] as u128,
        "the empty parent consumes no global candidate ordinals"
    );

    let mut limited_subject = world.subject(&["x", "y"]);
    limited_subject.simulation.input = limited_subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    limited_subject.simulation.limits.expansion.max_candidates = 1;
    let mut limited_setup_ctx = root.exec();
    let limited_system = fsl_eval::simulation::model::ModelSystem::new(
        limited_subject.simulation,
        &mut limited_setup_ctx,
    )
    .expect("the limited checked model admits");
    assert!(limited_system
        .prepare_native_successors(&limited_setup_ctx, &mut PreparationMeter)
        .expect("the limited native provider prepares"));

    let parent_ordinal = parents[2].0;
    let predecessor = &parents[2].1;
    let global_base = NativeRowOrdinal(500 + parent_counts[0] as u128);
    let mut synchronous_ctx = root.exec();
    let mut synchronous_emitted = Vec::new();
    let synchronous_stop = match limited_system
        .native_expand_live(
            fsl_eval::simulation::model::NativeExpansionParent::Packed(predecessor),
            &mut synchronous_ctx,
            &mut |candidate, _ctx| {
                synchronous_emitted.push(candidate_identity(candidate));
                Ok(())
            },
        )
        .expect("the limited provider supports synchronous expansion")
    {
        Err(fsl_eval::simulation::NativeExpansionError::Semantic(stop)) => stop,
        other => panic!("the second candidate is stopped at the adjacent limit: {other:?}"),
    };
    assert_eq!(synchronous_emitted.len(), 1);
    assert_eq!(synchronous_stop.ordinal.0, 1);
    assert_eq!(
        synchronous_stop.failure.limit(),
        Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates)
    );

    let mut cursor_ctx = root.exec();
    let mut cursor = limited_system
        .native_expansion_cursor(
            parent_ordinal,
            global_base,
            fsl_eval::simulation::model::NativeExpansionParent::Packed(predecessor),
            &mut cursor_ctx,
        )
        .expect("the limited provider supports retained cursors")
        .expect("the limited cursor starts");
    let first = cursor
        .next_candidate()
        .expect("the first candidate fits the adjacent limit")
        .expect("the first candidate is emitted");
    assert_eq!(first.parent, parent_ordinal);
    assert_eq!(first.global_ordinal, global_base);
    assert_eq!(candidate_identity(first), synchronous_emitted[0]);
    let stop = cursor
        .next_candidate()
        .expect_err("the next candidate exceeds the adjacent limit");
    let semantic = match stop.error {
        fsl_eval::simulation::NativeExpansionError::Semantic(stop) => stop,
        other => panic!("the limit remains a semantic stop: {other:?}"),
    };
    assert_eq!(stop.parent, parent_ordinal);
    assert_eq!(stop.ordinal, synchronous_stop.ordinal);
    assert_eq!(
        stop.global_ordinal,
        Some(NativeRowOrdinal(global_base.0 + 1))
    );
    assert_eq!(semantic.failure, synchronous_stop.failure);
}

#[trace("FR-1070-AC-4")]
#[test]
fn liveness_request_outside_native_capability_routes_to_the_reference_explorer() {
    let model = Model {
        package: "test/native-liveness-fallback",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "f0",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { true }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
        "temporal NativeOracle using t over (c: M::Cell) on origin { eventually holds(c.f0 = 1) }\n",
    );
    let profile = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
    let cell: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let world = World::with_profiles(model, profile, body, &[&cell]);
    let reference = outcome(&world, false, 1, ModelCheckLimits::default());
    let compiled = outcome(&world, true, 1, ModelCheckLimits::default());
    assert_eq!(
        format!("{compiled:?}"),
        format!("{reference:?}"),
        "a liveness request outside the native capability uses exact EN-1 reference behavior"
    );
}
