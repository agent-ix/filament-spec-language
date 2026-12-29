// SPDX-License-Identifier: AGPL-3.0-or-later
//! A checked finite model must give the same EN-1 result through the JIT route.

use filament_checked::model::temporal::FormulaNodeId;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::{
    model::{ModelSimState, NativeKernelPreparationMeter, NativeKernelPreparationStopped},
    ExplorationLimits, NativeCandidatePhase, NativeCandidatePhaseObserver,
    NativeCandidatePhaseReply, NativeCandidateVerifierBinding, NativeKernelProviderFailure,
    NativeParentOrdinal, NativeRowOrdinal,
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

struct FailingPhaseObserver {
    binding: NativeCandidateVerifierBinding,
}

struct RecordingPhaseObserver<'a> {
    verifier: fsl_jit::NativeModelVerifier<'a>,
    seen: Vec<(
        NativeCandidatePhase,
        NativeParentOrdinal,
        NativeRowOrdinal,
        Option<u32>,
        Option<u32>,
    )>,
}

impl NativeCandidatePhaseObserver for RecordingPhaseObserver<'_> {
    fn binding(&self, operation: u32) -> Option<&NativeCandidateVerifierBinding> {
        NativeCandidatePhaseObserver::binding(&self.verifier, operation)
    }

    fn verify(
        &mut self,
        batch: &fsl_eval::simulation::NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeKernelProviderFailure> {
        let row = batch.rows().first().expect("phase hook emits one row");
        self.seen.push((
            batch.phase(),
            row.parent,
            row.ordinal,
            row.precondition.map(|identity| identity.index),
            row.postcondition.map(|identity| identity.index),
        ));
        NativeCandidatePhaseObserver::verify(&mut self.verifier, batch)
    }
}

impl NativeCandidatePhaseObserver for FailingPhaseObserver {
    fn binding(&self, operation: u32) -> Option<&NativeCandidateVerifierBinding> {
        (self.binding.operation_index() == operation).then_some(&self.binding)
    }

    fn verify(
        &mut self,
        _batch: &fsl_eval::simulation::NativePreparedCandidateBatch,
    ) -> Result<NativeCandidatePhaseReply, NativeKernelProviderFailure> {
        Err(NativeKernelProviderFailure::Backend)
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

fn preflight_cursor(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    parent: NativeParentOrdinal,
    global: NativeRowOrdinal,
    packed: &[u8],
    ctx: &mut EvalContext<'_>,
) -> fsl_eval::simulation::NativeParentPreflight {
    match system
        .native_parent_preflight(
            parent,
            global,
            fsl_eval::simulation::model::NativeExpansionParent::Packed(packed),
            ctx,
            u64::MAX,
            u64::MAX,
        )
        .expect("the prepared provider exposes parent preflight")
        .expect("the fixture parent preflights")
    {
        fsl_eval::simulation::NativeParentPreflightResult::Ready(preflight) => preflight,
        fsl_eval::simulation::NativeParentPreflightResult::Paused { .. } => {
            panic!("unbounded fixture preflight does not pause")
        }
    }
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
        fields: vec![
            Field {
                name: "f0",
                range: Some((0, 1)),
            },
            Field {
                name: "f1",
                range: Some((0, 1)),
            },
        ],
        operations: vec![Operation {
            name: "step",
            modifies: &["f0", "f1"],
        }],
    };
    let body = concat!(
        "pre CanStep using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
    );
    let cells: [Object<'_>; 2] = [
        ("x", &[("f0", 0), ("f1", 0)]),
        ("y", &[("f0", 0), ("f1", 0)]),
    ];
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

    let mut bounded_ctx = root.exec();
    let bounded_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(19),
        NativeRowOrdinal(0),
        &predecessor,
        &mut bounded_ctx,
    );
    let mut bounded = system
        .native_expansion_cursor(
            NativeParentOrdinal(19),
            NativeRowOrdinal(0),
            &bounded_preflight,
            &mut bounded_ctx,
        )
        .expect("the bounded cursor is available")
        .expect("the bounded cursor starts");
    let (initial_output, initial_scratch) = match bounded
        .advance_bounded(fsl_eval::simulation::NativeCandidateAdvanceAllowance {
            output_bytes: 0,
            scratch_bytes: 0,
        })
        .expect("the initial pause is not a stop")
    {
        fsl_eval::simulation::NativeCandidateAdvance::Paused {
            required_output_bytes,
            required_scratch_bytes,
        } => (required_output_bytes, required_scratch_bytes),
        other => panic!("zero allowance must pause before the first row: {other:?}"),
    };
    let repeated_initial = bounded
        .advance_bounded(fsl_eval::simulation::NativeCandidateAdvanceAllowance {
            output_bytes: 0,
            scratch_bytes: 0,
        })
        .expect("repeated operation preflight pause stays resumable");
    assert!(matches!(
        repeated_initial,
        fsl_eval::simulation::NativeCandidateAdvance::Paused {
            required_output_bytes,
            required_scratch_bytes,
        } if required_output_bytes == initial_output && required_scratch_bytes == initial_scratch
    ));
    assert!(initial_output > 0 && initial_scratch > 0);
    drop(bounded);

    let mut charged_ctx = root.exec();
    let charged_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(19),
        NativeRowOrdinal(0),
        &predecessor,
        &mut charged_ctx,
    );
    let mut charged = system
        .native_expansion_cursor(
            NativeParentOrdinal(19),
            NativeRowOrdinal(0),
            &charged_preflight,
            &mut charged_ctx,
        )
        .expect("the charged cursor is available")
        .expect("the charged cursor starts");
    let first = charged
        .next_candidate()
        .expect("the first row has no provider stop")
        .expect("the first row exists");
    assert_eq!(first.ordinal.0, 0);
    assert_eq!(
        first.disposition,
        fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted
    );
    let second = charged
        .advance_bounded(fsl_eval::simulation::NativeCandidateAdvanceAllowance {
            output_bytes: u64::MAX,
            scratch_bytes: u64::MAX,
        })
        .expect("the first frame continuation succeeds");
    assert!(matches!(
        second,
        fsl_eval::simulation::NativeCandidateAdvance::Candidate { candidate, .. }
            if candidate.ordinal.0 == 1
    ));
    let pause = fsl_eval::simulation::NativeCandidateAdvanceAllowance {
        output_bytes: 0,
        scratch_bytes: 0,
    };
    let first_pause = charged
        .advance_bounded(pause)
        .expect("the next row pauses without stopping");
    let repeated_pause = charged
        .advance_bounded(pause)
        .expect("repeated pause stays resumable");
    let (required_output_bytes, required_scratch_bytes) = match (&first_pause, &repeated_pause) {
        (
            fsl_eval::simulation::NativeCandidateAdvance::Paused {
                required_output_bytes: first_output,
                required_scratch_bytes: first_scratch,
            },
            fsl_eval::simulation::NativeCandidateAdvance::Paused {
                required_output_bytes: repeated_output,
                required_scratch_bytes: repeated_scratch,
            },
        ) => {
            assert_eq!(first_output, repeated_output);
            assert_eq!(first_scratch, repeated_scratch);
            (*first_output, *first_scratch)
        }
        _ => panic!("both polls must pause at the same pending candidate"),
    };
    let resumed = charged
        .advance_bounded(fsl_eval::simulation::NativeCandidateAdvanceAllowance {
            output_bytes: required_output_bytes,
            scratch_bytes: required_scratch_bytes,
        })
        .expect("the retained candidate resumes");
    assert!(matches!(
        resumed,
        fsl_eval::simulation::NativeCandidateAdvance::Candidate { candidate, .. }
            if candidate.ordinal.0 == 2
    ));

    let mut key_ctx = root.exec();
    let key_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(20),
        NativeRowOrdinal(0),
        &predecessor,
        &mut key_ctx,
    );
    let mut key_cursor = system
        .native_expansion_cursor(
            NativeParentOrdinal(20),
            NativeRowOrdinal(0),
            &key_preflight,
            &mut key_ctx,
        )
        .expect("the key cursor is available")
        .expect("the key cursor starts");
    let emitted_successor = loop {
        let candidate = key_cursor
            .next_candidate()
            .expect("the candidate-backed key fixture has no stop")
            .expect("the fixture emits a successor");
        if candidate.disposition
            == fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor
        {
            break candidate;
        }
    };
    drop(key_cursor);
    let recomputed_key = system
        .native_transition_key_for_candidate(&emitted_successor, &mut key_ctx)
        .expect("the real candidate descriptor encodes canonically");
    let fsl_eval::simulation::NativeTransitionKeyOutcome::Encoded(emitted_key) = emitted_successor
        .transition_key
        .as_ref()
        .expect("successor carries its canonical key")
    else {
        panic!("successor key is encoded");
    };
    assert_eq!(recomputed_key.as_ref(), emitted_key.as_ref());

    for split in 0..=expected.len() {
        let mut cursor_ctx = root.exec();
        let cursor_preflight = preflight_cursor(
            &system,
            NativeParentOrdinal(17),
            NativeRowOrdinal(0),
            &predecessor,
            &mut cursor_ctx,
        );
        let mut cursor = system
            .native_expansion_cursor(
                NativeParentOrdinal(17),
                NativeRowOrdinal(0),
                &cursor_preflight,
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
    let limited_preflight = preflight_cursor(
        &limited_system,
        NativeParentOrdinal(23),
        NativeRowOrdinal(100),
        &predecessor,
        &mut cursor_budget_ctx,
    );
    let mut limited_cursor = limited_system
        .native_expansion_cursor(
            NativeParentOrdinal(23),
            NativeRowOrdinal(100),
            &limited_preflight,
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
    let stop_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(17),
        NativeRowOrdinal(90),
        &predecessor,
        &mut cursor_stop_ctx,
    );
    let mut cursor = system
        .native_expansion_cursor(
            NativeParentOrdinal(17),
            NativeRowOrdinal(90),
            &stop_preflight,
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
    let packed_view = layout
        .packed_view()
        .expect("the shared packed-layout view exports");
    assert!(
        packed_view.row_stride_bytes > packed_view.logical_byte_len,
        "the fixture layout has padded bytes after its non-byte-aligned logical row"
    );

    let packed_parent = |keys: &[&[u8]]| {
        let mut bytes = vec![0; layout.bit_len.div_ceil(8)];
        for key in keys {
            let object = layout
                .objects
                .iter()
                .find(|object| object.identity.key == *key)
                .expect("the parent object is in the model");
            bytes[object.presence_bit / 8] |= 1 << (object.presence_bit % 8);
        }
        bytes
    };
    let packed_rejected_parent = || {
        let mut bytes = packed_parent(&[b"x"]);
        let object = layout
            .objects
            .iter()
            .find(|object| object.identity.key == b"x")
            .expect("the first parent object is in the model");
        let field = &object.variants[0].fields[0];
        assert_eq!(field.bit_width, 1, "the bounded 0..1 field uses one bit");
        bytes[field.bit_offset / 8] |= 1 << (field.bit_offset % 8);
        bytes
    };
    let parents = fsl_eval::simulation::NativeParentRange::new(vec![
        fsl_eval::simulation::NativePackedParentRow {
            ordinal: NativeParentOrdinal(31),
            packed_state: packed_rejected_parent(),
        },
        fsl_eval::simulation::NativePackedParentRow {
            ordinal: NativeParentOrdinal(32),
            packed_state: vec![0; layout.bit_len.div_ceil(8)],
        },
        fsl_eval::simulation::NativePackedParentRow {
            ordinal: NativeParentOrdinal(33),
            packed_state: packed_parent(&[b"x", b"y"]),
        },
    ])
    .expect("parent ordinals are strictly increasing");
    type RangeCandidate = (
        NativeParentOrdinal,
        u128,
        NativeRowOrdinal,
        CandidateIdentity,
    );
    let mut expected = Vec::<RangeCandidate>::new();
    let mut next_global = 0_u128;
    let mut parent_counts = Vec::new();

    for parent in parents.rows() {
        let mut synchronous_ctx = root.exec();
        let mut synchronous = Vec::<RangeCandidate>::new();
        let charged = system
            .native_expand_live(
                fsl_eval::simulation::model::NativeExpansionParent::Packed(&parent.packed_state),
                &mut synchronous_ctx,
                &mut |candidate, _ctx| {
                    let global = next_global
                        .checked_add(candidate.ordinal.0)
                        .expect("the parent range global ordinal fits");
                    synchronous.push((
                        parent.ordinal,
                        candidate.ordinal.0,
                        NativeRowOrdinal(global),
                        candidate_identity(candidate),
                    ));
                    Ok(())
                },
            )
            .expect("the actual prepared provider supports synchronous expansion")
            .expect("the synchronous parent expansion completes");
        assert_eq!(u64::try_from(synchronous.len()).unwrap(), charged);
        parent_counts.push(synchronous.len());
        expected.extend(synchronous);
        next_global = next_global
            .checked_add(charged.into())
            .expect("the parent range global ordinal fits");
    }

    assert_eq!(parent_counts[0], 1, "the first parent emits one candidate");
    assert_eq!(parent_counts[1], 0, "the absent parent emits no candidates");
    assert!(
        parent_counts[2] >= 2,
        "the final parent has multiple candidates for its local limit stop"
    );
    assert_eq!(
        expected[0].3 .4,
        fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionRejected
    );
    assert_eq!(
        next_global,
        parent_counts[0] as u128 + parent_counts[2] as u128,
        "the empty parent consumes no global candidate ordinals"
    );

    let mut actual = Vec::<RangeCandidate>::new();
    let mut terminal_parents = Vec::new();
    let mut range_ctx = root.exec();
    let page_limit = fsl_eval::simulation::NativeCandidateRange::new(
        std::num::NonZeroUsize::new(1).expect("one is a nonzero page size"),
    );
    let summary = system
        .native_expand_range(&parents, page_limit, &mut range_ctx, &mut |page| {
            assert!(page.events.len() <= 1, "each page respects its row limit");
            if page.terminal {
                terminal_parents.push(page.parent);
            }
            for event in page.events {
                match event {
                    fsl_eval::simulation::NativeExpansionPageEvent::Candidate(candidate) => {
                        assert_eq!(candidate.parent, page.parent);
                        actual.push((
                            page.parent,
                            candidate.ordinal.0,
                            candidate.global_ordinal,
                            candidate_identity(candidate),
                        ));
                    }
                    fsl_eval::simulation::NativeExpansionPageEvent::Invariant(_) => {
                        panic!("the fixture has no invariant events")
                    }
                }
            }
            Ok::<(), std::convert::Infallible>(())
        })
        .expect("the actual prepared provider supports ordered parent ranges")
        .expect("the complete ordered parent range succeeds");
    assert_eq!(actual, expected, "range order and global ordinals match");
    assert_eq!(
        terminal_parents,
        vec![
            NativeParentOrdinal(31),
            NativeParentOrdinal(32),
            NativeParentOrdinal(33)
        ]
    );
    assert_eq!(summary.parents, 3);
    assert_eq!(summary.candidates, expected.len() as u128);
    assert_eq!(summary.charged, expected.len() as u128);
    assert_eq!(summary.pages, expected.len() as u128 + 3);

    let row_arena = fsl_eval::simulation::ModelRowArena::try_new()
        .expect("the stored-parent fixture row arena allocates");
    let stored_ids = parents
        .rows()
        .iter()
        .map(|parent| {
            let padded = packed_view
                .pad_logical_row(&parent.packed_state)
                .expect("the logical fixture row pads to the declared stride");
            row_arena
                .intern(&padded)
                .expect("the packed parent is interned without changing its bytes")
        })
        .collect::<Vec<_>>();
    let stored_rows = parents
        .rows()
        .iter()
        .zip(&stored_ids)
        .map(|(parent, row)| fsl_eval::simulation::NativeStoredParentRow::new(parent.ordinal, row))
        .collect::<Vec<_>>();
    let mut stored_range = fsl_eval::simulation::NativeStoredParentRange::new(
        &system,
        &row_arena,
        &stored_rows,
        &setup_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(0),
    )
    .expect("stored parent ordinals are strictly increasing");
    let mut stored_range_ctx = root.exec();
    let mut stored_actual = Vec::<RangeCandidate>::new();
    loop {
        let global_before = stored_range.next_global_ordinal();
        let mut session =
            match stored_range.start_next_parent(&mut stored_range_ctx, u64::MAX, u64::MAX) {
                Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Ready(session)) => session,
                Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Complete) => break,
                Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Paused { .. }) => {
                    panic!("unbounded stored-parent preflight does not pause")
                }
                Err(error) => panic!("the stored parent starts without error: {error:?}"),
            };

        let (paused, paused_custody) = session.next_page(1, u64::MAX, 0).into_parts();
        assert!(paused_custody.is_none(), "raw stored rows have no sidecar");
        assert!(
            matches!(
                paused.state,
                fsl_eval::simulation::NativeExpansionPageState::Paused { .. }
            ),
            "zero scratch allowance pauses before advancing the retained cursor"
        );
        assert_eq!(
            paused.next_local_ordinal,
            fsl_eval::simulation::NativeExpansionOrdinal(0),
            "a bounded pause leaves the parent-local ordinal unchanged"
        );
        assert_eq!(
            paused.next_global_ordinal, global_before,
            "a bounded pause leaves the range-global ordinal unchanged"
        );

        let mut output_cap = 1_000_000;
        let mut scratch_cap = 1_000_000;
        let (mut page, mut page_custody) =
            session.next_page(1, output_cap, scratch_cap).into_parts();
        loop {
            assert!(page_custody.is_none(), "raw stored rows have no sidecar");
            assert!(page.events.len() <= 1, "stored pages respect the row limit");
            for event in page.events {
                match event {
                    fsl_eval::simulation::NativeExpansionPageEvent::Candidate(candidate) => {
                        stored_actual.push((
                            candidate.parent,
                            candidate.ordinal.0,
                            candidate.global_ordinal,
                            candidate_identity(candidate),
                        ));
                    }
                    fsl_eval::simulation::NativeExpansionPageEvent::Invariant(_) => {
                        panic!("the fixture has no invariant events")
                    }
                }
            }
            match page.state {
                fsl_eval::simulation::NativeExpansionPageState::Complete => {
                    assert!(page.output_bytes <= output_cap);
                    assert!(page.scratch_bytes <= scratch_cap);
                    break;
                }
                fsl_eval::simulation::NativeExpansionPageState::More => {
                    assert!(page.output_bytes <= output_cap);
                    assert!(page.scratch_bytes <= scratch_cap);
                    (page, page_custody) =
                        session.next_page(1, output_cap, scratch_cap).into_parts();
                }
                fsl_eval::simulation::NativeExpansionPageState::Paused {
                    required_output_bytes,
                    required_scratch_bytes,
                    ..
                } => {
                    let next_output_cap = output_cap.max(required_output_bytes);
                    let next_scratch_cap = scratch_cap.max(required_scratch_bytes);
                    assert!(
                        next_output_cap > output_cap || next_scratch_cap > scratch_cap,
                        "a reported page pause gives a larger retry bound"
                    );
                    output_cap = next_output_cap;
                    scratch_cap = next_scratch_cap;
                    (page, page_custody) =
                        session.next_page(1, output_cap, scratch_cap).into_parts();
                }
                other => panic!("the stored parent completes without a stop: {other:?}"),
            }
        }
    }
    assert!(stored_range.is_complete());
    assert_eq!(
        stored_actual, expected,
        "row-backed pages preserve candidate identity, order, and global ordinals"
    );

    let wrong_owner_arena = fsl_eval::simulation::ModelRowArena::try_new()
        .expect("the wrong-owner fixture arena allocates");
    let wrong_owner_padded = packed_view
        .pad_logical_row(&parents.rows()[0].packed_state)
        .expect("the wrong-owner fixture row pads");
    let wrong_owner_id = wrong_owner_arena
        .intern(&wrong_owner_padded)
        .expect("the wrong-owner row is interned");
    let wrong_owner_rows = [fsl_eval::simulation::NativeStoredParentRow::new(
        parents.rows()[0].ordinal,
        &wrong_owner_id,
    )];
    let mut wrong_owner_range = fsl_eval::simulation::NativeStoredParentRange::new(
        &system,
        &row_arena,
        &wrong_owner_rows,
        &setup_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(0),
    )
    .expect("a single stored parent has a valid ordinal");
    let mut wrong_owner_ctx = root.exec();
    match wrong_owner_range.start_next_parent(&mut wrong_owner_ctx, u64::MAX, u64::MAX) {
        Err(fsl_eval::simulation::NativeStoredParentStartError::RowStorage {
            error: fsl_eval::simulation::ModelRowError::WrongOwner,
            ..
        }) => {}
        Ok(_) => panic!("the wrong-owner row must be rejected by its arena"),
        Err(other) => panic!("the row arena returns the exact wrong-owner error: {other:?}"),
    }

    let mut nonzero_padding = packed_view
        .pad_logical_row(&parents.rows()[0].packed_state)
        .expect("the malformed-row fixture first pads correctly");
    nonzero_padding[packed_view.logical_byte_len] = 1;
    let nonzero_padding_id = row_arena
        .intern(&nonzero_padding)
        .expect("the malformed padded row is interned");
    let nonzero_padding_rows = [fsl_eval::simulation::NativeStoredParentRow::new(
        parents.rows()[0].ordinal,
        &nonzero_padding_id,
    )];
    let mut nonzero_padding_range = fsl_eval::simulation::NativeStoredParentRange::new(
        &system,
        &row_arena,
        &nonzero_padding_rows,
        &setup_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(0),
    )
    .expect("a single malformed parent still has a valid ordinal");
    let mut nonzero_padding_ctx = root.exec();
    match nonzero_padding_range.start_next_parent(&mut nonzero_padding_ctx, u64::MAX, u64::MAX) {
        Err(fsl_eval::simulation::NativeStoredParentStartError::PackedRow {
            error: fsl_eval::simulation::NativePackedRowError::NonzeroPadding,
            ..
        }) => {}
        Ok(_) => panic!("nonzero row padding must be rejected before preflight"),
        Err(other) => panic!("the packed-row validator reports its exact error: {other:?}"),
    }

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

    let mut limited_actual = Vec::<RangeCandidate>::new();
    let mut limited_range_ctx = root.exec();
    let limited_range_result = limited_system
        .native_expand_range(&parents, page_limit, &mut limited_range_ctx, &mut |page| {
            for event in page.events {
                match event {
                    fsl_eval::simulation::NativeExpansionPageEvent::Candidate(candidate) => {
                        limited_actual.push((
                            page.parent,
                            candidate.ordinal.0,
                            candidate.global_ordinal,
                            candidate_identity(candidate),
                        ));
                    }
                    fsl_eval::simulation::NativeExpansionPageEvent::Invariant(_) => {
                        panic!("the fixture has no invariant events")
                    }
                }
            }
            Ok::<(), std::convert::Infallible>(())
        })
        .expect("the limited provider supports ordered parent ranges");
    let range_stop = match limited_range_result {
        Err(fsl_eval::simulation::NativeExpansionRangeError::Stop(stop)) => stop,
        other => panic!("the final parent reaches its candidate limit: {other:?}"),
    };
    let expected_prefix = expected
        .iter()
        .take(parent_counts[0] + 1)
        .cloned()
        .collect::<Vec<_>>();
    assert_eq!(limited_actual, expected_prefix);
    assert_eq!(range_stop.parent, NativeParentOrdinal(33));
    assert_eq!(range_stop.ordinal.0, 1);
    assert_eq!(range_stop.global_ordinal, Some(NativeRowOrdinal(2)));
    match range_stop.error {
        fsl_eval::simulation::NativeExpansionError::Semantic(stop) => assert_eq!(
            stop.failure.limit(),
            Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates)
        ),
        other => panic!("the candidate limit remains semantic: {other:?}"),
    }
}

#[trace("FR-1070-AC-1")]
#[test]
fn stored_session_emits_no_postcondition_candidates_with_write_and_invariant_events() {
    let model = Model {
        package: "test/native-stored-event-contract",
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
    let body = "invariant Safe using v on M::Cell at current { self.f0 <= 1 }\n";
    let cells: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let world = World::new(model, body, &[&cells]);
    let mut subject = world.subject(&["x"]);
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
    let packed_view = layout
        .packed_view()
        .expect("the shared packed-layout view exports");
    let mut parent = vec![0; layout.bit_len.div_ceil(8)];
    let object = layout
        .objects
        .iter()
        .find(|object| object.identity.key == b"x")
        .expect("the parent object is in the model");
    parent[object.presence_bit / 8] |= 1 << (object.presence_bit % 8);

    let arena = fsl_eval::simulation::ModelRowArena::try_new()
        .expect("the event-contract row arena allocates");
    let padded = packed_view
        .pad_logical_row(&parent)
        .expect("the parent row pads to the shared stride");
    let row = arena
        .intern(&padded)
        .expect("the packed parent is interned");
    let rows = [fsl_eval::simulation::NativeStoredParentRow::new(
        NativeParentOrdinal(41),
        &row,
    )];
    let mut range = fsl_eval::simulation::NativeStoredParentRange::new(
        &system,
        &arena,
        &rows,
        &setup_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(700),
    )
    .expect("the single stored parent has a valid order");
    let mut run_ctx = root.exec();
    let mut session = match range.start_next_parent(&mut run_ctx, u64::MAX, u64::MAX) {
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Ready(session)) => session,
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Complete) => {
            panic!("the nonempty stored-parent range is not complete")
        }
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Paused { .. }) => {
            panic!("unbounded stored-parent preflight does not pause")
        }
        Err(error) => panic!("the stored parent opens its retained session: {error:?}"),
    };

    let mut events = Vec::new();
    loop {
        let (page, custody) = session.next_page(1, u64::MAX, u64::MAX).into_parts();
        assert!(custody.is_none(), "raw stored rows have no sidecar");
        assert!(
            page.events.len() <= 1,
            "each page respects its event-row bound"
        );
        events.extend(page.events);
        match page.state {
            fsl_eval::simulation::NativeExpansionPageState::Complete => break,
            fsl_eval::simulation::NativeExpansionPageState::More => {}
            other => panic!("the no-postcondition stream completes: {other:?}"),
        }
    }

    let mut event_order = Vec::new();
    let mut candidate_ordinals = Vec::new();
    let mut successors = Vec::new();
    for event in events {
        match event {
            fsl_eval::simulation::NativeExpansionPageEvent::Invariant(outcome) => {
                event_order.push("invariant");
                assert_eq!(outcome.invariant, 0);
                assert_eq!(outcome.object, Some(0));
                assert!(!outcome.violated);
            }
            fsl_eval::simulation::NativeExpansionPageEvent::Candidate(candidate) => {
                event_order.push(match candidate.disposition {
                    fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted => {
                        "precondition"
                    }
                    fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor => {
                        "successor"
                    }
                    other => panic!("the operation emits only accepted invocations and successors: {other:?}"),
                });
                assert!(candidate
                    .model
                    .operations
                    .get(candidate.operation as usize)
                    .expect("the emitted operation is in its model")
                    .postconditions
                    .is_empty());
                assert_eq!(candidate.parent, NativeParentOrdinal(41));
                assert_eq!(candidate.global_ordinal.0, 700 + candidate.ordinal.0);
                candidate_ordinals.push(candidate.ordinal.0);
                match candidate.disposition {
                    fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted => {
                        assert!(candidate.post_state.is_none());
                        assert!(candidate.writes.is_empty());
                    }
                    fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor => {
                        assert!(candidate.post_state.is_some());
                        assert_eq!(candidate.writes.len(), 1);
                        assert_eq!(candidate.writes[0].object, 0);
                        assert_eq!(candidate.writes[0].field, 0);
                        assert!(candidate.transition_key.is_some());
                        successors.push(candidate);
                    }
                    other => panic!("the operation emits only accepted invocations and successors: {other:?}"),
                }
            }
        }
    }
    assert_eq!(
        event_order,
        ["invariant", "precondition", "successor", "successor"],
        "the invariant, invocation and frame events retain their order"
    );
    assert_eq!(
        successors.len(),
        2,
        "both no-postcondition frame candidates emit"
    );
    assert_eq!(candidate_ordinals, [0, 1, 2]);
    assert_eq!(successors[0].ordinal.0, 1);
    assert_eq!(successors[1].ordinal.0, 2);
    drop(session);
    assert!(range.is_complete());
}

#[test]
#[trace("FR-1070-AC-1", "FR-226-AC-13")]
fn stored_session_pages_preserve_reference_origin_custody_and_write_order() {
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
        SubjectRunLimits,
    };
    use fsl_semantics::check::PackageDeclarations;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
    use std::collections::BTreeMap;

    let root = TestRoot::new();
    let mut setup_ctx = root.exec();
    let mut model: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("reference-bearing model JSON");
    let config_version = model["types"]
        .as_array_mut()
        .expect("model types")
        .iter_mut()
        .find(|object| object["identity"] == "ix://example/config-version/ConfigVersion")
        .expect("reference-bearing object type");
    for operation in config_version["operations"]
        .as_array_mut()
        .expect("model operations")
    {
        let operation = operation.as_object_mut().expect("operation object");
        let _ = operation.remove("returns");
        operation["frame"]["modifies"] = serde_json::Value::Array(vec![serde_json::Value::String(
            "ix://example/config-version/ConfigVersion/parent".to_owned(),
        )]);
    }
    let model_bytes = serde_json::to_vec(&model).expect("model with bounded finite operation");
    let models = fsl_model_intake::package_input(
        [model_bytes.as_slice()],
        setup_ctx.bounds(),
        setup_ctx.builder(),
    )
    .expect("original reference-bearing model");
    let parser = fsl_cst::ParserContext::new();
    let text = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: Reference<M::ConfigVersion>) on origin {
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#;
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "origin-stored-session"),
        "origin-stored-session.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("origin session protocol parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("origin session forms");
    let selected = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &models,
        ModelNormalizationLimits::default(),
        setup_ctx.bounds(),
        setup_ctx.builder(),
    )
    .expect("reference-bearing model admission");
    let source = fsl_package::CheckedPackage::link(
        PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "origin-stored-session".to_owned(),
            unit,
            selected,
            Vec::new(),
            setup_ctx.bounds(),
            setup_ctx.builder(),
        )
        .expect("origin session declarations")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("origin session model checks"),
    );
    let initial = DocumentRef {
        authority: "test".to_owned(),
        identity: "origin-stored-session-state".to_owned(),
    };
    let snapshot = serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "origin-stored-session-state"},
        "observation": "current", "model": {"identity": "example/config-version"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://example/config-version/config_history",
            "complete": true, "objects": [{"key": "c1", "type": "ix://example/config-version/ConfigVersion",
                "fields": {"versionNumber": {"integer": "1"}, "parent": {"present": {"reference": {"population": "ix://example/config-version/config_history", "key": "c2"}}}}},
                {"key": "c2", "type": "ix://example/config-version/ConfigVersion", "fields": {"versionNumber": {"integer": "2"}, "parent": {"absent": {}}}}]}]
    }))
    .expect("origin session snapshot serializes");
    let snapshots = BTreeMap::from([(initial.clone(), snapshot)]);
    let population = filament_checked::key::DeclarationKey {
        package: "example/config-version".to_owned(),
        node: "ix://example/config-version/config_history".to_owned(),
    };
    let request = ModelSimulationRequest {
        input: ModelCheckInput::source(&source)
            .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler)),
        packages: &models,
        snapshots: &snapshots,
        initial: vec![initial],
        universes: vec![PopulationUniverse {
            population,
            keys: vec!["c1".to_owned(), "c2".to_owned()],
        }],
        limits: SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 100,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let system = ModelSystem::new(request, &mut setup_ctx).expect("origin model system");
    assert!(system
        .prepare_native_successors(&setup_ctx, &mut PreparationMeter)
        .expect("reference-bearing native provider prepares"));
    let initial_ctx = root.exec();
    let state = system
        .generated_initial()
        .pull(&initial_ctx)
        .expect("generated reference state")
        .expect("the fixture generates an initial state");

    let packed = system
        .pack_state(&state, &initial_ctx)
        .expect("reference state packs")
        .expect("the finite reference state is admitted");
    let logical_len = system
        .packed_layout(&initial_ctx)
        .expect("reference packed layout")
        .expect("the finite reference state has a packed layout")
        .logical_byte_len();
    let mut expected_ctx = root.exec();
    let expected_writes = packed
        .with_row_bytes(|bytes| {
            let mut writes = Vec::new();
            system
                .native_expand_live(
                    fsl_eval::simulation::NativeExpansionParent::Packed(
                        bytes
                            .get(..logical_len)
                            .expect("packed logical state bytes"),
                    ),
                    &mut expected_ctx,
                    &mut |candidate, _| {
                        writes.push(candidate.writes.clone());
                        Ok::<(), fsl_eval::simulation::ExpansionFailure>(())
                    },
                )
                .expect("prepared provider supports exact expansion")
                .expect("reference parent expansion completes");
            writes
        })
        .expect("packed state row remains live");
    let mut materialize_ctx = root.exec();
    let materialized = system
        .materialize_native_expansion(&state, &mut materialize_ctx)
        .expect("synchronous producer materializes reference successors");
    let expected_origin_indices = materialized
        .successors
        .iter()
        .map(|(_, successor)| {
            successor
                .product_test_origin_custody()
                .map(|(indices, _)| format!("{indices:?}"))
                .expect("reference-bearing successors retain origin indices")
        })
        .collect::<Vec<_>>();

    let arena =
        fsl_eval::simulation::ModelRowArena::try_new().expect("origin parent arena allocates");
    let parent = fsl_eval::simulation::NativeStoredParentRow::from_model_state(
        NativeParentOrdinal(91),
        &arena,
        &system,
        &state,
        &initial_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
    )
    .expect("row and exact origin sidecar pair together");
    let next_row = parent.row().clone();
    let rows = [
        parent,
        fsl_eval::simulation::NativeStoredParentRow::new(NativeParentOrdinal(92), &next_row),
    ];
    let mut range = fsl_eval::simulation::NativeStoredParentRange::new(
        &system,
        &arena,
        &rows,
        &initial_ctx,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(0),
    )
    .expect("one owner-validated parent");
    let mut run_ctx = root.exec();
    let mut session = match range.start_next_parent(&mut run_ctx, u64::MAX, u64::MAX) {
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Ready(session)) => session,
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Complete) => {
            panic!("the reference-bearing parent range is nonempty")
        }
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Paused { .. }) => {
            panic!("unbounded origin parent preflight does not pause")
        }
        Err(error) => panic!("origin parent session starts: {error:?}"),
    };

    let mut sidecar_identity = None;
    let mut page_writes = Vec::new();
    let mut page_origin_deltas = Vec::new();
    loop {
        let page = session.next_page(1, u64::MAX, u64::MAX);
        let sidecar = page
            .origin_custody()
            .expect("every page retains its exact reference-origin sidecar");
        assert_eq!(sidecar.parent(), NativeParentOrdinal(91));
        match (
            sidecar.writes(),
            state
                .product_test_origin_custody()
                .and_then(|(_, writes)| writes),
        ) {
            (Some(actual), Some(expected)) => {
                assert!(std::sync::Arc::ptr_eq(actual, expected));
            }
            (None, None) => {}
            _ => panic!("stored parent preserves the exact optional write-mask root"),
        }
        let identity = std::ptr::from_ref(sidecar);
        assert!(sidecar_identity.is_none_or(|first| first == identity));
        sidecar_identity = Some(identity);
        let delta_ctx = root.exec();
        let origin_page = page
            .candidate_origin_deltas(&system, &delta_ctx, &mut || {
                Ok::<(), std::convert::Infallible>(())
            })
            .expect("bounded candidate page exports origin deltas")
            .expect("reference-bearing parent exports its write origins");
        assert_eq!(origin_page.parent(), NativeParentOrdinal(91));
        for delta in origin_page.deltas() {
            assert_eq!(delta.parent(), NativeParentOrdinal(91));
            assert_eq!(delta.global_ordinal().0, delta.ordinal().0);
            assert_eq!(delta.writes().len(), 2);
            assert!(delta.writes().iter().all(|write| write
                .holder()
                .population
                .node
                .ends_with("/config_history")));
            assert_eq!(delta.writes()[0].holder().key, b"c1");
            assert_eq!(delta.writes()[1].holder().key, b"c2");
            assert!(delta
                .writes()
                .iter()
                .all(|write| write.field().node.ends_with("/parent")));
            page_origin_deltas.push((delta.ordinal().0, format!("{:?}", delta.indices())));
        }
        for event in &page.events {
            if let fsl_eval::simulation::NativeExpansionPageEvent::Candidate(candidate) = event {
                page_writes.push(candidate.writes.clone());
            }
        }
        if matches!(
            &page.state,
            fsl_eval::simulation::NativeExpansionPageState::Complete
        ) {
            break;
        }
        assert!(matches!(
            &page.state,
            fsl_eval::simulation::NativeExpansionPageState::More
        ));
    }
    assert_eq!(page_writes, expected_writes);
    assert!(page_writes.iter().any(|writes| !writes.is_empty()));
    assert_eq!(page_origin_deltas.len(), expected_origin_indices.len());
    for ((ordinal, indices), expected) in page_origin_deltas.iter().zip(&expected_origin_indices) {
        assert!(ordinal > &0, "accepted invocations do not produce deltas");
        assert_eq!(
            indices, expected,
            "bounded and synchronous origin results match"
        );
    }
    let repeated_terminal = session.next_page(1, u64::MAX, u64::MAX);
    assert_eq!(repeated_terminal.parent, NativeParentOrdinal(91));
    assert!(matches!(
        &repeated_terminal.state,
        fsl_eval::simulation::NativeExpansionPageState::Complete
    ));
    let repeated_sidecar = repeated_terminal
        .origin_custody()
        .expect("repeated terminal page retains the completed parent's custody");
    assert_eq!(
        std::ptr::from_ref(repeated_sidecar),
        sidecar_identity.expect("the first page captured the sidecar identity")
    );

    let plain_model = Model {
        package: "test/native-stored-no-origin-sidecar",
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
    let plain_cells: [Object<'_>; 1] = [("x", &[("f0", 0)])];
    let plain_world = World::new(plain_model, "", &[&plain_cells]);
    let mut plain_subject = plain_world.subject(&["x"]);
    plain_subject.simulation.input = plain_subject
        .simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let mut plain_setup = root.exec();
    let plain_system = ModelSystem::new(plain_subject.simulation, &mut plain_setup)
        .expect("reference-free finite model admits");
    assert!(plain_system
        .prepare_native_successors(&plain_setup, &mut PreparationMeter)
        .expect("reference-free provider prepares"));
    let plain_state = plain_system
        .generated_initial()
        .pull(&plain_setup)
        .expect("reference-free initial generator")
        .expect("reference-free state exists");
    let plain_arena = fsl_eval::simulation::ModelRowArena::try_new()
        .expect("reference-free parent arena allocates");
    let plain_parent = fsl_eval::simulation::NativeStoredParentRow::from_model_state(
        NativeParentOrdinal(92),
        &plain_arena,
        &plain_system,
        &plain_state,
        &plain_setup,
        &mut || Ok::<(), std::convert::Infallible>(()),
    )
    .expect("reference-free row packs without origin storage");
    let plain_rows = [plain_parent];
    let mut plain_range = fsl_eval::simulation::NativeStoredParentRange::new(
        &plain_system,
        &plain_arena,
        &plain_rows,
        &plain_setup,
        &mut || Ok::<(), std::convert::Infallible>(()),
        NativeRowOrdinal(0),
    )
    .expect("reference-free parent order is valid");
    let mut plain_run = root.exec();
    let mut plain_session = match plain_range.start_next_parent(&mut plain_run, u64::MAX, u64::MAX)
    {
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Ready(session)) => session,
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Complete) => {
            panic!("reference-free parent range is nonempty")
        }
        Ok(fsl_eval::simulation::NativeStoredParentSessionStart::Paused { .. }) => {
            panic!("unbounded reference-free parent does not pause")
        }
        Err(error) => panic!("reference-free parent session starts: {error:?}"),
    };
    let plain_page = plain_session.next_page(1, u64::MAX, u64::MAX);
    assert!(plain_page.origin_custody().is_none());
    let plain_delta_ctx = root.exec();
    assert!(plain_page
        .candidate_origin_deltas(&plain_system, &plain_delta_ctx, &mut || Ok::<
            (),
            std::convert::Infallible,
        >(()),)
        .expect("reference-free pages need no origin work")
        .is_none());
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

#[trace("FR-1070-AC-1")]
#[test]
fn observed_phase_session_checks_selected_clauses_before_cpu_evaluation() {
    let model = Model {
        package: "test/native-phase-session",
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
        "pre Bounds using v on M::Cell::step { self.f0 = 0 or self.f0 = 1 }\n",
        "pre Enabled using v on M::Cell::step { self.f0 = 0 }\n",
        "post Step using v on M::Cell::step { pre(self.f0) = 0 and self.f0 = 1 }\n",
    );
    let cells: [Object<'_>; 2] = [("x", &[("f0", 0)]), ("y", &[("f0", 1)])];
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
        .expect("the compiled provider prepares"));

    let ir = system
        .native_model_ir(&setup_ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the same admitted model exports")
        .expect("the model has a finite native layout");
    let mut verifier_meter = PreparationMeter;
    let prepared_verifier = fsl_jit::NativeModelCompiler
        .prepare(ir, &mut verifier_meter)
        .expect("the same checked model compiles for phase comparison");
    let verifier = prepared_verifier
        .candidate_phase_verifier(0)
        .expect("the operation phase verifier binds");
    let mut observer = RecordingPhaseObserver {
        verifier,
        seen: Vec::new(),
    };

    let layout = system
        .native_state_layout(&setup_ctx, &mut || Ok::<(), std::convert::Infallible>(()))
        .expect("the packed layout exports");
    let mut predecessor = vec![0; layout.bit_len.div_ceil(8)];
    for (key, value) in [(b"x".as_slice(), 0), (b"y".as_slice(), 1)] {
        let object = layout
            .objects
            .iter()
            .find(|object| object.identity.key == key)
            .expect("each parent object is in the packed layout");
        predecessor[object.presence_bit / 8] |= 1 << (object.presence_bit % 8);
        let field = &object.variants[0].fields[0];
        if value != 0 {
            predecessor[field.bit_offset / 8] |= 1 << (field.bit_offset % 8);
        }
    }
    let mut cursor_ctx = root.exec();
    let observed_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(41),
        NativeRowOrdinal(100),
        &predecessor,
        &mut cursor_ctx,
    );
    let mut cursor = system
        .native_expansion_cursor_with_observer(
            NativeParentOrdinal(41),
            NativeRowOrdinal(100),
            &observed_preflight,
            &mut cursor_ctx,
            &mut observer,
        )
        .expect("the compiled provider has an observed session")
        .expect("the observed session starts");
    let mut dispositions = Vec::new();
    while let Some(candidate) = cursor
        .next_candidate()
        .expect("the same-input verifier agrees with CPU evaluation")
    {
        dispositions.push(candidate.disposition);
    }
    drop(cursor);
    assert_eq!(
        dispositions,
        vec![
            fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionAccepted,
            fsl_eval::simulation::NativeExpansionCandidateDisposition::PostconditionRejected,
            fsl_eval::simulation::NativeExpansionCandidateDisposition::Successor,
            fsl_eval::simulation::NativeExpansionCandidateDisposition::PreconditionRejected,
        ]
    );
    assert_eq!(
        observer.seen,
        vec![
            (
                NativeCandidatePhase::Precondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(100),
                Some(0),
                None
            ),
            (
                NativeCandidatePhase::Precondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(100),
                Some(1),
                None
            ),
            (
                NativeCandidatePhase::Postcondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(101),
                None,
                Some(0)
            ),
            (
                NativeCandidatePhase::Postcondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(102),
                None,
                Some(0)
            ),
            (
                NativeCandidatePhase::Precondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(103),
                Some(0),
                None
            ),
            (
                NativeCandidatePhase::Precondition,
                NativeParentOrdinal(41),
                NativeRowOrdinal(103),
                Some(1),
                None
            ),
        ],
        "each bounded one-row hook follows canonical candidate and clause order"
    );

    let binding = NativeCandidatePhaseObserver::binding(&observer, 0)
        .expect("operation binding remains available")
        .clone();
    let mut failing_observer = FailingPhaseObserver { binding };
    let mut failure_ctx = root.exec();
    let failure_preflight = preflight_cursor(
        &system,
        NativeParentOrdinal(41),
        NativeRowOrdinal(100),
        &predecessor,
        &mut failure_ctx,
    );
    let mut failing_cursor = system
        .native_expansion_cursor_with_observer(
            NativeParentOrdinal(41),
            NativeRowOrdinal(100),
            &failure_preflight,
            &mut failure_ctx,
            &mut failing_observer,
        )
        .expect("the compiled provider has an observed session")
        .expect("the failing observer binds");
    assert!(matches!(
        failing_cursor.next_candidate(),
        Err(stop)
            if stop.parent == NativeParentOrdinal(41)
                && stop.ordinal == fsl_eval::simulation::NativeExpansionOrdinal(0)
                && stop.global_ordinal == Some(NativeRowOrdinal(100))
                && matches!(
                    stop.error,
                    fsl_eval::simulation::NativeExpansionError::Provider(provider_stop)
                        if provider_stop.failure == NativeKernelProviderFailure::Backend
                )
    ));
}
