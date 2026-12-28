// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native and reference EN-1 parity over the admitted finite model catalogue.

use filament_checked::model::temporal::FormulaNodeId;
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_engine_explicit::model_check::{prepare_native_successors, NativePreparationRoute};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::{
    model::{ModelSimState, ModelSystem},
    ExpansionFailure, ExplorationLimits, NativeCandidatePhaseDisposition,
    NativeCandidatePhaseOutcome, NativeExpansionOrdinal, NativeExpansionParent, NativeExpression,
    NativeLiteral, NativePostconditionBatch, NativePostconditionIdentity,
    NativePreparedCandidateRow, TransitionSystem,
};
use fsl_eval::temporal::AtomReading;
use fsl_replay::{ModelCheckItem, ModelCheckLimits};
use fsl_route::reductions::Reductions;
use ix_trace_rs::trace;

use crate::route::TestRoot;
use crate::state_space_catalogue::{Case, Family};

const CLAIM: &str =
    "temporal NativeOracle using t over (c: M::Cell) on origin { always holds(c.f0 = 0) }\n";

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

struct NativeFlagLetters<'a> {
    world: &'a crate::graph_world::World,
    flag_value: bool,
}

impl ModelLetters for NativeFlagLetters<'_> {
    crate::letters::unguarded!();

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(
            if self.world.boolean(state, &instance.key, "flag") == self.flag_value {
                AtomReading::True
            } else {
                AtomReading::False
            },
        )
    }

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::letters::Reads {
        crate::letters::unread()
    }
}

fn checked_case(case: &Case) -> crate::graph_world::World {
    let world = case.world_with(CLAIM);
    assert_eq!(world.package.checked().temporal_clauses().len(), 1);
    world
}

fn outcome(
    case: &Case,
    workers: usize,
    reference: bool,
    max_states: usize,
) -> (fsl_replay::ModelCheckOutcome, NativePreparationRoute) {
    let world = checked_case(case);
    let mut subject = world.subject(&["x"]);
    if reference {
        subject.simulation.input = subject
            .simulation
            .input
            .clone()
            .with_reference_successors_for_test();
    }
    let letters = CounterZeroLetters { world: &world };
    let root = TestRoot::new();
    let request = ModelCheckRequest {
        native_prepare_limits: Default::default(),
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
        limits: ModelCheckLimits {
            limits: ExplorationLimits {
                max_states,
                ..ExplorationLimits::default()
            },
            ..ModelCheckLimits::default()
        },
        reductions: Reductions::default(),
        smt_encoding: Default::default(),
        smt_run: Default::default(),
    };
    let mut ctx = root.exec();
    let system = ModelSystem::new(request.subject.simulation.clone(), &mut ctx)
        .expect("the direct native preparation probe admits the reference system");
    let route = prepare_native_successors(&request, &system, &mut ctx)
        .expect("the direct native preparation probe returns a route");
    assert_eq!(
        route,
        if reference {
            NativePreparationRoute::Reference
        } else {
            NativePreparationRoute::Native
        },
        "direct native preparation returned an unexpected route for {}: {route:?}",
        case.name,
    );
    drop(system);
    let result =
        check_model(request, &mut root.exec()).expect("the checked finite model produces a result");
    (result, route)
}

fn assert_worker_parity(case: &Case, max_states: usize) {
    for workers in [1, 2, 4] {
        eprintln!("case-start {} workers={workers} route=reference", case.name);
        let (reference, _) = outcome(case, workers, true, max_states);
        eprintln!("case-start {} workers={workers} route=native", case.name);
        let (native, route) = outcome(case, workers, false, max_states);
        assert_eq!(
        format!("{native:?}"),
        format!("{reference:?}"),
        "result, ordered counterexample, or budget stop varies for {} at {workers} workers with max_states={max_states}",
        case.name,
    );
        assert_eq!(route, NativePreparationRoute::Native);
        eprintln!("case-finish {} workers={workers} route=native", case.name);
    }
}

fn assert_family(family: Family) {
    let cases: Vec<_> = Case::catalogue()
        .into_iter()
        .filter(|case| case.family == family)
        .collect();
    assert!(
        !cases.is_empty(),
        "the family must be present in the catalogue"
    );
    for case in cases {
        assert_worker_parity(&case, usize::MAX);
    }
}

#[test]
fn native_smallest_counter_grid_matches_reference_at_one_worker() {
    let case = Case::catalogue()
        .into_iter()
        .find(|case| case.name == "counter grid n=1,m=5")
        .expect("the smallest counter-grid case exists");
    assert_worker_parity(&case, usize::MAX);
}

#[test]
fn compiled_postcondition_verifier_returns_same_input_results_with_original_ordinals() {
    use fsl_eval::simulation::NativeRowOrdinal;

    let model = crate::graph_world::Model {
        package: "test/native-postcondition-verifier",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![crate::graph_world::Field {
            name: "flag",
            range: None,
            boolean: true,
        }],
        operations: vec![crate::graph_world::Operation {
            name: "select",
            modifies: &["flag"],
        }],
    };
    let body = format!(
        "pre Select using v on M::Cell::select {{ self.flag = false }}\n\
         post Selected using v on M::Cell::select {{ self.flag = true }}\n\
         temporal NativeOracle using t over (c: M::Cell) on origin {{ always holds(c.flag = false) }}\n"
    );
    let profile = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
    let cell: [crate::graph_world::Object<'_>; 1] = [("x", &[("flag", 0)])];
    let world = crate::graph_world::World::with_profiles(model, profile, &body, &[&cell]);
    let subject = world.subject(&["x"]);
    let letters = NativeFlagLetters {
        world: &world,
        flag_value: false,
    };
    let request = ModelCheckRequest {
        native_prepare_limits: Default::default(),
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        subject,
        workers: 1,
        temporal_clock_selections: &[],
        item: ModelCheckItem::Clause {
            clause: world.package.checked().temporal_clauses()[0].clause(),
            letters: &letters,
        },
        max_depth: None,
        limits: ModelCheckLimits::default(),
        reductions: Reductions::default(),
        smt_encoding: Default::default(),
        smt_run: Default::default(),
    };
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(request.subject.simulation.clone(), &mut ctx)
        .expect("the finite no-result operation admits a reference system");
    assert_eq!(
        prepare_native_successors(&request, &system, &mut ctx)
            .expect("native preparation returns a route"),
        NativePreparationRoute::Native
    );
    let verifier = system
        .native_candidate_phase_verifier()
        .expect("the compiled CPU provider exposes its optional postcondition seam");
    let ir = system
        .native_model_ir(&ctx, &mut || Ok::<(), ()>(()))
        .expect("the checked finite IR exports")
        .expect("the finite package has a native layout");
    assert_eq!(ir.operations.len(), 1);
    assert_eq!(ir.operations[0].postconditions.len(), 1);
    let view = ir.layout.packed_view();
    let pre = pack_single_counter_row(&view, 0);
    let accepted_post = pack_single_counter_row(&view, 1);
    let rejected_post = pack_single_counter_row(&view, 0);
    let row = |ordinal, candidate_state| NativePreparedCandidateRow {
        ordinal: NativeRowOrdinal(ordinal),
        operation: 0,
        receiver: 0,
        parameters: Vec::new(),
        frame_values: Vec::new(),
        bound_locals: vec![0],
        postcondition: Some(NativePostconditionIdentity {
            operation: 0,
            index: 0,
        }),
        predecessor_state: pre.clone(),
        candidate_state: Some(candidate_state),
    };
    let batch = NativePostconditionBatch::new(
        std::num::NonZeroUsize::new(2).expect("batch limit is nonzero"),
        vec![row(17, accepted_post), row(29, rejected_post)],
        None,
    )
    .expect("rows retain canonical occurrence ordinals and selected clause identity");
    let reply = verifier
        .verify(&batch)
        .expect("the existing compiled postcondition predicate evaluates both same-input rows");
    batch
        .validate_reply(&reply)
        .expect("the reply preserves input order and all row identities");
    assert_eq!(
        reply.outcomes,
        vec![
            NativeCandidatePhaseOutcome {
                ordinal: NativeRowOrdinal(17),
                disposition: NativeCandidatePhaseDisposition::Accepted,
            },
            NativeCandidatePhaseOutcome {
                ordinal: NativeRowOrdinal(29),
                disposition: NativeCandidatePhaseDisposition::Rejected,
            },
        ]
    );
}

#[test]
#[trace("FR-1070-AC-5")]
fn cpu_provider_prepares_bounded_postcondition_batch_for_same_input_verifier() {
    let model = crate::graph_world::Model {
        package: "test/native-candidate-batch-source",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![crate::graph_world::Field {
            name: "flag",
            range: None,
            boolean: true,
        }],
        operations: vec![crate::graph_world::Operation {
            name: "select",
            modifies: &["flag"],
        }],
    };
    let body = "pre CanSelect using v on M::Cell::select { self.flag = false }\n\
        post Selected using v on M::Cell::select { self.flag = true }\n\
        temporal NativeOracle using t over (c: M::Cell) on origin { always holds(c.flag = false) }\n";
    let profile = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
    let cell: [crate::graph_world::Object<'_>; 1] = [("x", &[("flag", 0)])];
    let world = crate::graph_world::World::with_profiles(model, profile, body, &[&cell]);
    let subject = world.subject(&["x"]);
    let letters = NativeFlagLetters {
        world: &world,
        flag_value: false,
    };
    let request = ModelCheckRequest {
        native_prepare_limits: Default::default(),
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        subject,
        workers: 1,
        temporal_clock_selections: &[],
        item: ModelCheckItem::Clause {
            clause: world.package.checked().temporal_clauses()[0].clause(),
            letters: &letters,
        },
        max_depth: None,
        limits: ModelCheckLimits::default(),
        reductions: Reductions::default(),
        smt_encoding: Default::default(),
        smt_run: Default::default(),
    };
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(request.subject.simulation.clone(), &mut ctx)
        .expect("the finite model admits a reference system");
    assert_eq!(
        prepare_native_successors(&request, &system, &mut ctx)
            .expect("native preparation returns a route"),
        NativePreparationRoute::Native
    );
    let initial = system
        .try_initial(&mut ctx)
        .expect("the initial state is admitted");
    let state = initial.first().expect("the fixture has one initial state");
    let batch = system
        .native_prepare_postcondition_batch(
            state,
            fsl_eval::simulation::NativeRowOrdinal(0),
            std::num::NonZeroUsize::new(2).expect("batch limit is nonzero"),
            &mut ctx,
        )
        .expect("the native CPU provider publishes its bounded batch source")
        .expect("the finite candidate stream can be prepared");
    assert!(!batch.rows().is_empty());
    assert!(batch.rows().len() <= 2);
    assert!(batch.rows().iter().all(|row| {
        row.postcondition.is_some() && row.candidate_state.is_some() && !row.bound_locals.is_empty()
    }));
    assert!(batch
        .rows()
        .windows(2)
        .all(|pair| pair[0].ordinal < pair[1].ordinal));
    let reply = system
        .native_candidate_phase_verifier()
        .expect("the compiled CPU provider exposes the same-input verifier")
        .verify(&batch)
        .expect("the verifier evaluates the exact CPU-prepared rows");
    batch
        .validate_reply(&reply)
        .expect("the CPU reply preserves row identity and order");
}

#[test]
#[trace("FR-1070-AC-1")]
fn live_packed_expansion_preserves_writes_order_and_adjacent_candidate_limits() {
    let model = crate::graph_world::Model {
        package: "test/native-live-expansion",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![crate::graph_world::Field {
            name: "flag",
            range: None,
            boolean: true,
        }],
        operations: vec![
            crate::graph_world::Operation {
                name: "advance",
                modifies: &["flag"],
            },
            crate::graph_world::Operation {
                name: "write",
                modifies: &["flag"],
            },
        ],
    };
    let body = "pre CanAdvance using v on M::Cell::advance { self.flag = false }\n\
        post First using v on M::Cell::advance { self.flag = true or pre(self.flag) = true }\n\
        post Second using v on M::Cell::advance { self.flag != false or pre(self.flag) = true }\n\
        temporal NativeOracle using t over (c: M::Cell) on origin { always holds(c.flag = false) }\n";
    let profile = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
    let cell: [crate::graph_world::Object<'_>; 1] = [("x", &[("flag", 0)])];
    let world = crate::graph_world::World::with_profiles(model, profile, body, &[&cell]);
    let letters = NativeFlagLetters {
        world: &world,
        flag_value: false,
    };
    let request = |limit, reference| {
        let mut subject = world.subject(&["x"]);
        subject.simulation.limits.expansion.max_candidates = limit;
        if reference {
            subject.simulation.input = subject
                .simulation
                .input
                .with_reference_successors_for_test();
        }
        ModelCheckRequest {
            native_prepare_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject,
            workers: 1,
            temporal_clock_selections: &[],
            item: ModelCheckItem::Clause {
                clause: world.package.checked().temporal_clauses()[0].clause(),
                letters: &letters,
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            reductions: Reductions::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        }
    };
    let root = TestRoot::new();
    for limit in [5, 6] {
        let native_request = request(limit, false);
        let mut ctx = root.exec();
        let system = ModelSystem::new(native_request.subject.simulation.clone(), &mut ctx)
            .expect("the finite model is admitted");
        assert_eq!(
            prepare_native_successors(&native_request, &system, &mut ctx)
                .expect("native preparation"),
            NativePreparationRoute::Native
        );
        let initial = system
            .try_initial(&mut ctx)
            .expect("the initial state is admitted");
        let mut accepted = Vec::new();
        let result = system
            .native_expand_live(
                NativeExpansionParent::State(&initial[0]),
                &mut ctx,
                &mut |candidate, _ctx| {
                    let operation = &candidate.model.operations[candidate.operation as usize];
                    assert_eq!(candidate.writes.len(), 1, "the explicit write survives");
                    accepted.push((
                        candidate.ordinal.0,
                        operation.postconditions.len(),
                        candidate.post_state,
                    ));
                    Ok(())
                },
            )
            .expect("the checked native kernel has a live packed route");

        if limit == 5 {
            let stop = result.expect_err("the sixth charge is denied");
            assert_eq!(stop.ordinal, NativeExpansionOrdinal(5));
            let ExpansionFailure::Stopped(record) = stop.failure else {
                panic!(
                    "expected the original candidate stop, got {:?}",
                    stop.failure
                );
            };
            assert_eq!(record.setting, Some("expansion.max_candidates"));
            assert_eq!(record.bound, Some(5));
        } else {
            assert_eq!(result, Ok(6), "two invocations and four frame trials");
            assert_eq!(
                accepted[1].2,
                system
                    .pack_state(&initial[0], &ctx)
                    .expect("pack the original state")
                    .expect("finite layout")
                    .native_bytes()
            );
            let mut next = Vec::new();
            let count = system
                .native_expand_live(
                    NativeExpansionParent::Packed(&accepted[0].2),
                    &mut ctx,
                    &mut |candidate, _ctx| {
                        next.push(candidate.ordinal.0);
                        assert!(candidate.model.operations[candidate.operation as usize]
                            .postconditions
                            .is_empty());
                        Ok(())
                    },
                )
                .expect("the checked provider accepts its packed successor");
            assert_eq!(count, Ok(4));
            assert_eq!(
                next,
                [2, 3],
                "the changed flag disables advance after its invocation charge"
            );
            let visitor_failure = ExpansionFailure::allocation(23);
            let mut visited = Vec::new();
            let stop = system
                .native_expand_live(
                    NativeExpansionParent::State(&initial[0]),
                    &mut ctx,
                    &mut |candidate, _ctx| {
                        visited.push(candidate.ordinal.0);
                        if candidate.ordinal.0 == 4 {
                            Err(visitor_failure.clone())
                        } else {
                            Ok(())
                        }
                    },
                )
                .expect("live packed expansion")
                .expect_err("the visitor stops while owning row 4");
            assert_eq!(stop.ordinal, NativeExpansionOrdinal(4));
            assert_eq!(stop.failure, visitor_failure);
            assert_eq!(visited, [2, 4]);
        }
        let expected = if limit == 5 {
            &[(2, 2), (4, 0)][..]
        } else {
            &[(2, 2), (4, 0), (5, 0)][..]
        };
        assert_eq!(
            accepted
                .iter()
                .map(|(ordinal, clauses, _)| (*ordinal, *clauses))
                .collect::<Vec<_>>(),
            expected
        );

        let native =
            check_model(native_request, &mut root.exec()).expect("native safety search settles");
        let exact = check_model(request(limit, true), &mut root.exec())
            .expect("reference safety search settles");
        if limit == 5 {
            assert!(matches!(
                &exact,
                fsl_replay::ModelCheckOutcome::Stopped { .. }
            ));
        } else {
            assert!(matches!(
                &exact,
                fsl_replay::ModelCheckOutcome::Violated { .. }
            ));
        }
        assert_eq!(
            format!("{native:?}"),
            format!("{exact:?}"),
            "safety parity at {limit} candidates"
        );
    }
}

#[test]
fn finite_integer_literal_outside_field_interval_folds_comparison_exactly() {
    let model = crate::graph_world::Model {
        package: "test/native-out-of-domain-literal",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![
            crate::graph_world::Field {
                name: "count",
                range: Some((-2, -1)),
                boolean: false,
            },
            crate::graph_world::Field {
                name: "flag",
                range: None,
                boolean: true,
            },
        ],
        operations: vec![crate::graph_world::Operation {
            name: "step",
            modifies: &["count"],
        }],
    };
    let body = "pre CanStep using v on M::Cell::step { self.count < 0 }\n\
        post Step using v on M::Cell::step { self.count = pre(self.count) and pre(self.count) < 0 }\n\
        temporal NativeOracle using t over (c: M::Cell) on origin { always holds(c.flag = true) }\n";
    let profile = "profile t = \"filament.temporal.infinite-trace/v1\";\n";
    let cell: [crate::graph_world::Object<'_>; 1] = [("x", &[("count", -2), ("flag", 1)])];
    let world = crate::graph_world::World::with_profiles(model, profile, body, &[&cell]);
    let subject = world.subject(&["x"]);
    let letters = NativeFlagLetters {
        world: &world,
        flag_value: true,
    };
    let request = ModelCheckRequest {
        native_prepare_limits: Default::default(),
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        subject,
        workers: 1,
        temporal_clock_selections: &[],
        item: ModelCheckItem::Clause {
            clause: world.package.checked().temporal_clauses()[0].clause(),
            letters: &letters,
        },
        max_depth: None,
        limits: ModelCheckLimits::default(),
        reductions: Reductions::default(),
        smt_encoding: Default::default(),
        smt_run: Default::default(),
    };
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(request.subject.simulation.clone(), &mut ctx)
        .expect("the finite integer field admits a reference system");
    assert_eq!(
        prepare_native_successors(&request, &system, &mut ctx)
            .expect("the finite literal route is classified"),
        NativePreparationRoute::Native
    );
    let ir = system
        .native_model_ir(&ctx, &mut || Ok::<(), ()>(()))
        .expect("the checked finite IR exports")
        .expect("the model has a packed layout");
    let precondition = &ir.operations[0].preconditions[0];
    assert_eq!(
        precondition.nodes[precondition.root].expression,
        NativeExpression::Literal(NativeLiteral::Boolean(true))
    );
}

fn pack_single_counter_row(
    view: &fsl_eval::simulation::NativePackedLayoutView,
    value: u64,
) -> Vec<u8> {
    let mut logical = vec![0; view.logical_byte_len];
    let object = view.objects.first().expect("one admitted receiver row");
    logical[object.presence_bit_offset / 8] |= 1 << (object.presence_bit_offset % 8);
    let field = object.variants[0]
        .fields
        .first()
        .expect("one finite counter field");
    for bit in 0..field.value_bit_width {
        if value & (1_u64 << bit) != 0 {
            let absolute = field.value_bit_offset + usize::from(bit);
            logical[absolute / 8] |= 1 << (absolute % 8);
        }
    }
    view.pad_logical_row(&logical)
        .expect("prepared candidate state has the shared padded row stride")
}

#[test]
fn native_counter_grid_is_stable_at_worker_counts() {
    assert_family(Family::CounterGrid);
}

#[test]
fn native_wrapping_counter_is_stable_at_worker_counts() {
    assert_family(Family::WrappingCounter);
}

#[test]
fn native_token_ring_is_stable_at_worker_counts() {
    assert_family(Family::TokenRing);
}

#[test]
fn native_buffer_is_stable_at_worker_counts() {
    assert_family(Family::Buffer);
}

#[test]
fn native_peterson_mutex_is_stable_at_worker_counts() {
    assert_family(Family::Peterson);
}

#[test]
fn native_flag_mutex_is_stable_at_worker_counts() {
    assert_family(Family::FlagMutex);
}

#[test]
fn native_test_and_set_mutex_is_stable_at_worker_counts() {
    assert_family(Family::TestAndSet);
}

#[test]
fn native_no_lock_is_stable_at_worker_counts() {
    assert_family(Family::NoLock);
}

#[test]
fn native_two_phase_commit_is_stable_at_worker_counts() {
    assert_family(Family::TwoPhaseCommit);
}

#[test]
fn native_dining_is_stable_at_worker_counts() {
    assert_family(Family::Dining);
}

#[test]
fn native_budget_stop_is_stable_at_worker_counts() {
    let case = Case::catalogue()
        .into_iter()
        .find(|case| case.family == Family::CounterGrid && case.initial.len() == 2)
        .expect("the small two-dimensional counter case exists");
    assert_worker_parity(&case, 1);
}
