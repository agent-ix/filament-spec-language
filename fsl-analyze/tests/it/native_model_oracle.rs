// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native and reference EN-1 parity over the admitted finite model catalogue.

use filament_checked::model::temporal::FormulaNodeId;
use fsl_analyze::model_check::{
    check_model, check_state_graph, ModelCheckRequest, StateGraphItem, StateGraphRequest,
};
use fsl_engine_explicit::model_check::{prepare_native_successors, NativePreparationRoute};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::{
    model::{ModelSimState, ModelSystem},
    ExpansionFailure, ExplorationLimits, NativeCandidatePhaseDisposition,
    NativeCandidatePhaseOutcome, NativeCandidateRange, NativeExpansionOrdinal,
    NativeExpansionParent, NativeExpression, NativeIrExportError, NativeIrUnsupported,
    NativeLiteral, NativePackedParentRow, NativeParentOrdinal, NativeParentRange,
    NativePostconditionBatch, NativePostconditionIdentity, NativePreparedCandidateRow,
    NativeRowOrdinal, NativeValueDomain, TransitionSystem,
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
#[trace("FR-1070-AC-1")]
fn compiled_postcondition_verifier_returns_same_input_results_with_original_ordinals() {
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
    let parents = NativeParentRange::new(vec![
        NativePackedParentRow {
            ordinal: NativeParentOrdinal(5),
            packed_state: pre[..view.logical_byte_len].to_vec(),
        },
        NativePackedParentRow {
            ordinal: NativeParentOrdinal(9),
            packed_state: pre[..view.logical_byte_len].to_vec(),
        },
    ])
    .expect("parent ordinals are in canonical range order");
    let mut ids = Vec::new();
    system
        .native_visit_postcondition_range(
            &parents,
            NativeCandidateRange::new(std::num::NonZeroUsize::MIN),
            &mut ctx,
            &mut |page| {
                assert_eq!(page.rows().len(), 1);
                let reply = verifier.verify(page)?;
                page.validate_reply(&reply)
                    .expect("the verifier echoes exact identities");
                ids.extend(
                    reply
                        .outcomes
                        .into_iter()
                        .map(|outcome| (outcome.parent, outcome.ordinal)),
                );
                Ok(())
            },
        )
        .expect("the compiled CPU provider exposes its ordered parent-range seam")
        .expect("both packed parent rows enumerate successfully");
    assert_eq!(
        ids,
        [
            (NativeParentOrdinal(5), NativeRowOrdinal(0)),
            (NativeParentOrdinal(9), NativeRowOrdinal(0))
        ]
    );
    let accepted_post = pack_single_counter_row(&view, 1);
    let rejected_post = pack_single_counter_row(&view, 0);
    let row = |ordinal, candidate_state| NativePreparedCandidateRow {
        parent: NativeParentOrdinal(0),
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
    let mixed = NativePostconditionBatch::new(
        std::num::NonZeroUsize::new(2).unwrap(),
        vec![
            row(0, accepted_post.clone()),
            NativePreparedCandidateRow {
                parent: NativeParentOrdinal(9),
                ..row(0, rejected_post.clone())
            },
        ],
    );
    assert_eq!(
        mixed,
        Err(fsl_eval::simulation::NativeCandidateBatchError::ParentOrderMismatch)
    );
    let batch = NativePostconditionBatch::new(
        std::num::NonZeroUsize::new(2).expect("batch limit is nonzero"),
        vec![row(17, accepted_post), row(29, rejected_post)],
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
                parent: NativeParentOrdinal(0),
                ordinal: NativeRowOrdinal(17),
                disposition: NativeCandidatePhaseDisposition::Accepted,
            },
            NativeCandidatePhaseOutcome {
                parent: NativeParentOrdinal(0),
                ordinal: NativeRowOrdinal(29),
                disposition: NativeCandidatePhaseDisposition::Rejected,
            },
        ]
    );
}

#[test]
#[trace("FR-1070-AC-2", "FR-1070-AC-5", "FR-1070-AC-1")]
fn compiled_postcondition_refuses_a_read_that_can_lose_its_receiver() {
    let model = live_fixture_model("test/native-deleted-receiver", &["erase"]);
    let mut document: serde_json::Value = serde_json::from_slice(&model.document()).unwrap();
    document["types"][0]["operations"][0]["frame"]["deletes_receiver"] = serde_json::json!(true);
    let cells = [("x", &[("flag", 0)][..])];
    let world = crate::graph_world::World::from_model_document(
        model,
        serde_json::to_vec(&document).unwrap(),
        LIVE_FIXTURE_PROFILE,
        "post A using v on M::Cell::erase { self.flag implies true }\n\
         temporal Q using t over (c: M::Cell) on origin { always holds(c.flag = false) }\n",
        &[&cells],
        filament_semantic_value::checking::CheckMode::Linked,
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let mut subject = world.subject(&["x"]);
    subject.simulation.input = fsl_eval::simulation::model::ModelCheckInput::source(&world.package);
    let system = ModelSystem::new(subject.simulation.clone(), &mut ctx).unwrap();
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
    let Err(NativeIrExportError::Unsupported {
        kind: NativeIrUnsupported::Expression,
        locus,
    }) = system.native_model_ir(&ctx, &mut || Ok::<_, ()>(()))
    else {
        panic!("export must refuse the potentially dead receiver's field read");
    };
    assert!(matches!(
        &locus.node,
        fsl_eval::simulation::NativeIrNodeIdentity::Expression { .. }
    ));
    assert_eq!(
        prepare_native_successors(&request, &system, &mut ctx).unwrap(),
        NativePreparationRoute::ReferenceRefused(
            fsl_engine_explicit::model_check::NativePreparationRefusal::from_export(
                NativeIrUnsupported::Expression,
                locus,
            ),
        ),
        "direct admission preserves the checked locus without an injected compiler",
    );
}

#[test]
#[trace("FR-1070-AC-6", "FR-1070-AC-7", "FR-1070-AC-8")]
fn compiled_postcondition_meters_relation_nodes_before_retaining_code() {
    use fsl_eval::simulation::{
        NativeKernelCompileError, NativeKernelCompiler, NativeKernelPreparationMeter,
        NativeKernelPreparationStopped,
    };

    struct Deny {
        visits: usize,
        bytes: u64,
        work_limit: usize,
        byte_limit: u64,
        chunks: Vec<u64>,
    }

    impl NativeKernelPreparationMeter for Deny {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            self.visits += 1;
            if self.visits > self.work_limit {
                Err(NativeKernelPreparationStopped)
            } else {
                Ok(())
            }
        }

        fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            self.chunks.push(bytes);
            let needed = self
                .bytes
                .checked_add(bytes)
                .ok_or(NativeKernelPreparationStopped)?;
            if needed > self.byte_limit {
                return Err(NativeKernelPreparationStopped);
            }
            self.bytes = needed;
            Ok(())
        }
    }

    let mut model = live_fixture_model("test/native-relation-budget", &["step"]);
    model.operations[0].modifies = &["flag"];
    let cells = [("x", &[("flag", 0)][..])];
    let world = crate::graph_world::World::with_profiles(
        model,
        LIVE_FIXTURE_PROFILE,
        "post A using v on M::Cell::step { self.flag = not pre(self.flag) }\n",
        &[&cells],
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(world.subject(&["x"]).simulation, &mut ctx).unwrap();
    let ir = system
        .native_model_ir(&ctx, &mut || Ok::<_, ()>(()))
        .unwrap()
        .unwrap();
    let budget = |work_limit, byte_limit| Deny {
        visits: 0,
        bytes: 0,
        work_limit,
        byte_limit,
        chunks: Vec::new(),
    };
    let mut meter = budget(3, u64::MAX);
    let result = fsl_jit::NativeModelCompiler.compile(ir.clone(), &mut meter);
    assert_eq!(
        result.err(),
        Some(NativeKernelCompileError::PreparationStopped)
    );
    assert_eq!((meter.visits, meter.bytes), (4, 0));

    let node_index = std::mem::size_of::<(usize, usize)>() as u64;
    let classifications = ir.operations[0].postconditions[0].nodes.len() as u64;
    let mut table_limit = budget(usize::MAX, node_index + classifications - 1);
    assert_eq!(
        fsl_jit::NativeModelCompiler
            .compile(ir.clone(), &mut table_limit)
            .err(),
        Some(NativeKernelCompileError::PreparationStopped),
    );
    assert_eq!(table_limit.chunks, [node_index, classifications]);
    assert_eq!(
        table_limit.bytes, node_index,
        "the denied table contributed no retained bytes"
    );

    let mut measured = budget(usize::MAX, u64::MAX);
    assert!(fsl_jit::NativeModelCompiler
        .compile(ir.clone(), &mut measured)
        .is_ok());
    assert!(
        measured.bytes > node_index + classifications,
        "call tables and executable code are charged"
    );
    let mut exact = budget(usize::MAX, measured.bytes);
    assert!(fsl_jit::NativeModelCompiler
        .compile(ir.clone(), &mut exact)
        .is_ok());
    let mut below = budget(usize::MAX, measured.bytes - 1);
    assert_eq!(
        fsl_jit::NativeModelCompiler.compile(ir, &mut below).err(),
        Some(NativeKernelCompileError::PreparationStopped),
    );
}

#[test]
#[trace("FR-1070-AC-1")]
fn compiled_postcondition_cpu_provider_prepares_bound_rows() {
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
    let parents = NativeParentRange::new(vec![NativePackedParentRow {
        ordinal: NativeParentOrdinal(0),
        packed_state: system
            .pack_state(state, &ctx)
            .unwrap()
            .unwrap()
            .native_bytes()
            .to_vec(),
    }])
    .unwrap();
    let mut count = 0;
    system
        .native_visit_postcondition_range(
            &parents,
            NativeCandidateRange::new(std::num::NonZeroUsize::new(2).unwrap()),
            &mut ctx,
            &mut |batch| {
                assert!(batch.rows().len() <= 2);
                assert!(batch.rows().iter().all(|row| {
                    row.postcondition.is_some()
                        && row.candidate_state.is_some()
                        && !row.bound_locals.is_empty()
                }));
                let verifier = system
                    .native_candidate_phase_verifier()
                    .expect("same-input verifier");
                let reply = verifier.verify(batch)?;
                batch
                    .validate_reply(&reply)
                    .expect("the CPU reply preserves row identity and order");
                count += batch.rows().len();
                Ok(())
            },
        )
        .expect("the native CPU provider publishes its bounded batch source")
        .expect("the finite candidate stream can be prepared");
    assert_eq!(count, 1, "the checked direct assignment solves the Boolean");
}

#[test]
#[trace("FR-120-AC-29", "FR-120-AC-31", "FR-1070-AC-1")]
fn compiled_postcondition_swap_and_narrowing_preserve_adjacent_charges() {
    let cell = [("x", &[("a", 3), ("b", 5)][..])];
    for (clauses, count) in [
        (
            "post A using v on M::Cell::step { self.a = pre(self.b) }\n\
          post B using v on M::Cell::step { self.b = pre(self.a) }\n",
            2,
        ),
        (
            "post A using v on M::Cell::step { pre(self.a) = 3 implies self.a = pre(self.b) }\n\
          post B using v on M::Cell::step { self.b > 96 }\n",
            4,
        ),
        ("post A using v on M::Cell::step { self.b > 100 }\n", 1),
        (
            "post A using v on M::Cell::step { self.a = pre(self.b) }\n\
          post B using v on M::Cell::step { self.a = 1 }\n",
            10_001,
        ),
    ] {
        let model = crate::graph_world::Model {
            package: "test/native-compiled-relation",
            alias: "M",
            object: "Cell",
            population: "Cells",
            symmetric: false,
            fields: ["a", "b"]
                .map(|name| crate::graph_world::Field {
                    name,
                    range: Some((0, 99)),
                    boolean: false,
                })
                .into(),
            operations: vec![crate::graph_world::Operation {
                name: "step",
                modifies: &["a", "b"],
            }],
        };
        let body = format!(
            "{clauses}temporal Q using t over (c: M::Cell) on origin {{ always holds(c.a = 3) }}\n"
        );
        let world =
            crate::graph_world::World::with_profiles(model, LIVE_FIXTURE_PROFILE, &body, &[&cell]);
        let limits = if count == 10_001 {
            vec![2, 3]
        } else if count == 1 {
            vec![1]
        } else {
            vec![count - 1, count]
        };
        let root = TestRoot::new();
        for limit in limits {
            let mut ctx = root.exec();
            let (reference, native) = prepare_live_fixture(&world, &["x"], limit, &mut ctx);
            let states = native.try_initial(&mut ctx).unwrap();
            let parent = &states[0];
            let mut packed = Vec::new();
            let actual = native
                .native_expand_live(
                    NativeExpansionParent::State(parent),
                    &mut ctx,
                    &mut |candidate, _| {
                        packed.push(candidate.post_state);
                        Ok(())
                    },
                )
                .expect("native transition provider");
            let expected = reference.successors(parent, &mut ctx);
            if limit < count {
                let stop = actual.expect_err("candidate just beyond capacity must be denied");
                assert_eq!(stop.ordinal, NativeExpansionOrdinal(limit));
                assert_eq!(stop.failure, expected.unwrap_err());
            } else {
                assert_eq!(actual, Ok(count));
                let expected = expected
                    .unwrap()
                    .successors
                    .into_iter()
                    .map(|(_, state)| {
                        reference
                            .pack_state(&state, &ctx)
                            .unwrap()
                            .unwrap()
                            .native_bytes()
                            .to_vec()
                    })
                    .collect::<Vec<_>>();
                assert_eq!(packed, expected);
            }
        }
    }
}

#[test]
#[trace("FR-120-AC-34", "FR-1070-AC-1")]
fn compiled_postcondition_binary64_numeric_equality_preserves_zero_and_rejects_nan() {
    let model = crate::graph_world::Model {
        package: "test/native-compiled-float",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![crate::graph_world::Field {
            name: "a",
            range: None,
            boolean: false,
        }],
        operations: vec![crate::graph_world::Operation {
            name: "step",
            modifies: &["a"],
        }],
    };
    let mut document: serde_json::Value = serde_json::from_slice(&model.document()).unwrap();
    document["types"][0]["fields"][0]["typeRef"] =
        serde_json::json!("ix://filament/native/Float64");
    let mut world = crate::graph_world::World::from_model_document(
        model,
        serde_json::to_vec(&document).unwrap(),
        LIVE_FIXTURE_PROFILE,
        "post A using v on M::Cell::step { self.a = pre(self.a) }\n\
         temporal Q using t over (c: M::Cell) on origin { always holds(c.a = c.a) }\n",
        &[],
        filament_semantic_value::checking::CheckMode::Linked,
    );
    world.add_typed_start(
        "x",
        serde_json::json!({"a": {"kind": "float64", "bits": "8000000000000000"}}),
    );
    world.add_typed_start(
        "x",
        serde_json::json!({"a": {"kind": "float64", "bits": "ffffffffffffffff"}}),
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let (reference, native) = prepare_live_fixture(&world, &["x"], 3, &mut ctx);
    let states = native.try_initial(&mut ctx).unwrap();
    let state = &states[0];
    let expected = reference.successors(state, &mut ctx).unwrap().successors;
    let expected = expected
        .into_iter()
        .map(|(_, state)| {
            reference
                .pack_state(&state, &ctx)
                .unwrap()
                .unwrap()
                .native_bytes()
                .to_vec()
        })
        .collect::<Vec<_>>();
    let mut actual = Vec::new();
    let charges = native
        .native_expand_live(
            NativeExpansionParent::State(state),
            &mut ctx,
            &mut |row, _| {
                actual.push(row.post_state);
                Ok(())
            },
        )
        .expect("native transition provider");
    assert_eq!(charges, Ok(3));
    assert_eq!(actual, expected);
    assert_eq!(actual.len(), 2);
    assert_ne!(
        actual[0], actual[1],
        "the two zeros retain distinct packed bits"
    );
    let nan = &states[1];
    let expected = reference.successors(nan, &mut ctx).unwrap();
    assert!(expected.successors.is_empty());
    assert!(expected.findings.is_empty());
    let charges = native
        .native_expand_live(NativeExpansionParent::State(nan), &mut ctx, &mut |_, _| {
            panic!("NaN has no numerically equal successor")
        })
        .unwrap();
    assert_eq!(
        charges,
        Ok(1),
        "a NaN assignment charges only the invocation"
    );
    let ir = native
        .native_model_ir(&ctx, &mut || Ok::<_, ()>(()))
        .unwrap()
        .unwrap();
    let view = ir.layout.packed_view();
    let nan = pack_single_counter_row(&view, u64::MAX);
    let batch = NativePostconditionBatch::new(
        std::num::NonZeroUsize::MIN,
        vec![NativePreparedCandidateRow {
            parent: NativeParentOrdinal(9),
            ordinal: NativeRowOrdinal(0),
            operation: 0,
            receiver: 0,
            parameters: Vec::new(),
            frame_values: Vec::new(),
            bound_locals: vec![0],
            postcondition: Some(NativePostconditionIdentity {
                operation: 0,
                index: 0,
            }),
            predecessor_state: nan.clone(),
            candidate_state: Some(nan),
        }],
    )
    .unwrap();
    let outcome = native
        .native_candidate_phase_verifier()
        .unwrap()
        .verify(&batch)
        .unwrap();
    assert_eq!(
        outcome.outcomes[0].disposition,
        NativeCandidatePhaseDisposition::Rejected
    );
}

#[test]
#[trace("FR-1070-AC-1")]
fn compiled_postcondition_pages_preserve_live_charge_and_stop_parent() {
    let (model, mut document) = live_reference_model();
    document["types"][0]["operations"][0]["frame"]["modifies"] =
        serde_json::json!(["ix://test/native-live-reference/Cell/flag"]);
    let starts = [("z-live", &[("flag", 1)][..])];
    let world = crate::graph_world::World::from_model_document(
        model,
        serde_json::to_vec(&document).unwrap(),
        LIVE_FIXTURE_PROFILE,
        "post Keep using v on M::Cell::keep { argument.flag = not pre(argument.flag) }\n\
         post KeepAgain using v on M::Cell::keep { true }\n\
         temporal Q using t over (c: M::Cell) on origin { always holds(c.flag = true) }\n",
        &[&starts],
        filament_semantic_value::checking::CheckMode::Linked,
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let keys = &["a-absent", "z-live"];
    for limit in [1, 2] {
        let (_, system) = prepare_live_fixture(&world, keys, limit, &mut ctx);
        let initial = system.try_initial(&mut ctx).unwrap();
        let row = system
            .pack_state(&initial[0], &ctx)
            .unwrap()
            .unwrap()
            .native_bytes()
            .to_vec();
        let parents = NativeParentRange::new(vec![
            NativePackedParentRow {
                ordinal: NativeParentOrdinal(5),
                packed_state: row.clone(),
            },
            NativePackedParentRow {
                ordinal: NativeParentOrdinal(9),
                packed_state: row,
            },
        ])
        .unwrap();
        let mut ids = Vec::new();
        let result = system
            .native_visit_postcondition_range(
                &parents,
                NativeCandidateRange::new(std::num::NonZeroUsize::MIN),
                &mut ctx,
                &mut |page| {
                    let [row] = page.rows() else {
                        panic!("the page holds one row")
                    };
                    assert_eq!(
                        row.parameters.len(),
                        1,
                        "the operation has a live reference argument"
                    );
                    let argument = &row.parameters[0];
                    assert_eq!(
                        argument.rank(),
                        fsl_eval::simulation::NativeRank::Present(1)
                    );
                    assert_eq!(
                        argument.value(),
                        &fsl_eval::simulation::NativeFiniteValue::ReferenceOrdinal(1)
                    );
                    let [flag] = row.frame_values.as_slice() else {
                        panic!("the type-wide frame writes the live object's Boolean field");
                    };
                    assert_eq!(flag.rank(), fsl_eval::simulation::NativeRank::Present(0));
                    assert_eq!(
                        flag.value(),
                        &fsl_eval::simulation::NativeFiniteValue::Boolean(false)
                    );
                    let reply = system
                        .native_candidate_phase_verifier()
                        .unwrap()
                        .verify(page)?;
                    page.validate_reply(&reply).unwrap();
                    assert_eq!(
                        reply.outcomes[0].disposition,
                        NativeCandidatePhaseDisposition::Accepted
                    );
                    ids.push((row.parent, row.ordinal));
                    Ok(())
                },
            )
            .expect("native packed range");
        if limit == 1 {
            let stop = result.expect_err("the first frame charge is denied before filling a page");
            assert!(ids.is_empty());
            assert_eq!(stop.parent(), Some(NativeParentOrdinal(5)));
            assert_eq!(stop.expansion_ordinal(), Some(NativeExpansionOrdinal(1)));
            assert_eq!(stop.ordinal(), NativeRowOrdinal(0));
            let live = system
                .native_expand_live(
                    NativeExpansionParent::State(&initial[0]),
                    &mut ctx,
                    &mut |_, _| Ok(()),
                )
                .unwrap()
                .unwrap_err();
            assert_eq!(stop.failure(), &live.failure);
        } else {
            result.expect("only live reference bindings are charged, once per parent");
            assert_eq!(
                ids,
                [
                    (NativeParentOrdinal(5), NativeRowOrdinal(0)),
                    (NativeParentOrdinal(5), NativeRowOrdinal(1)),
                    (NativeParentOrdinal(9), NativeRowOrdinal(0)),
                    (NativeParentOrdinal(9), NativeRowOrdinal(1)),
                ]
            );
        }
    }
}

#[test]
#[trace("FR-1070-AC-1")]
fn compiled_postcondition_range_matches_live_with_empty_and_wide_parents() {
    const WIDTH: u64 = 512;
    let mut model = live_fixture_model("test/native-wide-range", &["choose"]);
    model.fields.push(crate::graph_world::Field {
        name: "choice",
        range: Some((0, WIDTH as i64 - 1)),
        boolean: false,
    });
    model.operations[0].modifies = &["choice"];
    let disabled: [crate::graph_world::Object<'_>; 1] = [("x", &[("flag", 0), ("choice", 0)])];
    let enabled: [crate::graph_world::Object<'_>; 1] = [("x", &[("flag", 1), ("choice", 0)])];
    let world = crate::graph_world::World::with_profiles(
        model,
        LIVE_FIXTURE_PROFILE,
        "pre Enabled using v on M::Cell::choose { self.flag }
         post AnyChoice using v on M::Cell::choose { true }
         temporal Q using t over (c: M::Cell) on origin { always holds(c.flag = true) }",
        &[&disabled, &enabled],
    );
    let root = TestRoot::new();
    for limit in [WIDTH, WIDTH + 1, WIDTH + 2] {
        let mut ctx = root.exec();
        let (_, native) = prepare_live_fixture(&world, &["x"], limit, &mut ctx);
        let initial = native.try_initial(&mut ctx).unwrap();
        let [disabled, enabled] = [false, true].map(|flag| {
            let state = initial
                .iter()
                .find(|state| world.boolean(state, "x", "flag") == flag)
                .expect("both initial rows are admitted");
            native
                .pack_state(state, &ctx)
                .unwrap()
                .unwrap()
                .native_bytes()
                .to_vec()
        });
        let logical_byte_len = enabled.len();
        let parents = NativeParentRange::new(vec![
            NativePackedParentRow {
                ordinal: NativeParentOrdinal(1),
                packed_state: disabled,
            },
            NativePackedParentRow {
                ordinal: NativeParentOrdinal(5),
                packed_state: enabled.clone(),
            },
            NativePackedParentRow {
                ordinal: NativeParentOrdinal(9),
                packed_state: enabled,
            },
        ])
        .unwrap();

        let mut live_rows = Vec::new();
        let mut live_stop = None;
        for parent in parents.rows() {
            let result = native
                .native_expand_live(
                    NativeExpansionParent::Packed(&parent.packed_state),
                    &mut ctx,
                    &mut |row, _| {
                        live_rows.push((
                            parent.ordinal,
                            NativeRowOrdinal(u128::from(row.ordinal.0 - 1)),
                            row.post_state,
                        ));
                        Ok(())
                    },
                )
                .unwrap();
            match result {
                Ok(charges) => assert_eq!(
                    charges,
                    if parent.ordinal == NativeParentOrdinal(1) {
                        1
                    } else {
                        WIDTH + 1
                    }
                ),
                Err(stop) => {
                    live_stop = Some((parent.ordinal, stop));
                    break;
                }
            }
        }

        for page_size in [17, 127] {
            let mut range_rows = Vec::new();
            let verifier = native.native_candidate_phase_verifier().unwrap();
            let result = native
                .native_visit_postcondition_range(
                    &parents,
                    NativeCandidateRange::new(std::num::NonZeroUsize::new(page_size).unwrap()),
                    &mut ctx,
                    &mut |page| {
                        assert!(!page.rows().is_empty());
                        assert!(page.rows().len() <= page_size);
                        let reply = verifier.verify(page)?;
                        page.validate_reply(&reply).unwrap();
                        for (row, outcome) in page.rows().iter().zip(reply.outcomes) {
                            assert_eq!(
                                outcome.disposition,
                                NativeCandidatePhaseDisposition::Accepted
                            );
                            let post = row.candidate_state.as_ref().unwrap();
                            range_rows.push((
                                row.parent,
                                row.ordinal,
                                post[..logical_byte_len].to_vec(),
                            ));
                        }
                        Ok(())
                    },
                )
                .unwrap();
            assert_eq!(
                range_rows, live_rows,
                "candidate order at page size {page_size}"
            );
            if limit == WIDTH {
                assert_eq!(range_rows.len(), WIDTH as usize - 1);
                let stop = result.unwrap_err();
                let (parent, live_stop) = live_stop.as_ref().unwrap();
                assert_eq!(stop.parent(), Some(*parent));
                assert_eq!(*parent, NativeParentOrdinal(5));
                assert_eq!(stop.ordinal(), NativeRowOrdinal(u128::from(WIDTH - 1)));
                assert_eq!(
                    stop.expansion_ordinal(),
                    Some(NativeExpansionOrdinal(WIDTH))
                );
                assert_eq!(stop.expansion_ordinal(), Some(live_stop.ordinal));
                assert_eq!(stop.failure(), &live_stop.failure);
            } else {
                assert!(live_stop.is_none());
                result.unwrap();
                assert_eq!(range_rows.len(), 2 * WIDTH as usize);
            }
        }
    }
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
        post First using v on M::Cell::advance { not (self.flag = false) }\n\
        post Second using v on M::Cell::advance { not pre(self.flag) }\n\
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
            assert!(
                matches!(&exact, fsl_replay::ModelCheckOutcome::Stopped { .. }),
                "the reference run must hit the candidate bound: {exact:?}"
            );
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

fn live_fixture_model(
    package: &'static str,
    operations: &[&'static str],
) -> crate::graph_world::Model {
    crate::graph_world::Model {
        package,
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![crate::graph_world::Field {
            name: "flag",
            range: None,
            boolean: true,
        }],
        operations: operations
            .iter()
            .map(|&name| crate::graph_world::Operation {
                name,
                modifies: &[],
            })
            .collect(),
    }
}

#[test]
#[trace("FR-1070-AC-9", "FR-1070-AC-10")]
fn finite_execution_prepared_ranges_preserve_reference_order_and_stops() {
    use fsl_eval::execution::{
        CandidateRange, FiniteCompiler, FinitePlanV1, FinitePrepareError, FiniteRejection,
        ModelFiniteCompiler, PackedParent, ParentRange, PreparedFinite, Scratch, StepEventV1,
        StepOutcomeV1,
    };

    let mut model = live_fixture_model("test/finite-execution-ranges", &["choose"]);
    model.fields.push(crate::graph_world::Field {
        name: "choice",
        range: Some((0, 2)),
        boolean: false,
    });
    model.operations[0].modifies = &["choice"];
    let disabled: [crate::graph_world::Object<'_>; 1] = [("x", &[("flag", 0), ("choice", 0)])];
    let enabled: [crate::graph_world::Object<'_>; 1] = [("x", &[("flag", 1), ("choice", 0)])];
    let world = crate::graph_world::World::with_profiles(
        model,
        LIVE_FIXTURE_PROFILE,
        "pre Enabled using v on M::Cell::choose { self.flag }
         post Filter using v on M::Cell::choose { not (self.choice = 1) }
         invariant OnlyZero using v on M::Cell at current { self.choice = 0 }
         invariant UnderTwo using v on M::Cell at current { self.choice < 2 }
         temporal Q using t over (c: M::Cell) on origin { always holds(c.flag = true) }",
        &[&disabled, &enabled],
    );
    let root = TestRoot::new();
    for limit in [3, 4, 5] {
        let mut subject = world.subject(&["x"]);
        subject.simulation.limits.expansion.max_candidates = limit;
        let mut ctx = root.exec();
        let system = ModelSystem::new(subject.simulation, &mut ctx).unwrap();
        let initial = system.try_initial(&mut ctx).unwrap();
        let [off, on] = [false, true].map(|flag| {
            initial
                .iter()
                .find(|state| world.boolean(state, "x", "flag") == flag)
                .unwrap()
        });
        let rows = [off, on].map(|state| {
            system
                .pack_state(state, &ctx)
                .unwrap()
                .unwrap()
                .native_bytes()
                .to_vec()
        });
        let plan = FinitePlanV1 {
            package_digest: [7; 32],
            subject: "test/finite-execution-ranges".into(),
            clauses: Vec::new(),
            semantics_version: 1,
            layout_version: 1,
            source_map: "unit".into(),
            capabilities: vec!["safety".into()],
        };
        let compiler = ModelFiniteCompiler::from_admitted(&system, &ctx, plan.clone());
        let cancel = filament_exact::Cancel::new();
        let mut stale = plan.clone();
        stale.source_map.push_str("-stale");
        assert!(matches!(
            compiler.prepare(&stale, Default::default(), &cancel),
            Err(FinitePrepareError::Binding)
        ));
        let prepared = compiler
            .prepare(&plan, Default::default(), &cancel)
            .unwrap();
        let parents = [
            PackedParent {
                ordinal: 5,
                state: &rows[0],
                origins: &[19],
            },
            PackedParent {
                ordinal: 6,
                state: &rows[1],
                origins: &[41, 42],
            },
        ];
        let mut unsplit = Vec::new();
        let receipt = prepared
            .expand(
                ParentRange::new(&parents).unwrap(),
                CandidateRange::new(0, u64::MAX).unwrap(),
                &mut Scratch::new(&mut ctx),
                &mut |event| {
                    unsplit.push(event);
                    Ok(())
                },
            )
            .unwrap();
        assert_eq!(receipt.parents.len(), 2);
        assert_eq!(unsplit[0].position.parent, 5);
        assert_eq!(
            unsplit[0].outcome,
            StepOutcomeV1::Rejected(FiniteRejection::PreconditionFalse)
        );
        assert_eq!(unsplit[0].charges.values().sum::<u64>(), 1);
        assert!(system
            .successors(off, &mut ctx)
            .unwrap()
            .successors
            .is_empty());
        assert!(unsplit.iter().all(|event| prepared
            .source_occurrence(event.source_occurrence)
            .is_some()));

        let mut packed = Vec::new();
        let mut findings = Vec::new();
        let mut rejected = 0;
        for event in &unsplit[1..] {
            match &event.outcome {
                StepOutcomeV1::PostState(post) => {
                    assert_eq!(post.origins, [41, 42]);
                    packed.push((post.transition.as_bytes().to_vec(), post.state.clone()));
                }
                StepOutcomeV1::Finding(finding) => {
                    findings.push((event.source_occurrence, finding.slot))
                }
                StepOutcomeV1::Rejected(FiniteRejection::PostconditionFalse) => rejected += 1,
                StepOutcomeV1::Stopped(_) => {}
                other => panic!("unexpected event: {other:?}"),
            }
        }
        assert_eq!(rejected, 1);
        assert_eq!(
            unsplit[1..]
                .iter()
                .flat_map(|event| event.charges.values())
                .sum::<u64>(),
            limit.min(4)
        );
        let reference = system.successors(on, &mut ctx);
        if limit == 3 {
            assert_eq!(receipt.stop.as_ref(), reference.unwrap_err().stop_record());
            assert_eq!(packed.len(), 1, "the caller owns the incomplete prefix");
            assert!(findings.is_empty());
        } else {
            assert!(receipt.stop.is_none());
            let reference = reference.unwrap();
            let expected = reference
                .successors
                .iter()
                .map(|(transition, state)| {
                    (
                        system.transition_key(transition).unwrap(),
                        system
                            .pack_state(state, &ctx)
                            .unwrap()
                            .unwrap()
                            .native_bytes()
                            .to_vec(),
                    )
                })
                .collect::<Vec<_>>();
            assert_eq!(packed, expected);
            assert_eq!(findings.len(), reference.findings.len());
            assert_eq!(findings.len(), 2);
            assert!(findings[0].0 < findings[1].0);
            assert!(findings.iter().all(|(_, slot)| *slot == 1));
        }

        let wire = |events: &[StepEventV1]| {
            events
                .iter()
                .flat_map(|event| event.wire_bytes().unwrap())
                .collect::<Vec<_>>()
        };
        let full_wire = wire(&unsplit);
        for split in 0..=unsplit.len() as u64 - 1 {
            let mut ctx = root.exec();
            let mut scratch = Scratch::new(&mut ctx);
            let mut segmented = Vec::new();
            let mut sink = |event| {
                segmented.push(event);
                Ok(())
            };
            prepared
                .expand(
                    ParentRange::new(&parents[..1]).unwrap(),
                    CandidateRange::new(0, u64::MAX).unwrap(),
                    &mut scratch,
                    &mut sink,
                )
                .unwrap();
            let prefix = prepared
                .expand(
                    ParentRange::new(&parents[1..]).unwrap(),
                    CandidateRange::new(0, split).unwrap(),
                    &mut scratch,
                    &mut sink,
                )
                .unwrap();
            if prefix.stop.is_none() {
                let suffix = prepared
                    .expand(
                        ParentRange::new(&parents[1..]).unwrap(),
                        CandidateRange::new(split, u64::MAX).unwrap(),
                        &mut scratch,
                        &mut sink,
                    )
                    .unwrap();
                assert_eq!(suffix.stop, receipt.stop);
            } else {
                assert_eq!(prefix.stop, receipt.stop);
            }
            assert_eq!(wire(&segmented), full_wire, "split at position {split}");
            assert_eq!(
                segmented, unsplit,
                "split retains the same packed rows and stop"
            );
        }
    }
}

fn prepare_live_fixture<'a>(
    world: &'a crate::graph_world::World,
    keys: &[&str],
    limit: u64,
    ctx: &mut EvalContext<'_>,
) -> (ModelSystem<'a>, ModelSystem<'a>) {
    prepare_live_subject(world, world.subject(keys), limit, ctx)
}

fn prepare_live_subject<'a>(
    world: &'a crate::graph_world::World,
    mut subject: fsl_eval::model_subject::ModelSubject<'a>,
    limit: u64,
    ctx: &mut EvalContext<'_>,
) -> (ModelSystem<'a>, ModelSystem<'a>) {
    let letters = NativeFlagLetters {
        world,
        flag_value: true,
    };
    subject.simulation.limits.expansion.max_candidates = limit;
    let reference =
        ModelSystem::new(subject.simulation.clone(), ctx).expect("the reference model is admitted");
    let native =
        ModelSystem::new(subject.simulation.clone(), ctx).expect("the native model is admitted");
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
    assert_eq!(
        prepare_native_successors(&request, &native, ctx).expect("native preparation"),
        NativePreparationRoute::Native,
    );
    (reference, native)
}

const LIVE_FIXTURE_PROFILE: &str = "profile t = \"filament.temporal.infinite-trace/v1\";\n";

fn live_reference_model() -> (crate::graph_world::Model, serde_json::Value) {
    let model = live_fixture_model("test/native-live-reference", &["keep"]);
    let document = live_reference_document(&model);
    (model, document)
}

fn live_reference_document(model: &crate::graph_world::Model) -> serde_json::Value {
    let mut document: serde_json::Value = serde_json::from_slice(&model.document()).unwrap();
    let cell_type = format!("ix://{}/Cell", model.package);
    let parameter = format!("{cell_type}/keep/argument");
    let cell = document["types"]
        .as_array_mut()
        .unwrap()
        .last_mut()
        .unwrap();
    cell["operations"][0]["params"] = serde_json::json!([{
        "identity": parameter,
        "name": "argument",
        "typeRef": cell_type,
        "presence": "required", "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"generated": {"generatorIdentity": parameter, "generatorVersion": "1.0.0",
            "inputIdentities": [cell_type]}},
    }]);
    document
}

#[test]
#[trace("FR-851-AC-9", "FR-1070-AC-1")]
fn compiled_postcondition_right_guard_preserves_defined_argument_prefix() {
    for x in [0_i64, 1] {
        let mut model = live_fixture_model("test/native-argument-defined-prefix", &["keep"]);
        model.fields.push(crate::graph_world::Field {
            name: "x",
            range: Some((0, 4095)),
            boolean: false,
        });
        model.operations[0].modifies = &["x"];
        let document = live_reference_document(&model);
        let fields = [("flag", 1), ("x", x)];
        let cells = [("cell", fields.as_slice())];
        let world = crate::graph_world::World::from_model_document(
            model,
            serde_json::to_vec(&document).unwrap(),
            LIVE_FIXTURE_PROFILE,
            "post Keep using v on M::Cell::keep {
                 (argument.flag = pre(argument.flag) or pre(self.x) = 0) and self.x <= pre(self.x)
             }
             temporal Q using t over (c: M::Cell) on origin { always holds(c.flag = true) }\n",
            &[&cells],
            filament_semantic_value::checking::CheckMode::Linked,
        );
        let root = TestRoot::new();
        let exact_charges = x as u64 + 2;
        for limit in [exact_charges - 1, exact_charges] {
            let mut ctx = root.exec();
            let (reference, native) = prepare_live_fixture(&world, &["cell"], limit, &mut ctx);
            let initial = native.try_initial(&mut ctx).unwrap();
            let expected = reference.successors(&initial[0], &mut ctx);
            let mut rows = Vec::new();
            let actual = native
                .native_expand_live(
                    NativeExpansionParent::State(&initial[0]),
                    &mut ctx,
                    &mut |candidate, _| {
                        rows.push(candidate.post_state);
                        Ok(())
                    },
                )
                .unwrap();
            if limit < exact_charges {
                let stop = actual.unwrap_err();
                assert_eq!(stop.ordinal, NativeExpansionOrdinal(limit));
                assert_eq!(stop.failure, expected.unwrap_err());
            } else {
                assert_eq!(
                    actual,
                    Ok(exact_charges),
                    "the prefix admits the following integer bound"
                );
                let reference_rows = expected
                    .unwrap()
                    .successors
                    .into_iter()
                    .map(|(_, state)| {
                        reference
                            .pack_state(&state, &ctx)
                            .unwrap()
                            .unwrap()
                            .native_bytes()
                            .to_vec()
                    })
                    .collect::<Vec<_>>();
                assert_eq!(reference_rows.len(), x as usize + 1);
                assert_eq!(rows, reference_rows);
            }
        }
    }
}

#[test]
#[trace("FR-1070-AC-1")]
fn compiled_postcondition_reads_the_live_slot_of_a_repeated_population_key() {
    let (model, mut document) = live_reference_model();
    let primary = "ix://test/native-live-reference/Cells";
    let secondary = "ix://test/native-live-reference/Cells2";
    let cell_type = "ix://test/native-live-reference/Cell";
    let mut population = document["populations"][0].clone();
    population["identity"] = serde_json::json!(secondary);
    population["displayName"] = serde_json::json!(secondary);
    population["origin"]["generated"]["generatorIdentity"] = serde_json::json!(secondary);
    document["populations"]
        .as_array_mut()
        .unwrap()
        .push(population);
    let mut world = crate::graph_world::World::from_model_document(
        model,
        serde_json::to_vec(&document).unwrap(),
        LIVE_FIXTURE_PROFILE,
        "pre Live using v on M::Cell::keep { self.flag and argument.flag }
         post Keep using v on M::Cell::keep { self.flag and argument.flag }
         temporal Q using t over (c: M::Cell) on origin { always holds(c.flag = true) }\n",
        &[],
        filament_semantic_value::checking::CheckMode::Linked,
    );
    world.add_initial_populations(vec![
        serde_json::json!({"population": primary, "complete": true, "objects": []}),
        serde_json::json!({"population": secondary, "complete": true, "objects": [
            {"key": "x", "type": cell_type, "fields": {"flag": {"boolean": true}}},
        ]}),
    ]);
    let mut subject = world.subject(&["x"]);
    subject
        .simulation
        .universes
        .push(fsl_eval::simulation::model::PopulationUniverse {
            population: filament_checked::key::DeclarationKey {
                package: "test/native-live-reference".to_owned(),
                node: secondary.to_owned(),
            },
            keys: vec!["x".to_owned()],
        });

    let root = TestRoot::new();
    let mut ctx = root.exec();
    let (reference, native) = prepare_live_subject(&world, subject, 2, &mut ctx);
    let initial = native.try_initial(&mut ctx).unwrap();
    let mut rows = Vec::new();
    let actual = native
        .native_expand_live(
            NativeExpansionParent::State(&initial[0]),
            &mut ctx,
            &mut |candidate, _| {
                rows.push(candidate.post_state);
                Ok(())
            },
        )
        .unwrap();
    assert_eq!(actual, Ok(2), "both guards read the one live object");
    let expected = reference.successors(&initial[0], &mut ctx).unwrap();
    assert_eq!(expected.successors.len(), 1);
    assert_eq!(
        rows,
        [reference
            .pack_state(&expected.successors[0].1, &ctx)
            .unwrap()
            .unwrap()
            .native_bytes()
            .to_vec()],
    );
}

#[test]
#[trace("FR-1070-AC-1")]
fn live_packed_expansion_charges_only_present_reference_bindings() {
    let (model, document) = live_reference_model();
    let starts = [("z-live", &[("flag", 1)][..])];
    let world = crate::graph_world::World::from_model_document(
        model,
        serde_json::to_vec(&document).unwrap(),
        LIVE_FIXTURE_PROFILE,
        "pre Keep using v on M::Cell::keep { true }\n\
         temporal Q using t over (c: M::Cell) on origin { always holds(c.flag = true) }\n",
        &[&starts],
        filament_semantic_value::checking::CheckMode::Linked,
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let (reference, native) = prepare_live_fixture(&world, &["a-absent", "z-live"], 2, &mut ctx);
    let initial = native.try_initial(&mut ctx).expect("initial state");
    let mut visited = 0;
    let charges = native
        .native_expand_live(
            NativeExpansionParent::State(&initial[0]),
            &mut ctx,
            &mut |row, _| {
                let NativeValueDomain::Reference { identities, .. } =
                    &row.model.operations[row.operation as usize].parameters[0].domain
                else {
                    panic!("the operation takes a reference");
                };
                let reference = &identities[row.argument_ranks[0] as usize].reference;
                assert_eq!(reference.object().as_str(), "z-live");
                assert_eq!(row.ordinal, NativeExpansionOrdinal(1));
                visited += 1;
                Ok(())
            },
        )
        .expect("live packed provider");
    assert_eq!(charges, Ok(2), "one invocation and one identity candidate");
    assert_eq!(visited, 1);
    let expected = reference
        .successors(&initial[0], &mut ctx)
        .expect("reference fits the bound");
    let actual = native
        .successors(&initial[0], &mut ctx)
        .expect("native fits the same bound");
    assert_eq!(actual.successors.len(), 1);
    assert_eq!(actual.successors[0].0, expected.successors[0].0);
}

#[test]
#[trace("FR-1070-AC-1")]
fn live_packed_expansion_uses_the_active_variant_reference_universe() {
    let (model, mut document) = live_reference_model();
    let cell = "ix://test/native-live-reference/Cell";
    let first = "ix://test/native-live-reference/A";
    let mut other = document["types"][0].clone();
    other["identity"] = serde_json::json!(first);
    other["displayName"] = serde_json::json!("A");
    other["fields"] = serde_json::json!([]);
    other["operations"] = serde_json::json!([]);
    document["types"].as_array_mut().unwrap().insert(0, other);
    document["populations"][0]["members"] = serde_json::json!([first, cell]);
    document["types"][1]["operations"][0]["frame"]["deletes_parameters"] =
        serde_json::json!(["argument"]);
    let starts = [("z-live", &[("flag", 1)][..])];
    let world = crate::graph_world::World::from_model_document(
        model,
        serde_json::to_vec(&document).unwrap(),
        LIVE_FIXTURE_PROFILE,
        "pre Keep using v on M::Cell::keep { self.flag = true }\n\
         temporal Q using t over (c: M::Cell) on origin { always holds(c.flag = true) }\n",
        &[&starts],
        filament_semantic_value::checking::CheckMode::Linked,
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let (reference, native) = prepare_live_fixture(&world, &["a-absent", "z-live"], 3, &mut ctx);
    let starts = native.try_initial(&mut ctx).unwrap();
    let mut ordinals = Vec::new();
    assert_eq!(
        native.native_expand_live(
            NativeExpansionParent::State(&starts[0]),
            &mut ctx,
            &mut |row, _| {
                let slot = &row.model.layout.objects[row.receiver as usize];
                assert_eq!(slot.variants[0].declaration.node, first);
                let NativeValueDomain::Reference { identities, .. } =
                    &row.model.operations[row.operation as usize].parameters[0].domain
                else {
                    panic!("keep takes a reference");
                };
                let argument = &identities[row.argument_ranks[0] as usize].reference;
                assert_eq!(argument.object().as_str(), "z-live");
                assert_ne!(slot.identity.universe.as_ref(), Some(argument.universe()));
                ordinals.push(row.ordinal);
                Ok(())
            },
        ),
        Some(Ok(3)),
    );
    assert_eq!(
        ordinals,
        [NativeExpansionOrdinal(1), NativeExpansionOrdinal(2)]
    );
    let expected = reference.successors(&starts[0], &mut ctx).unwrap();
    let actual = native.successors(&starts[0], &mut ctx).unwrap();
    assert_eq!(
        expected.successors.len(),
        2,
        "keep or delete the live argument"
    );
    assert_eq!(actual.successors.len(), expected.successors.len());
    let identity = native.identity_limits();
    for ((actual_step, actual_post), (expected_step, expected_post)) in
        actual.successors.iter().zip(&expected.successors)
    {
        assert_eq!(actual_step, expected_step);
        assert_eq!(
            native.state_key(actual_post, identity, &ctx).unwrap().1,
            reference
                .state_key(expected_post, identity, &ctx)
                .unwrap()
                .1,
        );
    }
}

#[test]
#[trace("FR-1070-AC-2", "FR-1070-AC-5")]
fn live_packed_expansion_refuses_missing_subtype_reference_codes_before_search() {
    let (model, mut document) = live_reference_model();
    let cell = "ix://test/native-live-reference/Cell";
    let child = "ix://test/native-live-reference/Child";
    let mut subclass = document["types"][0].clone();
    subclass["identity"] = serde_json::json!(child);
    subclass["displayName"] = serde_json::json!("Child");
    subclass["supertypes"] = serde_json::json!([cell]);
    subclass["fields"] = serde_json::json!([]);
    subclass["operations"] = serde_json::json!([]);
    document["types"].as_array_mut().unwrap().push(subclass);
    document["populations"][0]["members"] = serde_json::json!([cell, child]);
    let starts = [("x", &[("flag", 1)][..])];
    let world = crate::graph_world::World::from_model_document(
        model,
        serde_json::to_vec(&document).unwrap(),
        LIVE_FIXTURE_PROFILE,
        "temporal Q using t over (c: M::Cell) on origin { always holds(c.flag = true) }\n",
        &[&starts],
        filament_semantic_value::checking::CheckMode::Linked,
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(world.subject(&["x", "y"]).simulation, &mut ctx)
        .expect("the reference model admits the checked subtype");
    let result = system.native_model_ir(&ctx, &mut || Ok::<(), ()>(()));
    let Err(NativeIrExportError::Unsupported { kind, locus }) = result else {
        panic!("the native rank table must refuse the conforming subtype: {result:?}");
    };
    assert_eq!(kind, NativeIrUnsupported::ValueShape);
    assert_eq!(
        locus.declaration.node,
        "ix://test/native-live-reference/Cell/keep"
    );
    assert_eq!(
        locus.node,
        fsl_eval::simulation::NativeIrNodeIdentity::Declaration(
            filament_checked::key::DeclarationKey {
                package: locus.declaration.package.clone(),
                node: "ix://test/native-live-reference/Cell/keep/argument".into(),
            },
        )
    );
    let letters = NativeFlagLetters {
        world: &world,
        flag_value: true,
    };
    let request = |reference| {
        let mut subject = world.subject(&["x", "y"]);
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
    assert_eq!(
        prepare_native_successors(&request(false), &system, &mut ctx).unwrap(),
        NativePreparationRoute::ReferenceRefused(
            fsl_engine_explicit::model_check::NativePreparationRefusal::from_export(kind, locus),
        ),
    );
    let routed = check_model(request(false), &mut root.exec()).expect("exact fallback settles");
    let reference = check_model(request(true), &mut root.exec()).expect("reference settles");
    assert_eq!(format!("{routed:?}"), format!("{reference:?}"));
}

#[test]
#[trace("FR-101-AC-2")]
fn live_packed_expansion_orders_integer_bits_at_the_semantic_value_limit() {
    let mut model = live_fixture_model("test/native-live-key-bits", &["keep"]);
    model.fields.push(crate::graph_world::Field {
        name: "count",
        range: Some((-4, 4)),
        boolean: false,
    });
    let starts = [("x", &[("flag", 1), ("count", 4)][..])];
    let world = crate::graph_world::World::with_profiles(
        model,
        LIVE_FIXTURE_PROFILE,
        "temporal Q using t over (c: M::Cell) on origin { always holds(c.flag = true) }\n",
        &[&starts],
    );
    let setup = TestRoot::new();
    let mut setup_ctx = setup.exec();
    let (reference, native) = prepare_live_fixture(&world, &["x"], 2, &mut setup_ctx);
    let starts = native.try_initial(&mut setup_ctx).unwrap();
    let mut rows = Vec::new();
    assert_eq!(
        native.native_expand_live(
            NativeExpansionParent::State(&starts[0]),
            &mut setup_ctx,
            &mut |candidate, _| {
                rows.push(candidate.post_state);
                Ok(())
            },
        ),
        Some(Ok(2))
    );
    assert_eq!(rows.len(), 1);
    let limits = filament_exact::ValueLimits {
        integer_bits: 3,
        ..crate::route::value_limits()
    };
    let limited = TestRoot::with_limits(limits, &filament_exact::Cancel::new());
    let ctx = limited.exec();
    let identity = native.identity_limits();
    let expected = reference
        .state_key_bytes_with_budget(&starts[0], identity, &ctx)
        .expect("EN-1 writes 4 within three magnitude bits");
    let actual = native
        .native_packed_order_key(&rows[0], identity, &ctx)
        .expect("the packed ordinal 8 consumes no semantic integer bits");
    assert_eq!(actual.as_bytes(), expected);
}

#[test]
#[trace("FR-1070-AC-1")]
fn live_packed_expansion_canonicalizes_delete_and_recreate_rows() {
    let model = live_fixture_model("test/native-live-delete", &["erase", "make"]);
    let mut document: serde_json::Value = serde_json::from_slice(&model.document()).unwrap();
    document["types"][0]["operations"][0]["frame"]["deletes_receiver"] = serde_json::json!(true);
    document["types"][0]["operations"][1]["frame"]["creates"] =
        serde_json::json!(["ix://test/native-live-delete/Cell"]);
    let only_a = [("a", &[("flag", 1)][..])];
    let with_false = [only_a[0], ("b", &[("flag", 0)][..])];
    let with_true = [only_a[0], ("b", &[("flag", 1)][..])];
    let world = crate::graph_world::World::from_model_document(
        model,
        serde_json::to_vec(&document).unwrap(),
        LIVE_FIXTURE_PROFILE,
        "temporal Q using t over (c: M::Cell) on origin { always holds(c.flag = true) }\n",
        &[&only_a, &with_false, &with_true],
        filament_semantic_value::checking::CheckMode::Linked,
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let (reference, native) = prepare_live_fixture(&world, &["a", "b"], 100, &mut ctx);
    let declaring = world.reference("a").object_type().clone();
    let erase = reference
        .operation_text(declaring.clone(), "erase")
        .expect("erase identity");
    let make = reference
        .operation_text(declaring, "make")
        .expect("make identity");
    let initial = reference
        .try_initial(&mut ctx)
        .expect("three admitted snapshots");
    let has_b = |state: &ModelSimState| {
        state
            .state()
            .populations
            .values()
            .any(|members| members.contains_key("b"))
    };
    let without_b = initial
        .iter()
        .find(|state| !has_b(state))
        .expect("a-only snapshot");
    let with_b = initial
        .iter()
        .filter(|state| has_b(state))
        .collect::<Vec<_>>();
    assert_eq!(with_b.len(), 2);
    let pack = |state: &ModelSimState, ctx: &EvalContext<'_>| {
        reference
            .pack_state(state, ctx)
            .expect("packing succeeds")
            .expect("the checked state is finite")
            .native_bytes()
            .to_vec()
    };
    let absent = pack(without_b, &ctx);
    let mut deleted_rows = Vec::new();
    for &parent in &with_b {
        let parent_bytes = pack(parent, &ctx);
        let mut actual = Vec::new();
        native
            .native_expand_live(
                NativeExpansionParent::Packed(&parent_bytes),
                &mut ctx,
                &mut |row, _| {
                    if row.model.operations[row.operation as usize].operation_text == erase {
                        actual.push(row.post_state);
                    }
                    Ok(())
                },
            )
            .expect("live packed provider")
            .expect("the erase frame expands");
        let expected = reference
            .successors(parent, &mut ctx)
            .expect("reference expands")
            .successors
            .into_iter()
            .filter(|(transition, _)| transition.operation() == erase)
            .map(|(_, state)| {
                let row = pack(&state, &ctx);
                let key = reference
                    .state_key(&state, reference.identity_limits(), &ctx)
                    .expect("the reference writes its canonical key")
                    .0;
                (row, key)
            })
            .collect::<Vec<_>>();
        let mut expected_rows = expected
            .iter()
            .map(|(row, _)| row.clone())
            .collect::<Vec<_>>();
        let mut packed_order = actual
            .iter()
            .map(|row| {
                let key = native
                    .native_packed_order_key(row, native.identity_limits(), &ctx)
                    .expect("the bounded identity writer reads the packed row directly");
                let expected_key = &expected
                    .iter()
                    .find(|(candidate, _)| candidate == row)
                    .expect("the reference produces the same row")
                    .1;
                assert_eq!(key.as_bytes(), expected_key, "the order key is byte-equal");
                (key, row)
            })
            .collect::<Vec<_>>();
        packed_order.sort_unstable();
        let mut expected_order = expected.iter().collect::<Vec<_>>();
        expected_order.sort_unstable_by(|(_, left), (_, right)| left.cmp(right));
        assert_eq!(
            packed_order
                .into_iter()
                .map(|(_, row)| row)
                .collect::<Vec<_>>(),
            expected_order
                .into_iter()
                .map(|(row, _)| row)
                .collect::<Vec<_>>(),
        );
        actual.sort();
        expected_rows.sort();
        assert_eq!(
            actual, expected_rows,
            "all erase rows match canonical packing"
        );
        assert!(
            actual.contains(&absent),
            "erasing b produces the a-only row"
        );
        deleted_rows.push(actual.into_iter().find(|row| row == &absent).unwrap());
    }
    assert_eq!(deleted_rows[0], deleted_rows[1]);
    let mut actual = Vec::new();
    native
        .native_expand_live(
            NativeExpansionParent::Packed(&deleted_rows[0]),
            &mut ctx,
            &mut |row, _| {
                if row.model.operations[row.operation as usize].operation_text == make {
                    actual.push(row.post_state);
                }
                Ok(())
            },
        )
        .expect("live packed provider")
        .expect("the create frame expands from the deleted row");
    let mut expected = reference
        .successors(without_b, &mut ctx)
        .expect("reference expands a-only")
        .successors
        .into_iter()
        .filter(|(transition, _)| transition.operation() == make)
        .map(|(_, state)| pack(&state, &ctx))
        .collect::<Vec<_>>();
    actual.sort();
    expected.sort();
    assert_eq!(
        actual, expected,
        "recreated rows also match canonical packing"
    );
    for parent in with_b {
        assert!(actual.contains(&pack(parent, &ctx)));
    }
}

#[test]
#[trace("FR-101-AC-1", "FR-167-AC-8")]
fn live_packed_expansion_state_graph_workers_preserve_order_and_adjacent_limits() {
    let mut model = live_fixture_model("test/native-live-workers", &[]);
    model.fields.push(crate::graph_world::Field {
        name: "count",
        range: Some((0, 3)),
        boolean: false,
    });
    model.operations.push(crate::graph_world::Operation {
        name: "choose",
        modifies: &["count"],
    });
    let cell = [("x", &[("flag", 1), ("count", 0)][..])];
    let world = crate::graph_world::World::new(
        model,
        "possible Q using v over (c: M::Cell) { c.count = 3 }\n",
        &[&cell],
    );
    let root = TestRoot::new();
    for max_states in [3, 4] {
        let run = |workers| {
            check_state_graph(
                StateGraphRequest {
                    subject: world.subject(&["x"]),
                    temporal_clock_selections: Vec::new(),
                    items: vec![StateGraphItem::new(world.claim("Q"))],
                    reductions: Reductions::default(),
                    deadlock_freedom: false,
                    max_depth: None,
                    limits: ModelCheckLimits {
                        limits: ExplorationLimits {
                            max_states,
                            ..ExplorationLimits::default()
                        },
                        witness_samples: 0,
                        ..ModelCheckLimits::default()
                    },
                    workers,
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    seed: None,
                    retained: None,
                },
                &mut root.exec(),
            )
            .expect("the state graph settles")
        };
        let serial = run(1);
        assert_eq!(serial.graph.nodes.len(), max_states);
        assert_eq!(serial.graph.stats.successor_key_workers, 0);
        assert_eq!(
            matches!(&serial.graph.end, fsl_replay::RunEnd::Completed),
            max_states == 4
        );
        if max_states == 4 {
            assert_eq!(serial.graph.edges.len(), 16);
        }
        let available = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
        for workers in [2, 4, 64] {
            let parallel = run(workers);
            let used = workers.min(available).min(4);
            assert_eq!(
                parallel.graph.stats.successor_key_workers,
                if used > 1 { used } else { 0 },
                "every reported worker independently encoded a successor key",
            );
            assert_eq!(
                format!("{:?}", parallel.graph.nodes),
                format!("{:?}", serial.graph.nodes)
            );
            assert_eq!(parallel.graph.edges, serial.graph.edges);
            assert_eq!(parallel.graph.transitions(), serial.graph.transitions());
            assert_eq!(parallel.graph.open, serial.graph.open);
            assert_eq!(
                format!("{:?}", parallel.graph.end),
                format!("{:?}", serial.graph.end)
            );
            assert_eq!(
                format!("{:?}", parallel.items),
                format!("{:?}", serial.items)
            );
        }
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
