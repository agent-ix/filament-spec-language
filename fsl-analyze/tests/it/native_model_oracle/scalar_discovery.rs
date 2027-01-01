// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the real scalar producer and first-predecessor store together.

use super::{NativeParentOrdinal, PreparationMeter, TestRoot, TransitionSystem};
use filament_checked::key::DeclarationKey;
use fsl_engine_kernel::model_check::{
    runtime_contract::{Insertion, StoreErrorCode, StoreProductStateId},
    store::ExactStateStore,
};
use fsl_eval::simulation::{
    model::{
        native_ir::{NativeRank, NativeRowOrdinal},
        BorrowedRelation, CompletedDelivery, ModelFinding, ModelSimState, ModelSystem,
    },
    runtime_contract::{
        ActionKernel, ExpansionEvent, ExpansionScratch, ExpansionSummary, ObservationContext,
        RowRef, RowUpdate, SuccessorSink,
    },
    ExpansionFailure,
};
use ix_trace_rs::trace;

struct Discover<'a> {
    store: &'a mut ExactStateStore<Vec<u8>>,
    id: StoreProductStateId,
    row: RowRef<'a>,
    insertion: Option<Insertion>,
    expect_loop: bool,
}

impl SuccessorSink for Discover<'_> {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        _eval: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        let step = match event {
            ExpansionEvent::Enabled(step) if !self.expect_loop => step,
            ExpansionEvent::EnabledSelfLoop(step) if self.expect_loop => step,
            other => panic!("unexpected emission {other:?}"),
        };
        assert!(self.insertion.is_none());
        assert!(step.receiver().is_some());
        let mut rows = fsl_eval::simulation::ModelRowArena::new();
        let retained = rows
            .intern(step.post_state())
            .expect("C1 retains the scalar row");
        assert_eq!(
            rows.row(retained).unwrap().bytes(),
            step.post_state().bytes()
        );
        let mut fields = 0;
        step.visit_effects(|update| {
            let RowUpdate::Field { object, value, .. } = update else {
                panic!()
            };
            assert_eq!(Some(object), step.receiver());
            let filament_exact::FieldValue::Present(filament_exact::Value::Integer(n)) = value
            else {
                panic!()
            };
            assert_eq!(n.to_u64(), Some(3));
            fields += 1;
            Ok(())
        })?;
        assert_eq!(fields, 1);
        let other = self.row.bytes().to_vec();
        let copy = RowRef::try_from_bytes(&other, self.row.schema()).unwrap();
        assert_eq!(
            self.store
                .discover_step(
                    self.id,
                    self.row.bytes(),
                    step.post_state().bytes(),
                    copy,
                    step,
                    || panic!(),
                )
                .unwrap_err()
                .code,
            StoreErrorCode::UnknownId
        );
        self.insertion = Some(
            self.store
                .discover_step(
                    self.id,
                    self.row.bytes(),
                    step.post_state().bytes(),
                    self.row,
                    step,
                    || {
                    Ok(step.post_state().bytes().to_vec())
                    },
                )
                .unwrap(),
        );
        Ok(())
    }
}

struct Reject;
impl SuccessorSink for Reject {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        _: ExpansionEvent<'_>,
        _eval: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        Err(ExpansionFailure::allocation(123))
    }
}

fn conserved_jug(left: i64, right: i64) -> fsl_bench::world::Model {
    let mut source = fsl_bench::mc::ring(1, 4, false, "");
    source.integers.push(("Right".into(), 0, 5));
    source.fields.push(("right".into(), source.int("Right")));
    source.objects[0].1[0].1 = left;
    source.objects[0].1.push(("right".into(), right));
    source.operations[0].modifies.push("right".into());
    source
}

#[test]
#[trace("FR-1070-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
fn checked_conservation_coalesces_the_saturated_boundary() {
    for initial_right in [2, 3, 4] {
        let mut source = conserved_jug(2, initial_right);
        source.body = concat!(
            "pre CanPour using v on M::Cell::step { self.v > 0 and self.right < 5 }\n",
            "post Pour using v on M::Cell::step {\n",
            "  self.v + self.right = pre(self.v) + pre(self.right)\n",
            "  and (self.v = 0 or self.right = 5)\n",
            "}\n",
            "invariant NotYet using v on M::Cell at current { self.v = 2 }\n",
            "invariant Moved using v on M::Cell at current { self.v != 2 }\n",
        )
        .into();
        let world =
            fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
                .unwrap();
        let cancel = filament_exact::Cancel::new();
        let root = TestRoot::with_limits(fsl_foundation::setting::default_value_limits(), &cancel);
        let mut ctx = root.exec();
        let mut simulation = world.simulation();
        simulation.input = simulation
            .input
            .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
        let system = ModelSystem::new(simulation, &mut ctx).unwrap();
        let initial = &system.initial_states(&ctx).unwrap()[0];
        let ordinary = system.successors(initial, &mut ctx).unwrap();
        let [(label, post)] = ordinary.successors.as_slice() else {
            panic!("the two saturated branches share just one successor at the boundary");
        };
        let expected_key = system.shared_transition_key(label).unwrap();
        let packed = system.pack_state(post, &ctx).unwrap().unwrap();
        let expected_row = packed.with_row_bytes(<[u8]>::to_vec).unwrap();
        for (claim, before) in [("NotYet", true), ("Moved", false)] {
            let fused = system
                .prepare_fused(initial, claim, &mut ctx, &mut PreparationMeter)
                .unwrap()
                .expect("the complete conserved assignment must prepare a fused plan");
            let root = fused.plan().root();
            assert_eq!(fused.plan().holds(root), Some(before));
            let mut emitted = Vec::new();
            let count = fused.plan().visit_positions(root, &mut |index, row| {
                emitted.push((index, row));
                true
            }).unwrap();
            assert_eq!(count, 1);
            let [(index, Some(post))] = emitted.as_slice() else {
                panic!("the conserved assignment must emit exactly one successor");
            };
            assert_ne!(*post, root);
            assert_eq!(post.to_le_bytes().as_slice(), expected_row);
            assert_eq!(fused.plan().action(*index).unwrap().key, expected_key);
            assert_eq!(fused.plan().holds(*post), Some(!before));
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct OrdinaryEdge {
    row: Vec<u8>,
    ordinal: NativeRowOrdinal,
    choice: NativeRank,
    operation: DeclarationKey,
    transition: Arc<[u8]>,
    writes: Vec<(DeclarationKey, u64)>,
    self_loop: bool,
    violated: bool,
}

struct OrdinaryEdges<'a, 's, 'm> {
    relation: &'a BorrowedRelation<'s, 'm>,
    parent: NativeParentOrdinal,
    context: ObservationContext<'a>,
    other_visit: ObservationContext<'a>,
    observes_disabled: bool,
    edges: Vec<OrdinaryEdge>,
}

impl SuccessorSink for OrdinaryEdges<'_, '_, '_> {
    type Error = ExpansionFailure;

    fn observes_disabled(&self) -> bool {
        self.observes_disabled
    }

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        let (step, self_loop) = match event {
            ExpansionEvent::Enabled(step) => (step, false),
            ExpansionEvent::EnabledSelfLoop(step) => (step, true),
            ExpansionEvent::Disabled { .. } if self.observes_disabled => return Ok(()),
            other => panic!("unexpected emission {other:?}"),
        };
        assert!(step.is_successor_of_context(&self.context));
        assert!(!step.is_successor_of_context(&self.other_visit));
        let successor = self.relation.step_observation_context(self.parent, step)?;
        assert!(!step.is_successor_of_context(&successor));
        step.post_state().check_publication().unwrap();
        let mut writes = Vec::new();
        step.visit_effects(|update| {
            let RowUpdate::Field {
                object,
                field,
                value,
                ..
            } = update
            else {
                panic!("expected a field write");
            };
            assert_eq!(Some(object), step.receiver());
            let filament_exact::FieldValue::Present(filament_exact::Value::Integer(value)) = value
            else {
                panic!("expected an integer write");
            };
            writes.push((field.clone(), value.to_u64().unwrap()));
            Ok(())
        })?;
        let finding = self
            .relation
            .selected_step_invariant_finding(self.parent, step, eval)?;
        if let Some(finding) = &finding {
            assert!(matches!(&finding.finding, ModelFinding::InvariantViolated {
                clause, self_object, ..
            } if clause == "Moved" && Some(self_object) == step.receiver()));
        }
        let transition = step.encode_transition(eval).unwrap();
        assert_eq!(
            self.relation
                .retained_label(step.occurrence(), self.parent, eval)
                .unwrap()
                .key,
            transition,
        );
        self.edges.push(OrdinaryEdge {
            row: step.post_state().bytes().to_vec(),
            ordinal: step.occurrence().ordinal(),
            choice: step.choice(),
            operation: step.operation().clone(),
            transition,
            writes,
            self_loop,
            violated: finding.is_some(),
        });
        Ok(())
    }
}

fn capture_ordinary_edges(
    relation: &BorrowedRelation<'_, '_>,
    initial: &ModelSimState,
    eval: &mut fsl_eval::context::EvalContext<'_>,
    observes_disabled: bool,
) -> (ExpansionSummary, Vec<OrdinaryEdge>) {
    relation
        .with_admitted_root(initial, eval, |root, eval| {
            let row = root.row();
            let finding = root.selected_invariant_finding(eval)?.unwrap();
            assert!(matches!(finding.finding, ModelFinding::InvariantViolated { clause, .. }
                if clause == "Moved"));
            let parent = NativeParentOrdinal(7);
            let context = relation.context(parent, row)?;
            let mut sink = OrdinaryEdges {
                relation,
                parent,
                context,
                other_visit: relation.context(parent, row)?,
                observes_disabled,
                edges: Vec::new(),
            };
            let summary = relation.expand(
                row,
                &context,
                eval,
                &mut ExpansionScratch::new(&mut []),
                &mut sink,
            )?;
            Ok((summary, sink.edges))
        })
        .unwrap()
}

#[test]
#[trace("FR-1070-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
fn ordinary_direct_conservation_matches_exact_occurrences() {
    for (left, right, candidates, expected) in [
        (2, 2, 24, Some(([0, 4], false))),
        (0, 3, 24, Some(([0, 3], true))),
        (2, 1, 1, None),  // False precondition charges no frame.
        (3, 5, 24, None), // True precondition, but neither saturation arm fits.
    ] {
        let mut source = conserved_jug(left, right);
        // The left-empty arm must stop at total 4 so the two arms agree wherever they overlap.
        source.body = format!(
            concat!(
                "pre CanPour using v on M::Cell::step {{ self.right != 1 }}\n",
                "post Pour using v on M::Cell::step {{\n",
                "  (self.v = 0 and self.v + self.right = pre(self.v) + pre(self.right)\n",
                "   and pre(self.v) + pre(self.right) <= 4)\n",
                "  or (self.right = 4 and self.v + self.right = pre(self.v) + pre(self.right))\n",
                "}}\n",
                "invariant Moved using v on M::Cell at current {{ self.v != {} }}\n",
            ),
            left
        );
        let world =
            fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
                .unwrap();
        let cancel = filament_exact::Cancel::new();
        let root = TestRoot::with_limits(fsl_foundation::setting::default_value_limits(), &cancel);
        let mut eval = root.exec();
        let mut simulation = world.simulation();
        simulation.input = simulation
            .input
            .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
        let system = ModelSystem::new(simulation, &mut eval).unwrap();
        let initial = &system.initial_states(&eval).unwrap()[0];
        let exact = system
            .interpreted_borrowed_relation(initial, "Moved", &mut eval)
            .unwrap()
            .unwrap();
        let mut prepared = system
            .borrowed_relation(initial, "Moved", &mut eval)
            .unwrap()
            .unwrap();
        prepared
            .prepare_invariant(initial, &mut eval, &mut PreparationMeter)
            .unwrap();
        assert_eq!(exact.completed_delivery(), None);
        assert_eq!(prepared.completed_delivery(), None);

        let mut captures = Vec::new();
        for (relation, observes_disabled, execution, (direct, staged)) in [
            (&exact, false, (false, false), (false, true)),
            (&prepared, false, (false, true), (true, false)),
            (&prepared, true, (true, true), (true, true)),
        ] {
            if observes_disabled && (left, right) != (2, 2) {
                continue;
            }
            let (summary, edges) =
                capture_ordinary_edges(relation, initial, &mut eval, observes_disabled);
            assert_eq!(
                relation.packed_action_execution(),
                execution,
                "initial jug ({left}, {right}), observes disabled {observes_disabled}",
            );
            assert_eq!(
                relation.completed_delivery(),
                Some(CompletedDelivery {
                    direct,
                    staged,
                    row_stride_bytes: relation.root().with_row_bytes(<[u8]>::len).unwrap(),
                    row_bits: relation.packed_layout().row_schema().bit_len(),
                }),
            );
            assert_eq!(
                summary.candidates, candidates,
                "initial jug ({left}, {right}), observes disabled {observes_disabled}",
            );
            assert_eq!(summary.enabled, expected.is_some());
            assert!(!summary.finding);
            match (expected, edges.as_slice()) {
                (Some((writes, self_loop)), [edge]) => {
                    let mut values: Vec<_> = edge.writes.iter().map(|(_, value)| *value).collect();
                    values.sort_unstable();
                    assert_eq!(values, writes);
                    assert_eq!(edge.self_loop, self_loop);
                    assert_eq!(edge.violated, self_loop);
                }
                (None, []) => {}
                _ => panic!("unexpected occurrences for ({left}, {right}): {edges:?}"),
            }
            captures.push(edges);
        }
        for edges in &captures[1..] {
            assert_eq!(&captures[0], edges, "initial jug ({left}, {right})");
        }
    }
}

#[test]
#[trace("FR-1070-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
fn ordinary_mixed_packed_and_exact_positions_share_the_cursor() {
    let mut source = fsl_bench::mc::ring(1, 5, false, "");
    source.integers.push(("Doubled".into(), 0, 8));
    source.fields.push(("doubled".into(), source.int("Doubled")));
    source.objects[0].1[0].1 = 1;
    source.objects[0].1.push(("doubled".into(), 0));
    source.operations.push(fsl_bench::world::Operation {
        name: "double".into(),
        parameters: Vec::new(),
        modifies: vec!["doubled".into()],
    });
    source.body = concat!(
        "post Step using v on M::Cell::step { self.v = 3 }\n",
        "post Double using v on M::Cell::double { self.doubled = 2 * pre(self.v) }\n",
        "invariant Moved using v on M::Cell at current { self.v != 1 }\n",
    )
    .into();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let cancel = filament_exact::Cancel::new();
    let root = TestRoot::with_limits(fsl_foundation::setting::default_value_limits(), &cancel);
    let mut eval = root.exec();
    let mut simulation = world.simulation();
    simulation.input = simulation
        .input
        .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(simulation, &mut eval).unwrap();
    let initial = &system.initial_states(&eval).unwrap()[0];
    let exact = system
        .interpreted_borrowed_relation(initial, "Moved", &mut eval)
        .unwrap()
        .unwrap();
    let mut prepared = system
        .borrowed_relation(initial, "Moved", &mut eval)
        .unwrap()
        .unwrap();
    prepared
        .prepare_invariant(initial, &mut eval, &mut PreparationMeter)
        .unwrap();
    assert!(system
        .prepare_fused(initial, "Moved", &mut eval, &mut PreparationMeter)
        .unwrap()
        .is_none());

    let (summary, edges) = capture_ordinary_edges(&prepared, initial, &mut eval, false);
    assert_eq!(prepared.packed_action_execution(), (true, false));
    assert!(summary.enabled && !summary.finding);
    assert_eq!(edges.len(), 2);
    assert_ne!(edges[0].ordinal, edges[1].ordinal);
    assert_ne!(edges[0].transition, edges[1].transition);
    for (operation, field, value, violated) in [
        ("Cell/step", "Cell/v", 3, false),
        ("Cell/double", "Cell/doubled", 2, true),
    ] {
        let operation = world.key(operation);
        let edge = edges
            .iter()
            .find(|edge| edge.operation == operation)
            .unwrap();
        assert_eq!(edge.writes, [(world.key(field), value)]);
        assert!(!edge.self_loop);
        assert_eq!(edge.violated, violated);
    }
    assert_eq!(
        (summary, edges),
        capture_ordinary_edges(&exact, initial, &mut eval, false),
    );
    assert_eq!(exact.packed_action_execution(), (false, false));
}

#[test]
#[trace("FR-1097-AC-7", "FR-1097-AC-9", "FR-1097-AC-8", "FR-1070-AC-1")]
fn scalar_discovery_retains_only_the_issuing_relations_checked_step() {
    let mut source = fsl_bench::mc::ring(1, 4, false, "");
    source
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    source.body = concat!(
        "post Step using v on M::Cell::step { self.v = 3 }\n",
        "invariant Safe using v on M::Cell at current { self.v != 2 }\n",
    )
    .to_owned();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let mut simulation = world.simulation();
    simulation.input = simulation
        .input
        .clone()
        .with_native_kernel_compiler(std::sync::Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(simulation, &mut ctx).unwrap();
    assert!(system
        .prepare_native_successors(&ctx, &mut PreparationMeter)
        .unwrap());
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let relation = system
        .native_scalar_relation(initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    let other = system
        .native_scalar_relation(initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    let mut store = ExactStateStore::for_relation(2, relation.discovery_key());
    let bytes = relation.plan().root().to_le_bytes();
    let row = RowRef::try_from_bytes(&bytes, relation.schema()).unwrap();
    let Insertion::New(id) = store
        .discover_root(row.bytes(), || Ok(bytes.to_vec()))
        .unwrap()
    else {
        panic!()
    };
    let parent = NativeParentOrdinal(store.discovery_ordinal(id).unwrap() as u128);
    assert_eq!(relation.plan().holds(relation.plan().root()), Some(true));
    let context = relation.context(parent, row).unwrap();
    let mut scratch = ExpansionScratch::new(&mut []);
    let failure = ExpansionFailure::allocation(123);
    let tight = TestRoot::with_limits(
        filament_exact::ValueLimits {
            integer_bits: 1,
            ..crate::route::value_limits()
        },
        &filament_exact::Cancel::new(),
    );
    let limit = relation
        .expand(row, &context, &mut tight.exec(), &mut scratch, &mut Reject)
        .unwrap_err();
    assert!(
        matches!(&limit, ExpansionFailure::Stopped(record)
        if record.setting == Some("value.integer_bits")),
        "unexpected failure {limit:?}"
    );
    let copy = bytes;
    let detached = RowRef::try_from_bytes(&copy, relation.schema()).unwrap();
    assert_ne!(
        relation
            .expand(detached, &context, &mut ctx, &mut scratch, &mut Reject)
            .unwrap_err(),
        failure
    );
    assert_ne!(
        other
            .expand(row, &context, &mut ctx, &mut scratch, &mut Reject)
            .unwrap_err(),
        failure
    );
    assert_eq!(
        relation
            .expand(row, &context, &mut ctx, &mut scratch, &mut Reject)
            .unwrap_err(),
        failure
    );
    let mut sink = Discover {
        store: &mut store,
        id,
        row,
        insertion: None,
        expect_loop: false,
    };
    let summary = relation
        .expand(row, &context, &mut ctx, &mut scratch, &mut sink)
        .unwrap();
    assert!(summary.enabled);
    assert_eq!(summary.candidates, 1);
    let Some(Insertion::New(child)) = sink.insertion else {
        panic!()
    };
    let occurrence = store
        .with_predecessor(child, |view| {
            let step = view.step().unwrap();
            assert_eq!(step.parent, id);
            step.occurrence
        })
        .unwrap();
    assert!(other.retained_label(parent, occurrence).is_err());
    assert!(relation
        .retained_label(NativeParentOrdinal(1), occurrence)
        .is_err());
    let reference = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let ordinary = reference
        .successors(&reference.initial_states(&ctx).unwrap()[0], &mut ctx)
        .unwrap();
    assert_eq!(ordinary.successors.len(), 1);
    assert_eq!(
        relation.retained_label(parent, occurrence).unwrap().key,
        reference
            .shared_transition_key(&ordinary.successors[0].0)
            .unwrap()
    );
    let mut post = Vec::new();
    store
        .with_key(child, |chunk| {
            post.extend_from_slice(chunk);
            Ok(())
        })
        .unwrap();
    assert_eq!(
        relation
            .plan()
            .holds(u64::from_le_bytes(post.as_slice().try_into().unwrap())),
        Some(true)
    );
    let row = RowRef::try_from_bytes(&post, relation.schema()).unwrap();
    let context = relation
        .context(
            NativeParentOrdinal(store.discovery_ordinal(child).unwrap() as u128),
            row,
        )
        .unwrap();
    let mut sink = Discover {
        store: &mut store,
        id: child,
        row,
        insertion: None,
        expect_loop: true,
    };
    relation
        .expand(row, &context, &mut ctx, &mut scratch, &mut sink)
        .unwrap();
    assert_eq!(sink.insertion, Some(Insertion::Existing(child)));
    assert_eq!(store.len(), 2);
    assert_eq!(
        store
            .with_predecessor(child, |view| view.step().unwrap().occurrence)
            .unwrap(),
        occurrence
    );
}

use fsl_eval::simulation::{
    model::ModelKeyExpansionError, NativeKernelCompileError, NativeKernelCompiler,
    NativeKernelPreparationMeter, NativeKernelProviderFailure, NativeModelIr, NativeScalarAction,
    NativeScalarPlan, NativeSuccessorKernel,
};
use std::sync::Arc;

#[derive(Clone, Copy, Debug)]
enum Fault {
    Root,
    Membership,
    Disabled,
}

struct Kernel(Arc<NativeModelIr>, Fault);
struct Plan(u64, NativeScalarAction, Fault);

impl NativeKernelCompiler for Fault {
    fn compile(
        &self,
        ir: Arc<NativeModelIr>,
        _: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Arc<dyn NativeSuccessorKernel>, NativeKernelCompileError> {
        Ok(Arc::new(Kernel(ir, *self)))
    }
}

impl NativeSuccessorKernel for Kernel {
    fn prepared_model(&self) -> Option<&Arc<NativeModelIr>> {
        Some(&self.0)
    }
    fn scalar_plan<'a>(
        &'a self,
        system: &ModelSystem<'_>,
        root: u64,
        _: &str,
        ctx: &super::EvalContext<'_>,
    ) -> Result<Option<Box<dyn NativeScalarPlan + 'a>>, ModelKeyExpansionError> {
        Ok(Some(Box::new(Plan(
            root,
            system.native_scalar_action(&self.0, 0, 0, ctx)?,
            self.1,
        ))))
    }
}

impl NativeScalarPlan for Plan {
    fn root(&self) -> u64 {
        if matches!(self.2, Fault::Root) {
            self.0 ^ 2
        } else {
            self.0
        }
    }
    fn key_bits(&self) -> u32 {
        2
    }
    fn scalar_key(&self, row: u64) -> u64 {
        row >> 1
    }
    fn action_count(&self) -> u32 {
        1
    }
    fn action(&self, index: u32) -> Option<&NativeScalarAction> {
        (index == 0).then_some(&self.1)
    }
    fn holds(&self, _: u64) -> Option<bool> {
        Some(true)
    }
    fn visit_positions(
        &self,
        parent: u64,
        emit: &mut dyn FnMut(u32, Option<u64>) -> bool,
    ) -> Result<u32, NativeKernelProviderFailure> {
        match self.2 {
            Fault::Root => panic!("wrong root must fail at preparation"),
            Fault::Membership => {
                emit(0, Some(parent ^ 1));
            }
            Fault::Disabled => assert!(!emit(0, None), "disabled rejection must stop the provider"),
        }
        Ok(1)
    }
}

#[test]
#[trace("FR-1097-AC-9", "FR-1070-AC-1")]
fn scalar_discovery_checks_provider_root_frame_and_disabled_stop() {
    let mut source = fsl_bench::mc::ring(1, 4, false, "");
    source
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    source.body = concat!(
        "post Step using v on M::Cell::step { self.v = 3 }\n",
        "invariant Safe using v on M::Cell at current { self.v != 2 }\n",
    )
    .to_owned();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    for fault in [Fault::Root, Fault::Membership, Fault::Disabled] {
        let mut simulation = world.simulation();
        simulation.input = simulation
            .input
            .with_native_kernel_compiler(Arc::new(fault));
        let system = ModelSystem::new(simulation, &mut ctx).unwrap();
        assert!(system
            .prepare_native_successors(&ctx, &mut PreparationMeter)
            .unwrap());
        let initial = &system.initial_states(&ctx).unwrap()[0];
        let prepared = system.native_scalar_relation(initial, "Safe", &mut ctx);
        if matches!(fault, Fault::Root) {
            assert!(prepared.is_err());
            continue;
        }
        let relation = prepared.unwrap().unwrap();
        let bytes = relation.plan().root().to_le_bytes();
        let row = RowRef::try_from_bytes(&bytes, relation.schema()).unwrap();
        let context = relation.context(NativeParentOrdinal(0), row).unwrap();
        let error = relation
            .expand(
                row,
                &context,
                &mut ctx,
                &mut ExpansionScratch::new(&mut []),
                &mut Reject,
            )
            .unwrap_err();
        assert_eq!(
            error == ExpansionFailure::allocation(123),
            matches!(fault, Fault::Disabled)
        );
    }
}
