// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the real scalar producer and first-predecessor store together.

use super::{NativeParentOrdinal, PreparationMeter, TestRoot, TransitionSystem};
use fsl_engine_kernel::model_check::{
    runtime_contract::{Insertion, StateStore, StoreErrorCode, StoreProductStateId},
    store::ExactStateStore,
};
use fsl_eval::simulation::{
    model::ModelSystem,
    runtime_contract::{
        ActionKernel, ExpansionEvent, ExpansionScratch, RowRef, RowUpdate, SuccessorSink,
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
    fn observe(&mut self, event: ExpansionEvent<'_>) -> Result<(), ExpansionFailure> {
        let step = match event {
            ExpansionEvent::Enabled(step) if !self.expect_loop => step,
            ExpansionEvent::EnabledSelfLoop(step) if self.expect_loop => step,
            other => panic!("unexpected emission {other:?}"),
        };
        assert!(self.insertion.is_none());
        assert!(step.receiver().is_some());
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
                .discover_step(self.id, copy, step, || panic!())
                .unwrap_err()
                .code,
            StoreErrorCode::UnknownId
        );
        self.insertion = Some(
            self.store
                .discover_step(self.id, self.row, step, || {
                    Ok(step.post_state().bytes().to_vec())
                })
                .unwrap(),
        );
        Ok(())
    }
}

struct Reject;
impl SuccessorSink for Reject {
    fn observe(&mut self, _: ExpansionEvent<'_>) -> Result<(), ExpansionFailure> {
        Err(ExpansionFailure::allocation(123))
    }
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-8", "FR-1070-AC-1")]
fn scalar_discovery_retains_only_the_issuing_relations_checked_step() {
    let mut source = fsl_bench::mc::ring(1, 4, false, "");
    source
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    source.body = concat!(
        "post Step using v on M::Cell::step { self.v = 3 }\n",
        "invariant Safe using v on M::Cell at current { self.v != 3 }\n",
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
    let initial = system
        .initial_states(&ctx)
        .unwrap()
        .into_iter()
        .next()
        .unwrap();
    let relation = system
        .native_scalar_relation(&initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    let other = system
        .native_scalar_relation(&initial, "Safe", &mut ctx)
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
    let context = relation.context(parent, row).unwrap();
    let mut scratch = ExpansionScratch::new(&mut []);
    let failure = ExpansionFailure::allocation(123);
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
    assert_eq!(
        relation.retained_label(parent, occurrence).unwrap().key,
        relation.plan().action(0).unwrap().key
    );
    let post = store.with_key(child, Clone::clone).unwrap();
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
