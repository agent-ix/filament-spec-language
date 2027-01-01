// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_semantic_value::checking::CheckMode;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ExpansionEvent, ExpansionScratch, SuccessorSink,
};
use fsl_eval::simulation::{test_route::with_ctx, ExpansionFailure, TransitionSystem};
use ix_trace_rs::trace;

use crate::counter::{self, CounterStarts as _};

use super::*;

struct CheckAdmission<'a, 'p, 'r, 's, 'm> {
    publisher: &'a mut ParentPublisher<'p, 'r, 's, 'm>,
    parent_key: &'a [u8],
    admitted_model: Option<Vec<u8>>,
    rejected_other_model: bool,
}

impl CheckAdmission<'_, '_, '_, '_, '_> {
    fn reject(&mut self, step: StepRef<'_>, ctx: &mut EvalContext<'_>) {
        let row_count = self.publisher.rows.row_arenas.lock().unwrap().len();
        let position_count = self.publisher.store.backend_len();
        let result: Result<CheckedStepDiscovery<(_, ())>, DiscoveryError<()>> = self
            .publisher
            .with_product_step(step, ctx, |model, mut publisher, ctx| {
                let query: Vec<_> = model.bytes().chain([3]).collect();
                assert!(publisher.lookup(&query).unwrap().is_none());
                publisher.discover(self.parent_key, &query, ctx, |_| {
                    panic!("denied composite cannot retain a post")
                })
            });
        assert!(
            matches!(result, Err(DiscoveryError::Store(error)) if error.code == StoreErrorCode::Bound)
        );
        assert_eq!(self.publisher.store.backend_len(), position_count);
        assert_eq!(
            self.publisher.rows.row_arenas.lock().unwrap().len(),
            row_count
        );
    }
}

impl SuccessorSink for CheckAdmission<'_, '_, '_, '_, '_> {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        let ExpansionEvent::Enabled(step) = event else {
            return Ok(());
        };
        if self.publisher.store.max_states() == 2 {
            self.reject(step, ctx);
            self.rejected_other_model = true;
            return Ok(());
        }
        if let Some(admitted) = &self.admitted_model {
            let another_model = self
                .publisher
                .with_product_step(step, ctx, |model, _, _| {
                    Ok::<_, DiscoveryError<()>>(!model.bytes().eq(admitted.iter().copied()))
                })
                .unwrap();
            if another_model {
                self.reject(step, ctx);
                self.rejected_other_model = true;
            }
            return Ok(());
        }

        let admitted = self
            .publisher
            .with_product_step(step, ctx, |model, mut publisher, ctx| {
                let mut row = None;
                let mut position = None;
                for binding in [1, 2] {
                    assert_eq!(publisher.step().occurrence(), step.occurrence());
                    let query: Vec<_> = model.bytes().chain([binding]).collect();
                    assert!(publisher.lookup(&query).unwrap().is_none());
                    let result = publisher.discover(self.parent_key, &query, ctx, |_| {
                        Ok::<_, ()>((query.clone(), ()))
                    })?;
                    let CheckedStepDiscovery::New(id, (physical, ())) = result else {
                        panic!("distinct binding needs its own position");
                    };
                    assert_ne!(position, Some(id));
                    assert_eq!(*row.get_or_insert(physical), physical);
                    position = Some(id);
                }
                let duplicate: Vec<_> = model.bytes().chain([2]).collect();
                assert_eq!(publisher.lookup(&duplicate).unwrap(), position);
                let duplicate: CheckedStepDiscovery<(_, ())> = publisher.discover(self.parent_key, &duplicate, ctx, |_| {
                    panic!("a composite hit needs no preparation")
                })?;
                assert!(matches!(duplicate, CheckedStepDiscovery::Existing(id) if Some(id) == position));
                let denied: Vec<_> = model.bytes().chain([3]).collect();
                let denied: Result<CheckedStepDiscovery<(_, ())>, DiscoveryError<()>> = publisher
                    .discover(self.parent_key, &denied, ctx, |_| panic!("a bound denies this other binding"));
                assert!(matches!(denied, Err(DiscoveryError::Store(error)) if error.code == StoreErrorCode::Bound));
                Ok::<_, DiscoveryError<()>>(model.bytes().collect())
            }).unwrap();
        self.admitted_model = Some(admitted);
        Ok(())
    }
}

#[test]
#[trace("FR-1097-AC-8", "FR-1097-AC-11", "FR-196-AC-8", "FR-203-AC-14")]
fn composite_admission_gates_physical_row_publication() {
    let document = counter::document(false);
    let source = format!(
        "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
        counter::CONTRACT
    );
    let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = vec![documents.start("initial", &[("a", 0), ("b", 0)])];
    let subject = counter::subject(&package, &documents, initial, &["a", "b"]);
    with_ctx(|ctx| {
        let system = ModelSystem::new(subject.simulation, ctx).unwrap();
        let start = system.try_initial(ctx).unwrap().into_iter().next().unwrap();
        let relation = system
            .borrowed_relation(&start, "Safe", ctx)
            .unwrap()
            .unwrap();
        for (limit, physical_count) in [(2, 1), (4, 2)] {
            let mut store = ProductDiscoveryStore::new_composite(&relation, limit);
            let (root, mut draw_key) = relation
                .with_admitted_root(&start, ctx, |root, ctx| {
                    let model = relation.project_canonical_key(root.row(), ctx)?;
                    let query: Vec<_> = model.bytes().chain([0]).collect();
                    let found = store
                        .discover_product_root(root, &query, ctx, |_, _| {
                            Ok::<_, ()>((query.clone(), ()))
                        })
                        .unwrap();
                    let CheckedStepDiscovery::New(id, ()) = found else {
                        panic!("new composite root")
                    };
                    Ok((id, query))
                })
                .unwrap();
            *draw_key.last_mut().unwrap() = 4;
            let draw = store
                .with_parent(root, |_, _, publisher| {
                    publisher
                        .discover_alias(&draw_key, ctx, |_| Ok::<_, ()>((draw_key.clone(), ())))
                })
                .unwrap();
            let CheckedStepDiscovery::New(draw, (draw_row, ())) = draw else {
                panic!("pending draw occupies its own composite position");
            };
            assert_eq!(store.store().backend_len(), 2);
            assert_eq!(store.row_id(root).unwrap(), draw_row);
            assert_eq!(store.rows.row_arenas.lock().unwrap().len(), 1);
            store
                .with_parent(draw, |row, context, publisher| {
                    let mut sink = CheckAdmission {
                        publisher,
                        parent_key: &draw_key,
                        admitted_model: None,
                        rejected_other_model: false,
                    };
                    relation.expand(
                        row,
                        &context,
                        ctx,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )?;
                    assert!(sink.rejected_other_model);
                    Ok::<_, ExpansionFailure>(())
                })
                .unwrap();
            assert_eq!(store.store().backend_len(), limit);
            assert_eq!(store.rows.row_arenas.lock().unwrap().len(), physical_count);
        }
    });
}
