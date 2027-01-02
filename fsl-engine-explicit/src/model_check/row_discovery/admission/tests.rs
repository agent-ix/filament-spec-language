// SPDX-License-Identifier: AGPL-3.0-or-later

use std::{cell::Cell, rc::Rc};

use filament_semantic_value::checking::CheckMode;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, RowExpansionFailure};
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ExpansionEvent, ExpansionScratch, RowLayout, SuccessorSink,
};
use fsl_eval::simulation::{
    test_route::with_ctx, ExpansionFailure, NativeParentOrdinal, TransitionSystem,
};
use fsl_foundation::native_execution_limits::{
    NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1, ResidentUsage,
};
use fsl_replay_base::model_check::fingerprint::{FingerprintBits, FingerprintSeed};
use ix_trace_rs::trace;

use crate::counter::{self, CounterStarts as _};

use super::*;

type Key = CompositeRowKey<Vec<u8>>;
type MemoryPublisher<'p, 'r, 's, 'm> = ParentPublisher<'p, 'r, 's, 'm, MemoryBackend<Key>, Key>;

#[test]
#[trace("FR-1097-AC-27")]
fn cancellation_during_root_retention_does_not_publish_c1_or_c2() {
    let document = counter::document(false);
    let source = format!(
        "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
        counter::CONTRACT
    );
    let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = vec![documents.start("initial", &[("a", 0)])];
    let subject = counter::subject(&package, &documents, initial, &["a"]);

    with_ctx(|ctx| {
        let system = ModelSystem::new(subject.simulation, ctx).unwrap();
        let start = system.try_initial(ctx).unwrap().into_iter().next().unwrap();
        let relation = system
            .borrowed_relation(&start, "Safe", ctx)
            .unwrap()
            .unwrap();
        let mut store = ProductDiscoveryStore::new(&relation, 8);
        let result = relation
            .with_admitted_root(&start, ctx, |root, ctx| {
                Ok::<_, fsl_eval::simulation::model::RowKeyExpansionError>(store.discover_root(
                    root,
                    ctx,
                    |_, ctx| {
                        ctx.bounds()
                            .cancel()
                            .cancel(filament_exact::CancelCause::Requested);
                        Ok::<_, ()>(())
                    },
                ))
            })
            .unwrap();
        assert!(matches!(
            result,
            Err(DiscoveryError::Cancelled(stop))
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ));
        assert_eq!(store.store().len(), 0);
        assert!(store.rows.arenas.lock().unwrap().is_empty());
        assert!(store.row_ids.is_empty());
        assert!(store.origins.is_empty());
    });
}

#[test]
#[trace("FR-1097-AC-8")]
fn empty_composite_remainder_uses_the_same_exact_row_bytes() {
    let schema = RowSchema::try_new(1, 8).unwrap();
    let mut arena = ModelRowArena::new();
    arena
        .intern(RowRef::try_from_bytes(&[0], schema).unwrap())
        .unwrap();
    let row = arena
        .intern(RowRef::try_from_bytes(&[1], schema).unwrap())
        .unwrap();
    assert_ne!(row.offset(), 0);

    let key = CompositeRowKey::new(row, []);
    let bytes = key.as_ref();
    assert_eq!(bytes.len(), 16);
    assert_eq!(bytes[..8], row.owner_id().to_le_bytes());
    assert_eq!(bytes[8..], row.offset().to_le_bytes());
    assert_eq!(key.exact_len().unwrap(), bytes.len() as u64);
    let mut visited = Vec::new();
    key.visit_chunks(&mut |chunk| {
        visited.extend_from_slice(chunk);
        Ok(())
    })
    .unwrap();
    assert_eq!(visited.as_slice(), bytes);
}

#[test]
#[trace("FR-1097-AC-7")]
fn packed_row_lookup_and_retention_require_layout_issuance() {
    let document = counter::document(false);
    let source = format!(
        "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
        counter::CONTRACT
    );
    let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = vec![documents.start("initial", &[("a", 0)])];
    let subject = counter::subject(&package, &documents, initial, &["a"]);
    with_ctx(|ctx| {
        let system = ModelSystem::new(subject.simulation, ctx).unwrap();
        let start = system.try_initial(ctx).unwrap().into_iter().next().unwrap();
        let relation = system
            .borrowed_relation(&start, "Safe", ctx)
            .unwrap()
            .unwrap();
        let layout = relation.packed_layout();
        let rows = ProductRows::new(layout.clone());

        relation
            .with_admitted_root(&start, ctx, |root, _| {
                let original = root.row();
                assert_eq!(original.payload_count(), 0);
                let raw = RowRef::try_from_bytes(original.bytes(), layout.row_schema()).unwrap();
                assert!(!raw.issued_by_layout());
                assert_eq!(rows.lookup(raw), Err(ModelRowError::InvalidSchema));
                let denied: Result<Result<(), ()>, _> = rows.reserve_admitted(raw, |_| {
                    panic!("an unissued row cannot enter the retention callback")
                });
                assert_eq!(denied, Err(ModelRowError::InvalidSchema));
                assert!(rows.row_arenas.lock().unwrap().is_empty());
                assert!(rows.arenas.lock().unwrap().is_empty());

                let issued = layout.validate(raw.bytes()).unwrap();
                assert!(issued.issued_by_layout());
                assert!(std::ptr::eq(issued.bytes(), raw.bytes()));
                assert_eq!(rows.lookup(issued), Ok(None));
                let id = rows.intern_admitted(issued).unwrap();
                assert_eq!(rows.lookup(issued), Ok(Some(id)));
                assert_eq!(rows.lookup(raw), Err(ModelRowError::InvalidSchema));
                rows.with_row(id, |retained| {
                    assert!(retained.issued_by_layout());
                    assert_eq!(retained.bytes(), issued.bytes());
                })
                .unwrap();
                Ok(())
            })
            .unwrap();
    });
}

struct RejectWrongVisit<'a, 'p, 'r, 's, 'm> {
    publisher: &'a mut MemoryPublisher<'p, 'r, 's, 'm>,
    rejected: bool,
}

impl SuccessorSink for RejectWrongVisit<'_, '_, '_, '_, '_> {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        let step = match event {
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
            _ => return Ok(()),
        };
        assert!(step.is_successor_of(
            self.publisher.relation,
            self.publisher.parent_row,
            NativeParentOrdinal(self.publisher.parent.index() as u128),
        ));
        let result = self
            .publisher
            .with_product_step::<(), ()>(step, ctx, |_, _| {
                panic!("a step from another visit cannot lend a product publisher")
            });
        assert!(
            matches!(result, Err(DiscoveryError::Store(error)) if error.code == StoreErrorCode::UnknownId)
        );
        self.rejected = true;
        Ok(())
    }
}

struct CheckAdmission<'a, 'p, 'r, 's, 'm> {
    publisher: &'a mut MemoryPublisher<'p, 'r, 's, 'm>,
    parent: StoreProductStateId,
    parent_row: ModelRowId,
    admitted: Option<StoreProductStateId>,
    rejected_other_model: bool,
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
        let positions = self.publisher.store.backend_len();
        let physical = self.publisher.rows.row_arenas.lock().unwrap().len();
        let capacity = self.publisher.store.max_states();
        let published = self.publisher.with_product_step(step, ctx, |mut publisher, ctx| {
            assert_eq!(publisher.step().occurrence(), step.occurrence());
            // This remainder names the pending parent only on the parent's
            // physical row. A changing step must never resolve to that ID.
            let current = publisher.lookup(&[4]).unwrap();
            assert_ne!(current, Some(self.parent));

            if let Some(admitted) = self.admitted {
                if publisher.lookup(&[2]).unwrap() == Some(admitted) {
                    return Ok(None);
                }
            }
            assert!(current.is_none());
            if self.admitted.is_some() || capacity == 2 {
                let denied: Result<CheckedStepDiscovery<(_, ())>, DiscoveryError<()>> =
                    publisher.discover_bytes(&[4], ctx, |_| panic!("a denied composite cannot retain a post"));
                assert!(matches!(denied, Err(DiscoveryError::Store(error)) if error.code == StoreErrorCode::Bound));
                self.rejected_other_model = true;
                return Ok(None);
            }

            let first = publisher.discover_bytes(&[4], ctx, |_| Ok::<_, ()>((vec![4], ())))?;
            let CheckedStepDiscovery::New(first, (row, ())) = first else {
                panic!("the parent's remainder on the actual post row is a new identity");
            };
            assert_ne!(first, self.parent);
            assert_ne!(row, self.parent_row);
            let second = publisher.discover_bytes(&[2], ctx, |_| Ok::<_, ()>((vec![2], ())))?;
            let CheckedStepDiscovery::New(second, (other, ())) = second else {
                panic!("a distinct remainder needs its own position");
            };
            assert_ne!(first, second);
            assert_eq!(row, other);
            assert_eq!(publisher.lookup(&[4]).unwrap(), Some(first));
            let duplicate: CheckedStepDiscovery<(_, ())> = publisher.discover_bytes(&[2], ctx, |_| {
                panic!("a complete composite hit needs no preparation")
            })?;
            assert!(matches!(duplicate, CheckedStepDiscovery::Existing(id) if id == second));
            let denied: Result<CheckedStepDiscovery<(_, ())>, DiscoveryError<()>> =
                publisher.discover_bytes(&[3], ctx, |_| panic!("the full owner denies another remainder"));
            assert!(matches!(denied, Err(DiscoveryError::Store(error)) if error.code == StoreErrorCode::Bound));
            Ok::<_, DiscoveryError<()>>(Some(second))
        }).unwrap();
        if let Some(published) = published {
            self.admitted = Some(published);
        } else {
            assert_eq!(self.publisher.store.backend_len(), positions);
            assert_eq!(
                self.publisher.rows.row_arenas.lock().unwrap().len(),
                physical
            );
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Default)]
enum FailurePoint {
    #[default]
    None,
    Reserve,
    Insert,
}

#[derive(Default)]
struct FailingInsert {
    keys: MemoryBackend<Key>,
    failure: Rc<Cell<FailurePoint>>,
}

impl ExactKeyBackend<Key> for FailingInsert {
    fn len(&self) -> usize {
        self.keys.len()
    }

    fn lookup<Q: ExactKeyView + ?Sized>(
        &self,
        query: &Q,
    ) -> Result<Option<usize>, ExactKeyAccessError> {
        self.keys.lookup(query)
    }

    fn lookup_by<E>(
        &self,
        fingerprint: u64,
        equals_retained: impl FnMut(usize) -> Result<bool, E>,
    ) -> Result<Option<usize>, fsl_eval_kernel::exact_key_index::ExactKeyProbeError<E>> {
        <MemoryBackend<Key> as ExactKeyBackend<Key>>::lookup_by::<E>(
            &self.keys,
            fingerprint,
            equals_retained,
        )
    }

    fn reserve_insert(&mut self, additional: usize) -> Result<(), ExactKeyAccessError> {
        if matches!(self.failure.get(), FailurePoint::Reserve) {
            return Err(ExactKeyAccessError::Allocation { requested_bytes: 1 });
        }
        self.keys.reserve_insert(additional)
    }

    fn insert(&mut self, key: Key, id: usize) -> Result<(), ExactKeyAccessError> {
        if matches!(self.failure.get(), FailurePoint::Insert) {
            return Err(ExactKeyAccessError::Write);
        }
        self.keys.insert(key, id)
    }

    fn insert_by_fingerprint(
        &mut self,
        key: Key,
        fingerprint: u64,
        handle: usize,
    ) -> Result<(), ExactKeyAccessError>
    where
        Key: ExactKeyFingerprint,
    {
        if matches!(self.failure.get(), FailurePoint::Insert) {
            return Err(ExactKeyAccessError::Write);
        }
        TypedExactKeyBackend::insert_by_fingerprint(&mut self.keys, fingerprint, handle)?;
        drop(key);
        Ok(())
    }

    fn visit_key<V>(&self, id: usize, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        self.keys.visit_key(id, visitor)
    }

    fn retained_capacity_bytes(&self) -> usize {
        self.keys.retained_capacity_bytes()
    }
}

struct CheckFailedPublication<'a, 'p, 'r, 's, 'm> {
    publisher: &'a mut ParentPublisher<'p, 'r, 's, 'm, FailingInsert, Key>,
    code: StoreErrorCode,
    expect_retention: bool,
    refused: bool,
}

impl SuccessorSink for CheckFailedPublication<'_, '_, '_, '_, '_> {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        let ExpansionEvent::Enabled(step) = event else {
            return Ok(());
        };
        let mut retained = false;
        let result = self
            .publisher
            .with_product_step(step, ctx, |mut publisher, ctx| {
                publisher.discover_bytes(&[0], ctx, |_| {
                    retained = true;
                    Ok::<_, ()>((vec![0], ()))
                })
            });
        assert!(matches!(result, Err(DiscoveryError::Store(error)) if error.code == self.code));
        assert_eq!(retained, self.expect_retention);
        self.refused = true;
        assert_eq!(self.publisher.store.backend_len(), 1);
        assert_eq!(self.publisher.row_ids.len(), 1);
        assert_eq!(self.publisher.origins.len(), 1);
        assert_eq!(self.publisher.rows.row_arenas.lock().unwrap().len(), 1);
        assert_eq!(self.publisher.rows.arenas.lock().unwrap().len(), 1);
        Ok(())
    }
}

#[trace("FR-1097-AC-8", "FR-203-AC-14")]
fn failed_insert_keeps_custody_unchanged(
    relation: &BorrowedRelation<'_, '_>,
    start: &ModelSimState,
    ctx: &mut EvalContext<'_>,
) {
    let backend = FailingInsert::default();
    let failure = Rc::clone(&backend.failure);
    let mut store = ProductDiscoveryStore::with_backend(relation, 4, backend, None);

    let failures = [
        (FailurePoint::Reserve, StoreErrorCode::Allocation, false),
        (FailurePoint::Insert, StoreErrorCode::Write, true),
    ];
    for (at, code, expect_retention) in failures {
        failure.set(at);
        let mut retained = false;
        let result = relation
            .with_admitted_root(start, ctx, |root, ctx| {
                Ok(store.discover_product_root(root, &[0], ctx, |_, _| {
                    retained = true;
                    Ok::<_, ()>((vec![0], ()))
                }))
            })
            .unwrap();
        assert!(matches!(result, Err(DiscoveryError::Store(error)) if error.code == code));
        assert_eq!(retained, expect_retention);
        assert_eq!(store.store().backend_len(), 0);
        assert!(store.row_ids.is_empty());
        assert!(store.origins.is_empty());
        assert!(store.rows.row_arenas.lock().unwrap().is_empty());
        assert!(store.rows.arenas.lock().unwrap().is_empty());
    }

    failure.set(FailurePoint::None);
    let root = relation
        .with_admitted_root(start, ctx, |root, ctx| {
            Ok(store
                .discover_product_root(root, &[0], ctx, |_, _| Ok::<_, ()>((vec![0], ())))
                .unwrap())
        })
        .unwrap();
    let CheckedStepDiscovery::New(root, ()) = root else {
        panic!("root published after refusal")
    };
    for (at, code, expect_retention) in failures {
        failure.set(at);
        store
            .with_parent(root, |row, context, publisher| {
                let mut sink = CheckFailedPublication {
                    publisher,
                    code,
                    expect_retention,
                    refused: false,
                };
                relation.expand(
                    row,
                    &context,
                    ctx,
                    &mut ExpansionScratch::new(&mut []),
                    &mut sink,
                )?;
                assert!(sink.refused);
                Ok::<_, ExpansionFailure>(())
            })
            .unwrap();
    }
}

struct CheckOrdinaryCeiling<'a, 'p, 'r, 's, 'm> {
    publisher: &'a mut ParentPublisher<'p, 'r, 's, 'm>,
    refused: bool,
}

impl SuccessorSink for CheckOrdinaryCeiling<'_, '_, '_, '_, '_> {
    type Error = ExpansionFailure;

    #[trace("FR-203-AC-14")]
    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        let ExpansionEvent::Enabled(step) = event else {
            return Ok(());
        };
        let denied: Result<CheckedStepDiscovery<()>, DiscoveryError<()>> =
            self.publisher.discover_checked_step(step, ctx, |_, _| {
                panic!("a full store cannot retain a post")
            });
        assert!(
            matches!(denied, Err(DiscoveryError::Store(error)) if error.code == StoreErrorCode::Bound)
        );
        self.refused = true;
        Ok(())
    }
}

#[trace("FR-203-AC-14")]
fn ordinary_ceiling_refuses_before_c1_allocation(
    relation: &BorrowedRelation<'_, '_>,
    start: &ModelSimState,
    ctx: &mut EvalContext<'_>,
) {
    let mut empty = ProductDiscoveryStore::new(relation, 0);
    relation.with_admitted_root(start, ctx, |root, ctx| {
        let denied: Result<CheckedStepDiscovery<()>, DiscoveryError<()>> = empty
            .discover_root(root, ctx, |_, _| panic!("a full store cannot retain a root"));
        assert!(matches!(denied, Err(DiscoveryError::Store(error)) if error.code == StoreErrorCode::Bound));
        Ok(())
    }).unwrap();
    assert_eq!(empty.rows.arenas.lock().unwrap().capacity(), 0);
    assert_eq!(empty.rows.row_arenas.lock().unwrap().capacity(), 0);
    assert_eq!(empty.rows.segment_arenas.lock().unwrap().capacity(), 0);

    let mut full = ProductDiscoveryStore::new(relation, 1);
    let root = relation
        .with_admitted_root(start, ctx, |root, ctx| {
            Ok(full
                .discover_root(root, ctx, |_, _| Ok::<_, ()>(()))
                .unwrap())
        })
        .unwrap();
    let CheckedStepDiscovery::New(root, ()) = root else {
        panic!("the first root occupies the only C2 slot");
    };
    {
        // A write for a new row while the only arena is pinned would need
        // another arena and would grow this directory.
        let mut arenas = full.rows.arenas.lock().unwrap();
        let [owner] = arenas.as_slice() else {
            panic!("the only root owns one C1 arena");
        };
        *arenas = vec![Arc::clone(owner)];
        assert_eq!(arenas.capacity(), 1);
    }
    full.with_parent(root, |row, context, publisher| {
        let mut sink = CheckOrdinaryCeiling {
            publisher,
            refused: false,
        };
        relation.expand(
            row,
            &context,
            ctx,
            &mut ExpansionScratch::new(&mut []),
            &mut sink,
        )?;
        assert!(sink.refused);
        Ok::<_, ExpansionFailure>(())
    })
    .unwrap();
    assert_eq!(full.rows.arenas.lock().unwrap().capacity(), 1);
    assert_eq!(full.rows.row_arenas.lock().unwrap().len(), 1);
    assert_eq!(full.store().backend_len(), 1);
}

struct WrongFingerprint(Vec<u8>);

impl ExactKeyView for WrongFingerprint {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        self.0.visit_chunks(visitor)
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        self.0.exact_len()
    }
}

impl ExactKeyFingerprint for WrongFingerprint {
    fn exact_key_fingerprint(&self) -> u64 {
        exact_key_view_fingerprint(self).unwrap() ^ 1
    }
}

fn mismatched_fingerprint_retains_no_root(
    relation: &BorrowedRelation<'_, '_>,
    start: &ModelSimState,
    ctx: &mut EvalContext<'_>,
) {
    let mut store = CompositeDiscoveryStore::<WrongFingerprint>::new_composite(relation, 1);
    let result = relation
        .with_admitted_root(start, ctx, |root, ctx| {
            Ok(store.discover_product_root(root, &[0], ctx, |_, _| {
                Ok::<_, ()>((WrongFingerprint(vec![0]), ()))
            }))
        })
        .unwrap();
    assert!(
        matches!(result, Err(DiscoveryError::Store(error)) if error.code == StoreErrorCode::KeyMismatch)
    );
    assert_eq!(store.store().backend_len(), 0);
    assert!(store.rows.row_arenas.lock().unwrap().is_empty());
    assert!(store.rows.arenas.lock().unwrap().is_empty());
}

#[test]
#[trace("FR-1097-AC-8", "FR-1097-AC-9", "FR-1097-AC-11", "FR-203-AC-14")]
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
            let mut store = CompositeDiscoveryStore::new_composite(&relation, limit);
            let root = relation
                .with_admitted_root(&start, ctx, |root, ctx| {
                    Ok(store
                        .discover_product_root(root, &[0], ctx, |_, _| Ok::<_, ()>((vec![0], ())))
                        .unwrap())
                })
                .unwrap();
            let CheckedStepDiscovery::New(root, ()) = root else {
                panic!("new composite root")
            };
            let draw = store
                .with_parent(root, |_, _, publisher| {
                    publisher.discover_alias(&[4], ctx, |_| Ok::<_, ()>((vec![4], ())))
                })
                .unwrap();
            let CheckedStepDiscovery::New(draw, (draw_row, ())) = draw else {
                panic!("the alias occupies its own composite position");
            };
            assert_eq!(store.store().backend_len(), 2);
            assert_eq!(store.row_id(root).unwrap(), draw_row);
            assert_eq!(store.rows.row_arenas.lock().unwrap().len(), 1);
            let root_bytes = store
                .with_retained_row(root, |row| row.bytes().to_vec())
                .unwrap();
            assert!(store
                .with_retained_row(draw, |row| row.bytes() == root_bytes)
                .unwrap());
            let draw_ordinal = store.store().discovery_ordinal(draw).unwrap();
            let draw_origins = store.origins[draw_ordinal].clone();
            store
                .with_parent(draw, |row, context, publisher| {
                    let wrong_visit = relation
                        .context_with_origins(
                            NativeParentOrdinal(draw_ordinal as u128),
                            row,
                            &draw_origins,
                        )
                        .expect("the same row and ordinal can issue a distinct visit");
                    let mut wrong = RejectWrongVisit {
                        publisher,
                        rejected: false,
                    };
                    relation.expand(
                        row,
                        &wrong_visit,
                        ctx,
                        &mut ExpansionScratch::new(&mut []),
                        &mut wrong,
                    )?;
                    assert!(wrong.rejected);
                    let publisher = wrong.publisher;
                    assert_eq!(publisher.store.backend_len(), 2);
                    assert_eq!(publisher.row_ids.len(), 2);
                    assert_eq!(publisher.origins.len(), 2);
                    assert_eq!(publisher.rows.row_arenas.lock().unwrap().len(), 1);

                    let mut sink = CheckAdmission {
                        publisher,
                        parent: draw,
                        parent_row: draw_row,
                        admitted: None,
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
        failed_insert_keeps_custody_unchanged(&relation, &start, ctx);
        ordinary_ceiling_refuses_before_c1_allocation(&relation, &start, ctx);
        mismatched_fingerprint_retains_no_root(&relation, &start, ctx);
    });
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn native_budget_denies_root_and_fingerprint_projection_before_publication() {
    let mut document: serde_json::Value =
        serde_json::from_slice(&counter::document(false)).unwrap();
    let lower = format!("1{}", "0".repeat(80));
    let upper = format!("1{}3", "0".repeat(79));
    let level_type = document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|value| value["identity"] == format!("ix://{}/Level", counter::PACKAGE))
        .unwrap();
    level_type["constraints"][0]["operands"]["value"] = lower.clone().into();
    level_type["constraints"][1]["operands"]["value"] = upper.into();
    let document = serde_json::to_vec(&document).unwrap();
    let source = format!(
        "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
        counter::CONTRACT
    );
    let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = vec![documents.write(
        "initial",
        counter::PACKAGE,
        vec![serde_json::json!({
            "population": format!("ix://{}/counters", counter::PACKAGE),
            "complete": true,
            "objects": [{
                "key": "a",
                "type": format!("ix://{}/Counter", counter::PACKAGE),
                "fields": {"value": {"integer": lower}}
            }]
        })],
    )];
    let subject = counter::subject(&package, &documents, initial, &["a"]);

    with_ctx(|ctx| {
        let system = ModelSystem::new(subject.simulation, ctx).unwrap();
        let start = system.try_initial(ctx).unwrap().into_iter().next().unwrap();
        let relation = system
            .borrowed_relation(&start, "Safe", ctx)
            .unwrap()
            .unwrap();
        let denied_limits = NativeExecutionLimitsV1 {
            merge_workspace_bytes: 0,
            ..NativeExecutionLimitsV1::default()
        };

        let root_budget = NativeExecutionBudget::new(denied_limits);
        let mut root_lease = root_budget.reserve(ResidentUsage::default()).unwrap();
        let mut root_store = ProductDiscoveryStore::new(&relation, 4);
        let root_result =
            relation.with_funded_root(&start, Some(&mut root_lease), ctx, |root, ctx| {
                Ok::<_, RowKeyExpansionError>(root_store.discover_root(
                    root,
                    ctx,
                    |_, _| -> Result<(), RowKeyExpansionError> {
                        panic!("a denied root projection cannot reach retention")
                    },
                ))
            });
        let Err(RowKeyExpansionError::Expansion(RowExpansionFailure::Expansion(
            ExpansionFailure::Stopped(stop),
        ))) = root_result
        else {
            panic!("root intake must preserve its native workspace refusal");
        };
        assert_eq!(
            NativeExecutionLimit::from_stop(&stop),
            Some(NativeExecutionLimit::MergeWorkspaceBytes)
        );
        assert_eq!(root_lease.available(), ResidentUsage::default());
        assert_eq!(root_store.store().backend_len(), 0);
        assert!(root_store.rows.row_arenas.lock().unwrap().is_empty());
        drop(root_lease);

        let candidate_budget = NativeExecutionBudget::new(denied_limits);
        let mut candidate_store = ProductDiscoveryStore::new(&relation, 4)
            .with_fingerprint(Some(FingerprintOptions {
                bits: FingerprintBits::Bits128,
                seed: FingerprintSeed::from_hex(&"31".repeat(32)).unwrap(),
            }))
            .with_native_budget(&candidate_budget);
        let candidate_result = relation.with_admitted_root(&start, ctx, |root, ctx| {
            Ok(candidate_store.discover_root(
                root,
                ctx,
                |_, _| -> Result<(), RowKeyExpansionError> {
                    panic!("a denied fingerprint projection cannot reach retention")
                },
            ))
        });
        let Ok(Err(DiscoveryError::Projection(RowKeyExpansionError::Expansion(
            RowExpansionFailure::Expansion(ExpansionFailure::Stopped(stop)),
        )))) = candidate_result
        else {
            panic!("fingerprint admission must preserve its native workspace refusal");
        };
        assert_eq!(
            NativeExecutionLimit::from_stop(&stop),
            Some(NativeExecutionLimit::MergeWorkspaceBytes)
        );
        assert_eq!(candidate_store.store().backend_len(), 0);
        assert!(candidate_store.rows.row_arenas.lock().unwrap().is_empty());
    });
}
