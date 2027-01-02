// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked evaluator observations with field values read at their use site.

use std::borrow::Cow;

use filament_checked::key::DeclarationKey;
use filament_checked::model::observation::Observation as Instant;
use filament_exact::{ObjectReference, Value};
use filament_semantic_value::declaration::FieldRef;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::ReferenceOriginIndices;
use fsl_semantics::model::observation::{
    AdmittedObservations, Observation, OperationContractObservations, SelfKind,
};
use ix_trace_rs::implements;

use super::super::{
    contracts, reference_bindings::ReferenceLiteralContext, state_document, walk, ClauseInfo,
    ModelSystem, ReferenceBindings,
};
use super::{
    scratch::Scratch, stop, BorrowedRelation, EvalContext, ExpansionFailure, ModelSimState,
    PackedLayout, RowRef, BROKEN,
};
use crate::simulation::runtime_contract::{
    Observation as PredicateObservation, ObservationContext, RowLayout, RowLayoutError,
    RowLayoutErrorCode,
};

type RowWithOrigins<'a> = (RowRef<'a>, Option<&'a ReferenceOriginIndices>);

impl BorrowedRelation<'_, '_> {
    /// Lend the current state of one authenticated observation to a reader
    /// that needs owned model values. Initial and successor observations
    /// retain their original anchors. A retained parent may be anchorless;
    /// its current values and retained reference origins are still exact.
    /// The callback performs a synchronous current-position read and returns
    /// its reading. The graph owns its retained rows.
    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub fn with_materialized_observation<R, E: From<ExpansionFailure>>(
        &self,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        read: impl FnOnce(&ModelSimState, &mut EvalContext<'_>) -> Result<R, E>,
    ) -> Result<R, E> {
        let row = self.checked_observation_row(context)?;
        if !row.issued_by_layout() {
            return Err(stop(BROKEN).into());
        }
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        if let Some((_, _, initial)) = context.initial {
            if context.relation.is_some()
                || context.binding().is_some()
                || !initial.admitted_by(context.owner)
            {
                return Err(stop(BROKEN).into());
            }
            return read(initial, eval);
        }
        let parent = context.pre_state().ok_or_else(|| stop(BROKEN))?;
        if !parent.issued_by_layout() || !self.admits_row(parent) {
            return Err(stop(BROKEN).into());
        }
        let step = context.binding();
        if !context.origin_custody.is_authenticated()
            && (self.layout.has_reference_fields()
                || context.parent_origins.is_some()
                || step.is_some_and(|step| step.origins.is_some()))
        {
            return Err(stop(BROKEN).into());
        }
        let (handler, origins) = match step {
            Some(step) => (Some(self.step_handler_name(step)?), step.origins),
            None => (None, context.parent_origins),
        };
        let _wrapper = eval
            .builder()
            .reserve(ModelSimState::materialized_observation_bytes(handler))
            .map_err(ExpansionFailure::from_stop)?;
        let (state, _lease) = self
            .layout
            .materialize_observation_row(row, eval)
            .map_err(read_failure)?;
        let anchor = handler.map(super::super::handler_anchor);
        let state = ModelSimState::materialized_observation(state, anchor, origins);
        read(&state, eval)
    }
}

#[cfg(test)]
mod materialized_tests {
    use super::*;
    use crate::simulation::expansion::ExpansionLimit;
    use crate::simulation::model::{AnchorKind, RowKeyExpansionError};
    use crate::simulation::runtime_contract::{
        ExpansionEvent, ExpansionScratch, RetainedOriginPublisher, RetainedRowOrigins,
        SuccessorSink,
    };
    use crate::simulation::sampled::world::{initial, Model, Operation, World, BOOLEAN};
    use crate::simulation::test_route;
    use crate::simulation::NativeParentOrdinal;
    use filament_eval::StorageLimits;
    use filament_exact::StorageClass;
    use fsl_eval_kernel::model_rows::{ModelRowArena, ModelRowId};
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FR-1097-AC-7", "FR-1097-AC-10")]
    fn graph_origin_custody_authenticates_committed_rows_and_ordinals() {
        let world = World::new(&Model {
            package: "test/materialized-custody",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: Vec::new(),
            fields: vec![
                ("ready", BOOLEAN.into()),
                ("peer", "ix://test/materialized-custody/Cell".into()),
            ],
            operations: vec![Operation {
                name: "advance",
                parameters: Vec::new(),
                modifies: vec!["ready"],
            }],
            body: "post Advance using v on M::Cell::advance { self.ready = true }".into(),
            initial: json!({
                "ready": {"boolean": false},
                "peer": {"reference": {"population": "ix://test/materialized-custody/cells", "key": "a"}},
            }),
        });
        let system = world.system();
        let initial = initial(&system);
        test_route::with_ctx(|eval| {
            let relation = system
                .borrowed_product_relation(&initial, eval)
                .unwrap()
                .unwrap();
            let foreign = system
                .borrowed_product_relation(&initial, eval)
                .unwrap()
                .unwrap();
            let mut publisher = relation.graph_origin_publisher().unwrap();
            let mut other_publisher = relation.graph_origin_publisher().unwrap();
            relation
                .with_admitted_root(&initial, eval, |loan, eval| {
                    let root_ordinal = NativeParentOrdinal(0);
                    let step_ordinal = NativeParentOrdinal(1);
                    let alias_ordinal = NativeParentOrdinal(2);
                    let mut arena = ModelRowArena::new();
                    let row = loan.row();
                    let root = arena.intern(row).unwrap();
                    assert_eq!(arena.intern(row).unwrap(), root);
                    let raw_origins = loan.retain_origins();
                    assert!(relation
                        .context_with_bound_origins(
                            root_ordinal,
                            &arena,
                            root,
                            &raw_origins,
                            &publisher,
                        )
                        .is_err());
                    let copy = row.retain().unwrap();
                    let copied_row = copy.row().unwrap();
                    assert_eq!(arena.find(copied_row).unwrap(), Some(root));
                    let copied_source = arena.find_source(copied_row).unwrap().unwrap();
                    assert!(publisher.prepare_root(&loan, copied_source).is_err());
                    // Neither a declined slot nor a rolled-back stage can
                    // authenticate the row subsequently occupying its offset.
                    for stage in [false, true] {
                        let mut refused = ModelRowArena::new();
                        let slot = refused.reserve_row_slot(row).unwrap();
                        let aborted_id = slot.id();
                        let mut isolated = relation.graph_origin_publisher().unwrap();
                        let held = isolated.prepare_root(&loan, slot.source_witness())?;
                        if stage {
                            drop(slot.stage().unwrap());
                        } else {
                            drop(slot);
                        }
                        let replacement = refused.intern(copied_row).unwrap();
                        assert_eq!(replacement, aborted_id);
                        let stale = held.commit();
                        assert!(relation
                            .context_with_bound_origins(
                                root_ordinal,
                                &refused,
                                replacement,
                                &stale,
                                &isolated,
                            )
                            .is_err());
                    }
                    let source = arena.find_source(row).unwrap().unwrap();
                    let root_origins = publisher.prepare_root(&loan, source)?.commit();
                    let other_origins = other_publisher
                        .prepare_root(&loan, arena.find_source(row).unwrap().unwrap())?
                        .commit();
                    assert!(relation
                        .context_with_bound_origins(
                            root_ordinal,
                            &arena,
                            root,
                            &other_origins,
                            &publisher,
                        )
                        .is_err());
                    let raw = relation.context(root_ordinal, row)?;
                    assert_origin_read_refused(&relation, &raw, eval);
                    let parent = relation.context_with_bound_origins(
                        root_ordinal,
                        &arena,
                        root,
                        &root_origins,
                        &publisher,
                    )?;
                    assert!(other_publisher.prepare_alias(&parent).is_err());
                    assert!(publisher.prepare_alias(&raw).is_err());
                    assert!(publisher
                        .prepare_alias(&loan.observation_context())
                        .is_err());
                    let mut child_arena = ModelRowArena::new();
                    let mut sink = CommitGraphStep {
                        relation: &relation,
                        arena: &mut child_arena,
                        publisher: &mut publisher,
                        root,
                        ordinal: step_ordinal,
                        retained: None,
                    };
                    relation.expand_all_results(
                        parent.pre_state().unwrap(),
                        &parent,
                        eval,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )?;
                    let (child, child_origins) = sink.retained.take().unwrap();
                    {
                        // Simulate a C2 refusal after the origin reservation.
                        let _aborted = publisher.prepare_alias(&parent)?;
                    }
                    let alias = publisher.prepare_alias(&parent)?.commit();
                    assert!(std::sync::Arc::ptr_eq(
                        root_origins.origins.as_ref().unwrap(),
                        alias.origins.as_ref().unwrap(),
                    ));
                    assert!(relation
                        .context_with_bound_origins(
                            alias_ordinal,
                            &arena,
                            root,
                            &root_origins,
                            &publisher,
                        )
                        .is_err());
                    assert!(relation
                        .context_with_bound_origins(root_ordinal, &arena, root, &alias, &publisher,)
                        .is_err());
                    assert!(relation
                        .context_with_bound_origins(
                            root_ordinal,
                            &child_arena,
                            child,
                            &root_origins,
                            &publisher,
                        )
                        .is_err());
                    assert!(relation
                        .context_with_bound_origins(
                            root_ordinal,
                            &ModelRowArena::new(),
                            root,
                            &root_origins,
                            &publisher,
                        )
                        .is_err());
                    assert!(foreign
                        .context_with_bound_origins(
                            root_ordinal,
                            &arena,
                            root,
                            &root_origins,
                            &publisher,
                        )
                        .is_err());

                    let alias_view = relation.context_with_bound_origins(
                        alias_ordinal,
                        &arena,
                        root,
                        &alias,
                        &publisher,
                    )?;
                    let successor = relation.context_with_bound_origins(
                        step_ordinal,
                        &child_arena,
                        child,
                        &child_origins,
                        &publisher,
                    )?;
                    for context in [&parent, &alias_view, &successor] {
                        relation.with_materialized_observation(context, eval, |state, _| {
                            assert!(state.origin_custody().is_some());
                            Ok::<_, ExpansionFailure>(())
                        })?;
                    }

                    let legacy = relation.context_with_origins(root_ordinal, row, &raw_origins)?;
                    assert_origin_read_refused(&relation, &legacy, eval);
                    assert!(relation
                        .context_with_origins(root_ordinal, row, &root_origins)
                        .is_err());
                    let mut rejected = RejectLegacyGraphStep {
                        relation: &relation,
                        root_ordinal,
                        publisher: &mut publisher,
                        step_ordinal,
                        observed: false,
                    };
                    relation.expand_all_results(
                        row,
                        &legacy,
                        eval,
                        &mut ExpansionScratch::new(&mut []),
                        &mut rejected,
                    )?;
                    assert!(rejected.observed);
                    let next = publisher.prepare_alias(&alias_view)?.commit();
                    assert!(relation
                        .context_with_bound_origins(
                            NativeParentOrdinal(3),
                            &arena,
                            root,
                            &next,
                            &publisher,
                        )
                        .is_ok());
                    Ok(())
                })
                .unwrap();
        });
    }

    struct CommitGraphStep<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        arena: &'a mut ModelRowArena,
        publisher: &'a mut RetainedOriginPublisher,
        root: ModelRowId,
        ordinal: NativeParentOrdinal,
        retained: Option<(ModelRowId, RetainedRowOrigins)>,
    }

    impl SuccessorSink for CommitGraphStep<'_, '_, '_> {
        type Error = RowKeyExpansionError;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::Enabled(step) = event else {
                panic!("expected a changed successor: {event:?}");
            };
            assert!(self.retained.is_none());
            let copy = step.post_state().retain().unwrap();
            let wrong = self.arena.reserve_row_slot(copy.row().unwrap()).unwrap();
            assert!(self
                .publisher
                .prepare_step(step, wrong.source_witness())
                .is_err());
            drop(wrong);
            let slot = self.arena.reserve_row_slot(step.post_state()).unwrap();
            let child = slot.id();
            assert_ne!(child, self.root);
            let snapshot = step.retain_observation()?;
            let unregistered = self.relation.retained_context(self.ordinal, &snapshot)?;
            assert_origin_read_refused(self.relation, &unregistered, eval);
            let prepared = self.publisher.prepare_step(step, slot.source_witness())?;
            assert_eq!(slot.stage().unwrap().commit(), child);
            let origins = prepared.commit();
            self.retained = Some((child, origins));
            Ok(())
        }
    }

    struct RejectLegacyGraphStep<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        root_ordinal: NativeParentOrdinal,
        publisher: &'a mut RetainedOriginPublisher,
        step_ordinal: NativeParentOrdinal,
        observed: bool,
    }

    impl SuccessorSink for RejectLegacyGraphStep<'_, '_, '_> {
        type Error = RowKeyExpansionError;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::Enabled(step) = event else {
                panic!("expected a changed successor: {event:?}");
            };
            let successor = self
                .relation
                .step_observation_context(self.root_ordinal, step)?;
            assert_origin_read_refused(self.relation, &successor, eval);
            let mut arena = ModelRowArena::new();
            let slot = arena.reserve_row_slot(step.post_state()).unwrap();
            assert!(self
                .publisher
                .prepare_step(step, slot.source_witness())
                .is_err());
            let retained = step.retain_observation()?;
            let parent = self
                .relation
                .retained_context(self.step_ordinal, &retained)?;
            assert_origin_read_refused(self.relation, &parent, eval);
            self.observed = true;
            Ok(())
        }
    }

    fn assert_origin_read_refused(
        relation: &BorrowedRelation<'_, '_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
    ) {
        let refused = relation.with_materialized_observation::<(), ExpansionFailure>(
            context,
            eval,
            |_, _| panic!("unbound origin custody must not reach the graph reader"),
        );
        assert!(matches!(refused, Err(ExpansionFailure::Fault(code)) if code == BROKEN));
    }

    #[test]
    #[trace("FR-1097-AC-7", "FR-1097-AC-10")]
    fn materialized_observations_authenticate_roots_parents_and_indirect_successors() {
        let world = World::new(&Model {
            package: "test/materialized-observation",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: Vec::new(),
            fields: vec![
                ("ready", BOOLEAN.into()),
                ("memo", "ix://filament/native/String".into()),
            ],
            operations: vec![Operation {
                name: "advance",
                parameters: Vec::new(),
                modifies: vec!["ready"],
            }],
            body: "post Advance using v on M::Cell::advance { self.ready = true }".into(),
            initial: json!({
                "ready": {"boolean": false},
                "memo": {"kind": "string", "text": "original memo"},
            }),
        });
        exercise(&world.system());
        world.with_package_system(|system| exercise(&system));
    }

    fn exercise(system: &ModelSystem<'_>) {
        let initial = initial(system);
        crate::simulation::test_route::with_ctx(|eval| {
            let exact = system.relation_successors(&initial, eval).unwrap();
            let [(_, successor)] = exact.successors.as_slice() else {
                panic!("expected one exact successor");
            };
            let relation = system
                .borrowed_product_relation(&initial, eval)
                .unwrap()
                .unwrap();
            let foreign = system
                .borrowed_product_relation(&initial, eval)
                .unwrap()
                .unwrap();
            relation
                .with_admitted_root(&initial, eval, |loan, eval| {
                    let root = loan.observation_context();
                    relation.with_materialized_observation(&root, eval, |state, _| {
                        assert!(std::ptr::eq(state, &initial));
                        assert_eq!(state.anchor().unwrap().kind, AnchorKind::Initialization);
                        assert!(!fields(state));
                        Ok::<_, ExpansionFailure>(())
                    })?;

                    let ordinal = NativeParentOrdinal(0);
                    let mut arena = ModelRowArena::new();
                    let row_id = arena.intern(loan.row()).unwrap();
                    let mut publisher = relation.graph_origin_publisher().unwrap();
                    let source = arena.find_source(loan.row()).unwrap().unwrap();
                    let origins = publisher.prepare_root(&loan, source)?.commit();
                    let parent = relation.context_with_bound_origins(
                        ordinal, &arena, row_id, &origins, &publisher,
                    )?;
                    let row = parent.pre_state().unwrap();
                    assert_eq!(row.payload_count(), 2);
                    relation.with_materialized_observation(&parent, eval, |state, _| {
                        assert!(state.anchor().is_none());
                        assert!(!state.admitted_by(&system.observation_owner));
                        assert!(!fields(state));
                        Ok::<_, ExpansionFailure>(())
                    })?;
                    let bounds = test_route::bounds();
                    let mut limited = EvalContext::route_root(
                        &bounds,
                        StorageLimits {
                            builder_bytes: 0,
                            ..test_route::storage()
                        },
                        test_route::SETTINGS,
                    );
                    let failure = relation
                        .with_materialized_observation::<(), ExpansionFailure>(
                            &parent,
                            &mut limited,
                            |_, _| panic!("an unfunded materialized row must not reach the reader"),
                        )
                        .unwrap_err();
                    assert_eq!(
                        failure.limit(),
                        Some(ExpansionLimit::Storage(StorageClass::Builder))
                    );
                    assert!(foreign
                        .with_materialized_observation::<(), ExpansionFailure>(
                            &parent,
                            eval,
                            |_, _| panic!("a foreign relation must not lend a state"),
                        )
                        .is_err());

                    let detached = RowRef::try_from_bytes(row.bytes(), row.schema()).unwrap();
                    let mut unattached = parent;
                    let (binding, ordinal, visit, _) = parent.relation.unwrap();
                    unattached.relation = Some((binding, ordinal, visit, detached));
                    assert!(relation
                        .with_materialized_observation::<(), ExpansionFailure>(
                            &unattached,
                            eval,
                            |_, _| panic!("detached bytes must not lend a state"),
                        )
                        .is_err());

                    let mut sink = ReadSuccessor {
                        relation: &relation,
                        parent: ordinal,
                        expected_anchor: successor.anchor().unwrap(),
                        count: 0,
                    };
                    relation.expand_all_results(
                        row,
                        &parent,
                        eval,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )?;
                    assert_eq!(sink.count, 1);
                    Ok(())
                })
                .unwrap();
        });
    }

    fn fields(state: &ModelSimState) -> bool {
        let object = &state.state().populations.values().next().unwrap()["a"];
        let mut ready = None;
        let mut memo = None;
        for value in object.fields.values() {
            match &**value {
                Value::Boolean(value) => ready = Some(*value),
                Value::String(value) => memo = Some(value.as_str()),
                other => panic!("unexpected materialized field: {other:?}"),
            }
        }
        assert_eq!(memo, Some("original memo"));
        ready.unwrap()
    }

    struct ReadSuccessor<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        parent: NativeParentOrdinal,
        expected_anchor: &'a fsl_semantics::model::observation::SelectedAnchor,
        count: usize,
    }

    struct RejectExpansion;

    impl SuccessorSink for RejectExpansion {
        type Error = ExpansionFailure;

        fn preflight_complete(&mut self, _: &mut EvalContext<'_>) -> Result<(), Self::Error> {
            panic!("a successor context cannot open parent preflight")
        }

        fn observe(
            &mut self,
            _: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            panic!("a successor context cannot open parent delivery")
        }
    }

    impl SuccessorSink for ReadSuccessor<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observes_disabled(&self) -> bool {
            false
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::Enabled(step) = event else {
                panic!("expected a changed successor: {event:?}");
            };
            let context = self.relation.step_observation_context(self.parent, step)?;
            let pre = context.pre_state().unwrap();
            assert_eq!(context.binding().unwrap().occurrence(), step.occurrence());
            let refused = self.relation.expand_all_results(
                pre,
                &context,
                eval,
                &mut ExpansionScratch::new(&mut []),
                &mut RejectExpansion,
            );
            assert!(matches!(refused, Err(ExpansionFailure::Fault(code)) if code == BROKEN));
            self.relation
                .with_materialized_observation(&context, eval, |state, _| {
                    assert_eq!(state.anchor(), Some(self.expected_anchor));
                    assert!(state.reached_by().is_none());
                    assert!(!state.admitted_by(&self.relation.system.observation_owner));
                    assert!(fields(state));
                    Ok::<_, ExpansionFailure>(())
                })?;
            self.count += 1;
            Ok(())
        }
    }
}

impl ModelSystem<'_> {
    // Source intake already resolved clause literals. Read the original checked
    // package projection only when an exact row evaluator needs this clause.
    #[implements("FR-1097-AC-10")]
    fn exact_row_reference_bindings<'a>(
        &'a self,
        entry: &'a ClauseInfo,
        ctx: &EvalContext<'_>,
    ) -> Result<&'a ReferenceBindings, ExpansionFailure> {
        if self.source_package().is_some() {
            return Ok(&self.reference_bindings);
        }
        if let Some(bindings) = entry.row_reference_bindings.get() {
            return Ok(bindings);
        }
        let owner = self.input().package_owner().ok_or_else(|| stop(BROKEN))?;
        let mut literals = Vec::new();
        let clause = owner
            .package()
            .project_state_clause_with_types(
                &entry.identity,
                &entry.name,
                self.types,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|error| {
                crate::value::selection_stop(&error)
                    .map(ExpansionFailure::from_stop)
                    .unwrap_or_else(|| stop(BROKEN))
            })?;
        crate::value::action_frame::package_literals_live(
            &clause,
            ctx.bounds(),
            |object_type, identity| {
                let mut bytes = Vec::new();
                bytes
                    .try_reserve_exact(identity.len())
                    .map_err(|_| ExpansionFailure::allocation(identity.len()))?;
                bytes.extend_from_slice(identity);
                literals.try_reserve(1).map_err(|_| {
                    ExpansionFailure::allocation(std::mem::size_of::<(
                        filament_exact::EffectiveId,
                        Vec<u8>,
                    )>())
                })?;
                literals.push((object_type.clone(), bytes));
                Ok(true)
            },
        )?;
        let bindings = self
            .reference_bindings
            .with_literals(
                literals,
                Default::default(),
                ReferenceLiteralContext {
                    model: &self.model,
                    types: self.types,
                    populations: &self.populations,
                    universes: &self.universes,
                    initial: &self.initial_base,
                },
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|failure| {
                failure
                    .stop_record()
                    .map(walk::stopped)
                    .unwrap_or_else(|| stop(BROKEN))
            })?;
        // Concurrent readers derive the same identities from this immutable
        // admitted model. Only a successful derivation is retained.
        let _ = entry.row_reference_bindings.set(bindings);
        entry
            .row_reference_bindings
            .get()
            .ok_or_else(|| stop(BROKEN))
    }
}

pub(super) struct RowObservations<'a> {
    layout: &'a PackedLayout,
    parent: RowRef<'a>,
    post: Option<RowRef<'a>>,
    pre_metadata: Cow<'a, Observation>,
    post_metadata: Option<Observation>,
    pub(super) origins: Option<ReferenceOriginIndices>,
}

pub(super) fn active(
    layout: &PackedLayout,
    row: RowRef<'_>,
    population: &DeclarationKey,
    reference: &ObjectReference,
) -> Result<bool, ExpansionFailure> {
    let object = layout
        .object(
            layout
                .object_id(population, reference)
                .map_err(read_failure)?,
        )
        .map_err(read_failure)?;
    let original = reference.object_type().original();
    Ok(layout
        .variant(row, &object)
        .map_err(read_failure)?
        .is_some_and(|variant| {
            let declaration = variant.declaration();
            declaration.package == original.package() && declaration.node == original.node()
        }))
}

pub(in crate::simulation::model) fn read_failure(error: RowLayoutError) -> ExpansionFailure {
    if let Some(cause) = error.stop {
        return ExpansionFailure::from_stop(cause);
    }
    if error.code == RowLayoutErrorCode::Allocation {
        return ExpansionFailure::allocation(std::mem::size_of::<Value>());
    }
    stop(BROKEN)
}

pub(super) fn live_members<'a>(
    system: &ModelSystem<'_>,
    layout: &'a PackedLayout,
    row: RowRef<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Scratch<(&'a DeclarationKey, &'a ObjectReference)>, ExpansionFailure> {
    let mut members = Scratch::default();
    for (population, references) in layout.population_references() {
        for reference in references {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            if active(layout, row, population, reference)? {
                members.push((population, reference), ctx)?;
            }
        }
    }
    members.as_mut_slice().sort_unstable_by(|(p, r), (q, s)| {
        p.cmp(q)
            .then_with(|| r.object().as_str().cmp(s.object().as_str()))
    });
    if members
        .iter()
        .any(|(_, reference)| system.type_key_of(reference).is_none())
    {
        return Err(stop(BROKEN));
    }
    Ok(members)
}

fn metadata(
    system: &ModelSystem<'_>,
    layout: &PackedLayout,
    row: RowRef<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Observation, ExpansionFailure> {
    let graph = layout.row_graph(row, ctx.bounds()).map_err(read_failure)?;
    let mut listed = std::collections::BTreeMap::new();
    let mut complete = Vec::new();
    for population in system.populations() {
        if let Some(graph) = &graph {
            let ordinal = layout
                .population_ordinal(&population.key)
                .ok_or_else(|| stop(BROKEN))?;
            if !graph.state.is_listed(ordinal).map_err(read_failure)? {
                continue;
            }
            complete
                .try_reserve(1)
                .map_err(|_| ExpansionFailure::allocation(std::mem::size_of::<DeclarationKey>()))?;
            complete.push(population.key.clone());
        }
        listed.insert(PopulationKey::from_declaration(&population.key), Vec::new());
    }
    for &(population, reference) in live_members(system, layout, row, ctx)?.iter() {
        listed
            .get_mut(&PopulationKey::from_declaration(population))
            .ok_or_else(|| stop(BROKEN))?
            .push(reference.clone());
    }
    let model = system.reference_model();
    let admitted = if let Some(graph) = graph {
        let bytes = graph
            .state
            .decoded_bytes(graph.relationships)
            .map_err(read_failure)?;
        let _lease = ctx
            .builder()
            .reserve(bytes)
            .map_err(ExpansionFailure::from_stop)?;
        let extents = graph
            .state
            .decode_extents(graph.relationships, graph.references, ctx.bounds())
            .map_err(read_failure)?;
        model.observation_membership_with_extents(
            listed,
            complete,
            extents,
            state_document(),
            ctx.bounds(),
            ctx.builder(),
        )
    } else {
        model.observation_membership(listed, state_document(), ctx.bounds(), ctx.builder())
    };
    admitted.map_err(|failure| {
        failure
            .stop_record()
            .map(walk::stopped)
            .unwrap_or_else(|| stop(BROKEN))
    })
}

impl<'a> RowObservations<'a> {
    pub(super) fn for_context(
        system: &ModelSystem<'_>,
        layout: &'a PackedLayout,
        row: RowRef<'a>,
        context: &ObservationContext<'a>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let (parent, post) = match context.binding() {
            Some(step) => (
                (step.parent, step.parent_origins),
                Some((row, step.origins)),
            ),
            None => ((row, context.parent_origins), None),
        };
        Self::new(system, layout, parent, post, ctx)
    }

    pub(super) fn current_environment(
        &self,
    ) -> &fsl_semantics::model::object_environment::ObjectEnvironment {
        &self.post_metadata().environment
    }

    pub(super) fn read_observed_field(
        &self,
        system: &ModelSystem<'_>,
        pre: bool,
        reference: &ObjectReference,
        field: &FieldRef,
        ctx: &EvalContext<'_>,
    ) -> Result<filament_exact::FieldValue, RowLayoutError> {
        let row = if pre {
            self.parent
        } else {
            self.post.unwrap_or(self.parent)
        };
        self.field(system, row, reference, field, ctx)
    }

    pub(super) fn predicate_rows(&self) -> (RowRef<'a>, RowRef<'a>) {
        (self.parent, self.post.unwrap_or(self.parent))
    }

    #[implements("FR-1097-AC-10")]
    pub(super) fn new(
        system: &ModelSystem<'_>,
        layout: &'a PackedLayout,
        (parent, parent_origins): RowWithOrigins<'a>,
        post: Option<RowWithOrigins<'a>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let pre_metadata = install_origins(metadata(system, layout, parent, ctx)?, parent_origins);
        let post_metadata = post
            .map(|(row, origins)| {
                metadata(system, layout, row, ctx)
                    .map(|observation| install_origins(observation, origins))
            })
            .transpose()?;
        Ok(Self {
            layout,
            parent,
            post: post.map(|(row, _)| row),
            pre_metadata: Cow::Owned(pre_metadata),
            post_metadata,
            origins: post.and_then(|(_, origins)| origins.cloned()),
        })
    }

    #[implements("FR-1097-AC-10")]
    pub(super) fn for_predicate(
        system: &ModelSystem<'_>,
        layout: &'a PackedLayout,
        observation: PredicateObservation<'a>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let row = observation.row();
        let (parent, post) = match observation.step {
            Some(step) => (
                (step.parent, step.parent_origins),
                Some((row, step.origins)),
            ),
            None => ((row, observation.parent_origins), None),
        };
        Self::new(system, layout, parent, post, ctx)
    }

    pub(super) fn with_post<'post>(
        &'post self,
        system: &ModelSystem<'_>,
        post: RowRef<'post>,
        same_membership: bool,
        origins: Option<ReferenceOriginIndices>,
        ctx: &EvalContext<'_>,
    ) -> Result<RowObservations<'post>, ExpansionFailure> {
        Ok(RowObservations {
            layout: self.layout,
            parent: self.parent,
            post: Some(post),
            pre_metadata: Cow::Borrowed(self.pre_metadata.as_ref()),
            post_metadata: if !same_membership {
                Some(install_origins(
                    metadata(system, self.layout, post, ctx)?,
                    origins.as_ref(),
                ))
            } else {
                origins.as_ref().map(|origins| {
                    install_origins(self.pre_metadata.as_ref().clone(), Some(origins))
                })
            },
            origins,
        })
    }

    fn post_metadata(&self) -> &Observation {
        self.post_metadata
            .as_ref()
            .unwrap_or(self.pre_metadata.as_ref())
    }

    fn field(
        &self,
        system: &ModelSystem<'_>,
        row: RowRef<'_>,
        reference: &ObjectReference,
        field: &FieldRef,
        ctx: &EvalContext<'_>,
    ) -> Result<filament_exact::FieldValue, RowLayoutError> {
        let unknown = || RowLayoutError::new(RowLayoutErrorCode::UnknownField);
        let type_key = system.type_key_of(reference).ok_or_else(unknown)?;
        let attribute = system
            .types
            .attributes(reference.object_type().clone())
            .and_then(|attributes| {
                attributes
                    .iter()
                    .find(|attribute| attribute.stands_for(field))
            })
            .ok_or_else(unknown)?;
        let field = system
            .fields
            .get(type_key)
            .and_then(|fields| {
                fields
                    .iter()
                    .find(|candidate| candidate.name == attribute.field().name())
            })
            .ok_or_else(unknown)?;
        let population = self.population(reference, row).ok_or_else(unknown)?;
        let handle = self.layout.field_id(population, reference, &field.key)?;
        self.layout
            .materialize_field(row, &self.layout.field(handle)?, ctx)
    }

    fn population(&self, reference: &ObjectReference, row: RowRef<'_>) -> Option<&DeclarationKey> {
        self.layout
            .population_references()
            .iter()
            .find_map(|(population, references)| {
                references
                    .contains(reference)
                    .then_some(population)
                    .filter(|population| {
                        active(self.layout, row, population, reference).unwrap_or(false)
                    })
            })
    }

    fn self_population(
        &self,
        reference: &ObjectReference,
        parent: bool,
    ) -> Option<filament_exact::NodeKey> {
        let metadata = if parent {
            self.pre_metadata.as_ref()
        } else {
            self.post_metadata()
        };
        let row = if parent {
            self.parent
        } else {
            self.post.unwrap_or(self.parent)
        };
        let population = self.population(reference, row)?;
        metadata
            .environment
            .population_node(&PopulationKey::from_declaration(population))
            .cloned()
    }

    fn clause_observations(
        &self,
        system: &ModelSystem<'_>,
        entry: &ClauseInfo,
        receiver: &ObjectReference,
        args: &[(String, Value)],
        result: Option<&Value>,
        instant: Instant,
        ctx: &EvalContext<'_>,
    ) -> Result<AdmittedObservations, ExpansionFailure> {
        Ok(AdmittedObservations {
            usage: Default::default(),
            clause: entry.identity.clone(),
            current: (instant == Instant::Current).then(|| self.post_metadata().clone()),
            pre: (instant != Instant::Current).then(|| self.pre_metadata.as_ref().clone()),
            post: (instant == Instant::Post).then(|| self.post_metadata().clone()),
            self_object: receiver.clone(),
            self_population: self.self_population(receiver, instant != Instant::Current),
            invocation: None,
            self_kind: SelfKind::Object,
            receiver_pre: None,
            receiver_post: None,
            parameters: copy_arguments(args, ctx)?,
            value_origins: super::origins::value_origins(
                self.pre_metadata.as_ref(),
                self.post_metadata(),
                args,
                result,
                system.types,
                ctx,
            )?,
            result: copy_result(result, ctx)?,
            created: Vec::new(),
            deleted: Vec::new(),
        })
    }

    /// Evaluate pre-state terms for simultaneous writes.
    pub(super) fn post_targets(
        &self,
        system: &ModelSystem<'_>,
        entry: &ClauseInfo,
        receiver: &ObjectReference,
        args: &[(String, Value)],
        result: Option<&Value>,
        admitted: &dyn Fn(&crate::value::PostField) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<crate::value::PostTargets, filament_eval::CallFailure>, ExpansionFailure>
    {
        let observations =
            self.clause_observations(system, entry, receiver, args, result, Instant::Post, ctx)?;
        let row_field =
            |_, reference: &ObjectReference, field: &FieldRef, ctx: &EvalContext<'_>| {
                self.field(system, self.parent, reference, field, ctx)
            };
        Ok(system.evaluator().evaluate_post_targets(
            &entry.qualified,
            &observations,
            admitted,
            Some((system.types, &row_field)),
            ctx,
        ))
    }

    #[implements("FR-1097-AC-9", "FR-1097-AC-10")]
    pub(super) fn evaluate_clause(
        &self,
        system: &ModelSystem<'_>,
        entry: &ClauseInfo,
        receiver: &ObjectReference,
        args: &[(String, Value)],
        result: Option<&Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::value::ClauseEvaluation, ExpansionFailure> {
        let instant = system.input.state_clauses[entry.source_index].observation;
        let observations =
            self.clause_observations(system, entry, receiver, args, result, instant, ctx)?;
        let reference_bindings = system.exact_row_reference_bindings(entry, ctx)?;
        let row_field =
            |pre, reference: &ObjectReference, field: &FieldRef, ctx: &EvalContext<'_>| {
                let row = if pre || instant == Instant::Pre {
                    self.parent
                } else {
                    self.post.unwrap_or(self.parent)
                };
                self.field(system, row, reference, field, ctx)
            };
        match system.source_package() {
            Some(source) => crate::value::evaluate_source_clause_on_rows(
                source,
                &entry.qualified,
                &observations,
                system.types,
                &row_field,
                reference_bindings,
                ctx,
            ),
            None => crate::value::evaluate_package_clause_on_rows(
                system
                    .input()
                    .package_owner()
                    .ok_or_else(|| stop(BROKEN))?
                    .package(),
                &entry.qualified,
                &observations,
                system.types,
                &row_field,
                reference_bindings,
                ctx,
            ),
        }
        .map_err(contracts::evaluation_stop)
    }

    pub(super) fn evaluate_operation(
        &self,
        system: &ModelSystem<'_>,
        clause: crate::value::OperationClause<'_>,
        receiver: &ObjectReference,
        args: &[(String, Value)],
        result: Option<&Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<filament_eval::Evaluation, ExpansionFailure> {
        let observations = OperationContractObservations {
            pre: self.pre_metadata.as_ref(),
            post: self.post_metadata(),
            self_reference: receiver.clone(),
            self_population: self.self_population(receiver, true),
            parameters: copy_arguments(args, ctx)?,
            result: copy_result(result, ctx)?,
            value_origins: super::origins::value_origins(
                self.pre_metadata.as_ref(),
                self.post_metadata(),
                args,
                result,
                system.types,
                ctx,
            )?,
        };
        let requires =
            clause.kind() == filament_semantic_value::location::OperationClauseKind::Requires;
        let row_field =
            |pre, reference: &ObjectReference, field: &FieldRef, ctx: &EvalContext<'_>| {
                let row = if pre || requires {
                    self.parent
                } else {
                    self.post.unwrap_or(self.parent)
                };
                self.field(system, row, reference, field, ctx)
            };
        clause
            .evaluate_with_rows(&observations, Some(&row_field), ctx)
            .map_err(|_| stop(BROKEN))
    }
}

fn install_origins(
    mut observation: Observation,
    origins: Option<&ReferenceOriginIndices>,
) -> Observation {
    if let Some(origins) = origins {
        observation.environment = origins.clone().install(observation.environment);
    }
    observation
}

fn copy_arguments(
    args: &[(String, Value)],
    ctx: &EvalContext<'_>,
) -> Result<Vec<(String, Value)>, ExpansionFailure> {
    args.iter()
        .map(|(name, value)| {
            value
                .checked_copy(ctx.bounds())
                .map(|value| (name.clone(), value))
                .map_err(ExpansionFailure::from_stop)
        })
        .collect()
}

fn copy_result(
    result: Option<&Value>,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, ExpansionFailure> {
    result
        .map(|value| value.checked_copy(ctx.bounds()))
        .transpose()
        .map_err(ExpansionFailure::from_stop)
}
