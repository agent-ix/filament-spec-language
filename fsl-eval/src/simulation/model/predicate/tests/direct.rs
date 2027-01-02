// SPDX-License-Identifier: AGPL-3.0-or-later
//! C4 reads the owner's typed value, without unpacking a model state.

use super::*;
use crate::simulation::runtime_contract::RowLayoutErrorCode;
use crate::simulation::sampled::world::BOOLEAN;
use fsl_eval_kernel::row_view::{
    FieldId, RowBuffer, RowField, RowObject, RowObjectId, RowRef, RowSchema, ValueChild,
    ValueSelector,
};

struct Flags {
    reads: std::sync::atomic::AtomicUsize,
    schema: RowSchema,
    issuer: fsl_eval_kernel::row_view::PayloadIssuer,
}

impl Default for Flags {
    fn default() -> Self {
        let (schema, issuer) =
            fsl_eval_kernel::row_view::PayloadIssuer::try_new(1, 2).expect("test row schema");
        Self {
            reads: std::sync::atomic::AtomicUsize::default(),
            schema,
            issuer,
        }
    }
}

impl RowLayout for Flags {
    type State<'a>
        = [bool; 2]
    where
        Self: 'a;
    type Input<'a>
        = ()
    where
        Self: 'a;

    fn try_new(_: &(), _: &filament_exact::Bounds) -> Result<Self, RowLayoutError> {
        Ok(Self::default())
    }
    fn schema(&self) -> RowSchema {
        self.schema
    }
    fn field(&self, field: FieldId) -> Result<RowField, RowLayoutError> {
        if field.schema_id() != self.schema().id() {
            return Err(RowLayoutError::new(RowLayoutErrorCode::WrongSchema));
        }
        if field.ordinal() >= 2 {
            return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownField));
        }
        self.issuer.field(field, 0, 1).map_err(Into::into)
    }
    fn object(&self, object: RowObjectId) -> Result<RowObject, RowLayoutError> {
        self.issuer.object(object).map_err(Into::into)
    }
    fn contains(&self, _row: RowRef<'_>, _object: &RowObject) -> Result<bool, RowLayoutError> {
        Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))
    }
    fn variant<'a>(
        &'a self,
        _row: RowRef<'_>,
        _object: &RowObject,
    ) -> Result<Option<fsl_eval_kernel::row_view::RowVariant<'a>>, RowLayoutError> {
        Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))
    }
    fn encode_fields(
        &self,
        state: &[bool; 2],
        out: &mut RowBuffer,
        _: &filament_exact::Bounds,
    ) -> Result<(), RowLayoutError> {
        Ok(out.try_extend_from_slice(&[u8::from(state[0]) | (u8::from(state[1]) << 1)])?)
    }
    fn read<'a>(
        &'a self,
        row: RowRef<'a>,
        field: &RowField,
    ) -> Result<ValueRef<'a>, RowLayoutError> {
        row.read_field(field)?;
        self.reads
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Ok(ValueRef::Bool(
            row.bytes()[0] & (1 << field.id().ordinal()) != 0,
        ))
    }
    fn visit_children<'a>(
        &'a self,
        row: RowRef<'a>,
        field: &RowField,
        path: &[ValueSelector],
        _: impl FnMut(ValueChild<'a>) -> Result<(), RowLayoutError>,
    ) -> Result<(), RowLayoutError> {
        self.read(row, field)?;
        if path.is_empty() {
            Ok(())
        } else {
            Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath))
        }
    }
}

#[test]
#[trace("FR-1097-AC-10")]
fn direct_checked_field_reads_only_the_bound_observation() {
    let world = World::new(&Model {
        package: "test/direct-row",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![],
        fields: vec![("ready", BOOLEAN.to_owned())],
        operations: vec![],
        body: "invariant Check using v on M::Cell at current { not self.ready }
               invariant Other using v on M::Cell at current { self.ready }"
            .to_owned(),
        initial: json!({"ready": {"boolean": false}}),
    })
    .with_universe_keys(&["a", "b"]);
    let system = world.system();
    let state = initial(&system);
    let entry = &system.input().state_clauses[0];
    let occurrence = OccurrenceKey::new(entry.identity.clone(), entry.claim.clone());
    let other = &system.input().state_clauses[1];
    let other_occurrence = OccurrenceKey::new(other.identity.clone(), other.claim.clone());
    with_ctx(|ctx| {
        let rows = crate::simulation::model::walk::rows_of(&system, state.state(), ctx).unwrap();
        let receiver = &rows[0].reference;
        let other_receiver = system
            .object_reference(&rows[0].type_key, "b", ctx)
            .unwrap();
        let bounds = crate::simulation::test_route::bounds();
        let layout = Flags::default();
        let foreign_layout = Flags::default();
        let field_id = layout.schema().field_id(0);
        let prepared = DirectRowPredicate::prepare(
            &system,
            &layout,
            &occurrence,
            receiver,
            ObservationPhase::Parent,
            |_, _| Ok(field_id),
        )
        .unwrap()
        .expect("direct Boolean field");
        let mut bytes = RowBuffer::new();
        for ready in [false, true] {
            layout.encode(&[ready, false], &mut bytes, &bounds).unwrap();
            let observation = Observation {
                owner: &system.observation_owner,
                relation: None,
                step: None,
                parent_origins: None,
                row: layout.validate(bytes.as_slice()).unwrap(),
                occurrence: &occurrence,
                receiver: Some(receiver),
                arguments: &[],
                result: None,
                choice: None,
                phase: ObservationPhase::Parent,
            };
            let context = ObservationContext {
                owner: &system.observation_owner,
                initial: None,
                relation: None,
                step: None,
                predicate: None,
                parent_origins: None,
                origin_custody: crate::simulation::runtime_contract::OriginCustody::Unbound,
                observations: &[observation],
                history: &[],
                clocks: &[],
                candidate_limit: 1,
            };
            assert!(matches!(
                (
                    ready,
                    prepared.evaluate(observation, ctx, &context).unwrap()
                ),
                (true, PredicateReading::False) | (false, PredicateReading::True)
            ));
            let foreign = world.system();
            let wrong_owner = Observation {
                owner: &foreign.observation_owner,
                ..observation
            };
            assert!(prepared.evaluate(wrong_owner, ctx, &context).is_err());
            let wrong = Observation {
                phase: ObservationPhase::Successor,
                ..observation
            };
            assert!(prepared.evaluate(wrong, ctx, &context).is_err());
            let different_binding = Observation {
                arguments: &[ValueRef::Bool(true)],
                result: Some(ValueRef::Bool(false)),
                ..observation
            };
            assert!(prepared.evaluate(different_binding, ctx, &context).is_err());
            for substituted in [
                Observation {
                    occurrence: &other_occurrence,
                    ..observation
                },
                Observation {
                    receiver: Some(&other_receiver),
                    ..observation
                },
                Observation {
                    row: foreign_layout.validate(bytes.as_slice()).unwrap(),
                    ..observation
                },
            ] {
                let substituted_context = ObservationContext {
                    observations: std::slice::from_ref(&substituted),
                    ..context
                };
                assert!(prepared
                    .evaluate(substituted, ctx, &substituted_context)
                    .is_err());
            }

            let historical = Observation {
                phase: ObservationPhase::Historical,
                ..observation
            };
            let history = [
                historical,
                Observation {
                    owner: &foreign.observation_owner,
                    ..historical
                },
            ];
            let historical_context = ObservationContext {
                history: &history,
                ..context
            };
            let selected = historical_context.historical(&occurrence, 0).unwrap();
            assert!(historical_context.historical(&occurrence, 1).is_none());
            assert!(historical_context
                .historical(&other_occurrence, 0)
                .is_none());
            let prepared_historical = DirectRowPredicate::prepare(
                &system,
                &layout,
                &occurrence,
                receiver,
                ObservationPhase::Historical,
                |_, _| Ok(field_id),
            )
            .unwrap()
            .expect("direct historical field");
            assert!(matches!(
                (
                    ready,
                    prepared_historical
                        .evaluate(selected, ctx, &historical_context)
                        .unwrap()
                ),
                (true, PredicateReading::False) | (false, PredicateReading::True)
            ));
            assert!(prepared_historical
                .evaluate(selected, ctx, &context)
                .is_err());
        }
    });
}

#[test]
#[trace("FR-1097-AC-10")]
fn unsupported_left_operand_declines_before_resolving_the_right_field() {
    let world = World::new(&Model {
        package: "test/row-fallback",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![("Level", 0, 2)],
        fields: vec![
            ("level", "ix://test/row-fallback/Level".to_owned()),
            ("ready", BOOLEAN.to_owned()),
        ],
        operations: vec![],
        body: "invariant Check using v on M::Cell at current { self.level > 0 and self.ready }"
            .to_owned(),
        initial: json!({"level": {"integer": "0"}, "ready": {"boolean": true}}),
    });
    let system = world.system();
    let state = initial(&system);
    let entry = &system.input().state_clauses[0];
    let occurrence = OccurrenceKey::new(entry.identity.clone(), entry.claim.clone());
    with_ctx(|ctx| {
        let rows = crate::simulation::model::walk::rows_of(&system, state.state(), ctx).unwrap();
        let layout = Flags::default();
        let prepared = DirectRowPredicate::prepare(
            &system,
            &layout,
            &occurrence,
            &rows[0].reference,
            ObservationPhase::Parent,
            |_, _| panic!("a declined expression cannot demand a layout slot"),
        )
        .unwrap();
        assert!(prepared.is_none());
    });
}

#[test]
#[trace("FR-1097-AC-10")]
fn direct_boolean_decisions_read_only_the_selected_operands() {
    use std::sync::atomic::Ordering;
    let world = World::new(&Model {
        package: "test/row-decisions",
        object: "Cell",
        population: "cells",
        key: "a",
        integers: vec![],
        fields: vec![("ready", BOOLEAN.to_owned()), ("done", BOOLEAN.to_owned())],
        operations: vec![],
        body: "invariant Both using v on M::Cell at current { self.ready and self.done }\n\
               invariant Either using v on M::Cell at current { self.ready or self.done }\n\
               invariant Required using v on M::Cell at current { self.ready implies not self.done }\n\
               invariant Choice using v on M::Cell at current { if self.ready then self.done != true else true = self.done }".to_owned(),
        initial: json!({"ready": {"boolean": false}, "done": {"boolean": false}}),
    });
    let system = world.system();
    let state = initial(&system);
    let layout = Flags::default();
    let bounds = crate::simulation::test_route::bounds();
    with_ctx(|ctx| {
        let rows = crate::simulation::model::walk::rows_of(&system, state.state(), ctx).unwrap();
        let receiver = &rows[0].reference;
        let entries = &system.input().state_clauses;
        assert_eq!(entries.len(), 4);
        for entry in entries {
            let occurrence = OccurrenceKey::new(entry.identity.clone(), entry.claim.clone());
            let prepared = DirectRowPredicate::prepare(
                &system,
                &layout,
                &occurrence,
                receiver,
                ObservationPhase::Parent,
                |_, field| {
                    let ordinal = match field.name.as_str() {
                        "ready" => 0,
                        "done" => 1,
                        other => panic!("unexpected field {other}"),
                    };
                    Ok(layout.schema().field_id(ordinal))
                },
            )
            .unwrap()
            .expect("checked direct connective");
            let mut bytes = RowBuffer::new();
            for [ready, done] in [[false, false], [false, true], [true, false], [true, true]] {
                layout.encode(&[ready, done], &mut bytes, &bounds).unwrap();
                let observation = Observation {
                    owner: &system.observation_owner,
                    relation: None,
                    step: None,
                    parent_origins: None,
                    row: layout.validate(bytes.as_slice()).unwrap(),
                    occurrence: &occurrence,
                    receiver: Some(receiver),
                    arguments: &[],
                    result: None,
                    choice: None,
                    phase: ObservationPhase::Parent,
                };
                let context = ObservationContext {
                    owner: &system.observation_owner,
                    initial: None,
                    relation: None,
                    step: None,
                    predicate: None,
                    parent_origins: None,
                    origin_custody: crate::simulation::runtime_contract::OriginCustody::Unbound,
                    observations: &[observation],
                    history: &[],
                    clocks: &[],
                    candidate_limit: 1,
                };
                let (expected, reads) = match entry.name.as_str() {
                    "Both" => (ready && done, 1 + usize::from(ready)),
                    "Either" => (ready || done, 1 + usize::from(!ready)),
                    "Required" => (!ready || !done, 1 + usize::from(ready)),
                    "Choice" => (ready != done, 2),
                    other => panic!("unexpected invariant {other}"),
                };
                layout.reads.store(0, Ordering::Relaxed);
                let reading = prepared.evaluate(observation, ctx, &context).unwrap();
                assert!(matches!(
                    (expected, reading),
                    (true, PredicateReading::True) | (false, PredicateReading::False)
                ));
                assert_eq!(layout.reads.load(Ordering::Relaxed), reads);
            }
        }
    });
}
