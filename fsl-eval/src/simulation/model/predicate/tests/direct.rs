// SPDX-License-Identifier: AGPL-3.0-or-later
//! C4 reads the owner's typed value, without unpacking a model state.

use super::*;
use crate::simulation::runtime_contract::{row_field, RowLayoutErrorCode};
use crate::simulation::sampled::world::BOOLEAN;
use fsl_eval_kernel::row_view::{
    RowBuffer, RowField, RowRef, RowSchema, RowSchemaId, ValueChild, ValueSelector,
};

struct Flag;

impl RowLayout for Flag {
    type State = bool;
    type Input = ();

    fn try_new(_: &()) -> Result<Self, RowLayoutError> {
        Ok(Self)
    }
    fn schema(&self) -> RowSchema {
        RowSchema::new(RowSchemaId(11), 1, 1)
    }
    fn field(&self, field: FieldId) -> Result<RowField, RowLayoutError> {
        if field.ordinal() != 0 {
            return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownField));
        }
        Ok(row_field(self.schema().id, field, 0, 1))
    }
    fn encode_fields(&self, state: &bool, out: &mut RowBuffer) -> Result<(), RowLayoutError> {
        Ok(out.try_extend_from_slice(&[u8::from(*state)])?)
    }
    fn read<'a>(&'a self, row: RowRef<'a>, field: FieldId) -> Result<ValueRef<'a>, RowLayoutError> {
        row.read_field(&self.field(field)?)?;
        Ok(ValueRef::Bool(row.bytes()[0] != 0))
    }
    fn visit_children<'a>(
        &'a self,
        row: RowRef<'a>,
        field: FieldId,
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
        body: "invariant Check using v on M::Cell at current { not self.ready }".to_owned(),
        initial: json!({"ready": {"boolean": false}}),
    });
    let system = world.system();
    let state = initial(&system);
    let entry = &system.input().state_clauses()[0];
    let occurrence = OccurrenceKey::new(entry.identity.clone(), entry.claim.clone());
    with_ctx(|ctx| {
        let rows = crate::simulation::model::walk::rows_of(&system, state.state(), ctx).unwrap();
        let receiver = &rows[0].reference;
        let prepared = DirectRowPredicate::prepare(
            &system,
            &Flag,
            &occurrence,
            receiver,
            ObservationPhase::Parent,
            |_, _| Ok(FieldId::new(0)),
        )
        .unwrap()
        .expect("direct Boolean field");
        let mut bytes = RowBuffer::new();
        for ready in [false, true] {
            Flag.encode(&ready, &mut bytes).unwrap();
            let observation = Observation {
                row: Flag.validate(bytes.as_slice()).unwrap(),
                occurrence: &occurrence,
                receiver: Some(receiver),
                arguments: &[],
                result: None,
                choice: None,
                phase: ObservationPhase::Parent,
            };
            let context = ObservationContext {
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
            let wrong = Observation {
                phase: ObservationPhase::Successor,
                ..observation
            };
            assert!(prepared.evaluate(wrong, ctx, &context).is_err());
        }
    });
}
