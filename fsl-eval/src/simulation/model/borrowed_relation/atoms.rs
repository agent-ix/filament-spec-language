// SPDX-License-Identifier: AGPL-3.0-or-later
//! C4 access to authenticated temporal atoms on the shared C3 loans.

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::Value;
use ix_trace_rs::implements;

use super::super::{PredicateReading, PreparedClauseLetters};
use super::{observation, BorrowedRelation, EvalContext, ExpansionFailure, ObservationContext};
use crate::model_subject::ModelInstance;
use crate::value::TemporalUseFailure;

/// A temporal atom's original evaluation or observation failure.
#[derive(Debug, thiserror::Error)]
pub enum BorrowedPredicateError {
    /// The row, preparation, or binding could not be observed.
    #[error("{0}")]
    Expansion(ExpansionFailure),
    /// The checked evaluator rejected the consuming occurrence or its call.
    #[error(transparent)]
    Evaluation(#[from] TemporalUseFailure),
}

impl From<ExpansionFailure> for BorrowedPredicateError {
    fn from(error: ExpansionFailure) -> Self {
        Self::Expansion(error)
    }
}

/// Read C4 predicates with the relation and original evaluation owner.
pub struct BorrowedPredicateReader<'r, 'bounds, 's, 'm> {
    relation: &'r BorrowedRelation<'s, 'm>,
    eval: &'r mut EvalContext<'bounds>,
}

impl<'s, 'm> BorrowedRelation<'s, 'm> {
    /// Lend predicate execution to a consumer for the original request.
    pub fn predicate_reader<'r, 'bounds>(
        &'r self,
        eval: &'r mut EvalContext<'bounds>,
    ) -> BorrowedPredicateReader<'r, 'bounds, 's, 'm> {
        BorrowedPredicateReader {
            relation: self,
            eval,
        }
    }
}

impl BorrowedPredicateReader<'_, '_, '_, '_> {
    /// Read one authenticated temporal expression at the producer-issued position.
    #[implements("FR-1097-AC-10")]
    pub fn read_holds(
        &mut self,
        prepared: &PreparedClauseLetters<'_, '_>,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        captures: &[Value],
        context: &ObservationContext<'_>,
    ) -> Result<PredicateReading, BorrowedPredicateError> {
        let relation = self.relation;
        let system = relation.system;
        let row = relation.checked_observation_row(context)?;
        let observations = observation::RowObservations::for_context(
            system,
            &relation.layout,
            row,
            context,
            self.eval,
        )?;
        let members = observation::live_members(system, &relation.layout, row, self.eval)?;
        let fields = |pre,
                      reference: &filament_exact::ObjectReference,
                      field: &filament_semantic_value::declaration::FieldRef,
                      eval: &EvalContext<'_>| {
            observations.read_observed_field(system, pre, reference, field, eval)
        };
        prepared.read_borrowed_atom(
            system,
            atom,
            instance,
            captures,
            &members,
            observations.current_environment(),
            &fields,
            self.eval,
        )
    }
}
