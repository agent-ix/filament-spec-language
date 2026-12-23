// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed history rows over the original checked and admitted definitions.

use filament_checked::key::DeclarationKey;
use filament_checked::model::refinement::{CheckedHistoryRow, CheckedHistoryUpdate};
use filament_exact::{Value, ValueType};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::model::{
    operation_identity_text, ModelSystem, RowReading, StateObservation,
};
use fsl_eval::simulation::ExpansionFailure;
use fsl_semantics::source::SourceRefinement;

use crate::refinement::package::vocabulary::{PackageHistory, PackageHistoryUpdate};

/// A refinement's original history rows in canonical evaluation order.
pub struct HistoryRows<'a>(Rows<'a>);

enum Rows<'a> {
    Source(SourceRefinement<'a>, usize),
    Package(std::slice::Iter<'a, PackageHistory<'a>>),
}

impl<'a> HistoryRows<'a> {
    pub(super) fn source(refinement: SourceRefinement<'a>) -> Self {
        Self(Rows::Source(refinement, 0))
    }

    pub(super) fn package(rows: &'a [PackageHistory<'a>]) -> Self {
        Self(Rows::Package(rows.iter()))
    }
}

impl<'a> Iterator for HistoryRows<'a> {
    type Item = HistoryRow<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        match &mut self.0 {
            Rows::Source(refinement, position) => {
                let row = refinement.history_at_in_read_order(*position)?;
                *position += 1;
                Some(HistoryRow(Row::Source(row)))
            }
            Rows::Package(rows) => rows.next().map(|row| HistoryRow(Row::Package(row))),
        }
    }
}

/// One history row of a refinement, in its original representation.
#[derive(Clone, Copy)]
pub struct HistoryRow<'a>(Row<'a>);

#[derive(Clone, Copy)]
enum Row<'a> {
    Source(&'a CheckedHistoryRow),
    Package(&'a PackageHistory<'a>),
}

impl<'a> HistoryRow<'a> {
    /// The concrete type that declares the history field.
    pub fn object_type(self) -> &'a DeclarationKey {
        match self.0 {
            Row::Source(row) => row.object_type(),
            Row::Package(row) => &row.object_type,
        }
    }

    /// The history field's authored name.
    pub fn field(self) -> &'a str {
        match self.0 {
            Row::Source(row) => row.field(),
            Row::Package(row) => row.field,
        }
    }

    /// The declared type whose membership constrains the history value.
    pub fn declared(self) -> &'a ValueType {
        match self.0 {
            Row::Source(row) => row.declared(),
            Row::Package(row) => &row.declared,
        }
    }

    /// The checked literal for a newly present object.
    pub fn initial(self) -> &'a Value {
        match self.0 {
            Row::Source(row) => row.initial(),
            Row::Package(row) => &row.initial,
        }
    }

    /// The update for the resolved model transition's operation, if declared.
    ///
    /// # Errors
    /// Refuses an operation key without its canonical spelling.
    pub fn update(self, operation: &str) -> Result<Option<HistoryUpdate<'a>>, CatalogCode> {
        match self.0 {
            Row::Source(row) => {
                matching_update(row.updates().iter().map(Update::Source), operation)
            }
            Row::Package(row) => {
                matching_update(row.updates.iter().map(Update::Package), operation)
            }
        }
        .map(|update| update.map(HistoryUpdate))
    }
}

fn matching_update<'a>(
    updates: impl Iterator<Item = Update<'a>>,
    operation: &str,
) -> Result<Option<Update<'a>>, CatalogCode> {
    for update in updates {
        let text =
            operation_identity_text(update.operation()).map_err(|stop| stop.catalog_code())?;
        if text == operation {
            return Ok(Some(update));
        }
    }
    Ok(None)
}

/// The authentic update of one history row for one concrete operation.
#[derive(Clone, Copy)]
pub struct HistoryUpdate<'a>(Update<'a>);

#[derive(Clone, Copy)]
enum Update<'a> {
    Source(&'a CheckedHistoryUpdate),
    Package(&'a PackageHistoryUpdate<'a>),
}

impl<'a> Update<'a> {
    fn operation(self) -> &'a DeclarationKey {
        match self {
            Self::Source(update) => update.operation(),
            Self::Package(update) => &update.operation,
        }
    }
}

impl<'a> HistoryUpdate<'a> {
    /// The declarations that identify the updating operation.
    pub fn operation(self) -> &'a DeclarationKey {
        self.0.operation()
    }

    /// Read the update through the model system's checked expression evaluator.
    ///
    /// # Errors
    /// Returns the evaluator's invariant or expansion refusal.
    pub fn read(
        self,
        system: &ModelSystem<'_>,
        states: (&StateObservation, &StateObservation),
        bindings: &[Value],
        ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<RowReading, ExpansionFailure> {
        match self.0 {
            Update::Source(update) => {
                let mut owned = Vec::new();
                owned.try_reserve_exact(bindings.len()).map_err(|_| {
                    ExpansionFailure::allocation(
                        bindings.len().saturating_mul(std::mem::size_of::<Value>()),
                    )
                })?;
                for binding in bindings {
                    owned.push(binding.checked_copy(ctx.bounds(), ctx.builder())?);
                }
                system.read_history_update(update.expression(), states, owned, ctx)
            }
            Update::Package(update) => system.read_package_history_update(
                update.expression.world,
                &update.expression.projection,
                states,
                bindings,
                &update.input_slots,
                ctx,
            ),
        }
    }
}
