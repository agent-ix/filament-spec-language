// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed history rows over the original checked and admitted definitions.

use filament_checked::key::DeclarationKey;
use filament_checked::model::refinement::{CheckedHistoryRow, CheckedHistoryUpdate};
use filament_exact::{Value, ValueType};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::model::{
    operation_identity_text, ModelSystem, RowReading, StateObservation,
};
use fsl_eval::simulation::ExpansionStop;

use crate::refinement::package::vocabulary::{PackageHistory, PackageHistoryUpdate};

/// One history row of a refinement, in its original representation.
#[derive(Clone, Copy)]
pub enum HistoryRow<'a> {
    /// The checked source row.
    Source(&'a CheckedHistoryRow),
    /// The admitted package row.
    Package(&'a PackageHistory<'a>),
}

impl<'a> HistoryRow<'a> {
    /// The concrete type that declares the history field.
    pub fn object_type(self) -> &'a DeclarationKey {
        match self {
            Self::Source(row) => row.object_type(),
            Self::Package(row) => &row.object_type,
        }
    }

    /// The history field's authored name.
    pub fn field(self) -> &'a str {
        match self {
            Self::Source(row) => row.field(),
            Self::Package(row) => row.field,
        }
    }

    /// The declared type whose membership constrains the history value.
    pub fn declared(self) -> &'a ValueType {
        match self {
            Self::Source(row) => row.declared(),
            Self::Package(row) => &row.declared,
        }
    }

    /// The checked literal for a newly present object.
    pub fn initial(self) -> &'a Value {
        match self {
            Self::Source(row) => row.initial(),
            Self::Package(row) => &row.initial,
        }
    }

    /// The update for the resolved model transition's operation, if declared.
    ///
    /// # Errors
    /// Refuses an operation key without its canonical spelling.
    pub fn update(self, operation: &str) -> Result<Option<HistoryUpdate<'a>>, CatalogCode> {
        match self {
            Self::Source(row) => {
                matching_update(row.updates().iter().map(HistoryUpdate::Source), operation)
            }
            Self::Package(row) => {
                matching_update(row.updates.iter().map(HistoryUpdate::Package), operation)
            }
        }
    }
}

fn matching_update<'a>(
    updates: impl Iterator<Item = HistoryUpdate<'a>>,
    operation: &str,
) -> Result<Option<HistoryUpdate<'a>>, CatalogCode> {
    for update in updates {
        let text = operation_identity_text(update.operation()).map_err(|stop| stop.cause)?;
        if text == operation {
            return Ok(Some(update));
        }
    }
    Ok(None)
}

/// The authentic update of one history row for one concrete operation.
#[derive(Clone, Copy)]
pub enum HistoryUpdate<'a> {
    /// The checked source update.
    Source(&'a CheckedHistoryUpdate),
    /// The admitted package update.
    Package(&'a PackageHistoryUpdate<'a>),
}

impl<'a> HistoryUpdate<'a> {
    /// The declarations that identify the updating operation.
    pub fn operation(self) -> &'a DeclarationKey {
        match self {
            Self::Source(update) => update.operation(),
            Self::Package(update) => &update.operation,
        }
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
    ) -> Result<RowReading, ExpansionStop> {
        match self {
            Self::Source(update) => {
                system.read_history_update(update.expression(), states, bindings.to_vec())
            }
            Self::Package(update) => system.read_package_history_update(
                update.expression.world,
                &update.expression.projection,
                states,
                bindings,
                &update.input_slots,
            ),
        }
    }
}
