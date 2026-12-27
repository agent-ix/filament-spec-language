// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-025 MA-5 and TSO-1: the one cell a field location names, read and
//! written in place, for a memory model that keeps a shared location's value
//! apart from the model state.

use ix_trace_rs::implements;

use super::walk::{absent_rows, rows_of, Row};
use super::{ModelSimState, ModelSystem};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::footprint::Location;
use filament_checked::key::DeclarationKey;
use filament_exact::{StorageBox, Value};
use filament_semantic_value::model_transition::ModelTransition;

use super::application::OperationRef;
use super::frames;
use super::walk::{walk_of, CandidateCount};

/// One field of one object of a model state: the population and key that
/// hold the object, and the field's declaration key and name.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Cell {
    /// The population that holds the object.
    pub population: DeclarationKey,
    /// The object's key in it.
    pub key: String,
    /// The field's declaration key.
    pub field: DeclarationKey,
    /// The field's declared name.
    pub name: String,
}

impl ModelSimState {
    /// The value `cell` holds; `None` when the object is absent or leaves
    /// the field absent.
    pub fn cell(&self, cell: &Cell) -> Option<&Value> {
        self.retained_cell(cell).map(|value| &**value)
    }

    /// The retained value `cell` holds, so a copy shares its storage.
    pub(crate) fn retained_cell(&self, cell: &Cell) -> Option<&StorageBox<Value>> {
        self.state()
            .populations
            .get(&cell.population)?
            .get(cell.key.as_str())?
            .fields
            .get(&cell.field)
    }

    /// This state with `cell` holding `value`; an absent object is left
    /// absent, and `None` leaves the field absent.
    #[implements("FR-101-AC-2")]
    #[implements("FR-226-AC-9")]
    pub(crate) fn set_cell(&mut self, cell: &Cell, value: Option<StorageBox<Value>>) {
        self.write_field(&cell.population, &cell.key, &cell.field, value);
    }

    /// Exercise the native in-place write and its origin mask in product tests.
    #[cfg(feature = "test-support")]
    pub fn set_product_test_cell(&mut self, cell: &Cell, value: StorageBox<Value>) {
        self.set_cell(cell, Some(value));
    }
}

impl ModelSystem<'_> {
    /// Every FR-120 transition identity of `operation` at `state`, enabled or
    /// not: the operation on held receivers and absent universe-key receivers,
    /// over every argument vector. EN-1 uses these potential identities to
    /// reserve memory backing, not to classify enabled accesses.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when the state cannot be walked or the identity
    /// set exceeds the candidate bound.
    pub(crate) fn attempt_identities(
        &self,
        state: &ModelSimState,
        operation: &OperationRef<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelTransition>, ExpansionFailure> {
        let mut walk = walk_of(self, state, None, ctx)?;
        let absent = absent_rows(self, state, &walk.ctx())?;
        walk.rows.extend(absent);
        let mut budget = CandidateCount::new(self.limits.max_candidates);
        let mut found = Vec::new();
        for row in &walk.rows {
            let application = self.application_at(row, operation, &walk.ctx())?;
            if let Some(application) = application {
                frames::identities(&walk, row, application, &mut budget, &mut found)?;
            }
        }
        found.sort();
        found.dedup();
        Ok(found)
    }

    /// The cell the field location `location` names at `state`: the object
    /// the state holds, or a universe key could name, with that reference.
    /// `None` for a location that is not one object's field, or whose object
    /// no row names.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when the state cannot be walked.
    pub(crate) fn cell_of(
        &self,
        state: &ModelSimState,
        location: &Location,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Cell>, ExpansionFailure> {
        let Location::Field { object, field } = location else {
            return Ok(None);
        };
        let mut rows: Vec<Row> = rows_of(self, state.state(), ctx)?;
        rows.extend(absent_rows(self, state, ctx)?);
        let Some(row) = rows.into_iter().find(|row| row.reference == *object) else {
            return Ok(None);
        };
        let name = self
            .fields
            .values()
            .flat_map(|fields| fields.iter())
            .find(|declared| declared.key == *field)
            .map(|declared| declared.name.clone());
        Ok(name.map(|name| Cell {
            population: row.population,
            key: row.key,
            field: field.clone(),
            name,
        }))
    }
    /// The original field-cell lookup over caller-funded native rows. Its
    /// present/absent identities come from their original declared populations;
    /// no observation, state or runtime value is rebuilt to locate the cell.
    #[implements("FR-226-AC-13")]
    pub(crate) fn diagnostic_cell_of(
        &self,
        state: &ModelSimState,
        location: &Location,
        construct: &super::walk::DiagnosticValueConstructor<'_>,
    ) -> Result<Option<Cell>, ExpansionFailure> {
        let Location::Field { object, field } = location else {
            return Ok(None);
        };
        // This same-owner helper includes original absent-universe rows and
        // keeps the original present-then-absent lookup order.
        let mut rows = Some(super::walk::diagnostic_rows_with_absent(
            self, state, construct,
        )?);
        super::walk::prepare_diagnostic_metadata(self, construct, &mut |values| {
            let rows = rows.take().ok_or_else(|| {
                super::ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
            })?;
            let mut selected = None;
            for row in rows {
                values
                    .poll()
                    .ok_or_else(|| super::walk::row_failure(values))?;
                if super::walk::row_references_equal(values, &row.reference, object)? {
                    selected = Some(row);
                    break;
                }
            }
            let Some(row) = selected else {
                return Ok(None);
            };
            for declared in self.fields.values().flat_map(|fields| fields.iter()) {
                values
                    .poll()
                    .ok_or_else(|| super::walk::row_failure(values))?;
                // Use original DeclarationKey equality after admitting both
                // actual UTF-8 component scans; no native identity is copied.
                values
                    .poll()
                    .ok_or_else(|| super::walk::row_failure(values))?;
                if declared.key != *field {
                    continue;
                }
                values
                    .storage(256)
                    .ok_or_else(|| super::walk::row_failure(values))?;
                let field = super::walk::row_declaration_copy(values, field)?;
                let name = values
                    .text(&declared.name)
                    .ok_or_else(|| super::walk::row_failure(values))?;
                return Ok(Some(Cell {
                    population: row.population,
                    key: row.key,
                    field,
                    name,
                }));
            }
            Ok(None)
        })
    }
}
