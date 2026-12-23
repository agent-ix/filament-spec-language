// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer evaluation of the original source or package mapping row.

use filament_exact::Value;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSystem, RowReading, StateObservation};
use fsl_eval::simulation::ExpansionFailure;
use fsl_replay_base::refinement::read::vocabulary::MappingExpression;
use fsl_replay_base::refinement::read::vocabulary::MappingExpressionView;

/// Read one mapped expression against the supplied concrete model state.
pub fn read_expression(
    expression: &dyn MappingExpression,
    system: &ModelSystem<'_>,
    observed: &StateObservation,
    bindings: Vec<Value>,
    ctx: &mut EvalContext<'_>,
) -> Result<RowReading, ExpansionFailure> {
    match expression.member_view() {
        MappingExpressionView::Source(row) => system.read_row(row, observed, bindings, ctx),
        MappingExpressionView::Package(row) => {
            system.read_package_refinement_row(row.world, &row.projection, observed, bindings, ctx)
        }
    }
}
