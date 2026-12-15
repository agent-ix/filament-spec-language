// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admit the original history operands once for producer and replay consumers.

use super::vocabulary::{
    Expression, PackageHistory, PackageHistoryUpdate, PackageRefinementRefusal,
};
use filament_checked::model::operation::{OperationLookup, OperationTable};
use filament_contract_model::RefinementHistory;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;
use fsl_package_read::refinement_view::{RefinementProjector, RefinementView};
use fsl_package_read::BarePackage;
use ix_trace_rs::implements;

/// History and object expressions read in one invocation of the admitted walker.
pub struct PreparedPackageHistory<'a> {
    /// The type and field ordered execution rows.
    pub histories: Vec<PackageHistory<'a>>,
    /// Object projections in the admitted object and field table order.
    pub fields: Vec<ReaderProtocolProjection>,
}

/// Read the history fields and their containing object's mapping expressions.
/// Shared structural expressions are projected at their selected row owner.
///
/// # Errors
/// Retains unsupported facts and the original native traversal stop.
#[implements("FR-142-AC-4", "FR-149-AC-11")]
pub fn prepare_package_history<'a>(
    view: RefinementView<'a>,
    package: &BarePackage<'_>,
    input: &'a PackageModelInput<'_>,
) -> Result<PreparedPackageHistory<'a>, PackageRefinementRefusal> {
    if view.histories().is_empty() {
        return Ok(PreparedPackageHistory {
            histories: Vec::new(),
            fields: Vec::new(),
        });
    }
    let world = input.refinement_world();
    input.with_refinement_history_preparation(|graph, operations, preparation| {
        package.read_refinement_rows(view, graph, world, preparation, |reader| {
            let mut histories = Vec::new();
            for row in view.histories() {
                let history = history_row(view.name(), row, reader, operations, input)?;
                reader.push(&mut histories, history)?;
            }
            reader.work(histories.len())?;
            histories.sort_unstable_by(|left, right| {
                use fsl_semantics::check::history_row_order_key as order;
                order(&left.object_type, left.field).cmp(&order(&right.object_type, right.field))
            });
            let mut fields = Vec::new();
            for row in view.objects() {
                let (concrete, receiver) = reader.object(&row.concrete_type)?;
                for field in &row.fields {
                    let owner = reader.owner(format_args!(
                        "refinement {} object {:?} from {}::{} field {}",
                        view.name(),
                        row.abstract_type,
                        concrete.package,
                        concrete.node,
                        field.name,
                    ))?;
                    let (projection, _) =
                        reader.project(&field.expression, &receiver, &[], owner)?;
                    reader.push(&mut fields, projection)?;
                }
            }
            Ok(PreparedPackageHistory { histories, fields })
        })
    })
}

#[implements("FR-142-AC-4", "FR-149-AC-11")]
fn history_row<'a>(
    refinement: &str,
    row: &'a RefinementHistory,
    reader: &RefinementProjector<'_>,
    operations: &OperationTable,
    input: &'a PackageModelInput<'_>,
) -> Result<PackageHistory<'a>, PackageRefinementRefusal> {
    let (object_type, receiver) = reader.object(&row.concrete_type)?;
    let (declared, initial) = reader.initial(row)?;
    let world = input.refinement_world();
    let model = input.refinement_model();
    let fact = || PackageRefinementRefusal::Unsupported("history operation declaration");
    let mut updates = Vec::new();
    for update in &row.updates {
        let (owner, name) = reader.operation(&update.operation)?;
        let (declaring_key, declaring_id) = reader.object(owner)?;
        let OperationLookup::Declared {
            declaring,
            operation,
        } = operations.resolve(world.types(), reader.copy_effective(&receiver)?, name)
        else {
            return Err(fact());
        };
        if declaring != declaring_id {
            return Err(fact());
        }
        for view in &model.views {
            reader.work(view.view.domain_package().records.len())?;
        }
        let record = model
            .operation_declaration(&declaring_key, name)
            .ok_or_else(fact)?;
        let owner = reader.owner(format_args!(
            "refinement {refinement} history {}::{}.{} on {}::{}",
            object_type.package, object_type.node, row.name, record.key.package, record.key.node,
        ))?;
        let (projection, input_slots) =
            reader.project(&update.expression, &receiver, operation.parameters(), owner)?;
        reader.push(
            &mut updates,
            PackageHistoryUpdate {
                operation: reader.copy_declaration(&record.key)?,
                expression: Expression { world, projection },
                input_slots,
            },
        )?;
    }
    Ok(PackageHistory {
        object_type,
        field: &row.name,
        declared,
        initial,
        updates,
    })
}
