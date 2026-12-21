// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker reconstruction of history operands from admitted rows.

use super::vocabulary::{
    Expression, PackageHistory, PackageHistoryUpdate, PackageRefinementRefusal,
};
use filament_checked::model::operation::{OperationDeclaration, OperationTable};
use filament_contract_model::RefinementHistory;
use filament_exact::EffectiveId;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;
use fsl_package_read::refinement_view::{
    PreparedRefinementStep, RefinementProjector, RefinementView,
};
use fsl_package_read::BarePackage;
use ix_trace_rs::implements;
use std::cmp::Ordering;

/// History, object expressions and step receivers read with one admitted walker.
pub struct PreparedPackageHistory<'a> {
    /// The type and field ordered execution rows.
    pub histories: Vec<PackageHistory<'a>>,
    /// Object projections in the admitted object and field table order.
    pub fields: Vec<ReaderProtocolProjection>,
    /// Original step regions and projected operation receivers in admitted step order.
    pub steps: Vec<PreparedRefinementStep<'a>>,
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
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<PreparedPackageHistory<'a>, PackageRefinementRefusal> {
    if view.histories().is_empty() {
        return Ok(PreparedPackageHistory {
            histories: Vec::new(),
            fields: Vec::new(),
            steps: Vec::new(),
        });
    }
    let world = input.refinement_world();
    input.with_refinement_history_preparation(bounds, storage, |graph, operations, preparation| {
        let ((histories, fields), steps) =
            package.read_refinement_rows(view, graph, world, preparation, |reader| {
                let mut histories = Vec::new();
                for row in view.histories() {
                    let history = history_row(
                        view.name(),
                        row,
                        reader,
                        operations,
                        input,
                        (bounds, storage),
                    )?;
                    reader.push(&mut histories, history)?;
                }
                order_histories(&mut histories, reader)?;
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
                Ok::<_, PackageRefinementRefusal>((histories, fields))
            })?;
        Ok(PreparedPackageHistory {
            histories,
            fields,
            steps,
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
    route: Route<'_>,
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
        let operation = selected_operation(
            reader,
            operations,
            world.types(),
            &receiver,
            &declaring_id,
            name,
            route,
        )?;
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

fn selected_operation<'a>(
    reader: &RefinementProjector<'_>,
    operations: &'a OperationTable,
    types: &TypeEnvironment,
    receiver: &EffectiveId,
    declaring: &EffectiveId,
    name: &str,
    (bounds, storage): Route<'_>,
) -> Result<&'a OperationDeclaration, PackageRefinementRefusal> {
    let refused = || PackageRefinementRefusal::Unsupported("history operation declaration");
    let conforms = |sub: &EffectiveId, sup: &EffectiveId| {
        types.conforms(sub, sup, bounds, storage).map_err(stopped)
    };
    if !conforms(receiver, declaring)? {
        return Err(refused());
    }
    let operation = declared_operation(reader, operations, declaring, name)?.ok_or_else(refused)?;
    // A stored anchor must still be the unique most-derived declaration for
    // the selected receiver. The admitted type environment owns conformance.
    for candidate in types.object_types() {
        reader.work(1)?;
        let candidate = candidate.key_ref();
        if conforms(receiver, candidate)?
            && !conforms(declaring, candidate)?
            && declared_operation(reader, operations, candidate, name)?.is_some()
        {
            return Err(refused());
        }
    }
    Ok(operation)
}

fn declared_operation<'a>(
    reader: &RefinementProjector<'_>,
    operations: &'a OperationTable,
    owner: &EffectiveId,
    name: &str,
) -> Result<Option<&'a OperationDeclaration>, PackageRefinementRefusal> {
    reader.work(1)?;
    for operation in operations.declared_by(reader.copy_effective(owner)?) {
        if reader.compare_text(operation.name(), name)?.is_eq() {
            return Ok(Some(operation));
        }
    }
    Ok(None)
}

/// Heap sorting keeps all work in the already admitted row vector and can
/// return the first denied comparison without running the rest of the sort.
fn order_histories(
    rows: &mut [PackageHistory<'_>],
    reader: &RefinementProjector<'_>,
) -> Result<(), PackageRefinementRefusal> {
    for root in (0..rows.len() / 2).rev() {
        sift(rows, root, reader)?;
    }
    for end in (1..rows.len()).rev() {
        reader.work(1)?;
        rows.swap(0, end);
        sift(&mut rows[..end], 0, reader)?;
    }
    Ok(())
}

fn sift(
    rows: &mut [PackageHistory<'_>],
    mut root: usize,
    reader: &RefinementProjector<'_>,
) -> Result<(), PackageRefinementRefusal> {
    while root < rows.len() / 2 {
        let left = 2 * root + 1;
        let right = left + 1;
        let larger =
            if right < rows.len() && compare_history(&rows[left], &rows[right], reader)?.is_lt() {
                right
            } else {
                left
            };
        if !compare_history(&rows[root], &rows[larger], reader)?.is_lt() {
            break;
        }
        reader.work(1)?;
        rows.swap(root, larger);
        root = larger;
    }
    Ok(())
}

fn compare_history(
    left: &PackageHistory<'_>,
    right: &PackageHistory<'_>,
    reader: &RefinementProjector<'_>,
) -> Result<Ordering, PackageRefinementRefusal> {
    use fsl_semantics::check::history_row_order_key as order;
    let (left_type, left_field) = order(&left.object_type, left.field);
    let (right_type, right_field) = order(&right.object_type, right.field);
    for (left, right) in [
        (left_type.package.as_str(), right_type.package.as_str()),
        (left_type.node.as_str(), right_type.node.as_str()),
        (left_field, right_field),
    ] {
        let order = reader.compare_text(left, right)?;
        if !order.is_eq() {
            return Ok(order);
        }
    }
    Ok(Ordering::Equal)
}

/// The caller's route bounds and storage owner.
type Route<'r> = (
    &'r filament_exact::Bounds,
    &'r filament_exact::StorageBudget,
);

/// The route's stop during the history walk, carried as the preparation's.
fn stopped(stop: filament_exact::Stop) -> PackageRefinementRefusal {
    PackageRefinementRefusal::from(
        fsl_package_read::refinement_view::RefinementRowRefusal::from(
            fsl_package_read::input_preparation::InputPreparationFailure::from(stop),
        ),
    )
}
