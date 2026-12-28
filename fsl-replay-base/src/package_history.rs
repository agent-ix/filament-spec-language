// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer preparation of the history rows consumed by contract execution.
//! Keep operation selection independent from the replay reader. Both walks
//! charge the package projector in declaration order, including failed lookups.

use crate::refinement::package::vocabulary::{
    Expression, PackageHistory, PackageHistoryUpdate, PackageRefinementRefusal,
};
use crate::refinement::package::PreparedPackageHistory;
use filament_checked::model::operation::{OperationDeclaration, OperationTable};
use filament_exact::EffectiveId;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package_read::input_preparation::InputPreparationFailure;
use fsl_package_read::refinement_view::{RefinementProjector, RefinementView};
use fsl_package_read::BarePackage;
use ix_trace_rs::implements;
use std::cmp::Ordering;

/// Project original expressions into the producer's invocation frames.
///
/// # Errors
/// Propagates the first refused package read, charge or operation selection.
#[implements("FR-142-AC-4", "FR-149-AC-11")]
pub fn prepare_package_history<'a>(
    view: RefinementView<'a>,
    package: &BarePackage<'_>,
    input: &'a PackageModelInput<'_>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<PreparedPackageHistory<'a>, PackageRefinementRefusal> {
    let mut histories = Vec::new();
    let mut fields = Vec::new();
    if view.histories().is_empty() {
        return Ok(PreparedPackageHistory {
            histories,
            fields,
            steps: Vec::new(),
        });
    }
    let world = input.refinement_world();
    let model = input.refinement_model();
    let name = view.name();
    input.with_refinement_history_preparation(bounds, storage, |graph, operations, preparation| {
        let ((), steps) =
            package.read_refinement_rows(view, graph, world, preparation, |reader| {
                let missing =
                    || PackageRefinementRefusal::Unsupported("history operation declaration");
                for history in view.histories() {
                    let (object_type, receiver) = reader.object(&history.concrete_type)?;
                    let (declared, initial) = reader.initial(history)?;
                    let mut updates = Vec::new();
                    for update in &history.updates {
                        let (owner, method) = reader.operation(&update.operation)?;
                        let (key, anchor) = reader.object(owner)?;
                        let types = world.types();
                        let conforms = |sub: &EffectiveId, sup: &EffectiveId| {
                            types.conforms(sub, sup, bounds, storage).map_err(stopped)
                        };
                        if !conforms(&receiver, &anchor)? {
                            return Err(missing());
                        }
                        let declaration =
                            lookup(reader, operations, &anchor, method)?.ok_or_else(missing)?;
                        // Reject an inherited anchor shadowed on the receiver, or
                        // an incomparable competing declaration of this method.
                        for ty in types.object_types() {
                            reader.work(1)?;
                            let other = ty.key_ref();
                            if !conforms(&receiver, other)? || conforms(&anchor, other)? {
                                continue;
                            }
                            if lookup(reader, operations, other, method)?.is_some() {
                                return Err(missing());
                            }
                        }
                        for unit in &model.views {
                            reader.work(unit.view.domain_package().records.len())?;
                        }
                        let record = model
                            .operation_declaration(&key, method)
                            .ok_or_else(missing)?;
                        let owner = reader.owner(format_args!(
                            "refinement {name} history {}::{}.{} on {}::{}",
                            object_type.package,
                            object_type.node,
                            history.name,
                            record.key.package,
                            record.key.node,
                        ))?;
                        let (projection, input_slots) = reader.project(
                            &update.expression,
                            &receiver,
                            declaration.parameters(),
                            owner,
                        )?;
                        reader.push(
                            &mut updates,
                            PackageHistoryUpdate {
                                operation: reader.copy_declaration(&record.key)?,
                                expression: Expression { world, projection },
                                input_slots,
                            },
                        )?;
                    }
                    reader.push(
                        &mut histories,
                        PackageHistory {
                            object_type,
                            field: &history.name,
                            declared,
                            initial,
                            updates,
                        },
                    )?;
                }
                order_histories(&mut histories, reader)?;
                for object in view.objects() {
                    let (key, receiver) = reader.object(&object.concrete_type)?;
                    for field in &object.fields {
                        let owner = reader.owner(format_args!(
                            "refinement {name} object {:?} from {}::{} field {}",
                            object.abstract_type, key.package, key.node, field.name,
                        ))?;
                        let (projection, _) =
                            reader.project(&field.expression, &receiver, &[], owner)?;
                        reader.push(&mut fields, projection)?;
                    }
                }
                Ok::<_, PackageRefinementRefusal>(())
            })?;
        Ok(PreparedPackageHistory {
            histories,
            fields,
            steps,
        })
    })
}

fn lookup<'a>(
    reader: &RefinementProjector<'_>,
    table: &'a OperationTable,
    owner: &EffectiveId,
    name: &str,
) -> Result<Option<&'a OperationDeclaration>, PackageRefinementRefusal> {
    reader.work(1)?;
    let owner = reader.copy_effective(owner)?;
    for candidate in table.declared_by(owner) {
        if reader.compare_text(candidate.name(), name)? == Ordering::Equal {
            return Ok(Some(candidate));
        }
    }
    Ok(None)
}

/// Use the in-place heap comparison schedule required by the native ledger.
/// Charge each exchange before touching either admitted row.
fn order_histories(
    rows: &mut [PackageHistory<'_>],
    reader: &RefinementProjector<'_>,
) -> Result<(), PackageRefinementRefusal> {
    let less = |a: &PackageHistory<'_>, b: &PackageHistory<'_>| {
        for (x, y) in [
            (
                a.object_type.package.as_str(),
                b.object_type.package.as_str(),
            ),
            (a.object_type.node.as_str(), b.object_type.node.as_str()),
            (a.field, b.field),
        ] {
            match reader.compare_text(x, y)? {
                Ordering::Equal => continue,
                order => return Ok(order.is_lt()),
            }
        }
        Ok::<_, PackageRefinementRefusal>(false)
    };
    let count = rows.len();
    let build = (0..count / 2).rev().map(|root| (root, count));
    let extract = (1..count).rev().map(|end| (0, end));
    for (mut root, end) in build.chain(extract) {
        if end < count {
            reader.work(1)?;
            rows.swap(0, end);
        }
        while root < end / 2 {
            let mut child = root * 2 + 1;
            if child + 1 < end && less(&rows[child], &rows[child + 1])? {
                child += 1;
            }
            if !less(&rows[root], &rows[child])? {
                break;
            }
            reader.work(1)?;
            rows.swap(root, child);
            root = child;
        }
    }
    Ok(())
}

/// The route's stop during the history walk, carried as the preparation's.
fn stopped(stop: filament_exact::Stop) -> PackageRefinementRefusal {
    PackageRefinementRefusal::Preparation(Box::new(InputPreparationFailure::from(stop)))
}

#[cfg(test)]
mod tests {
    use super::{stopped, PackageRefinementRefusal};
    use filament_exact::{CancelCause, Stop};
    use fsl_package_read::input_preparation::InputPreparationFailure;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-149-AC-10")]
    fn stopped_preserves_preparation_stop() {
        let refusal = stopped(Stop::Cancelled {
            cause: CancelCause::Deadline,
        });
        assert!(matches!(
            refusal,
            PackageRefinementRefusal::Preparation(failure)
                if matches!(*failure, InputPreparationFailure::Stop(Stop::Cancelled { cause: CancelCause::Deadline }))
        ));
    }
}
