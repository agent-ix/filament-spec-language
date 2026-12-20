// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fund the original package projection once, retaining its original refusals.

use super::*;
use ix_trace_rs::implements;

impl PackageModelInput<'_> {
    #[implements("FR-752-AC-26")]
    pub(super) fn prepare_dependency_node_key(
        &self,
        declaring: &BarePackage<'_>,
        declaration: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<NodeKey, PendingPackageForm> {
        use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
        let mut preparation = InputPreparation::new(
            bounds,
            storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "plan-declaration-key",
            },
        );
        let mut owner = None;
        for (index, candidate) in self.package.dependency_views().iter().enumerate() {
            preparation.work(1).map_err(InputPreparationFailure::from)?;
            if std::ptr::eq(candidate, declaring) {
                owner = Some(index);
                break;
            }
        }
        let owner = owner.ok_or(PendingPackageForm::InvalidBinding)?;
        let mut keys = self.dependency_keys.lock().map_err(|original| {
            PendingPackageForm::World(Box::new(
                fsl_package_read::SlotSelectionFailure::Fault(super::poisoned_input_lock(
                    "dependency-keys",
                    original,
                ))
                .into(),
            ))
        })?;
        let mut selected = None;
        for (index, (candidate, _)) in keys.iter().enumerate() {
            preparation.work(1).map_err(InputPreparationFailure::from)?;
            if *candidate == owner {
                selected = Some(index);
                break;
            }
        }
        let selected = match selected {
            Some(index) => index,
            None => {
                preparation
                    .storage(
                        1,
                        std::mem::size_of::<(usize, fsl_package_base::wire_id::WireGraph)>()
                            as u128,
                    )
                    .map_err(InputPreparationFailure::from)?;
                let graph = declaring.package().resolved_graph();
                let graph = fsl_package_base::wire_id::WireGraph::try_with_operand_rows_native(
                    graph.nodes.iter().map(|node| &node.node_id),
                    &graph.operand_rows,
                    &mut preparation,
                )
                .map_err(InputPreparationFailure::from)?;
                keys.try_reserve_exact(1).map_err(|failure| {
                    InputPreparationFailure::Graph(
                        fsl_package_base::wire_id::NativeWireGraphError::Allocation(failure),
                    )
                })?;
                keys.push((owner, graph));
                keys.len() - 1
            }
        };
        keys[selected]
            .1
            .try_key_native(declaration, &mut preparation)
            .map_err(InputPreparationFailure::from)
            .map_err(Into::into)
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-39", "FR-940-AC-76")]
pub(super) fn timed_keys(
    package: &BarePackage<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<fsl_package_base::wire_id::WireGraph, PendingPackageForm> {
    let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
        bounds,
        storage,
        filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "timed-model-input",
        },
    );
    fsl_package_base::wire_id::WireGraph::try_of_admitted_package_native(
        package.package(),
        &mut preparation,
    )
    .map_err(|original| PendingPackageForm::Preparation(Box::new(original.into())))
}

#[implements("FR-940-AC-67", "FR-940-AC-39", "FR-940-AC-76", "FR-254-AC-16")]
pub(super) fn probability_claim_forms(
    package: &BarePackage<'_>,
    timed_nodes: &[fsl_package_read::TimedModelNodes],
    timed_keys: &fsl_package_base::wire_id::WireGraph,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<fsl_semantics::source::PackageProbabilityClaimForm>, PendingPackageForm> {
    let mut claim_forms = Vec::new();
    for row in package.package().claim_names().unwrap_or_default() {
        let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
            bounds,
            storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        preparation
            .work(1)
            .map_err(fsl_package_read::input_preparation::InputPreparationFailure::from)?;
        let kind = package
            .package()
            .node_kind_with_budget(
                &row.declaration,
                &mut preparation,
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "probability-claim-input",
                },
            )
            .map_err(fsl_package_read::input_preparation::InputPreparationFailure::from)?;
        if kind
            != Some(filament_contract_model::CheckedNodeKind::Claim(
                filament_contract_model::ClaimForm::ProbabilisticClaim,
            ))
        {
            continue;
        }
        let node = timed_keys
            .try_key_native(&row.declaration, &mut preparation)
            .map_err(fsl_package_read::input_preparation::InputPreparationFailure::from)?;
        let role = filament_exact::Role::construct("claim".to_owned(), bounds, storage)
            .map_err(fsl_package_read::input_preparation::InputPreparationFailure::from)?;
        let origin =
            filament_exact::Origin::construct(role, row.occurrence.ordinal, bounds, storage)
                .map_err(fsl_package_read::input_preparation::InputPreparationFailure::from)?;
        let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(node, origin);
        match package.probability_claim_form(&occurrence, timed_nodes, timed_keys, &mut preparation)
        {
            Ok(form) => claim_forms.push(form),
            Err(fsl_package_read::ProbabilityReadFailure::Form(
                fsl_package_read::BareClauseRefusal::Pending { .. },
            ))
            | Err(fsl_package_read::ProbabilityReadFailure::Policy(_)) => {}
            Err(fsl_package_read::ProbabilityReadFailure::Form(
                fsl_package_read::BareClauseRefusal::Selection(failure),
            )) => {
                return Err(PendingPackageForm::World(Box::new(failure)));
            }
            Err(fsl_package_read::ProbabilityReadFailure::Preparation(original)) => {
                return Err(PendingPackageForm::Preparation(Box::new(original)));
            }
            Err(fsl_package_read::ProbabilityReadFailure::Form(
                fsl_package_read::BareClauseRefusal::Stopped(stop),
            )) => return Err(stop.into()),
        }
    }
    Ok(claim_forms)
}
