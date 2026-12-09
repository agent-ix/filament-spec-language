// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: generated operation-contract claims owned by package forms.

use std::collections::BTreeSet;

use filament_contract_model::{CapabilityKind, CheckedNodeId, CheckedOccurrenceRole, CheckedTerm};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{ModelRelationDescriptor, PackageModelInput};
use fsl_package::{AnalysisView, BarePackage, PackageModelRelationForm};
use fsl_replay::contract_check::{
    ContractClaim, ContractForm, ContractOperationIdentity, ContractSelection,
    ContractSimulationInput, ContractSubject,
};
use fsl_replay::{OpenArgumentRows, PackageRefinement, RefinementRead, RefinementWorld};

mod fact;
mod simulation;

pub use fact::OperationContractFact;

use fsl_route::request::ExtentClassification;
use fsl_semantics::model::observation::DocumentRef;
use fsl_semantics::model::operation::OperationLookup;
use ix_trace_rs::implements;
use simulation::{simulation_facts, SimulationFacts};

/// The generated relation code claim, selected from admitted owner facts.
pub(super) enum PackageOperationContractInput<'a> {
    Relation {
        claim: Result<ContractClaim, ContractSelection>,
        relation: Box<ModelRelationDescriptor>,
        form: Box<PackageModelRelationForm>,
        extent: ExtentClassification,
    },
    NotStepSimulatable(ContractClaim),
    Simulation {
        claim: Result<ContractClaim, ContractSelection>,
        simulation: Box<dyn ContractSimulationInput + 'a>,
        extent: ExtentClassification,
    },
}

pub(crate) struct PackageSimulationInput<'r, 'p> {
    refinement: PackageRefinement<'r>,
    facts: SimulationFacts,
    input: &'r PackageModelInput<'p>,
    abstract_initial: Vec<DocumentRef>,
}

impl ContractSimulationInput for PackageSimulationInput<'_, '_> {
    #[implements("FR-940-AC-54")]
    fn refinement(&self) -> &dyn RefinementRead {
        &self.refinement
    }

    #[implements("FR-940-AC-54")]
    fn proof_eligible(&self) -> bool {
        true
    }

    #[implements("FR-940-AC-54")]
    fn operation(&self, row: usize) -> Option<ContractOperationIdentity> {
        self.facts.operations.get(row).cloned()
    }

    #[implements("FR-940-AC-54")]
    fn world(&self) -> &dyn RefinementWorld {
        self.input
    }

    #[implements("FR-940-AC-54")]
    fn abstract_initial(&self) -> &[DocumentRef] {
        &self.abstract_initial
    }

    #[implements("FR-940-AC-54")]
    fn typed_value_json(&self, value: &filament_exact::Value) -> Option<serde_json::Value> {
        let input = self.input.input();
        fsl_eval::simulation::model::typed_value_json(
            value,
            input.types,
            input.variant_types,
            input.enums,
        )
    }
}

impl<'a> PackageOperationContractInput<'a> {
    /// Build a relation claim from its package-owned body, operations and bindings.
    #[implements("FR-940-AC-53")]
    pub(super) fn relation(
        package: &BarePackage<'_>,
        form: &PackageModelRelationForm,
        relation: ModelRelationDescriptor,
        claim: OccurrenceKey,
        input: &PackageModelInput<'_>,
        position_limit: u64,
    ) -> Result<Self, OperationContractFact> {
        if !std::ptr::eq(input.package(), package) {
            return Err(OperationContractFact::RelationModelInputOwner);
        }
        let bindings = package
            .abstraction_bindings()
            .map_err(|_| OperationContractFact::AbstractionBindings)?;
        if form.occurrence() != relation.occurrence()
            || !form
                .body()
                .executions
                .iter()
                .map(|execution| execution.variable.as_ref())
                .eq(relation.executions().iter().map(|(name, _)| name.as_str()))
        {
            return Err(OperationContractFact::RelationExecutionOrder);
        }
        let body = form.body();
        let mut clauses = BTreeSet::new();
        let mut invariant_clauses = BTreeSet::new();
        for execution in &body.executions {
            clauses.extend(execution.preconditions.iter().cloned());
            clauses.extend(execution.postconditions.iter().cloned());
        }
        for (_, clause_invariants) in &body.invariants {
            clauses.extend(clause_invariants.iter().cloned());
            invariant_clauses.extend(clause_invariants.iter().cloned());
        }
        let mut execution_anchors = BTreeSet::new();
        for execution in &body.executions {
            execution_anchors.insert(execution.operation.clone());
        }
        for clause in &clauses {
            let owned: Vec<_> = std::iter::once(package)
                .chain(package.dependency_views())
                .flat_map(|owner| {
                    owner
                        .package()
                        .requirement_items()
                        .iter()
                        .filter(|row| {
                            row.kind == CapabilityKind::OperationContract && &row.claim == clause
                        })
                        .map(move |row| (owner, row))
                })
                .collect();
            if owned.is_empty() {
                return Err(OperationContractFact::SourceOwnedOperationContractRecord);
            }
            for (owner, row) in owned {
                let Some((record, _)) =
                    super::super::package_value::operation_contract_record(owner, row)
                else {
                    return Err(OperationContractFact::SourceOwnedOperationContractRecord);
                };
                if record.invariant != invariant_clauses.contains(clause)
                    || (!record.invariant
                        && !record
                            .operation
                            .as_ref()
                            .is_some_and(|operation| execution_anchors.contains(operation)))
                {
                    return Err(OperationContractFact::EffectiveOperationContractOwner);
                }
            }
        }
        let all_executions_bound = body.executions.iter().all(|execution| {
            let Some(operation) = package
                .package()
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| node.node_id == execution.operation)
            else {
                return false;
            };
            let CheckedTerm::OperationAnchorBody(anchor) = &operation.body else {
                return false;
            };
            let Some((context, name)) = operation_identity(&anchor.members) else {
                return false;
            };
            execution.implementation.is_some() && bindings.binds_frame(context, name)
        });
        let extent = if all_executions_bound {
            relation_operation_contract_extent(&relation, input, position_limit)?
        } else {
            ExtentClassification::Bounded
        };
        Ok(Self::Relation {
            claim: package_step_relation_claim(claim, all_executions_bound),
            relation: Box::new(relation),
            form: Box::new(form.clone()),
            extent,
        })
    }

    #[implements("FR-940-AC-53")]
    #[implements("FR-940-AC-54")]
    #[implements("FR-940-AC-55")]
    pub(super) fn into_parts(
        self,
    ) -> (
        Result<ContractClaim, ContractSelection>,
        Option<Box<dyn ContractSimulationInput + 'a>>,
    ) {
        match self {
            Self::Relation {
                claim,
                relation,
                form,
                ..
            } => {
                debug_assert_eq!(form.occurrence(), relation.occurrence());
                (claim, None)
            }
            Self::NotStepSimulatable(claim) => (Ok(claim), None),
            Self::Simulation {
                claim, simulation, ..
            } => (claim, Some(simulation)),
        }
    }

    #[implements("FR-940-AC-54")]
    #[implements("FR-940-AC-53")]
    pub(super) fn extent(&self) -> Option<ExtentClassification> {
        match self {
            Self::Simulation { extent, .. } | Self::Relation { extent, .. } => Some(*extent),
            Self::NotStepSimulatable(_) => None,
        }
    }

    #[implements("FR-940-AC-55")]
    pub(super) fn not_step_simulatable(claim: OccurrenceKey) -> Self {
        Self::NotStepSimulatable(not_step_simulable_claim(claim))
    }

    #[implements("FR-940-AC-54")]
    pub(super) fn simulation(
        package: &'a BarePackage<'_>,
        input: &'a PackageModelInput<'_>,
        declaration: &CheckedNodeId,
        occurrence: OccurrenceKey,
        abstract_initial: Vec<DocumentRef>,
        position_limit: u64,
    ) -> Result<Self, OperationContractFact> {
        if fsl_package::occurrence_role(occurrence.origin().role().as_str())
            != Some(filament_contract_model::CheckedOccurrenceRole::Generated)
            || package.node_key(declaration).as_ref() != Some(occurrence.node())
        {
            return Err(OperationContractFact::GeneratedRefinementOccurrenceIdentity);
        }
        if !std::ptr::eq(input.package(), package) {
            return Err(OperationContractFact::RefinementModelInputOwner);
        }
        let view = package
            .operation_contract_refinement_view(declaration)
            .map_err(|_| OperationContractFact::AdmittedRefinementView)?;
        let refinement = crate::model_check::refinement_kernel::read_package_refinement(
            view,
            package,
            input,
            OpenArgumentRows::Admit,
        )
        .map_err(|_| OperationContractFact::AdmittedPackageRefinement)?;
        let facts = simulation_facts(view, input, &refinement, position_limit)?;
        let ordinal = usize::try_from(occurrence.origin().ordinal())
            .map_err(|_| OperationContractFact::GeneratedRefinementOrdinal)?;
        if ordinal > crate::model_check::refinement_kernel::step_mappings(&refinement).count() {
            return Err(OperationContractFact::GeneratedRefinementOrdinalIsOutsideItsStepFamily);
        }
        let extent = facts
            .extents
            .get(ordinal)
            .ok_or(OperationContractFact::GeneratedRefinementExtent)?;
        let extent = ExtentClassification::of(extent);
        let claim = package_simulation_claim(occurrence);
        let simulation: Box<dyn ContractSimulationInput + 'a> = Box::new(PackageSimulationInput {
            refinement,
            facts,
            input,
            abstract_initial,
        });
        Ok(Self::Simulation {
            claim,
            simulation,
            extent,
        })
    }
}

/// Classify the relation code claim's receiver and argument roots from the
/// admitted operation signatures, in relation execution order.
#[implements("FR-940-AC-53")]
fn relation_operation_contract_extent(
    relation: &ModelRelationDescriptor,
    input: &PackageModelInput<'_>,
    position_limit: u64,
) -> Result<ExtentClassification, OperationContractFact> {
    let model_input = input.input();
    let model = input.refinement_model();
    let mut roots = Vec::new();
    for (_, operation_key) in relation.executions() {
        let selected_type = model
            .type_identity(&operation_key.declaring)
            .ok_or(OperationContractFact::RelationOperationDeclaringType)?;
        let OperationLookup::Declared {
            operation,
            ..
        } = model_input.operations.resolve(
            model_input.types,
            selected_type,
            operation_key.operation.as_str(),
        )
        else {
            return Err(OperationContractFact::RelationOperationSignature);
        };
        roots.extend(
            operation
                .parameters()
                .iter()
                .map(|(_, value_type)| value_type.clone()),
        );
    }
    let root_refs: Vec<_> = roots.iter().collect();
    let domains =
        fsl_semantics::family::classify_domains(&root_refs, model_input.types, position_limit)
            .map_err(|_| OperationContractFact::RelationOperationContractExtent)?;
    if domains.is_empty() {
        Ok(ExtentClassification::Bounded)
    } else {
        Ok(ExtentClassification::Unbounded {
            finite_bound_available: domains.values().all(|kind| kind.finite_kind().is_some()),
        })
    }
}

#[implements("FR-940-AC-53")]
fn operation_identity(members: &[CheckedTerm; 3]) -> Option<(&CheckedNodeId, &str)> {
    let CheckedTerm::Binding { value: context, .. } = &members[0] else {
        return None;
    };
    let CheckedTerm::Reference { target: context } = context.as_ref() else {
        return None;
    };
    let CheckedTerm::Binding {
        value: operation, ..
    } = &members[1]
    else {
        return None;
    };
    let CheckedTerm::Literal { value, .. } = operation.as_ref() else {
        return None;
    };
    Some((context, value.as_str()?))
}

/// The admitted package simulation claim of a generated owner occurrence.
/// Ordinal zero owns the initial rule; later ordinals name step rows in
/// declaration order.
#[implements("FR-940-AC-54")]
fn package_simulation_claim(claim: OccurrenceKey) -> Result<ContractClaim, ContractSelection> {
    if fsl_package::occurrence_role(claim.origin().role().as_str())
        != Some(CheckedOccurrenceRole::Generated)
    {
        return Err(ContractSelection::NoForm);
    }
    let ordinal =
        usize::try_from(claim.origin().ordinal()).map_err(|_| ContractSelection::NoForm)?;
    Ok(ContractClaim {
        claim,
        form: ContractForm::Simulation,
        target: ContractSubject::Simulation {
            row: ordinal.checked_sub(1),
        },
        bound: false,
    })
}

/// The declaration-owned selection for a refinement that cannot produce
/// simulation proof obligations.
#[implements("FR-940-AC-55")]
fn not_step_simulable_claim(claim: OccurrenceKey) -> ContractClaim {
    ContractClaim {
        claim,
        form: ContractForm::Simulation,
        target: ContractSubject::NotStepSimulable,
        bound: false,
    }
}

/// The generated operation-contract claim of a relation whose admitted
/// package bindings cover every execution and referenced model element.
#[implements("FR-940-AC-53")]
fn package_step_relation_claim(
    claim: OccurrenceKey,
    bound: bool,
) -> Result<ContractClaim, ContractSelection> {
    if fsl_package::occurrence_role(claim.origin().role().as_str())
        != Some(CheckedOccurrenceRole::Claim)
        || !bound
    {
        return Err(ContractSelection::NoForm);
    }
    Ok(ContractClaim {
        claim,
        form: ContractForm::StepRelation,
        target: ContractSubject::StepRelation,
        bound,
    })
}

/// The FR-146 extent of each generated occurrence of `view`'s refinement:
/// the initial-state rule, then one per step row.
///
/// # Errors
/// Names the admitted fact that is unavailable.
#[cfg(feature = "test-support")]
#[implements("FR-940-AC-54")]
pub fn simulation_extents(
    view: fsl_package::RefinementView<'_>,
    input: &PackageModelInput<'_>,
    refinement: &PackageRefinement<'_>,
    position_limit: u64,
) -> Result<Vec<fsl_semantics::family::ClaimExtent>, OperationContractFact> {
    simulation_facts(view, input, refinement, position_limit).map(|facts| facts.extents)
}
