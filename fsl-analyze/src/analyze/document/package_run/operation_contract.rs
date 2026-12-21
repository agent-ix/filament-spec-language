// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: generated operation-contract claims owned by package forms.

use filament_checked::model::operation::OperationLookup;
use std::collections::BTreeSet;

pub(crate) use crate::analyze::package_input::{
    OperationContractFact, PackageInputError, PackageSimulationInput,
};
use filament_contract_model::{CapabilityKind, CheckedNodeId, CheckedOccurrenceRole, CheckedTerm};
use filament_exact::Stop;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelRelationDescriptor, PackageModelInput};
use fsl_package::{AnalysisView, BarePackage, PackageModelRelationForm};
use fsl_replay::contract_check::{ContractClaim, ContractForm, ContractSelection, ContractSubject};

#[cfg(feature = "test-support")]
use fsl_replay_base::refinement::package::vocabulary::PackageRefinement;
use fsl_route::request::ExtentClassification;
use fsl_semantics::model::observation::DocumentRef;

use ix_trace_rs::implements;

/// Failure while reading generated simulation extents through the test-support API.
///
/// The package-input details remain internal while callers can retain the
/// original error as a source and display its diagnostic.
#[cfg(feature = "test-support")]
#[derive(Debug, thiserror::Error)]
#[error(transparent)]
pub struct SimulationExtentsError(#[from] PackageInputError);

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
        simulation: Box<PackageSimulationInput<'a, 'a>>,
        extent: ExtentClassification,
    },
}

impl<'a> PackageOperationContractInput<'a> {
    /// Build a relation claim from its package-owned body, operations and
    /// bindings. The outer error is a stop of the identity reads under
    /// `exec`; the inner one names the admitted fact that is unavailable.
    #[implements("FR-940-AC-53")]
    pub(super) fn relation(
        package: &BarePackage<'_>,
        form: &PackageModelRelationForm,
        relation: ModelRelationDescriptor,
        claim: OccurrenceKey,
        input: &PackageModelInput<'_>,
        position_limit: u64,
        exec: &EvalContext<'_>,
    ) -> Result<Result<Self, OperationContractFact>, Stop> {
        if !std::ptr::eq(input.package(), package) {
            return Ok(Err(OperationContractFact::RelationModelInputOwner));
        }
        let Ok(bindings) = package.abstraction_bindings() else {
            return Ok(Err(OperationContractFact::AbstractionBindings));
        };
        if form.occurrence() != relation.occurrence()
            || !form
                .body()
                .executions
                .iter()
                .map(|execution| execution.variable.as_ref())
                .eq(relation.executions().iter().map(|(name, _)| name.as_str()))
        {
            return Ok(Err(OperationContractFact::RelationExecutionOrder));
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
                return Ok(Err(
                    OperationContractFact::SourceOwnedOperationContractRecord,
                ));
            }
            for (owner, row) in owned {
                let Some((record, _)) = super::super::package_value::operation_contract_record(
                    owner,
                    row,
                    exec.bounds(),
                    exec.builder(),
                )?
                else {
                    return Ok(Err(
                        OperationContractFact::SourceOwnedOperationContractRecord,
                    ));
                };
                if record.invariant != invariant_clauses.contains(clause)
                    || (!record.invariant
                        && !record
                            .operation
                            .as_ref()
                            .is_some_and(|operation| execution_anchors.contains(operation)))
                {
                    return Ok(Err(OperationContractFact::EffectiveOperationContractOwner));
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
            match relation_operation_contract_extent(&relation, input, position_limit, exec)? {
                Ok(extent) => extent,
                Err(fact) => return Ok(Err(fact)),
            }
        } else {
            ExtentClassification::Bounded
        };
        Ok(Ok(Self::Relation {
            claim: package_step_relation_claim(claim, all_executions_bound),
            relation: Box::new(relation),
            form: Box::new(form.clone()),
            extent,
        }))
    }

    #[implements("FR-940-AC-53")]
    #[implements("FR-940-AC-54")]
    #[implements("FR-940-AC-55")]
    pub(super) fn into_parts(
        self,
    ) -> (
        Result<ContractClaim, ContractSelection>,
        Option<Box<PackageSimulationInput<'a, 'a>>>,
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
        exec: &EvalContext<'_>,
    ) -> Result<Result<Self, OperationContractFact>, Stop> {
        let simulation = PackageSimulationInput::from_package(
            package,
            input,
            declaration,
            &occurrence,
            abstract_initial,
            position_limit,
            exec.bounds(),
            exec.builder(),
        );
        let simulation = match simulation {
            Ok(simulation) => simulation,
            Err(PackageInputError::Fact(fact)) => return Ok(Err(fact)),
            Err(PackageInputError::Stopped(stop)) => return Err(stop),
        };
        let extent = ExtentClassification::of(simulation.extent());
        let claim = package_simulation_claim(occurrence);
        Ok(Ok(Self::Simulation {
            claim,
            simulation: Box::new(simulation),
            extent,
        }))
    }
}

/// Classify the relation code claim's receiver and argument roots from the
/// admitted operation signatures, in relation execution order. A stop of the
/// classification under `exec` is the outer error.
#[implements("FR-940-AC-53")]
fn relation_operation_contract_extent(
    relation: &ModelRelationDescriptor,
    input: &PackageModelInput<'_>,
    position_limit: u64,
    exec: &EvalContext<'_>,
) -> Result<Result<ExtentClassification, OperationContractFact>, Stop> {
    let model_input = input.input();
    let model = input.refinement_model();
    let mut roots = Vec::new();
    for (_, operation_key) in relation.executions() {
        let Some(selected_type) = model.type_identity(&operation_key.declaring) else {
            return Ok(Err(OperationContractFact::RelationOperationDeclaringType));
        };
        let OperationLookup::Declared { operation, .. } = model_input.operations.resolve(
            model_input.types,
            selected_type,
            operation_key.operation.as_str(),
            exec.bounds(),
            exec.builder(),
        )?
        else {
            return Ok(Err(OperationContractFact::RelationOperationSignature));
        };
        roots.extend(
            operation
                .parameters()
                .iter()
                .map(|(_, value_type)| value_type.clone()),
        );
    }
    let root_refs: Vec<_> = roots.iter().copied().collect();
    let domains = match fsl_semantics::family::classify_domains(
        &root_refs,
        model_input.types,
        position_limit,
        exec.bounds(),
        exec.builder(),
    ) {
        Ok(domains) => domains,
        Err(_) => return Ok(Err(OperationContractFact::RelationOperationContractExtent)),
    };
    if domains.is_empty() {
        Ok(Ok(ExtentClassification::Bounded))
    } else {
        Ok(Ok(ExtentClassification::Unbounded {
            finite_bound_available: domains.values().all(|kind| kind.finite_kind().is_some()),
        }))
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
    if claim.origin().role().as_str() != CheckedOccurrenceRole::Generated.as_wire() {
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
    if claim.origin().role().as_str() != CheckedOccurrenceRole::Claim.as_wire() || !bound {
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
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<fsl_semantics::family::ClaimExtent>, SimulationExtentsError> {
    crate::analyze::package_input::simulation_extents(
        view,
        input,
        refinement,
        position_limit,
        bounds,
        storage,
    )
    .map_err(SimulationExtentsError::from)
}
