// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: generated operation-contract claims owned by package forms.

use std::collections::BTreeSet;

use filament_contract_model::{
    CapabilityKind, CheckedLiteralValue, CheckedNodeId, CheckedTerm, RequirementRecord,
};
use fsl_eval::simulation::model::ModelRelationDescriptor;
use fsl_foundation::source::provenance::OccurrenceKey;
use fsl_package::{AnalysisView, BarePackage, PackageModelRelationForm};
use fsl_replay::contract_check::{ContractClaim, ContractSelection};
use ix_trace_rs::implements;

/// The generated relation code claim, selected from admitted owner facts.
pub(super) struct PackageOperationContractInput {
    claim: Result<ContractClaim, ContractSelection>,
    relation: ModelRelationDescriptor,
    form: PackageModelRelationForm,
}

impl PackageOperationContractInput {
    /// Build a relation claim from its package-owned body, operations and bindings.
    #[implements("FR-940-AC-53")]
    pub(super) fn relation(
        package: &BarePackage<'_>,
        form: &PackageModelRelationForm,
        relation: ModelRelationDescriptor,
        claim: OccurrenceKey,
    ) -> Result<Self, &'static str> {
        let bindings = package
            .abstraction_bindings()
            .map_err(|_| "abstraction bindings")?;
        if form.occurrence() != relation.occurrence()
            || !form
                .body()
                .executions
                .iter()
                .map(|execution| execution.variable.as_ref())
                .eq(relation.executions().iter().map(|(name, _)| name.as_str()))
        {
            return Err("relation execution order");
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
                return Err("source-owned operation-contract record");
            }
            for (owner, row) in owned {
                let Some((record, _)) =
                    super::super::package_value::operation_contract_record(owner, row)
                else {
                    return Err("source-owned operation-contract record");
                };
                if record.invariant != invariant_clauses.contains(clause)
                    || (!record.invariant
                        && !record
                            .operation
                            .as_ref()
                            .is_some_and(|operation| execution_anchors.contains(operation)))
                {
                    return Err("effective operation-contract owner");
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
        Ok(Self {
            claim: ContractClaim::package_step_relation(claim, all_executions_bound),
            relation,
            form: form.clone(),
        })
    }

    #[implements("FR-940-AC-53")]
    pub(super) fn claim(self) -> Result<ContractClaim, ContractSelection> {
        debug_assert_eq!(self.form.occurrence(), self.relation.occurrence());
        self.claim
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
    let CheckedTerm::Literal {
        value: CheckedLiteralValue::Text(operation) | CheckedLiteralValue::String(operation),
        ..
    } = operation.as_ref()
    else {
        return None;
    };
    Some((context, operation))
}
