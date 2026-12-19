// SPDX-License-Identifier: AGPL-3.0-or-later
//! One operation invocation layout for checked source and admitted package bodies.

use std::borrow::Borrow;

use filament_checked::key::DeclarationKey;
use filament_checked::model::operation_clause::CheckedOperationClause;
use filament_eval::Evaluation;
use filament_exact::{EffectiveId, Value};
use filament_semantic_value::catalog::InternalFault;
use crate::context::EvalContext;
use filament_semantic_value::location::OperationClauseKind;
use fsl_package_base::CheckedPackage;
use fsl_package_read::{BareImportedOperationClause, BareWorld};
use fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable;
use fsl_semantics::model::object_environment::ReferenceOriginLocus;
use fsl_semantics::model::observation::{Observation, OperationContractObservations};
use ix_trace_rs::implements;

use super::evaluate::reader_source::ReaderNode;
use super::evaluate::World;
use super::{operation_contract_context, Machine, ProtocolReferenceOccurrence, ReferenceOrigins};

/// The declaration and its original evaluator authority travel together.
#[derive(Clone, Copy)]
pub(crate) enum OperationClause<'a> {
    Source(&'a CheckedPackage, &'a CheckedOperationClause),
    Package {
        clause: &'a BareImportedOperationClause,
        world: &'a BareWorld,
        clocks: Option<&'a ClockDeclarationTable>,
    },
}

impl OperationClause<'_> {
    pub(crate) fn operation(&self) -> &DeclarationKey {
        match self {
            Self::Source(_, clause) => clause.operation(),
            Self::Package { clause, .. } => &clause.operation,
        }
    }

    pub(crate) fn declaring(&self) -> &EffectiveId {
        match self {
            Self::Source(_, clause) => clause.declaring(),
            Self::Package { clause, .. } => &clause.declaring,
        }
    }

    pub(crate) fn kind(&self) -> OperationClauseKind {
        match self {
            Self::Source(_, clause) => clause.kind(),
            Self::Package { clause, .. } => clause.kind,
        }
    }

    pub(crate) fn position(&self) -> usize {
        match self {
            Self::Source(_, clause) => clause.position(),
            Self::Package { clause, .. } => clause.position,
        }
    }

    #[implements("FR-940-AC-85")]
    pub(crate) fn evaluate<O: Borrow<Observation>>(
        self,
        observations: &OperationContractObservations<O>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        let (clause, world, clocks) = match self {
            Self::Source(package, clause) => {
                return super::evaluate_operation_contract(package, clause, observations, ctx);
            }
            Self::Package {
                clause,
                world,
                clocks,
            } => (clause, world, clocks),
        };
        let count = clause.clause.parameters().len();
        let (bindings, origins) = bind(observations, count, clause.has_result)?;
        let (current, pre) = operation_contract_context(clause.kind, observations);
        let projection = clause.clause.projection();
        let reads = pre.map(|_| {
            projection
                .pre_read_locations()
                .into_iter()
                .map(|location| {
                    (
                        location,
                        filament_checked::model::observation::Observation::Pre,
                    )
                })
                .collect()
        });
        let machine = Machine::with_world(
            World::Bytes(world),
            current,
            pre,
            reads.as_ref(),
            ctx,
            &[],
        );
        let machine = match clocks {
            Some(table) => machine.with_clock_declarations(table.clone()),
            None => machine,
        };
        machine.with_reference_origins(origins).run(
            ReaderNode::root(projection),
            projection.frame_slots().max(count),
            bindings,
        )
    }
}

/// Authored self, optional result and parameters in invocation slot order.
#[implements("FR-940-AC-85", "FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn bind<O: Borrow<Observation>>(
    observations: &OperationContractObservations<O>,
    count: usize,
    has_result: bool,
) -> Result<(Vec<Value>, Vec<ReferenceOrigins>), InternalFault> {
    let mut bindings = Vec::with_capacity(count);
    let mut origins = Vec::with_capacity(count);
    bindings.push(Value::Reference(observations.self_reference.clone()));
    origins.push(match &observations.self_population {
        Some(population) => ReferenceOrigins::from_occurrences(vec![ProtocolReferenceOccurrence {
            path: Vec::new(),
            population: population.clone(),
        }])
        .with_locus(ReferenceOriginLocus::Receiver),
        None => ReferenceOrigins::default(),
    });
    if has_result {
        let Some(result) = &observations.result else {
            return Err(InternalFault::new(
                "FR-702",
                "ensures-result-binding-is-admitted",
            ));
        };
        bindings.push(result.clone());
        origins.push(observations.value_origins.result.clone());
    }
    for (name, value) in &observations.parameters {
        bindings.push(value.clone());
        origins.push(
            observations
                .value_origins
                .parameters
                .get(name)
                .cloned()
                .unwrap_or_default(),
        );
    }
    if bindings.len() != count {
        return Err(InternalFault::new(
            "FR-702",
            "operation-contract-bindings-match-checked-slots",
        ));
    }
    Ok((bindings, origins))
}
