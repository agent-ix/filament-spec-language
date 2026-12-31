// SPDX-License-Identifier: AGPL-3.0-or-later
//! One operation invocation layout for checked source and admitted package bodies.

use std::borrow::Borrow;

use crate::context::EvalContext;
use filament_checked::key::DeclarationKey;
use filament_checked::model::operation_clause::CheckedOperationClause;
use filament_eval::Evaluation;
use filament_exact::{EffectiveId, Stop, Value};
use filament_semantic_value::catalog::InternalFault;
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
        self.evaluate_with_rows(observations, None, ctx)
    }

    pub(crate) fn evaluate_with_rows<O: Borrow<Observation>>(
        self,
        observations: &OperationContractObservations<O>,
        row_field: Option<&super::RowFieldRead<'_>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        let (clause, world, clocks) = match self {
            Self::Source(package, clause) => {
                return super::evaluate_operation_contract_with_rows(
                    package,
                    clause,
                    observations,
                    row_field,
                    ctx,
                );
            }
            Self::Package {
                clause,
                world,
                clocks,
            } => (clause, world, clocks),
        };
        let count = clause.clause.parameters().len();
        let (bindings, origins) = bind(observations, count, clause.has_result, ctx)?;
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
        let machine =
            Machine::with_world(World::Bytes(world), current, pre, reads.as_ref(), ctx, &[])
                .with_row_field(row_field);
        let machine = match clocks {
            Some(table) => machine.with_clock_declarations(table.clone()),
            None => machine,
        };
        let (machine, bindings) = machine.with_reference_origins(origins).with_entry(bindings);
        machine.run(
            ReaderNode::root(projection),
            projection.frame_slots().max(count),
            bindings,
        )
    }
}

/// The bound values, or the stop a bounded copy reported, and the reference
/// origins of each binding.
pub(super) type Bindings = (Result<Vec<Value>, Stop>, Vec<ReferenceOrigins>);

/// Authored self, optional result and parameters in invocation slot order.
/// The values are bounded copies under `ctx`; a copy that stops is returned
/// as the bindings' stop, for the machine to report at its root.
#[implements("FR-940-AC-85", "FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn bind<O: Borrow<Observation>>(
    observations: &OperationContractObservations<O>,
    count: usize,
    has_result: bool,
    ctx: &EvalContext<'_>,
) -> Result<Bindings, InternalFault> {
    let result = match (has_result, &observations.result) {
        (false, _) => None,
        (true, Some(result)) => Some(result),
        (true, None) => {
            return Err(InternalFault::new(
                "FR-702",
                "ensures-result-binding-is-admitted",
            ));
        }
    };
    if 1 + usize::from(result.is_some()) + observations.parameters.len() != count {
        return Err(InternalFault::new(
            "FR-702",
            "operation-contract-bindings-match-checked-slots",
        ));
    }
    let mut origins = Vec::with_capacity(count);
    origins.push(match &observations.self_population {
        Some(population) => ReferenceOrigins::from_occurrences(vec![ProtocolReferenceOccurrence {
            path: Vec::new(),
            population: population.clone(),
        }])
        .with_locus(ReferenceOriginLocus::Receiver),
        None => ReferenceOrigins::default(),
    });
    if result.is_some() {
        origins.push(observations.value_origins.result.clone());
    }
    for (name, _) in &observations.parameters {
        origins.push(
            observations
                .value_origins
                .parameters
                .get(name)
                .cloned()
                .unwrap_or_default(),
        );
    }
    let bindings = (|| {
        let mut bindings = Vec::new();
        bindings.try_reserve_exact(count).map_err(|_| {
            Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: count.saturating_mul(std::mem::size_of::<Value>()),
            })
        })?;
        bindings.push(Value::Reference(observations.self_reference.clone()));
        let values = result
            .into_iter()
            .chain(observations.parameters.iter().map(|(_, value)| value));
        for value in values {
            bindings.push(value.checked_copy(ctx.bounds())?);
        }
        Ok(bindings)
    })();
    Ok((bindings, origins))
}
