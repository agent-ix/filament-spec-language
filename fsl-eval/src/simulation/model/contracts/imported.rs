// SPDX-License-Identifier: AGPL-3.0-or-later
//! The requires group shared by successor enumeration and a supplied-step judgement.

use filament_exact::{NodeKey, Value};
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::observation::{AdmittedValueOrigins, OperationContractObservations};
use ix_trace_rs::implements;

use super::super::diagnostic_frames;
use super::{operation_conjunction, Conjunction, ExpansionFailure, Row, Walk};
use crate::value::OperationClause;

#[implements("FR-940-AC-85", "FR-120-AC-2")]
pub(in super::super) fn requires(
    walk: &Walk<'_, '_, '_>,
    clauses: &[OperationClause<'_>],
    row: &Row,
    args: &[(String, Value)],
    population: Option<&NodeKey>,
    value_origins: AdmittedValueOrigins,
    ordinary: Conjunction,
) -> Result<Conjunction, ExpansionFailure> {
    if clauses.is_empty() {
        return Ok(ordinary);
    }
    let pre = walk.observation.as_ref();
    let observations = if walk.diagnostic_value_constructor.is_some() {
        diagnostic_frames::operation_observations(
            walk,
            (pre, pre),
            &row.reference,
            args,
            None,
            population,
            value_origins,
        )?
    } else {
        OperationContractObservations {
            pre,
            post: pre,
            self_reference: row.reference.clone(),
            self_population: population.cloned().or_else(|| {
                pre.environment
                    .population_node(&PopulationKey::from_declaration(&row.population))
                    .cloned()
            }),
            parameters: {
                let ctx = walk.ctx();
                let mut parameters = Vec::new();
                parameters.try_reserve_exact(args.len()).map_err(|_| {
                    ExpansionFailure::from_stop(filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::Allocation {
                            requested_bytes: args
                                .len()
                                .saturating_mul(size_of::<(String, Value)>()),
                        },
                    ))
                })?;
                for (name, value) in args {
                    parameters.push((
                        name.clone(),
                        value
                            .checked_copy(ctx.bounds(), ctx.builder())
                            .map_err(ExpansionFailure::from_stop)?,
                    ));
                }
                parameters
            },
            value_origins,
            result: None,
        }
    };
    operation_conjunction(walk, clauses, &observations, ordinary)
}
