// SPDX-License-Identifier: AGPL-3.0-or-later
//! Named and occurrence-selected claims use one existing family dispatch.

use super::*;
use ix_trace_rs::implements;

impl<'r, 'a: 'r> ClaimReads<'r, 'a> {
    #[implements("FR-753-AC-9", "FSpec-FR-521-AC-2", "FR-622-AC-3")]
    #[implements("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
    pub(super) fn resolve_named(
        &self,
        selected: Named<'_>,
        cancel: &Cancel,
    ) -> Result<Resolution<Option<Route<'r>>>, PackageRunError> {
        Ok(match selected {
            Named::Clause {
                index,
                name,
                claim,
                selection,
            } => self
                .clause(index, name, &claim, selection)?
                .map(|route| {
                    Some(Route::Clause {
                        subject: route.subject,
                        protocol: route.protocol,
                    })
                })
                .map_settled(|settled| {
                    selection.settlement(settled, Some(Capability::TemporalSatisfaction))
                }),
            Named::StateClause {
                index,
                name,
                declaration,
                ordinal,
                selection,
            } => self
                .state_clause(index, name, &declaration, ordinal, selection)?
                .map(|()| Some(Route::StateClause))
                .map_settled(|settled| {
                    selection.settlement(settled, Some(Capability::OperationContract))
                }),
            Named::Value {
                index,
                name,
                function_name,
                selection,
                claim,
                role,
            } => super::resolution_helpers::value_item(
                self.value(index, name, function_name, selection, claim.as_ref(), role)?,
                self.registry,
            )
            .map(|target| target.map(|target| Route::Value(Box::new(target)))),
            Named::Probability {
                index,
                name,
                declaration,
                ordinal,
                selection,
            } => self
                .probability(index, name, &declaration, ordinal, selection)?
                .map(|()| Some(Route::Probability))
                .map_settled(|settled| {
                    selection.settlement(settled, Some(Capability::ProbabilisticSatisfaction))
                }),
            Named::Hyper {
                index,
                name,
                declaration,
                ordinal,
                selection,
            } => self
                .hyper(index, name, &declaration, ordinal, selection)?
                .map(|subject| Some(Route::Hyper(subject)))
                .map_settled(|settled| {
                    selection.settlement(settled, Some(Capability::TemporalSatisfaction))
                }),
            Named::Refinement {
                index,
                name,
                declaration,
                selection,
            } => self
                .refinement(index, name, &declaration, selection)?
                .map(|subject| Some(Route::Refinement(subject)))
                .map_settled(|settled| {
                    selection.settlement(settled, Some(Capability::TemporalSatisfaction))
                }),
            Named::RefinementOperationContract {
                index,
                name,
                declaration,
                occurrence,
                selection,
            } => self
                .refinement_operation_contract(index, name, &declaration, occurrence, selection)?
                .map(|input| Some(Route::OperationContract(input))),
            Named::Relation {
                index,
                name,
                declaration,
                ordinal,
                selection,
            } => self
                .model_relation(index, name, &declaration, ordinal, selection)?
                .map(|route| {
                    Some(match route {
                        RelationRoute::Temporal(subject) => Route::Relation(subject),
                        RelationRoute::OperationContract(input) => Route::OperationContract(input),
                    })
                })
                .map_settled(|settled| {
                    selection.settlement(settled, Some(Capability::TemporalSatisfaction))
                }),
            Named::StateGraph {
                index,
                name,
                declaration,
                ordinal,
                selection,
            } => self
                .state_graph(index, name, &declaration, ordinal, selection)?
                .map(|subject| Some(Route::StateGraph(subject)))
                .map_settled(|settled| {
                    selection.settlement(settled, Some(Capability::TemporalSatisfaction))
                }),
            Named::Schedule {
                index,
                name,
                declaration,
                ordinal,
                selection,
            } => {
                let input = self.input.ok_or(AnalyzeDocumentError::Fault)?;
                let original = input
                    .input()
                    .reference_budget()
                    .map(|(original, _)| original.clone())
                    .ok_or(AnalyzeDocumentError::Fault)?;
                if let Some(failure) =
                    task_preparation::refusal(self.input, &original, &declaration, ordinal, cancel)?
                {
                    return Ok(Resolution::Settled(task_preparation::conversion_refusal(
                        index, name, failure,
                    )));
                }
                let prepared = task_preparation::selection(
                    self.input,
                    &original,
                    &declaration,
                    ordinal,
                    selection.backend.as_deref(),
                    cancel,
                )?;
                self.schedule(index, name, &declaration, ordinal, selection, prepared)?
                    .map(|route| Some(Route::Schedule(Box::new(route))))
                    .map_settled(|settled| {
                        selection.settlement(settled, Some(Capability::Schedulability))
                    })
            }
            Named::Deadlock {
                index,
                name,
                kind,
                selection,
            } => self
                .deadlock(index, name, kind, selection)?
                .map(|source| Some(source.map_or(Route::Deadlock, Route::TimeLock)))
                .map_settled(|settled| {
                    selection.settlement(settled, Some(Capability::TemporalSatisfaction))
                }),
            Named::ProtocolFreedom {
                index,
                name,
                protocol,
                selection,
            } => self
                .protocol_freedom(index, name, &protocol, selection)?
                .map(|(protocol, protocol_key)| {
                    Some(Route::ProtocolFreedom {
                        protocol,
                        protocol_key,
                    })
                })
                .map_settled(|settled| {
                    selection.settlement(settled, Some(Capability::TemporalSatisfaction))
                }),
            Named::ProtocolAnalysis {
                index,
                name,
                selection,
            } => self
                .protocol_analysis(index, name, selection)?
                .map(|()| Some(Route::ProtocolAnalysis))
                .map_settled(|settled| selection.early_settlement(settled)),
            Named::SuppliedProtocol {
                index,
                name,
                selection,
            } => self
                .supplied_protocol(index, name, selection)?
                .map(|()| Some(Route::SuppliedProtocol(name.to_owned())))
                .map_settled(|settled| selection.early_settlement(settled)),
            Named::Settled(record) => Resolution::Settled(record),
            Named::Composition { .. } | Named::Simulation(_) | Named::Hybrid { .. } => {
                return Err(AnalyzeDocumentError::Fault.into())
            }
        })
    }
}
