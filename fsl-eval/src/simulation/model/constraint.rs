// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-021 SC-1 and SC-2 (FR-158): a state constraint's truth at a model
//! state.
//!
//! The constraint is a checked `at current` state clause of the package,
//! named by the request. It holds at a state when it holds for every object
//! whose most-specific type conforms to its context type, each evaluated
//! through FR-107 in ascending reference-key order under the route's
//! context, as an invariant is (FR-120 "Invariants").

use super::contracts::{invariant_observations, verdict, ClauseEvaluationVerdict};
use super::walk::{stop, stopped, walk_of};
use super::{ClauseInfo, ClauseOutcome, ModelSimState, ModelSystem, BROKEN};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionStop;
use crate::simulation::reduction::ConstraintValue;
use filament_semantic_value::location::ExpressionLocation;
use ix_trace_rs::implements;

impl ModelSystem<'_> {
    /// Where the body of the state clause `name` is, on either route: the
    /// locus of an undefined guard or state constraint (FR-170
    /// "Undefined"). `None` for a name with no clause.
    ///
    /// # Errors
    /// The kernel stop of reading the clause's projection under `ctx`.
    #[implements("FR-168-AC-11", "FR-168-AC-13")]
    pub fn state_clause_locus(
        &self,
        name: &str,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ExpressionLocation>, filament_exact::Stop> {
        self.evaluator()
            .state_clause_location(name, ctx.bounds(), ctx.builder())
    }

    /// The checked state constraint named `name`, identified by its node
    /// key (FR-158). Invariants, preconditions and postconditions are not
    /// valid constraint selections.
    pub fn constraint_node(&self, name: &str) -> Option<filament_exact::NodeKey> {
        self.input.constraint_node(name)
    }

    /// Whether the package declares a checked `at current` state clause
    /// named `name`, which a request may name as its state constraint.
    pub fn has_constraint(&self, name: &str) -> bool {
        self.input
            .state_clauses
            .iter()
            .any(|clause| clause.name == name && !clause.invariant && clause.operation.is_none())
    }

    /// FR-158 "Truth at a state": `Holds` when every evaluation is true;
    /// `Undefined` for the first object in key order whose evaluation is
    /// undefined; otherwise `Boundary` when some evaluation is false.
    ///
    /// # Errors
    ///
    /// The kernel stop of an evaluation that reaches a value limit or is
    /// cancelled, with its observed cause; a refused evaluation stops with
    /// its refusal's code. A non-Boolean value, unknown clause, or call
    /// fault stops with `runtime_invariant`/`established-invariant-broken`.
    #[implements("FR-158-AC-1", "FR-380-AC-7")]
    pub fn constraint_value(
        &self,
        state: &ModelSimState,
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionStop> {
        let clause = self
            .clauses
            .invariants
            .iter()
            .find(|clause| clause.name == name)
            .ok_or_else(|| stop(BROKEN))?;
        self.constraint_clause_value(state, clause, ctx)
    }

    /// Evaluate the exact admitted current-state clause at `node`.
    /// A foreign or unknown node never falls back to a clause of the same name.
    ///
    /// # Errors
    /// Preserves [`Self::constraint_value`]'s native evaluation stops; an
    /// unknown clause identity is the same native invariant failure.
    #[implements("FR-1051-AC-44", "FR-158-AC-1")]
    pub fn constraint_value_at(
        &self,
        state: &ModelSimState,
        node: &filament_exact::NodeKey,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionStop> {
        let clause = self
            .clauses
            .invariants
            .iter()
            .find(|clause| &clause.identity == node)
            .ok_or_else(|| stop(BROKEN))?;
        self.constraint_clause_value(state, clause, ctx)
    }

    /// One evaluation relation for name and identity selection.
    #[implements("FR-158-AC-1")]
    fn constraint_clause_value(
        &self,
        state: &ModelSimState,
        clause: &ClauseInfo,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionStop> {
        let walk = walk_of(self, state, None, ctx)?;
        let mut order: Vec<usize> = (0..walk.rows.len()).collect();
        order.sort_by(|left, right| walk.rows[*left].reference.cmp(&walk.rows[*right].reference));
        let mut boundary = false;
        for row in order {
            let reference = &walk.rows[row].reference;
            let conforms = {
                let ctx = walk.ctx();
                self.types.conforms(
                    reference.object_type(),
                    &clause.context,
                    ctx.bounds(),
                    ctx.builder(),
                )?
            };
            if !conforms {
                continue;
            }
            let observations = invariant_observations(&walk, clause, row);
            let evaluation = self
                .evaluator()
                .evaluate_clause(
                    &clause.qualified,
                    &observations,
                    self.types,
                    self.worker_request.input.session_limits,
                    &mut walk.ctx(),
                )
                .map_err(|_| stop(BROKEN))?;
            match verdict(
                evaluation.evaluation.outcome,
                evaluation.evaluation.location.as_ref(),
            ) {
                ClauseEvaluationVerdict::True => {}
                ClauseEvaluationVerdict::False => boundary = true,
                ClauseEvaluationVerdict::Undecided(outcome) => {
                    if let Some(stop) = outcome.allocation_stop() {
                        return Err(stop);
                    }
                    if let Some(cause) = outcome.undefined_cause() {
                        return Ok(ConstraintValue::Undefined {
                            object: reference.clone(),
                            cause,
                        });
                    }
                    return Err(match outcome {
                        ClauseOutcome::KernelStopped(kernel) => stopped(kernel),
                        ClauseOutcome::FamilyIncomplete(cause) => {
                            return Ok(ConstraintValue::FamilyIncomplete(Box::new(*cause)));
                        }
                        ClauseOutcome::FamilyRefused(code) | ClauseOutcome::Stopped(code) => {
                            stop(code)
                        }
                        ClauseOutcome::Allocation { requested, .. } => {
                            ExpansionStop::allocation(requested)
                        }
                        ClauseOutcome::KernelRefused(refusal) => {
                            match (refusal.code(), refusal.cause()) {
                                (Some(code), Some(cause)) => stop(
                                    filament_semantic_value::catalog::CatalogCode::new(code, cause),
                                ),
                                _ => stop(BROKEN),
                            }
                        }
                        ClauseOutcome::NotBoolean
                        | ClauseOutcome::KernelUndefined(_)
                        | ClauseOutcome::FamilyUndefined(_) => stop(BROKEN),
                    });
                }
            }
        }
        Ok(if boundary {
            ConstraintValue::Boundary
        } else {
            ConstraintValue::Holds
        })
    }
}

#[cfg(test)]
mod identity_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-380-AC-7", "FSpec-FR-322-AC-677", "FSpec-FR-341-AC-30")]
    fn a_context_bound_stops_model_constraint_evaluation_on_both_routes() {
        for maximum in [0, 1] {
            let source = format!(
                "language \"ix:native\" edition \"1-draft\";\n\
                 profile v = \"filament.model.complete/v1\";\n\
                 model M = \"example/config-version\";\n\
                 bound History on M::config_history [{maximum}]\n\
                 constraint Restrict using v on M::ConfigVersion at current {{ true }}\n\
                 invariant SameBody using v on M::ConfigVersion at current {{ true }}\n"
            );
            super::super::key_purpose_tests::fixture_with_source(
                source.as_bytes(),
                |source, package| {
                    for system in [source, package] {
                        let route_bounds = crate::simulation::test_route::bounds();
                        let states = system
                            .initial_states(&crate::simulation::test_route::root(&route_bounds))
                            .unwrap();
                        let result = super::super::key_purpose_tests::with_context(|ctx| {
                            system.constraint_value(&states[0], "Restrict", ctx)
                        });
                        if maximum == 0 {
                            let refusal =
                                result.expect_err("one object exceeds the authored maximum");
                            assert_eq!(refusal.cause.code(), "cardinality_out_of_bound");
                            assert_eq!(refusal.cause.cause(), "above-maximum");
                        } else {
                            assert!(matches!(result, Ok(ConstraintValue::Holds)), "{result:?}");
                        }
                    }
                },
            );
        }
    }

    #[trace("FR-1051-AC-44", "FR-158-AC-1")]
    #[test]
    fn keyed_clause_reads_keep_duplicate_names_and_foreign_nodes_distinct() {
        super::super::key_purpose_tests::fixture_with_source(
            b"language \"ix:native\" edition \"1-draft\"; profile v = \"filament.model.complete/v1\"; model M = \"example/config-version\"; invariant Allow using v on M::ConfigVersion at current { true } invariant Deny using v on M::ConfigVersion at current { false }",
            |source, package| {
                for mut system in [source, package] {
                    let allow = system.clauses.invariants.iter().find(|row| row.name == "Allow").unwrap().identity.clone();
                    let deny = system.clauses.invariants.iter().find(|row| row.name == "Deny").unwrap().identity.clone();
                    // The selector names coincide while their genuine checked
                    // identities and qualified expression bindings stay distinct.
                    for row in &mut system.clauses.invariants {
                        row.name = "Alias".to_owned();
                    }
                    let route_bounds = crate::simulation::test_route::bounds();
                    let initial_ctx = crate::simulation::test_route::root(&route_bounds);
                    let state = system.initial_states(&initial_ctx).unwrap().first().unwrap();
                    assert!(matches!(super::super::key_purpose_tests::with_context(|ctx| system.constraint_value(state, "Alias", ctx)), Ok(ConstraintValue::Holds)));
                    assert!(matches!(super::super::key_purpose_tests::with_context(|ctx| system.constraint_value_at(state, &allow, ctx)), Ok(ConstraintValue::Holds)));
                    assert!(matches!(super::super::key_purpose_tests::with_context(|ctx| system.constraint_value_at(state, &deny, ctx)), Ok(ConstraintValue::Boundary)));
                    let foreign = crate::test_support::built(filament_exact::NodeKey::construct(
                        "foreign".to_owned(),
                        vec![filament_exact::PathSegment::Text("Allow".to_owned())],
                        0,
                        &route_bounds,
                        &crate::test_support::context().1,
                    ));
                    assert!(super::super::key_purpose_tests::with_context(|ctx| system.constraint_value_at(state, &foreign, ctx)).is_err());
                }
            },
        );
    }
}
