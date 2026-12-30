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
use super::walk::{stop, walk_of};
use super::{ClauseInfo, ClauseOutcome, ModelSimState, ModelSystem, BROKEN};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::reduction::ConstraintValue;
use filament_semantic_value::location::ExpressionLocation;
use ix_trace_rs::implements;

impl ModelSystem<'_> {
    /// Read a named invariant during exact exploration. Other consumers,
    /// including the independent checker, retain the source evaluation path.
    #[implements("FR-1070-AC-1", "FR-158-AC-1")]
    pub fn exploration_constraint_value(
        &self,
        state: &ModelSimState,
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionFailure> {
        use super::{NativeExpansionError, NativeExpansionParent};
        if self.native_successors.get().is_none() {
            return self.constraint_value(state, name, ctx);
        }
        let clause = self
            .clauses
            .invariants
            .iter()
            .find(|c| c.name == name)
            .ok_or_else(|| stop(BROKEN))?;
        self.check_package_context_population_bound(state, clause, ctx)?;
        let result = self
            .native_invariant_outcomes(NativeExpansionParent::State(state), ctx)
            .ok_or_else(|| stop(BROKEN))?
            .map_err(|failure| match failure {
                NativeExpansionError::Semantic(error) => error.failure,
                NativeExpansionError::Provider(_) => stop(BROKEN),
            })?;
        let index = result
            .model
            .invariants
            .iter()
            .position(|item| item.identity == clause.identity && item.name == name)
            .ok_or_else(|| stop(BROKEN))?;
        let context = &result.model.invariants[index].locus.declaration;
        // Missing, duplicate and foreign rows cannot establish a universal claim.
        let mut matched = vec![false; result.model.layout.objects.len()];
        let mut boundary = false;
        for outcome in result
            .outcomes
            .iter()
            .filter(|row| row.invariant as usize == index)
        {
            let slot = outcome.object.ok_or_else(|| stop(BROKEN))? as usize;
            let seen = matched.get_mut(slot).ok_or_else(|| stop(BROKEN))?;
            if std::mem::replace(seen, true) {
                return Err(stop(BROKEN));
            }
            boundary |= outcome.violated;
        }
        for (object, seen) in result.model.layout.objects.iter().zip(matched) {
            let key = std::str::from_utf8(&object.identity.key).map_err(|_| stop(BROKEN))?;
            let instance = state
                .state()
                .populations
                .get(&object.identity.population)
                .and_then(|population| population.get(key));
            let required = if let Some(instance) = instance {
                let variant = object
                    .variants
                    .iter()
                    .find(|v| v.declaration == instance.type_identity)
                    .ok_or_else(|| stop(BROKEN))?;
                &variant.declaration == context || variant.conforms_to.contains(context)
            } else {
                false
            };
            if seen != required {
                return Err(stop(BROKEN));
            }
        }
        Ok(if boundary {
            ConstraintValue::Boundary
        } else {
            ConstraintValue::Holds
        })
    }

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
    ) -> Result<Option<ExpressionLocation>, fsl_foundation::stop_record::StopRecord> {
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
    ) -> Result<ConstraintValue, ExpansionFailure> {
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
    ) -> Result<ConstraintValue, ExpansionFailure> {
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
    ) -> Result<ConstraintValue, ExpansionFailure> {
        self.check_package_context_population_bound(state, clause, ctx)?;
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
                        ClauseOutcome::KernelStopped(record) => ExpansionFailure::Stopped(record),
                        ClauseOutcome::FamilyIncomplete(cause) => {
                            return Ok(ConstraintValue::FamilyIncomplete(Box::new(*cause)));
                        }
                        ClauseOutcome::FamilyRefused(code) | ClauseOutcome::Stopped(code) => {
                            stop(code)
                        }
                        ClauseOutcome::Allocation { requested, .. } => {
                            ExpansionFailure::allocation(requested)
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

    /// A constraint's context population is present in the checked census,
    /// even when the condition never reads that population. Its authored
    /// maximum therefore has to be enforced by the package route before the
    /// condition is evaluated. The separate clause population-bound table is
    /// intentionally limited to populations the condition reads.
    pub(super) fn check_package_context_population_bound(
        &self,
        state: &ModelSimState,
        clause: &ClauseInfo,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        if self.within_package_context_bound(clause, ctx, |key| {
            state
                .state()
                .populations
                .get(key)
                .map_or(0, |objects| objects.len())
        })? {
            Ok(())
        } else {
            Err(stop(filament_semantic_value::catalog::CatalogCode::new(
                "cardinality_out_of_bound",
                "above-maximum",
            )))
        }
    }

    // The ordinary route supplies the current population. A prepared relation
    // can instead prove every reachable membership fits the checked census.
    pub(super) fn within_package_context_bound(
        &self,
        clause: &ClauseInfo,
        ctx: &mut EvalContext<'_>,
        count: impl Fn(&filament_checked::key::DeclarationKey) -> usize,
    ) -> Result<bool, ExpansionFailure> {
        let Some(owner) = self.original_package_owner else {
            return Ok(true);
        };
        let package = owner.package();
        let Some(checked) = package.package().checked_term_data() else {
            return Ok(true);
        };
        let Some(entry) = self
            .input
            .state_clauses
            .iter()
            .find(|entry| entry.identity == clause.identity)
        else {
            return Err(stop(BROKEN));
        };
        let mut census = None;
        for row in &checked.clause_population_domains {
            if row.occurrence.role != filament_contract_model::CheckedOccurrenceRole::Claim
                || row.occurrence.ordinal != entry.claim.ordinal()
            {
                continue;
            }
            let key = package
                .node_key(&row.clause, ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop)?;
            if key.as_ref() == Some(&clause.identity) {
                census = Some(row);
                break;
            }
        }
        let Some(census) = census else {
            return Ok(true);
        };

        for population in &self.populations {
            let mut covers_context = false;
            for member in &population.member_types {
                let Some(member) = self.model.type_identity(member) else {
                    continue;
                };
                if member == clause.context
                    || self
                        .types
                        .conforms(&clause.context, &member, ctx.bounds(), ctx.builder())?
                {
                    covers_context = true;
                    break;
                }
            }
            if !covers_context {
                continue;
            }
            let Some(domain) = census.domains.iter().find(|domain| {
                domain.model.as_ref() == population.key.package
                    && domain.population.as_ref() == population.key.node
            }) else {
                continue;
            };
            let Some(maximum) = domain.maximum.as_deref() else {
                continue;
            };
            let Some(maximum) = maximum.parse::<u64>().ok() else {
                return Err(stop(BROKEN));
            };
            if u64::try_from(count(&population.key)).unwrap_or(u64::MAX) > maximum {
                return Ok(false);
            }
        }
        Ok(true)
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
                            if system.original_package_owner.is_some() {
                                let clause = system
                                    .clauses
                                    .invariants
                                    .iter()
                                    .find(|entry| entry.name == "Restrict")
                                    .unwrap();
                                // A single-member root may fit even though the
                                // operation's two-slot creation universe does not.
                                assert!(system
                                    .within_package_context_bound(clause, ctx, |_| maximum)
                                    .unwrap());
                                assert!(!system
                                    .within_package_context_bound(clause, ctx, |_| 2)
                                    .unwrap());
                            }
                            system.constraint_value(&states[0], "Restrict", ctx)
                        });
                        if maximum == 0 {
                            let refusal =
                                result.expect_err("one object exceeds the authored maximum");
                            let code = refusal.catalog_code();
                            assert_eq!(code.code(), "cardinality_out_of_bound");
                            assert_eq!(code.cause(), "above-maximum");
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
