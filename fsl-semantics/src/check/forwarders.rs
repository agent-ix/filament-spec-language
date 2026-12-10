// SPDX-License-Identifier: AGPL-3.0-or-later
//! TEMPORARY (QSL-4446): reads of the checked graph under the names the
//! checker record had before its content moved, so each consumer crate can
//! move to [`SourceCheckedGraph::checked`] on its own. This file is removed,
//! whole, once no crate reads through it.

use filament_checked::model::operation::CheckedOperationFrame;
use filament_checked::model::operation_clause::CheckedOperationClause;
use filament_checked::model::population::CheckedPopulationBound;
use filament_checked::model::state_clause::CheckedStateClause;
use filament_checked::model::type_node::CheckedTypeNode;
use filament_exact::{NodeKey, Origin, ReservationDenied};
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::location::ExpressionLocation;

use super::SourceCheckedGraph;
use crate::model::footprint::{FootprintBudget, GraphFootprint};
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::CheckedNode;

#[allow(
    missing_docs,
    reason = "temporary forwarding reads, each of one checked graph read"
)]
impl SourceCheckedGraph {
    pub fn package_name(&self) -> &str {
        self.checked.package_name()
    }

    pub fn population_bounds(&self) -> &[CheckedPopulationBound] {
        self.checked.population_bounds()
    }

    pub fn model_selections(&self) -> &[DomainPackageRef] {
        self.checked.model_selections()
    }

    pub fn protocol_population_types(
        &self,
        node: &NodeKey,
    ) -> Option<(
        &filament_checked::key::DeclarationKey,
        &[filament_exact::EffectiveId],
    )> {
        self.checked.protocol_population_types(node)
    }

    pub fn model_package_identity(&self, model: &str) -> Option<&str> {
        self.checked.model_package_identity(model)
    }

    pub fn node_key(&self, node: CheckedNode<'_>) -> Option<&NodeKey> {
        self.checked.node_key(node)
    }

    pub fn effective_limits(&self) -> CheckingLimits {
        self.checked.effective_limits()
    }

    pub fn resolve_declaration(
        &self,
        node: NodeKey,
    ) -> Option<&filament_checked::key::DeclarationKey> {
        self.checked.resolve_declaration(&node)
    }

    pub fn checked_type_node(&self, node: NodeKey) -> Option<&CheckedTypeNode> {
        self.checked.checked_type_node(&node)
    }

    pub fn checked_type_nodes(&self) -> impl Iterator<Item = &CheckedTypeNode> {
        self.checked.checked_type_nodes()
    }

    pub fn state_clause(&self, name: &str) -> Option<&CheckedStateClause> {
        self.checked.state_clause(name)
    }

    pub fn state_clauses(&self) -> &[CheckedStateClause] {
        self.checked.state_clauses()
    }

    pub fn state_clause_by_identity(&self, identity: NodeKey) -> Option<&CheckedStateClause> {
        self.checked
            .state_clauses()
            .iter()
            .find(|clause| clause.identity() == &identity)
    }

    pub fn state_graph_claim(
        &self,
        name: &str,
    ) -> Option<&filament_checked::model::state_graph::CheckedStateGraphClaim> {
        self.checked
            .state_graph_claims()
            .iter()
            .find(|claim| claim.name() == name)
    }

    pub fn state_graph_claims(
        &self,
    ) -> &[filament_checked::model::state_graph::CheckedStateGraphClaim] {
        self.checked.state_graph_claims()
    }

    pub fn probabilistic_model(
        &self,
    ) -> &filament_checked::model::probabilistic::CheckedProbabilisticModel {
        self.checked.probabilistic_model()
    }

    pub fn task_sets(&self) -> &filament_checked::model::task::CheckedTaskSets {
        self.checked.task_sets()
    }

    pub fn operation_clauses(&self) -> &[CheckedOperationClause] {
        self.checked.operation_clauses()
    }

    pub fn type_invariants(
        &self,
    ) -> &[filament_checked::model::type_invariant::CheckedTypeInvariant] {
        self.checked.type_invariants()
    }

    pub fn terminals(&self) -> &[filament_checked::model::terminal::CheckedTerminal] {
        self.checked.terminals()
    }

    pub fn timed_models(&self) -> &[filament_checked::model::timed::CheckedTimedModel] {
        self.checked.timed_models()
    }

    pub fn refinements(&self) -> &[filament_checked::model::refinement::CheckedRefinement] {
        self.checked.refinements()
    }

    pub fn protocols(&self) -> &[filament_checked::model::protocol::CheckedProtocol] {
        self.checked.protocols()
    }

    pub fn protocol(
        &self,
        name: &str,
    ) -> Option<&filament_checked::model::protocol::CheckedProtocol> {
        self.checked.protocol(name)
    }

    pub fn protocol_node_keys(
        &self,
        name: &str,
    ) -> Option<&filament_checked::model::protocol::CheckedProtocolNodeKeys> {
        self.checked.protocol_node_keys(name)
    }

    pub fn temporal_clauses(
        &self,
    ) -> &[filament_checked::model::temporal::CheckedTemporalClauseNode] {
        self.checked.temporal_clauses()
    }

    pub fn hyper_clauses(&self) -> &[filament_checked::model::hyper::CheckedHyperClause] {
        self.checked.hyper_clauses()
    }

    pub fn step_relations(&self) -> &[filament_checked::model::hyper::CheckedModelRelation] {
        self.checked.step_relations()
    }

    pub fn operation_frame_by_identity(&self, frame: NodeKey) -> Option<&CheckedOperationFrame> {
        self.checked.operation_frame_by_identity(&frame)
    }

    pub fn object_type_key(
        &self,
        id: filament_exact::EffectiveId,
    ) -> Option<&filament_checked::key::DeclarationKey> {
        self.checked.object_type_key(&id)
    }

    pub fn own_field_names(&self, owner: &filament_exact::EffectiveId) -> Option<Vec<String>> {
        self.checked.own_field_names(owner)
    }

    pub fn own_field_ordinal(
        &self,
        owner: &filament_exact::EffectiveId,
        name: &str,
    ) -> Option<usize> {
        self.checked.own_field_ordinal(owner, name)
    }

    pub fn terminal_keys(&self) -> filament_checked::model::terminal::TerminalKeys {
        self.checked.terminal_keys()
    }

    pub fn evaluator_functions(&self) -> &filament_checked::model::function::CheckedFunctions {
        self.checked.functions()
    }

    pub fn evaluator_dispatch_tables(&self) -> &[filament_checked::model::dispatch::DispatchTable] {
        self.checked.dispatch_tables()
    }

    pub fn dispatch_tables(&self) -> &[filament_checked::model::dispatch::DispatchTable] {
        self.checked.dispatch_tables()
    }

    pub fn evaluator_scope(&self) -> &filament_checked::model::scope::CheckedScopeView {
        self.checked.scope()
    }

    pub fn function_state(
        &self,
        index: usize,
    ) -> Option<filament_checked::model::function::FunctionState<'_>> {
        self.checked.functions().function_state(index)
    }

    pub fn function_by_identity(
        &self,
        identity: NodeKey,
    ) -> Option<filament_checked::model::function::FunctionState<'_>> {
        self.checked.functions().function_by_identity(&identity)
    }

    pub fn callable(
        &self,
        name: &str,
    ) -> Option<filament_checked::model::function::CallableFunction<'_>> {
        let (signature, function) = self.function(name)?;
        signature
            .callable_by_name
            .then(|| {
                self.checked
                    .functions()
                    .callable_by_identity(function.identity())
            })
            .flatten()
    }

    pub fn callable_by_identity(
        &self,
        identity: NodeKey,
    ) -> Option<filament_checked::model::function::CallableFunction<'_>> {
        self.checked.functions().callable_by_identity(&identity)
    }

    pub fn occurrence(&self, identity: NodeKey, origin: &Origin) -> Option<&ExpressionLocation> {
        self.checked.occurrences().resolve(&identity, origin)
    }

    pub fn occurrences_at(&self, location: &ExpressionLocation) -> &[(NodeKey, Origin)] {
        self.checked.occurrences().at(location)
    }

    pub fn shares_checked_owner_with(&self, other: &Self) -> bool {
        self.checked.shares_checked_owner_with(&other.checked)
    }

    pub fn authenticates_checked_body_with_work<E>(
        &self,
        body: &filament_checked::CheckedBody,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<bool, E> {
        self.checked
            .authenticates_checked_body_with_work(body, work)
    }

    pub fn diagnostic_protocol_keys_with_work<E>(
        &self,
        name: &str,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<&filament_checked::model::protocol::CheckedProtocolNodeKeys>, E> {
        self.checked.diagnostic_protocol_keys_with_work(name, work)
    }

    pub fn diagnostic_join_function_with_work<E>(
        &self,
        identity: &NodeKey,
        work: &mut impl FnMut(u64) -> Result<(), E>,
        comparison: &mut impl FnMut(&NodeKey, &NodeKey) -> Result<(), E>,
    ) -> Result<Option<CheckedNode<'_>>, E> {
        self.checked
            .diagnostic_join_function_with_work(identity, work, comparison)
    }

    pub fn diagnostic_point_at_with_budget<'a>(
        &'a self,
        location: &ExpressionLocation,
        budget: &mut (impl FootprintBudget + ?Sized),
    ) -> Result<Option<(&'a NodeKey, &'a Origin)>, ReservationDenied> {
        self.checked
            .diagnostic_point_at_with_budget(location, &mut GraphFootprint(budget))
    }

    pub fn try_for_each_diagnostic_point<'a, B, E>(
        &'a self,
        budget: &mut B,
        visit: &mut impl FnMut(
            &'a ExpressionLocation,
            Option<(&'a NodeKey, &'a Origin)>,
            &mut B,
        ) -> Result<(), E>,
    ) -> Result<(), E>
    where
        B: FootprintBudget + ?Sized,
        E: From<ReservationDenied>,
    {
        self.checked.try_for_each_diagnostic_point(
            &mut GraphFootprint(budget),
            &mut |location, point, budget| visit(location, point, budget.0),
        )
    }
}
