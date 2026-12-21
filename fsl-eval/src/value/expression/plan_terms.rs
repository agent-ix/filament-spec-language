// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed original synthesis expressions used by both plan rule owners.

use super::evaluate::{Machine, World};
use super::plan_nodes::{PlanNode, ReaderNode};
use crate::context::EvalContext;
use filament_checked::model::scope::CheckedScopeView;
use filament_checked::{CheckedBody, CheckedNode};
use filament_eval::Evaluation;
use filament_exact::Value;
use filament_semantic_value::catalog::InternalFault;
use fsl_package_read::BareSynthesis;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use std::collections::BTreeMap;

use crate::simulation::model::PackageModelInput;
use fsl_package_base::CheckedPackage;
use ix_trace_rs::implements;

/// Read and evaluate a synthesis's original admitted terms. The package
/// type selects the existing evaluator and its actual native world.
pub trait PlanTerms<'a>: 'a {
    /// A node borrowed from the original expression owner.
    type Node: PlanNode<'a>;
    /// The actual original evaluator context.
    type Context;
    /// The candidate's original local frame slot.
    fn candidate_slot(&self) -> usize;
    /// The original frame extent, including the candidate binding.
    fn frame_slots(&self, node: Self::Node) -> Option<usize>;
    /// The goal's original root.
    fn goal_node(&self) -> Self::Node;
    /// The optional objective's original root.
    fn objective_node(&self) -> Option<Self::Node>;
    /// Evaluate one original goal/objective node with the actual plan value.
    ///
    /// # Errors
    /// The existing evaluator's contract fault or an inconsistent native owner.
    fn evaluate(
        &self,
        context: &Self::Context,
        node: Self::Node,
        frame: Vec<Option<Value>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault>;
}

fn invalid(check: &'static str) -> InternalFault {
    InternalFault::new("plan-terms", check)
}

impl<'a> PlanTerms<'a> for (&'a CheckedBody, Option<&'a CheckedBody>) {
    type Node = CheckedNode<'a>;
    type Context = (&'a CheckedPackage, CheckedScopeView);
    fn candidate_slot(&self) -> usize {
        0
    }
    fn frame_slots(&self, node: Self::Node) -> Option<usize> {
        Some(node.body().frame_slots(1))
    }
    fn goal_node(&self) -> Self::Node {
        self.0.root()
    }
    fn objective_node(&self) -> Option<Self::Node> {
        self.1.map(CheckedBody::root)
    }
    #[implements("FSpec-FR-802-AC-7")]
    fn evaluate(
        &self,
        context: &Self::Context,
        node: Self::Node,
        frame: Vec<Option<Value>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        let (package, scope) = context;
        if !package.owns_source_plan_terms(self.0, self.1)
            || !(std::ptr::eq(node.body(), self.0)
                || self.1.is_some_and(|body| std::ptr::eq(body, node.body())))
        {
            return Err(invalid("source-node-belongs-to-selected-synthesis"));
        }
        super::evaluate_plan_node(package, scope, node, frame, ctx)
    }
}

impl<'a> PlanTerms<'a> for &'a BareSynthesis {
    type Node = ReaderNode<'a>;
    type Context = &'a PackageModelInput<'a>;
    fn candidate_slot(&self) -> usize {
        BareSynthesis::candidate_slot(self)
    }
    fn frame_slots(&self, node: Self::Node) -> Option<usize> {
        Some(
            node.frame_slots()
                .max(self.candidate_slot().checked_add(1)?),
        )
    }
    fn goal_node(&self) -> Self::Node {
        ReaderNode::root(self.satisfies())
    }
    fn objective_node(&self) -> Option<Self::Node> {
        BareSynthesis::objective(self).map(|objective| ReaderNode::root(objective.expression()))
    }
    #[implements("FSpec-FR-802-AC-7")]
    fn evaluate(
        &self,
        context: &Self::Context,
        node: Self::Node,
        mut frame: Vec<Option<Value>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Evaluation, InternalFault> {
        let owner = *context;
        if !self.belongs_to(owner.package())
            || !owner.refinement_world().belongs_to(owner.package())
            || !(node.belongs_to(self.satisfies())
                || BareSynthesis::objective(self)
                    .is_some_and(|objective| node.belongs_to(objective.expression())))
        {
            return Err(invalid(
                "package-node-and-world-belong-to-selected-synthesis",
            ));
        }
        frame.resize_with(node.frame_slots(), || None);
        let objects = ObjectEnvironment::default();
        let reads = BTreeMap::new();
        Machine::with_world(
            World::Bytes(owner.refinement_world()),
            &objects,
            None,
            Some(&reads),
            ctx,
            &[],
        )
        .for_plan_objective()
        .run_frame(node, frame)
    }
}
