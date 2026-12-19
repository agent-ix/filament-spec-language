// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1039: value synthesis terms read from an admitted package and its
//! `claim_names` rows, without source recompilation.

use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedPackageV2, CheckedTerm, ClaimForm,
};
use filament_exact::{EffectiveId, IntegerInterval, NodeKey, ValueType};
use filament_semantic_value::location::ExpressionOwner;
use ix_trace_rs::implements;
use std::collections::BTreeMap;

mod plan;
pub use plan::PlanSynthesisReadFailure;

use crate::bare::BarePackage;
use crate::bare_slot::BareSelectionFailure;
use crate::bare_term::{fault, walk_failure};
use crate::internal::plan_candidate::{binding, reference};
use crate::protocol_selection::SlotSelectionFailure;
use crate::read::wire_graph;
use crate::reader_protocol_projection::{BareWalker, ReaderProtocolProjection};

/// The optional objective of an admitted value synthesis.
pub struct BareSynthesisObjective {
    direction: String,
    text: String,
    is_candidate: bool,
    expression: ReaderProtocolProjection,
}

impl BareSynthesisObjective {
    /// The checked objective direction (`minimize` or `maximize`).
    pub fn direction(&self) -> &str {
        &self.direction
    }

    /// Whether the selected native objective uses the greater-value order.
    #[ix_trace_rs::string_edge]
    #[implements("FSpec-FR-802-AC-2")]
    pub fn maximizes(&self) -> bool {
        self.direction == "maximize"
    }

    /// The authored objective expression's source spelling.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Whether the objective is exactly the candidate binder, so the
    /// candidate's own value order is the cost order.
    pub fn is_candidate(&self) -> bool {
        self.is_candidate
    }

    /// The checked objective expression, projected for the shared evaluator.
    pub fn expression(&self) -> &ReaderProtocolProjection {
        &self.expression
    }
}

/// A synthesis declaration read from checked package terms. Plan synthesis
/// uses an integer interval of lengths; value synthesis uses a declared type.
pub struct BareSynthesis<Domain = IntegerInterval> {
    candidate: NodeKey,
    candidate_slot: usize,
    domain: Domain,
    satisfies: ReaderProtocolProjection,
    objective: Option<BareSynthesisObjective>,
    owner: std::sync::Arc<()>,
    plan_type: Option<ValueType>,
    grammar: Option<EffectiveId>,
    population_bounds: Vec<(filament_checked::key::DeclarationKey, u64)>,
}

impl<Domain> BareSynthesis<Domain> {
    /// Authored bounds in the selected plan's original author-label order.
    #[implements("FR-1013-AC-2", "FSpec-FR-806-AC-4")]
    pub fn population_bounds(&self) -> &[(filament_checked::key::DeclarationKey, u64)] {
        &self.population_bounds
    }

    /// The original candidate's checked plan record type.
    #[implements("FR-1012-AC-18")]
    pub(super) fn plan_type(&self) -> Option<&ValueType> {
        self.plan_type.as_ref()
    }

    /// Effective identity selected by this package declaration's grammar.
    pub fn grammar(&self) -> Option<&EffectiveId> {
        self.grammar.as_ref()
    }

    /// Whether these original projections belong to this exact package owner.
    pub fn belongs_to(&self, package: &BarePackage<'_>) -> bool {
        std::sync::Arc::ptr_eq(&self.owner, package.owner_ref())
    }

    /// The checked candidate binder's node key.
    pub fn candidate(&self) -> &NodeKey {
        &self.candidate
    }

    /// The candidate's local frame slot in each projected expression.
    pub fn candidate_slot(&self) -> usize {
        self.candidate_slot
    }

    /// The candidate domain or the interval of admitted plan lengths.
    pub fn domain(&self) -> &Domain {
        &self.domain
    }

    /// The checked `satisfies` expression.
    pub fn satisfies(&self) -> &ReaderProtocolProjection {
        &self.satisfies
    }

    /// The checked objective, when present.
    pub fn objective(&self) -> Option<&BareSynthesisObjective> {
        self.objective.as_ref()
    }
}

impl BarePackage<'_> {
    /// The effective declaration order of model record fields. Source record
    /// slots already follow declaration order.
    pub fn model_record_field_orders(&self) -> BTreeMap<NodeKey, Vec<String>> {
        self.exact_type_projections()
            .iter()
            .filter_map(|(node, projection)| {
                let projection = projection.as_ref().ok()?;
                if projection.type_node() != node {
                    return None;
                }
                let record = projection.record_view()?;
                let names = record
                    .fields()
                    .iter()
                    .map(|field| field.name().to_owned())
                    .collect();
                Some((record.record_key().clone(), names))
            })
            .collect()
    }

    /// Read and project a value `synthesis_request` node from this admitted
    /// package. `declaration` must be selected through this package's
    /// `claim_names` rows by the caller.
    #[implements("FSpec-FR-194-AC-9")]
    #[ix_trace_rs::string_edge]
    pub fn project_value_synthesis(
        &self,
        declaration: &CheckedNodeId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareSynthesis<ValueType>, BareSelectionFailure> {
        let package = self.package();
        let graph = wire_graph(package, bounds, storage).map_err(
            crate::BareSelectionFailure::wire("bare-package-has-structural-keys"),
        )?;
        let nodes: BTreeMap<_, _> = package
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let node = nodes
            .get(declaration)
            .copied()
            .filter(|node| {
                package.node_kind(&node.node_id)
                    == Some(CheckedNodeKind::Claim(ClaimForm::SynthesisRequest))
            })
            .ok_or_else(|| malformed(package, declaration))?;
        let domain_id = reference(
            binding(&node.body, "domain").ok_or_else(|| malformed(package, declaration))?,
        )
        .ok_or_else(|| malformed(package, declaration))?;
        let grammar_id = binding(&node.body, "grammar")
            .and_then(reference)
            .ok_or_else(|| malformed(package, declaration))?;
        let candidate_id = reference(
            binding(&node.body, "candidate").ok_or_else(|| malformed(package, declaration))?,
        )
        .ok_or_else(|| malformed(package, declaration))?;
        let satisfies_id = reference(
            binding(&node.body, "satisfies").ok_or_else(|| malformed(package, declaration))?,
        )
        .ok_or_else(|| malformed(package, declaration))?;
        let candidate =
            graph
                .key(candidate_id, bounds, storage)
                .map_err(crate::BareSelectionFailure::wire(
                    "bare-package-has-structural-keys",
                ))?;
        if nodes.get(candidate_id).map(|node| &node.semantic_type) != Some(domain_id) {
            return Err(malformed(package, declaration));
        }
        let satisfies_key =
            graph
                .key(satisfies_id, bounds, storage)
                .map_err(crate::BareSelectionFailure::wire(
                    "bare-package-has-structural-keys",
                ))?;
        let candidate_key = candidate.clone();
        let (_supply, identities) = self.witness()?;
        let walker = BareWalker::new(
            package,
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )
        .map_err(crate::BareSelectionFailure::walker(
            "bare-walker-indexes-the-package",
        ))?;
        let domain = walker
            .declared_type(domain_id)
            .map_err(|_| malformed(package, declaration))?;
        let owner = ExpressionOwner::Expression;
        let satisfies = walker
            .project_term(
                &satisfies_key,
                std::slice::from_ref(&candidate),
                owner.clone(),
            )
            .map_err(walk_failure)?;
        let candidate_slot = satisfies
            .local_slot(&candidate)
            .ok_or_else(|| malformed(package, declaration))?;
        let world = self.world(bounds, storage)?;
        let grammar = walker
            .declared_type(grammar_id)
            .map_err(|_| malformed(package, declaration))?;
        if !fsl_semantics::check::synthesis_domain_converts(world.types(), &domain, &grammar) {
            return Err(malformed(package, declaration));
        }
        if satisfies
            .has_unrepresented_types(world.types(), bounds, storage)
            .map_err(crate::BareSelectionFailure::stopped(
                "bare-type-representation",
            ))?
        {
            return Err(BareSelectionFailure::Unsupported(Box::new(
                crate::reader_protocol_projection::UnsupportedView::missing_type(
                    package.name(),
                    satisfies_key,
                ),
            )));
        }
        let objective =
            parse_objective(&node.body)
                .map(|(direction, text, root)| {
                    let is_candidate = root == candidate_id;
                    let root_key = graph.key(root, bounds, storage).map_err(
                        crate::BareSelectionFailure::wire("bare-package-has-structural-keys"),
                    )?;
                    let expression = walker
                        .project_term(&root_key, std::slice::from_ref(&candidate), owner)
                        .map_err(walk_failure)?;
                    if expression
                        .has_unrepresented_types(world.types(), bounds, storage)
                        .map_err(crate::BareSelectionFailure::stopped(
                            "bare-type-representation",
                        ))?
                    {
                        return Err(BareSelectionFailure::Unsupported(Box::new(
                            crate::reader_protocol_projection::UnsupportedView::missing_type(
                                package.name(),
                                root_key,
                            ),
                        )));
                    }
                    Ok(BareSynthesisObjective {
                        direction: direction.to_owned(),
                        text: text.to_owned(),
                        is_candidate,
                        expression,
                    })
                })
                .transpose()?;
        Ok(BareSynthesis {
            candidate: candidate_key,
            candidate_slot,
            domain,
            satisfies,
            objective,
            owner: self.owner(),
            plan_type: None,
            grammar: None,
            population_bounds: Vec::new(),
        })
    }
}

/// Whether the `synthesis_request` node `declaration` names a model object
/// type as its grammar, which makes it a plan synthesis rather than a value
/// synthesis (FR-1037).
#[ix_trace_rs::string_edge]
pub fn is_plan_synthesis(package: &CheckedPackageV2, declaration: &CheckedNodeId) -> bool {
    let nodes = &package.resolved_graph().nodes;
    let Some(grammar) = nodes
        .iter()
        .find(|node| &node.node_id == declaration)
        .and_then(|node| binding(&node.body, "grammar"))
        .and_then(reference)
    else {
        return false;
    };
    nodes.iter().any(|node| {
        &node.node_id == grammar && is_plan_grammar(&node.node_tag, &node.semantic_form)
    })
}

/// Whether a checked grammar node selects either FSpec FR-800's state plan
/// or FR-819's hybrid schedule plan.
#[implements("FR-1021-AC-3")]
fn is_plan_grammar(node_tag: &str, semantic_form: &str) -> bool {
    use filament_contract_model::{CheckedNodeKind, CheckedNodeTag, HybridForm, ModelForm};
    matches!(
        CheckedNodeTag::from_wire(node_tag)
            .and_then(|tag| CheckedNodeKind::decode(tag, semantic_form)),
        Some(
            CheckedNodeKind::Model(ModelForm::ObjectType)
                | CheckedNodeKind::Hybrid(HybridForm::Model)
        )
    )
}

fn parse_objective(term: &CheckedTerm) -> Option<(&str, &str, &CheckedNodeId)> {
    let objective = binding(term, "objective")?;
    let direction = binding(objective, "direction")?
        .literal_read()
        .and_then(|literal| match literal.value {
            filament_contract_model::CheckedLiteralValue::Text(value) => Some(value),
            _ => None,
        })?;
    let text = binding(objective, "text")?
        .literal_read()
        .and_then(|literal| match literal.value {
            filament_contract_model::CheckedLiteralValue::Text(value) => Some(value),
            _ => None,
        })?;
    let root = binding(objective, "expression").and_then(reference)?;
    Some((direction, text, root))
}

/// Turns an absent selected slot into its typed malformed refusal.
fn malformed(package: &CheckedPackageV2, declaration: &CheckedNodeId) -> BareSelectionFailure {
    use crate::protocol_selection::SlotSelectionFailure;
    let key = crate::read::wire_graph(package)
        .ok()
        .and_then(|graph| graph.key(declaration).ok());
    match key {
        Some(key) => SlotSelectionFailure::MalformedNode(key).into(),
        None => BareSelectionFailure::from(SlotSelectionFailure::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "bare-synthesis",
                "bare-package-has-structural-keys",
            ),
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::is_plan_grammar;

    #[test]
    fn both_state_and_hybrid_model_grammars_select_plan_synthesis() {
        assert!(is_plan_grammar("model", "object_type"));
        assert!(is_plan_grammar("hybrid", "hybrid_model"));
        assert!(!is_plan_grammar("hybrid", "hybrid_mode"));
        assert!(!is_plan_grammar("model", "object_type_member"));
    }
}
