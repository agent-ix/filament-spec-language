// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1036: lower a checked source synthesis into one `synthesis_request` node.

use filament_exact::{NodeKey, ValueType};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use ix_trace_rs::implements;

use super::super::node_key::{
    Binding, BindingValue, BodyTerm, GroupMember, GroupTerm, LeafTerm, MemberTerm, NodeTag,
};
use super::super::synthesis::CheckedSynthesis;
use super::Binder;
use super::{Binders, Lowering};
use crate::check::refusal::SemanticCheckRefusal;

impl<'a> Lowering<'a> {
    /// Lower one typed value or plan synthesis into the checked package graph.
    pub(crate) fn synthesis_request(
        &mut self,
        index: usize,
        checked: &'a CheckedSynthesis,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let scope = self.scope;
        if let Some(facts) = checked.plan_facts() {
            self.scope = facts.scope();
        }
        let result = self.synthesis_request_in_scope(index, checked);
        self.scope = scope;
        result
    }

    #[implements("FR-1013-AC-2", "FSpec-FR-806-AC-4")]
    fn synthesis_request_in_scope(
        &mut self,
        index: usize,
        checked: &'a CheckedSynthesis,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let form = &checked.form;
        let claim_at = synthesis_location(index, &form.name.name);
        let grammar = match &checked.grammar {
            ValueType::Reference(target) => self.object_node(target.clone(), &claim_at)?,
            other => self.type_node(other, &claim_at)?,
        };
        let domain = self.type_node(&checked.domain, &claim_at)?;
        if let Some(facts) = checked.plan_facts() {
            let binding = facts.operation_enum();
            self.enum_nodes_at(binding, claim_at.clone())?;
            for member in &binding.members {
                let key = self.enum_member_node(&claim_at, binding.declaration.key(), member)?;
                self.record(
                    key,
                    crate::check::family::OccurrenceRole::Generated,
                    claim_at.clone(),
                );
            }
        }
        let candidate_type = checked.plan().map_or_else(
            || checked.domain.clone(),
            |plan| ValueType::Composite(plan.shape().plan().clone()),
        );
        let candidate_type = self.type_node(&candidate_type, &claim_at)?;
        let candidate = self.parameter(&form.name.name, 0, candidate_type.clone(), &claim_at)?;
        let mut binders = Binders::new(
            &checked.slot_names,
            &[Binder {
                slot: 0,
                parameter: candidate.clone().into(),
                semantic_type: candidate_type.clone().into(),
            }],
        );
        let satisfies = self.expression(checked.satisfies.root(), &mut binders)?;
        let objective = match (&form.objective, &checked.objective) {
            (None, None) => BindingValue::Group(GroupTerm::new(Vec::new())),
            (Some(objective), Some(body)) => {
                let mut binders = Binders::new(
                    &checked.objective_slot_names,
                    &[Binder {
                        slot: 0,
                        parameter: candidate.clone().into(),
                        semantic_type: candidate_type.into(),
                    }],
                );
                let root = self.expression(body.root(), &mut binders)?;
                let direction = match objective.direction {
                    fsl_forms::SynthesisDirectionForm::Minimize => "minimize",
                    fsl_forms::SynthesisDirectionForm::Maximize => "maximize",
                };
                let text = objective.text.clone();
                BindingValue::Group(GroupTerm::new(vec![
                    GroupMember::Binding(Binding::new(
                        "direction",
                        self.text_literal(direction, &claim_at)?,
                    )),
                    GroupMember::Binding(Binding::new("expression", root)),
                    GroupMember::Binding(Binding::new(
                        "text",
                        self.text_literal(&text, &claim_at)?,
                    )),
                ]))
            }
            _ => {
                return Err(super::temporal::stage_fault(
                    &claim_at,
                    "synthesis-objective-check",
                ));
            }
        };
        let declaration = super::qualified_name(&form.name.name, &claim_at)?;
        let symmetry = self.text_literal("identity", &claim_at)?;
        let mut members = vec![
            MemberTerm::bound("grammar", LeafTerm::reference(grammar)),
            MemberTerm::bound("domain", LeafTerm::reference(domain)),
            MemberTerm::bound("candidate", LeafTerm::reference(candidate)),
            MemberTerm::binding("objective", objective),
            MemberTerm::bound("satisfies", satisfies),
            MemberTerm::bound("symmetry", symmetry),
        ];
        members.extend(self.plan_population_bounds(checked, &claim_at)?);
        let key = self.insert(
            &claim_at,
            NodeTag::Claim,
            "synthesis_request",
            None,
            Some(declaration),
            BodyTerm::aggregate(members),
        )?;
        self.record(
            key.clone(),
            crate::check::family::OccurrenceRole::Declaration,
            claim_at,
        );
        Ok(key)
    }

    #[implements("FR-1013-AC-2", "FSpec-FR-806-AC-4")]
    fn plan_population_bounds(
        &mut self,
        synthesis: &CheckedSynthesis,
        location: &Location,
    ) -> Result<Option<MemberTerm>, SemanticCheckRefusal> {
        if synthesis.plan().is_none() {
            return Ok(None);
        }
        let models = self.models;
        let model = models.iter().find(|model| model.alias() == synthesis.grammar_model())
            .ok_or_else(|| super::temporal::stage_fault(location, "plan-population-bound-model"))?;
        let mut ordered: Vec<(&filament_checked::node::AuthoredBound, _)> = Vec::new();
        for population in model.named_populations() {
            self.charge(1, location)?;
            if let Some(bound) = population.bound {
                let mut index = ordered.len();
                for (position, (known, _)) in ordered.iter().enumerate() {
                    let compared = bound.label.len().min(known.label.len()).saturating_add(1);
                    self.charge(u64::try_from(compared).unwrap_or(u64::MAX), location)?;
                    if bound.label < known.label {
                        index = position;
                        break;
                    }
                }
                let moved = ordered.len() - index;
                self.charge(u64::try_from(moved).unwrap_or(u64::MAX), location)?;
                ordered.insert(index, (bound, population.canonical));
            }
        }
        let mut members = Vec::new();
        for (bound, canonical) in ordered {
            let declared = self.population_reference_node(&bound.population, location)?;
            let domain = self.bounded_population(bound, canonical, location)?;
            members.push(GroupMember::Leaf(LeafTerm::reference(declared)));
            members.push(GroupMember::Leaf(LeafTerm::reference(domain)));
        }
        Ok((!members.is_empty()).then(|| MemberTerm::binding(
            "population_bounds", BindingValue::Group(GroupTerm::new(members)),
        )))
    }
}

/// The type-declaration origin that locates the source span of this claim.
pub(crate) fn synthesis_location(index: usize, name: &str) -> Location {
    Location::root(Origin::TypeDeclaration {
        name: synthesis_site(index, name),
    })
}

/// The site key of the block's source-bearing expression spans.
pub(crate) fn synthesis_satisfies_location(index: usize, name: &str) -> Location {
    Location::root(Origin::TypeDeclaration {
        name: format!("{} satisfies", synthesis_site(index, name)),
    })
}

/// The site key of the objective's source-bearing expression spans.
pub(crate) fn synthesis_objective_location(index: usize, name: &str) -> Location {
    Location::root(Origin::TypeDeclaration {
        name: format!("{} objective", synthesis_site(index, name)),
    })
}

fn synthesis_site(index: usize, name: &str) -> String {
    format!("synthesis {index} {name}")
}

/// The declared name of a `synthesis` whose root site is `site`, the inverse of
/// [`synthesis_location`]'s site key; `None` for any other origin name.
pub(crate) fn synthesis_site_declaration(site: &str) -> Option<&str> {
    let (index, name) = site.strip_prefix("synthesis ")?.split_once(' ')?;
    (index.parse::<usize>().is_ok() && !name.contains(' ')).then_some(name)
}

/// The declared name of the `synthesis` whose root, `satisfies` or
/// `objective` site is `site`; `None` for any other origin name.
#[ix_trace_rs::string_edge]
pub(crate) fn synthesis_owner_declaration(site: &str) -> Option<&str> {
    // The root key first: a synthesis may itself be named `satisfies` or
    // `objective`, and then its root key ends in that word too.
    synthesis_site_declaration(site).or_else(|| {
        site.strip_suffix(" satisfies")
            .or_else(|| site.strip_suffix(" objective"))
            .and_then(synthesis_site_declaration)
    })
}
