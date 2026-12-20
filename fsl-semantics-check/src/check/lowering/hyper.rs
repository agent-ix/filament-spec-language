// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-488: the `claim`/`hyperproperty` node each checked hyper clause over
//! `behaviours` lowers to (FSpec FR-402), with the nodes its body
//! references: the atom slots, the body wrapper and its formula, and the
//! `match` conjuncts with their step-label slots.
//!
//! The node's body is the aggregate of FR-402's seven bindings. Its
//! `quantifiers` binding is a Tuple of quantifier Groups, each ending in
//! references to its variable's fairness nodes (FR-488 "Grammar fit"), and
//! its `subjects` are the `model_root` nodes of the selected packages. The body wrapper is a
//! `temporal`/`temporal_clause` node over the first atom slot, with fixed
//! clock, activation, captures and fairness arguments.
//!
//! A clause names no position of its own beyond its declaration, so each
//! node is located at an `Origin::TypeDeclaration` site of the clause
//! (`hyper_site`); the node's `claim` occurrence is at the clause's name.
//! When the clause has no object-parameter slots, its temporal wrapper is
//! anchored to the first selected model root.

use crate::check::node_walk::NodeWalk;
use filament_contract_model::CheckedUseLocationSlot as UseSlot;
use std::collections::BTreeMap;

use filament_checked::node::NodeKind;
use filament_exact::{Identifier, NodeKey, ValueType};
use filament_semantic_value::location::ExpressionLocation as Location;
use ix_trace_rs::{implements, string_edge};

use super::temporal::{stage_fault, FormulaCondition, FormulaInput};
use super::{Binder, Binders, Lowering};
use crate::check::abstraction::{AbstractionKey, CheckedAbstractionRelation};
use crate::check::family::OccurrenceRole;
use crate::check::hyper_clause::lowering::{hyper_location, Site};
use crate::check::hyper_clause::{
    step_slot_type, CheckedFiniteHyperClause, HyperClauseDraft, MatchPart, RelationDraft,
};
use crate::check::node_key::{
    AggregateTerm, Binding, BindingValue, BodyTerm, GroupMember, GroupTerm, LawRole, LeafTerm,
    MemberTerm, NodeRef, NodeTag, Operation, OperationLaw, Owner, TupleMember, TupleTerm,
};
use crate::check::refusal::SemanticCheckRefusal;
use crate::value::member::FairnessTarget;
use filament_checked::model::hyper::{ObjectParameter, QuantifierKind, StepRead};
use filament_checked::model::semantic_graph::Operator;

type CapturedConjuncts = (GroupTerm, Vec<(UseSlot, Option<usize>)>);

/// One checked hyper clause over `behaviours`, as lowering reads it.
pub(crate) struct HyperClauseInput<'a> {
    /// The clause's index among the unit's hyper clauses over `behaviours`.
    pub(crate) index: usize,
    /// The checked clause.
    pub(crate) clause: &'a HyperClauseDraft,
    /// The `operation_anchor` node of each `align skip` operation, in the
    /// order written.
    pub(crate) align_skip: &'a [NodeKey],
    /// The `model_root` node of the package each alias of
    /// `clause.aliases()` selects, in that order (FSpec FR-402).
    pub(crate) subject_roots: &'a [NodeKey],
}

/// One checked finite trace-set hyper clause, as lowering reads it.
pub(crate) struct FiniteHyperClauseInput<'a> {
    /// The clause's index among all hyper clauses in the unit.
    pub(crate) index: usize,
    /// The checked clause.
    pub(crate) clause: &'a CheckedFiniteHyperClause,
}

/// One checked FR-180 step relation and the already keyed nodes it joins.
pub(crate) struct StepRelationInput<'a> {
    pub(crate) index: usize,
    pub(crate) relation: &'a RelationDraft,
    pub(crate) anchors: &'a [super::AnchorInput<'a>],
    pub(crate) subjects: &'a [(String, NodeKey)],
    pub(crate) state_forms: &'a [crate::check::state_clause::StateClauseDeclaration],
    pub(crate) state_nodes: &'a [Option<super::LoweredClause>],
}

/// A lowered hyper clause's keys.
#[derive(Clone, Debug)]
pub(crate) struct LoweredHyperClause {
    /// The `claim`/`hyperproperty` node: the clause's identity.
    pub(crate) key: NodeKey,
}

/// A lowered finite hyper clause's key.
#[derive(Clone, Debug)]
pub(crate) struct LoweredFiniteHyperClause {
    /// The `claim`/`hyperproperty` node.
    pub(crate) key: NodeKey,
}

/// A lowered FR-180 `claim`/`step_relation` node.
#[derive(Clone, Debug)]
pub(crate) struct LoweredStepRelation {
    /// The Boolean type node shared by the claim and its expression.
    pub(crate) boolean: NodeKey,
    /// The roots of FR-180's operation-contract extent, receiver then
    /// arguments for each execution, excluding any result binder.
    pub(crate) code_roots: Vec<NodeKey>,
    /// The closed claim body, pending its checked abstraction node reference.
    body: BodyTerm,
    /// The source declaration identifier.
    declaration: Identifier,
    /// The source owner retained by the claim node.
    owner: super::SourceOwner,
    /// The relation's claim location.
    location: Location,
    /// Whether each execution has a bound abstraction frame.
    bound_implementations: Vec<bool>,
}

impl Lowering<'_> {
    /// Lower and key a checked FR-898 finite trace-set clause.
    #[implements("FR-531-AC-65")]
    pub(crate) fn finite_hyper_clause(
        &mut self,
        input: &FiniteHyperClauseInput<'_>,
    ) -> Result<LoweredFiniteHyperClause, SemanticCheckRefusal> {
        let clause = input.clause;
        let claim = hyper_location(input.index, Site::Claim);
        let boolean = self.type_node(&ValueType::Boolean, &claim)?;

        let domain_at = hyper_location(input.index, Site::FiniteDomain);
        let bound =
            self.integer_literal(filament_exact::Integer::from(clause.bound()), &domain_at)?;
        let domain = self.bounded(
            "finite_trace_population",
            clause.record().clone(),
            vec![("bound", bound)],
            &domain_at,
        )?;
        let domain = super::require_admitted(domain, &domain_at)?;
        self.record(domain.clone(), OccurrenceRole::Type, domain_at)?;

        let body_slot_names: Vec<_> = clause
            .body_parameters()
            .iter()
            .map(|(name, _)| name.clone())
            .collect();
        let mut scope = Vec::with_capacity(body_slot_names.len());
        for (level, (name, value_type)) in clause.body_parameters().iter().enumerate() {
            let site = hyper_location(input.index, Site::FiniteSlot(level));
            let semantic_type = self.binder_type(value_type, None, &site)?;
            // The source slot name is `trace.field`, which is no identifier;
            // the parameter node carries the collision-free escape of it.
            let node_name = format!("finite_s{}", esc(name));
            let parameter = self.parameter(&node_name, level, semantic_type.clone(), &site)?;
            self.record(semantic_type.clone(), OccurrenceRole::Type, site)?;
            scope.push(Binder {
                slot: level,
                parameter: parameter.into(),
                semantic_type: semantic_type.into(),
            });
        }
        let mut binders = Binders::new(&body_slot_names, &scope);
        let body = self.captured_expression(clause.typed_body().root(), &mut binders)?;
        let body_capture = body.edge;
        let body = body.term;

        let mut quantifiers = Vec::with_capacity(clause.quantifiers().len());
        for quantifier in clause.quantifiers() {
            let variable = self.text_literal(&quantifier.variable, &claim)?;
            let spelling = match quantifier.kind {
                fsl_forms::QuantifierKind::Forall => "forall",
                fsl_forms::QuantifierKind::Exists => "exists",
            };
            let spelling = self.text_literal(spelling, &claim)?;
            quantifiers.push(TupleMember::Group(GroupTerm::new(vec![
                GroupMember::Binding(Binding::new("variable", variable)),
                GroupMember::Binding(Binding::new("quantifier", spelling)),
            ])));
        }
        let key = self.insert(
            &claim,
            NodeTag::Claim,
            "hyperproperty",
            Some(boolean),
            None,
            BodyTerm::aggregate_with_profile(
                vec![
                    MemberTerm::bound("domain", LeafTerm::reference(domain)),
                    MemberTerm::binding(
                        "subjects",
                        BindingValue::Group(GroupTerm::new(Vec::new())),
                    ),
                    MemberTerm::binding(
                        "parameters",
                        BindingValue::Group(GroupTerm::new(Vec::new())),
                    ),
                    MemberTerm::binding(
                        "quantifiers",
                        BindingValue::Tuple(TupleTerm::new(quantifiers)),
                    ),
                    MemberTerm::binding("match", BindingValue::Group(GroupTerm::new(Vec::new()))),
                    MemberTerm::binding(
                        "align_skip",
                        BindingValue::Group(GroupTerm::new(Vec::new())),
                    ),
                    MemberTerm::bound("body", body),
                ],
                clause.profile(),
            ),
        )?;
        let claim_record =
            self.selected_record(key.clone().into(), OccurrenceRole::Claim, &claim)?;
        if self.scope.authoring.is_some() {
            self.authoring_body(
                clause.typed_body().root().location(),
                claim_record,
                std::iter::empty(),
            );
        }
        self.capture_owner(
            claim_record,
            vec![(UseSlot::HyperBody, body_capture)],
            None,
            &claim,
        )?;
        Ok(LoweredFiniteHyperClause { key })
    }

    /// Lower and key a checked FR-180 step relation using its checked body,
    /// selected model roots, operation anchors, state clauses, and optional
    /// abstraction relation.
    pub(crate) fn step_relation(
        &mut self,
        input: &StepRelationInput<'_>,
    ) -> Result<LoweredStepRelation, SemanticCheckRefusal> {
        let relation = input.relation;
        if input.anchors.len() != relation.executions.len() {
            return Err(stage_fault(
                &hyper_location(input.index, Site::Relation(input.index)),
                "execution-anchor-count-matches",
            ));
        }
        let claim = hyper_location(input.index, Site::Relation(input.index));
        let boolean = self.type_node(&ValueType::Boolean, &claim)?;
        let mut subjects = Vec::with_capacity(input.subjects.len());
        for (alias, model) in input.subjects {
            subjects.push(GroupMember::Binding(Binding::new(
                alias.clone(),
                LeafTerm::reference(model.clone()),
            )));
        }

        let mut all_parameters = Vec::new();
        let mut code_roots = Vec::new();
        let mut execution_terms = Vec::with_capacity(relation.executions.len());
        let mut next_level = 0usize;
        for ((execution, alias), anchor) in relation
            .executions
            .iter()
            .zip(relation.execution_aliases())
            .zip(input.anchors)
        {
            let (variable, operation) = (execution.alias(), execution.operation());
            // FR-180's relation span is the source owner for generated
            // anchor and binder nodes. It is a non-empty source region and
            // remains stable when expression-local body locations differ.
            let at = claim.clone();
            if operation.operation.as_str() != anchor.operation.name() {
                return Err(stage_fault(&at, "execution-anchor-names-operation"));
            }
            let binding = self.operation_anchor(anchor, None, &at)?;
            self.record(binding.anchor.clone(), OccurrenceRole::Anchor, at.clone())?;
            let mut parameters = Vec::new();
            let receiver_type = ValueType::Reference(anchor.declaring.clone());
            let mut parameter_specs: Vec<(&str, &ValueType)> = vec![("self", &receiver_type)];
            if let Some(value_type) = anchor.operation.result() {
                parameter_specs.push(("result", value_type));
            }
            parameter_specs.extend(
                anchor
                    .operation
                    .parameters()
                    .iter()
                    .map(|(name, value_type)| (name.as_str(), value_type)),
            );
            let has_result = anchor.operation.result().is_some();
            for (parameter_index, (name, value_type)) in parameter_specs.into_iter().enumerate() {
                let parameter_at = claim.clone();
                let semantic_type = self.binder_type(value_type, None, &parameter_at)?;
                let key = self.parameter(name, next_level, semantic_type.clone(), &parameter_at)?;
                self.record(semantic_type, OccurrenceRole::Type, parameter_at.clone())?;
                self.record_binder(
                    super::BinderSite {
                        binder: parameter_at.clone(),
                        slot: next_level,
                    },
                    key.clone(),
                );
                if let Some(query) = &self.scope.authoring {
                    let site = crate::check::authoring::binding_site(
                        relation.typed_body.root().location(),
                        next_level,
                    );
                    self.authoring_bound_parameter(site.clone(), &parameter_at, &key);
                    if let Some(index) = parameter_index.checked_sub(1 + usize::from(has_result)) {
                        query.relation_parameter(
                            site,
                            &anchor.declaring,
                            anchor.operation.name(),
                            index,
                        );
                    }
                }
                parameters.push(LeafTerm::reference(key.clone()));
                all_parameters.push(key.clone());
                if parameter_index == 0 || (parameter_index > 1 || !has_result) {
                    code_roots.push(key);
                }
                next_level += 1;
            }
            let mut preconditions = Vec::new();
            let mut postconditions = Vec::new();
            for (form, node) in input.state_forms.iter().zip(input.state_nodes) {
                let Some(node) = node else { continue };
                // `selection.alias` names the clause's profile, not its
                // model. Join the already lowered clauses by the exact
                // operation anchor shared with this execution instead.
                if node.binding.as_ref().map(|clause| &clause.anchor) != Some(&binding.anchor) {
                    continue;
                }
                match form.kind {
                    filament_semantic_value::temporal::StateClauseKind::Precondition => {
                        preconditions.push(node.key.clone())
                    }
                    filament_semantic_value::temporal::StateClauseKind::Postcondition => {
                        postconditions.push(node.key.clone())
                    }
                    filament_semantic_value::temporal::StateClauseKind::Invariant
                    | filament_semantic_value::temporal::StateClauseKind::Constraint => {}
                }
            }
            preconditions.sort();
            preconditions.dedup();
            postconditions.sort();
            postconditions.dedup();
            let _ = operation;
            let implementation = BindingValue::Group(GroupTerm::new(Vec::new()));
            let alias = self.text_literal(alias, &at)?;
            execution_terms.push(MemberTerm::binding(
                variable,
                BindingValue::Aggregate(AggregateTerm::new(vec![
                    MemberTerm::binding("alias", BindingValue::Leaf(alias)),
                    MemberTerm::binding(
                        "operation",
                        BindingValue::Leaf(LeafTerm::reference(binding.anchor)),
                    ),
                    MemberTerm::binding(
                        "parameters",
                        BindingValue::Group(GroupTerm::new(
                            parameters.into_iter().map(GroupMember::Leaf).collect(),
                        )),
                    ),
                    MemberTerm::binding(
                        "preconditions",
                        BindingValue::Group(GroupTerm::references_nodes(preconditions)),
                    ),
                    MemberTerm::binding(
                        "postconditions",
                        BindingValue::Group(GroupTerm::references_nodes(postconditions)),
                    ),
                    MemberTerm::binding("implementation", implementation),
                ])),
            ));
        }

        let mut invariant_terms = Vec::with_capacity(input.subjects.len());
        for (alias, root) in input.subjects {
            let mut invariants = Vec::new();
            for (form, node) in input.state_forms.iter().zip(input.state_nodes) {
                let Some(node) = node else { continue };
                if form.kind != filament_semantic_value::temporal::StateClauseKind::Invariant {
                    continue;
                }
                // The actual lowered invariant anchor is a model-owned
                // object. Its owner joins the selected root's canonical
                // package identity, independently of profile/model aliases.
                let Some(Owner::Model(owner)) = self
                    .graph
                    .node(node.anchor.clone())
                    .and_then(|anchor| anchor.owner())
                else {
                    return Err(stage_fault(
                        &claim,
                        "relation-invariant-anchor-is-model-owned",
                    ));
                };
                if owner.identity() == root.package() {
                    invariants.push(node.key.clone());
                }
            }
            invariants.sort();
            invariants.dedup();
            invariant_terms.push(MemberTerm::binding(
                alias.clone(),
                BindingValue::Group(GroupTerm::references_nodes(invariants)),
            ));
        }

        let mut binders_scope = Vec::with_capacity(all_parameters.len());
        for (slot, parameter) in all_parameters.iter().cloned().enumerate() {
            let semantic_type = self
                .graph
                .node(parameter.clone())
                .and_then(|node| node.content.semantic_type.clone())
                .ok_or_else(|| stage_fault(&claim, "step-relation-parameter-has-type"))?;
            binders_scope.push(Binder {
                slot,
                parameter: parameter.into(),
                semantic_type,
            });
        }
        let body_slot_names: Vec<String> = relation
            .parameters
            .iter()
            .map(|(name, _)| name.clone())
            .collect();
        let mut binders = Binders::new(&body_slot_names, &binders_scope);
        let body = self.expression(relation.typed_body.root(), &mut binders)?;
        // FR-351 requires an expression root even when the Boolean body
        // lowers directly to a literal or parameter. A reference carrier
        // preserves the value and contributes no evaluator charge.
        let body = match &body {
            LeafTerm::Reference { target }
                if target
                    .admitted()
                    .and_then(|key| self.graph.nodes.get(key))
                    .is_some_and(|node| node.content.node_tag != NodeTag::Expression) =>
            {
                let location = relation.typed_body.root().location();
                let expression = self.insert(
                    location,
                    NodeTag::Expression,
                    "reference",
                    Some(boolean.clone()),
                    None,
                    BodyTerm::Leaf(body.clone()),
                )?;
                self.record(
                    expression.clone(),
                    OccurrenceRole::Expression,
                    location.clone(),
                )?;
                LeafTerm::reference(expression)
            }
            _ => body,
        };
        let subject_declaration_order = relation
            .aliases
            .iter()
            .map(|alias| {
                let (_, model) = input
                    .subjects
                    .iter()
                    .find(|(selected, _)| selected == alias)
                    .ok_or_else(|| stage_fault(&claim, "step-relation-subject-selected"))?;
                Ok(GroupMember::Binding(Binding::new(
                    alias.clone(),
                    LeafTerm::reference(model.clone()),
                )))
            })
            .collect::<Result<Vec<_>, SemanticCheckRefusal>>()?;
        let declaration =
            self.stage_identifier(&relation.name, &claim, "step-relation-name-is-identifier")?;
        let body = BodyTerm::aggregate(vec![
            MemberTerm::binding("subjects", BindingValue::Group(GroupTerm::new(subjects))),
            MemberTerm::binding(
                "executions",
                BindingValue::Aggregate(AggregateTerm::new(execution_terms)),
            ),
            MemberTerm::binding(
                "invariants",
                BindingValue::Aggregate(AggregateTerm::new(invariant_terms)),
            ),
            MemberTerm::bound("body", body),
            MemberTerm::binding(
                "subject_declaration_order",
                BindingValue::Group(GroupTerm::new(subject_declaration_order)),
            ),
        ]);
        Ok(LoweredStepRelation {
            boolean,
            code_roots,
            body,
            declaration,
            owner: self.owner.clone(),
            location: claim,
            bound_implementations: Vec::new(),
        })
    }

    /// Lower and key the hyper clause `input`, recording its one `claim`
    /// occurrence at its declared name and the body wrapper's at
    /// `hyper <c> body`.
    #[implements("FR-531-AC-65")]
    pub(crate) fn hyper_clause(
        &mut self,
        input: &HyperClauseInput<'_>,
    ) -> Result<LoweredHyperClause, SemanticCheckRefusal> {
        let clause = input.clause;
        let at = |site| hyper_location(input.index, site);
        let claim = at(Site::Claim);
        let boolean = self.type_node(&ValueType::Boolean, &claim)?;

        // The atom slots the formula reaches: one `<p>@<t>` parameter node
        // per name, at levels `0..n` in ascending byte order of the name
        // (FSpec FR-402 "Wrapper slot scope"). A binder a leaf of the
        // wrapper introduces then takes level `n`.
        let reached = reached_slots(clause);
        let mut named = Vec::with_capacity(reached.len());
        for slot_index in reached {
            let site = at(Site::Slot(slot_index));
            let slot = clause
                .atom_slots()
                .get(slot_index)
                .ok_or_else(|| stage_fault(&site, "slot-is-an-atom-slot"))?;
            let parameter = clause
                .parameters()
                .get(slot.parameter())
                .ok_or_else(|| stage_fault(&site, "slot-has-a-parameter"))?;
            let trace = clause
                .quantifiers()
                .get(slot.trace())
                .ok_or_else(|| stage_fault(&site, "slot-has-a-trace"))?;
            let name = format!("slot_s{}_s{}", esc(parameter.name()), esc(trace.variable()));
            named.push((name, slot_index, slot.parameter(), site));
        }
        named.sort_by(|left, right| left.0.cmp(&right.0));
        let mut scope: Vec<Binder> = Vec::with_capacity(named.len());
        for (level, (name, slot_index, parameter_index, site)) in named.into_iter().enumerate() {
            let object = clause
                .parameters()
                .get(parameter_index)
                .map(ObjectParameter::object)
                .ok_or_else(|| stage_fault(&site, "slot-parameter-has-an-object"))?;
            let semantic_type =
                self.binder_type(&ValueType::Reference(object.clone()), None, &site)?;
            let node = self.parameter(&name, level, semantic_type.clone(), &site)?;
            self.record(semantic_type.clone(), OccurrenceRole::Type, site)?;
            scope.push(Binder {
                slot: slot_index,
                parameter: node.into(),
                semantic_type: semantic_type.into(),
            });
        }
        let over = scope
            .first()
            .map(|binder| binder.parameter.clone())
            .or_else(|| input.subject_roots.first().cloned().map(NodeRef::from))
            .ok_or_else(|| stage_fault(&claim, "clause-has-a-subject"))?;

        // The body wrapper over the clause's formula.
        let conditions: BTreeMap<usize, FormulaCondition<'_>> = clause
            .atom_conditions()
            .map(|(index, condition, data)| {
                (
                    index,
                    FormulaCondition {
                        root: condition.body().root(),
                        slot_names: &data.slot_names,
                    },
                )
            })
            .collect();
        let wrapper_at = at(Site::Body);
        let (formula, _, formula_capture) = self.captured_temporal_formula_nodes(
            &FormulaInput {
                formula: clause.body(),
                node_site: &|node| hyper_location(input.index, Site::Node(node)),
                conditions: &conditions,
                aggregates: &BTreeMap::new(),
                root_site: &wrapper_at,
                tick_intervals: false,
                interval_site: Some(&|node| hyper_location(input.index, Site::Interval(node))),
                written_interval: None,
            },
            boolean.clone(),
            &scope,
        )?;
        let law = OperationLaw {
            role: LawRole::TemporalProfile,
            definition: crate::check::temporal_profile_definition(clause.profile()),
        };
        let kind = self.text_literal("origin", &wrapper_at)?;
        let clock = self.text_literal("model-steps", &wrapper_at)?;
        let wrapper = self.insert(
            &wrapper_at,
            NodeTag::Temporal,
            "temporal_clause",
            Some(boolean.clone()),
            None,
            BodyTerm::application(
                Operator::Temporal,
                Operation {
                    laws: vec![law],
                    ..Operation::plain("filament.op.temporal.clause")
                },
                boolean.clone(),
                vec![
                    MemberTerm::reference(super::require_admitted(over, &wrapper_at)?),
                    MemberTerm::Leaf(clock),
                    MemberTerm::Group(GroupTerm::new(vec![GroupMember::Binding(Binding::new(
                        "kind", kind,
                    ))])),
                    MemberTerm::Group(GroupTerm::new(Vec::new())),
                    MemberTerm::Group(GroupTerm::new(Vec::new())),
                    MemberTerm::reference(formula),
                ],
            ),
        )?;
        self.record(wrapper.clone(), OccurrenceRole::Claim, wrapper_at)?;

        // The seven bindings of FSpec FR-402, in order.
        let domain = self.text_literal("behaviours", &claim)?;
        let subjects = self.subjects(clause, input.subject_roots, &claim)?;
        let mut parameters = Vec::with_capacity(clause.parameters().len());
        for parameter in clause.parameters() {
            let node = self.object_node(parameter.object().clone(), &claim)?;
            parameters.push(GroupMember::Binding(Binding::new(
                parameter.name().to_owned(),
                LeafTerm::reference(node),
            )));
        }
        let quantifiers = self.quantifiers(input, &boolean, &claim)?;
        let (conjuncts, match_captures) = self.conjuncts(input)?;
        let align_skip = GroupTerm::references(input.align_skip.iter().cloned());
        let key = self.insert(
            &claim,
            NodeTag::Claim,
            "hyperproperty",
            Some(boolean),
            None,
            BodyTerm::aggregate(vec![
                MemberTerm::bound("domain", domain),
                MemberTerm::binding("subjects", BindingValue::Group(subjects)),
                MemberTerm::binding(
                    "parameters",
                    BindingValue::Group(GroupTerm::new(parameters)),
                ),
                MemberTerm::binding("quantifiers", BindingValue::Tuple(quantifiers)),
                MemberTerm::binding("match", BindingValue::Group(conjuncts)),
                MemberTerm::binding("align_skip", BindingValue::Group(align_skip)),
                MemberTerm::bound("body", LeafTerm::reference(wrapper)),
            ]),
        )?;
        let claim_record =
            self.selected_record(key.clone().into(), OccurrenceRole::Claim, &claim)?;
        if let Some(query) = &self.scope.authoring {
            self.authoring_body(&claim, claim_record, std::iter::empty());
            for condition in conditions.values() {
                self.authoring_body(condition.root.location(), claim_record, std::iter::empty());
            }
            query.with_state(|state| {
                for (index, quantifier) in clause.quantifiers().iter().enumerate() {
                    let Some(subject) = clause
                        .aliases()
                        .iter()
                        .position(|alias| alias == quantifier.model_alias())
                    else {
                        continue;
                    };
                    let Some(root) = input.subject_roots.get(subject) else {
                        continue;
                    };
                    if !state.charge(
                        1,
                        core::mem::size_of::<(Location, crate::check::HyperBindingSlot, NodeKey)>(),
                    ) {
                        return;
                    }
                    state.hyper_domains.insert(
                        (claim.clone(), crate::check::HyperBindingSlot::Trace(index)),
                        root.clone(),
                    );
                }
            });
        }
        self.capture_owner(claim_record, match_captures, Some(formula_capture), &claim)?;
        Ok(LoweredHyperClause { key })
    }

    /// `subjects`: one `binding(alias, reference)` per alias in order of
    /// first naming, to the `model_root` node of the package the alias
    /// selects (FSpec FR-402).
    fn subjects(
        &mut self,
        clause: &HyperClauseDraft,
        roots: &[NodeKey],
        claim: &Location,
    ) -> Result<GroupTerm, SemanticCheckRefusal> {
        if roots.len() != clause.aliases().len() {
            return Err(stage_fault(claim, "alias-selects-a-model-root"));
        }
        let mut members = Vec::with_capacity(roots.len());
        for (alias, root) in clause.aliases().iter().zip(roots) {
            members.push(GroupMember::Binding(Binding::new(
                alias.as_str(),
                LeafTerm::reference(root.clone()),
            )));
        }
        Ok(GroupTerm::new(members))
    }

    /// `quantifiers`: a Tuple of one Group per quantifier in source order
    /// (FSpec FR-402): `variable`, `quantifier` and `alias` bindings, then a
    /// reference to the `temporal`/`fairness` node of each constraint of the
    /// variable's resolved fairness set.
    fn quantifiers(
        &mut self,
        input: &HyperClauseInput<'_>,
        boolean: &NodeKey,
        claim: &Location,
    ) -> Result<TupleTerm, SemanticCheckRefusal> {
        let clause = input.clause;
        let mut members = Vec::new();
        for (position, quantifier) in clause.quantifiers().iter().enumerate() {
            let variable = self.text_literal(quantifier.variable(), claim)?;
            let spelling = if quantifier.kind() == QuantifierKind::Forall {
                "forall"
            } else {
                "exists"
            };
            let spelling = self.text_literal(spelling, claim)?;
            let alias = self.text_literal(quantifier.model_alias(), claim)?;
            let mut group = vec![
                GroupMember::Binding(Binding::new("variable", variable)),
                GroupMember::Binding(Binding::new("quantifier", spelling)),
                GroupMember::Binding(Binding::new("alias", alias)),
            ];
            for (index, constraint) in quantifier.fairness().iter().enumerate() {
                let location = hyper_location(input.index, Site::Fairness(position, index));
                let operation = constraint.operation();
                let declaration = self.object_node(operation.declaring_type(), &location)?;
                let name =
                    self.stage_identifier(operation.name(), &location, "fairness-operation-named")?;
                let node = self.fairness_node(
                    constraint.kind(),
                    constraint.granularity(),
                    FairnessTarget::Operation { declaration, name },
                    boolean,
                    &location,
                )?;
                group.push(GroupMember::Leaf(LeafTerm::reference_node(node)));
            }
            members.push(TupleMember::Group(GroupTerm::new(group)));
        }
        Ok(TupleTerm::new(members))
    }

    /// `match`: one term per conjunct in source order, each its lowered
    /// condition over its step-label slot nodes.
    #[implements("FR-531-AC-65")]
    fn conjuncts(
        &mut self,
        input: &HyperClauseInput<'_>,
    ) -> Result<CapturedConjuncts, SemanticCheckRefusal> {
        let clause = input.clause;
        let mut members = Vec::new();
        let mut captured = Vec::new();
        for (part, index) in clause.facts.conjuncts() {
            let (conjunct, site, slot_site): (_, Site, &dyn Fn(usize) -> Site) = match part {
                MatchPart::Universal => (
                    clause.mu_universal().get(index),
                    Site::Universal(index),
                    &move |slot| Site::UniversalSlot(index, slot),
                ),
                MatchPart::Existential => (
                    clause.mu_existential().get(index),
                    Site::Existential(index),
                    &move |slot| Site::ExistentialSlot(index, slot),
                ),
            };
            let site = hyper_location(input.index, site);
            let conjunct = conjunct.ok_or_else(|| stage_fault(&site, "conjunct-in-range"))?;
            let data = clause
                .conjunct_data(part, index)
                .ok_or_else(|| stage_fault(&site, "conjunct-in-range"))?;
            let reads: Vec<_> = conjunct
                .slots()
                .iter()
                .zip(&data.written)
                .filter(|(read, _)| !matches!(read, StepRead::Stutter))
                .collect();
            let mut scope: Vec<Binder> = Vec::with_capacity(reads.len());
            for (level, (read, written)) in reads.into_iter().enumerate() {
                let slot_at = hyper_location(input.index, slot_site(level));
                let name = read_slot_name(read, written.as_deref())
                    .ok_or_else(|| stage_fault(&slot_at, "slot-has-a-name"))?;
                let slot_type = step_slot_type(read, self.exact())
                    .map_err(super::stopped(&slot_at))?
                    .ok_or_else(|| stage_fault(&slot_at, "slot-has-a-type"))?;
                let semantic_type = self.binder_type(&slot_type, None, &slot_at)?;
                let parameter = self.parameter(&name, level, semantic_type.clone(), &slot_at)?;
                self.record(semantic_type.clone(), OccurrenceRole::Type, slot_at)?;
                scope.push(Binder {
                    slot: level,
                    parameter: parameter.into(),
                    semantic_type: semantic_type.into(),
                });
            }
            let mut binders = Binders::new(&data.slot_names, &scope);
            let term = self.captured_expression(conjunct.condition().0.root(), &mut binders)?;
            captured.push((
                UseSlot::HyperMatch {
                    index: u64::try_from(members.len())
                        .map_err(|_| stage_fault(&site, "match-index-fits"))?,
                },
                term.edge,
            ));
            members.push(GroupMember::Leaf(term.term));
        }
        Ok((GroupTerm::new(members), captured))
    }

    /// `text` as an identifier admitted under the stage bounds; a `text`
    /// that is not one is the stage fault `invariant`.
    pub(super) fn stage_identifier(
        &self,
        text: &str,
        location: &Location,
        invariant: &'static str,
    ) -> Result<Identifier, SemanticCheckRefusal> {
        let exact = self.exact();
        if !filament_exact::is_identifier(text, exact.bounds(), exact.storage())
            .map_err(super::stopped(location))?
        {
            return Err(stage_fault(location, invariant));
        }
        Identifier::construct(text.to_owned(), exact.bounds(), exact.storage())
            .map_err(super::stopped(location))
    }
}

/// Finish the step-relation node after the checked abstraction relation is
/// available. Its declared structural key uses the checked package name and
/// the relation's declared path.
#[string_edge]
pub(crate) fn finish_step_relation(
    mut lowered: LoweredStepRelation,
    relation: &RelationDraft,
    abstraction: Option<&CheckedAbstractionRelation>,
    abstraction_node: Option<NodeKey>,
    package_name: &str,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<(super::SemanticNode, Vec<NodeKey>), SemanticCheckRefusal> {
    let code_roots = lowered.code_roots.clone();
    lowered.bound_implementations = relation
        .executions
        .iter()
        .map(|execution| {
            abstraction.is_some_and(|relation| {
                relation
                    .get(&AbstractionKey::Frame(execution.operation().clone()))
                    .is_some()
            })
        })
        .collect();
    if lowered.bound_implementations.iter().any(|bound| *bound) && abstraction_node.is_none() {
        return Err(stage_fault(
            &lowered.location,
            "bound-step-relation-has-abstraction-node",
        ));
    }
    let BodyTerm::Aggregate(body) = &mut lowered.body else {
        return Err(stage_fault(
            &lowered.location,
            "step-relation-body-is-aggregate",
        ));
    };
    let executions = body
        .members
        .get_mut(1)
        .and_then(|member| match member {
            MemberTerm::Binding(binding) if binding.name == "executions" => {
                match &mut binding.value {
                    BindingValue::Aggregate(aggregate) => Some(aggregate),
                    _ => None,
                }
            }
            _ => None,
        })
        .ok_or_else(|| stage_fault(&lowered.location, "step-relation-executions-aggregate"))?;
    if executions.members.len() != lowered.bound_implementations.len() {
        return Err(stage_fault(
            &lowered.location,
            "step-relation-implementation-count-matches",
        ));
    }
    for (execution, bound) in executions
        .members
        .iter_mut()
        .zip(&lowered.bound_implementations)
    {
        if !bound {
            continue;
        }
        let MemberTerm::Binding(entry) = execution else {
            return Err(stage_fault(
                &lowered.location,
                "step-relation-execution-is-binding",
            ));
        };
        let BindingValue::Aggregate(entry) = &mut entry.value else {
            return Err(stage_fault(
                &lowered.location,
                "step-relation-execution-value-is-aggregate",
            ));
        };
        let Some(MemberTerm::Binding(implementation)) = entry.members.get_mut(5) else {
            return Err(stage_fault(
                &lowered.location,
                "step-relation-implementation-binding-exists",
            ));
        };
        if implementation.name != "implementation" {
            return Err(stage_fault(
                &lowered.location,
                "step-relation-implementation-is-last",
            ));
        }
        implementation.value = BindingValue::Leaf(LeafTerm::reference(
            abstraction_node.clone().ok_or_else(|| {
                stage_fault(
                    &lowered.location,
                    "bound-step-relation-has-abstraction-node",
                )
            })?,
        ));
    }
    let content = super::NodeContent {
        owner_model: None,
        node_tag: NodeTag::Claim,
        semantic_form: "step_relation",
        semantic_type: Some(lowered.boolean.into()),
        declaration: Some(vec![lowered.declaration]),
        owner: Some(super::Owner::Source(lowered.owner)),
        body: lowered.body,
    };
    let key = super::admitted_step_relation_key(package_name, &content, &lowered.location, exact)?;
    Ok((
        super::SemanticNode {
            key,
            recursion: None,
            nominal: None,
            content,
        },
        code_roots,
    ))
}

/// `esc(x)` of FR-488 "Slot node names": each UTF-8 byte of `x` that is an
/// ASCII letter or digit as itself, `_` as `__`, any other byte as `_x` and
/// two uppercase hexadecimal digits.
pub(crate) fn esc(text: &str) -> String {
    let mut escaped = String::with_capacity(text.len());
    for byte in text.bytes() {
        match byte {
            b'_' => escaped.push_str("__"),
            byte if byte.is_ascii_alphanumeric() => escaped.push(char::from(byte)),
            byte => escaped.push_str(&format!("_x{byte:02X}")),
        }
    }
    escaped
}

/// The identifier-safe name of the parameter node of a conjunct's step-label
/// read (FR-488 "Slot node names"); `None` for `stutter`, which has no slot,
/// and for an argument read whose operation is not written `T::name`.
pub(crate) fn read_slot_name(read: &StepRead, written: Option<&str>) -> Option<String> {
    match read {
        StepRead::Operation { trace } => Some(format!("op_s{}", esc(trace))),
        StepRead::Receiver { trace, .. } => Some(format!("rcv_s{}", esc(trace))),
        StepRead::Argument(argument) => {
            let (object, name) = written?.rsplit_once("::")?;
            Some(format!(
                "arg_s{}_s{}_s{}_s{}",
                esc(argument.trace()),
                esc(object),
                esc(name),
                esc(argument.parameter())
            ))
        }
        StepRead::Stutter => None,
    }
}

/// The atom slots the clause's formula reaches, in slot order: every slot a
/// `holds` atom's condition reads (FSpec FR-402 "Wrapper slot scope").
fn reached_slots(clause: &HyperClauseDraft) -> Vec<usize> {
    let count = clause.atom_slots().len();
    let mut reached = vec![false; count];
    for (_, condition, _) in clause.atom_conditions() {
        for node in condition.body().root().descendants() {
            if let NodeKind::Local(slot) = node.kind() {
                if let Some(held) = reached.get_mut(*slot) {
                    *held = true;
                }
            }
        }
    }
    (0..count).filter(|slot| reached[*slot]).collect()
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use ix_trace_rs::trace;

    use super::esc;

    /// FR-488-AC-23: `esc` is the byte-wise encoding of FR-488 "Slot node
    /// names", and `slot_s<p>_s<t>` is injective over underscores, `s`, `x`,
    /// digits and non-ASCII text.
    #[trace("TC-1266", "FR-488-AC-23")]
    #[test]
    fn slot_names_are_identifier_safe_and_injective() {
        assert_eq!(esc("a_b"), "a__b");
        assert_eq!(esc("é"), "_xC3_xA9");
        assert_eq!(esc("a.b"), "a_x2Eb");
        let fields = [
            "a", "a_b", "b", "_", "s", "x", "7", "é", "a_sb", "_sa", "", "a__b",
        ];
        let mut seen = std::collections::BTreeMap::new();
        for p in fields {
            for t in fields {
                let name = format!("slot_s{}_s{}", esc(p), esc(t));
                assert!(
                    name.bytes()
                        .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_'),
                    "{name}"
                );
                assert_eq!(seen.insert(name.clone(), (p, t)), None, "{name}");
            }
        }
        assert_eq!(
            format!("slot_s{}_s{}", esc("a"), esc("b_c")),
            "slot_sa_sb__c"
        );
        assert_eq!(
            format!("slot_s{}_s{}", esc("a_b"), esc("c")),
            "slot_sa__b_sc"
        );
    }
}
