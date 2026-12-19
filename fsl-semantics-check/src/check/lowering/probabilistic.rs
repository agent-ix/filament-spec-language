// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-498: the `claim`/`probabilistic_claim` node each checked probabilistic
//! claim lowers to, with its one declared `claim` occurrence.
//!
//! The producer keys the node structurally under FSpec FR-322's
//! `{package, path, ordinal}` rule: path `["claim", "probabilistic_claim", name, ...]`, the nodes the claim reads
//! following the name (FSpec FR-640), and an ordinal that ranks the claims sharing that path by their
//! written content ([`fsl_foundation::SignificantContent`]). No span, source position
//! or declaration order enters the key, so permuting the declarations keys
//! every claim as before; claims written identically are indistinguishable,
//! so which of them takes which rank is unobservable. The node's body is written by S4 from the nodes the claim reads.

use filament_checked::model::timed::ClockPlaceStep;
use std::collections::{hash_map, BTreeMap};

use filament_contract_model::CheckedUseLocationSlot as UseSlot;
use filament_exact::{NodeKey, PathSegment, Rational, ValueType};
use fsl_forms::DeclaredClauseKind;
use fsl_foundation::walk::{fold, Entered, Flow, Fold, Kids};
use ix_trace_rs::implements;

use super::temporal::{stage_fault, FormulaCondition, FormulaInput};
use super::timed_clause::ClaimConstraintInput;
use super::{
    collection_kind, literal_operand_text, Binder, Binders, FunctionInput, Lowering, ModelClause,
    NodeContent, NodeRef, SemanticNode, FUNCTION_BODY,
};
use crate::check::family::OccurrenceRole;
use crate::check::node_key::{
    Binding, BindingValue, BodyTerm, GroupMember, GroupTerm, LeafTerm, LiteralValue, MemberTerm,
    NodeTag, TupleMember, TupleTerm,
};
use crate::check::probabilistic::{
    ActivationDraft, ClaimDraft, ClockPartDraft, EventDraft, FractionDraft, MeasureDraft,
    PredicateDraft, ProbFormDraft, ProbabilisticModelDraft, ReachDraft, RewardDraft, Statement,
    TemporalFormulaDraft,
};
use crate::check::refusal::SemanticCheckRefusal;
use crate::check::timed_model::{clock_fields, ClockFieldDraft};
use crate::check::{
    clock_part_order, sort_clock_constraints, ClockConstraintOrder, ClockStepOrder, SlotMaximum,
};
use filament_checked::model::probabilistic::{Bound, Weighting};
use filament_checked::model::task::ClockOp;
use filament_semantic_value::location::ExpressionLocation as Location;

/// What lowering wrote for one reward: the node of the object type that
/// declares its operation, its clause function, and the operand that names the
/// function's content.
#[derive(Debug)]
pub(crate) struct LoweredReward {
    pub(crate) declaring: NodeKey,
    pub(crate) function: NodeKey,
    pub(crate) operand: PathSegment,
}

/// The semantic form of a probabilistic claim's node.
const FORM: &str = "probabilistic_claim";

impl Lowering<'_> {
    /// FSpec FR-640 "Emission": root the nodes a checked random parameter or
    /// workload refers to, so a package that emits it holds them: the model
    /// node of each declaring type and of each workload's model type, and the
    /// type node of each random parameter, which brings the unit of a
    /// quantity and the variant type, with its case nodes, of an enum.
    pub(crate) fn probabilistic_declarations(
        &mut self,
        model: &ProbabilisticModelDraft,
    ) -> Result<Vec<Option<LoweredReward>>, SemanticCheckRefusal> {
        for random in model.random_parameters() {
            let at = crate::check::probabilistic::declaration_location(random.declared());
            self.poll(&at)?;
            if let Some(declaring) = random.operation().declaring_key() {
                self.rooted_model_node(declaring, &at)?;
            }
            if let NodeRef::Admitted(key) = self.type_ref(random.value_type(), &at)? {
                self.record_generated(key, &at)?;
            }
        }
        for workload in model.workloads() {
            let at = crate::check::probabilistic::declaration_location(workload.declared());
            self.poll(&at)?;
            for (operation, _) in workload.operations() {
                if let Some(declaring) = operation.declaring_key() {
                    self.rooted_model_node(declaring, &at)?;
                }
            }
            if let Some(model) = workload.model_key() {
                self.rooted_model_node(model, &at)?;
            }
        }
        for delay in model.delays() {
            let at = crate::check::probabilistic::declaration_location(delay.declared());
            self.poll(&at)?;
            if let Some(declaring) = delay.operation().declaring_key() {
                self.rooted_model_node(declaring, &at)?;
            }
        }
        // Functions of one owner share a key path and take their ordinals in
        // the order they are lowered, so the rewards are lowered by
        // (operation, name), not by declaration order: writing them in
        // another order changes no key.
        let rewards = model.rewards();
        let mut order: Vec<usize> = (0..rewards.len()).collect();
        order.sort_by(|&left, &right| {
            (rewards[left].operation().key(), rewards[left].name())
                .cmp(&(rewards[right].operation().key(), rewards[right].name()))
        });
        let mut keys: Vec<Option<LoweredReward>> = std::iter::repeat_with(|| None)
            .take(rewards.len())
            .collect();
        for at in order {
            keys[at] = self.reward_function(&rewards[at])?;
        }
        Ok(keys)
    }

    /// The model node of `declaration`, given a `generated` occurrence at
    /// `at` when nothing else recorded one.
    fn rooted_model_node(
        &mut self,
        declaration: &filament_checked::key::DeclarationKey,
        at: &crate::check::Location,
    ) -> Result<(), SemanticCheckRefusal> {
        let key = self.model_node(declaration, at)?;
        self.record_generated(key, at)?;
        Ok(())
    }

    /// Give `key` a `generated` occurrence at `at` when nothing else recorded
    /// one, which places the nodes it brings with it at the declaration.
    fn record_generated(
        &mut self,
        key: NodeKey,
        at: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        if !self.occurrences.has(key.clone()) {
            self.record(key, OccurrenceRole::Generated, at.clone())?;
        }
        Ok(())
    }

    /// Key and add the node of each of `claims`, recording its one `claim`
    /// occurrence at the claim's declaration. The keys are in `claims`'
    /// order. `model` holds what the claims read and `rewards` the function
    /// node and content operand of each of its rewards, in its order.
    #[implements("FR-531-AC-65")]
    pub(crate) fn probabilistic_claims(
        &mut self,
        model: &ProbabilisticModelDraft,
        rewards: &[Option<LoweredReward>],
    ) -> Result<Vec<(NodeKey, Option<NodeKey>, Statement)>, SemanticCheckRefusal> {
        let claims = model.claims();
        let exact = self.exact();
        let mut reward_keys: Vec<Option<NodeKey>> = Vec::with_capacity(rewards.len());
        for (reward, lowered) in model.rewards().iter().zip(rewards) {
            reward_keys.push(match lowered {
                None => None,
                Some(lowered) => Some(
                    reward
                        .node_key_over(
                            &self.package_name,
                            &lowered.declaring,
                            &lowered.operand,
                            exact,
                        )
                        .map_err(super::stopped(&reward.declaration_location()))?,
                ),
            });
        }
        let reward_units: Vec<Option<NodeKey>> = rewards
            .iter()
            .map(|lowered| {
                lowered
                    .as_ref()
                    .and_then(|lowered| self.reward_unit(&lowered.function))
            })
            .collect();
        let mut paths: Vec<Vec<PathSegment>> = Vec::with_capacity(claims.len());
        let mut lowered: Vec<(Option<NodeKey>, Statement, ClaimUses)> =
            Vec::with_capacity(claims.len());
        for claim in claims {
            let mut path = claim
                .reads(&self.package_name, model, &reward_keys, self.exact())
                .map_err(super::stopped(&claim.declaration_location()))?
                .operands();
            let (over, scope) = self.claim_scope(claim)?;
            let reward_unit = claim.reward_read().and_then(|name| {
                model
                    .rewards()
                    .iter()
                    .zip(&reward_units)
                    .find(|(reward, _)| {
                        reward.name() == name
                            && reward.operation().declaring_key().is_some_and(|declaring| {
                                declaring.package == claim.subject.package.identity
                            })
                    })
                    .and_then(|(_, unit)| unit.clone())
            });
            let (statement, uses) =
                self.claim_statement(claim, over.as_ref(), scope, reward_unit.as_ref())?;
            statement.spell(&mut path);
            paths.push(path);
            lowered.push((over, statement, uses));
        }
        let mut ranked: Vec<(usize, &ClaimDraft)> = claims.iter().enumerate().collect();
        // Within one name and path, by content; equal content is equal
        // claims, whose tie order is unobservable.
        ranked.sort_by(|(left_at, left), (right_at, right)| {
            (&left.name, &paths[*left_at])
                .cmp(&(&right.name, &paths[*right_at]))
                .then_with(|| left.content.cmp(&right.content))
        });
        let mut ordinals = Vec::with_capacity(ranked.len());
        let mut ordinal = 0_u64;
        let mut previous: Option<(&str, &[PathSegment])> = None;
        for &(index, claim) in &ranked {
            let path = (claim.name.as_str(), paths[index].as_slice());
            if previous == Some(path) {
                ordinal += 1;
            } else {
                ordinal = 0;
            }
            previous = Some(path);
            ordinals.push(ordinal);
        }
        let mut keys = Vec::with_capacity(claims.len());
        for ((index, claim), ordinal) in ranked.into_iter().zip(ordinals) {
            let operands = std::mem::take(&mut paths[index]);
            let (key, claim_record) = self.probabilistic_claim(claim, operands, ordinal)?;
            let (over, statement, uses) = lowered[index].clone();
            self.capture_owner(
                claim_record,
                uses.direct,
                uses.formula,
                &claim.declaration_location(),
            )?;
            keys.push((index, (key, over, statement)));
        }
        keys.sort_by_key(|(index, _)| *index);
        Ok(keys.into_iter().map(|(_, key)| key).collect())
    }

    /// Add `claim`'s node at `ordinal` of the path its name and the nodes it
    /// reads (`operands`) make. The body is written by S4, which holds those
    /// nodes.
    #[implements("FR-531-AC-65")]
    fn probabilistic_claim(
        &mut self,
        claim: &ClaimDraft,
        operands: Vec<PathSegment>,
        ordinal: u64,
    ) -> Result<(NodeKey, usize), SemanticCheckRefusal> {
        let at = claim.declaration_location();
        self.poll(&at)?;
        let mut path = Vec::with_capacity(operands.len() + 1);
        path.push(PathSegment::Text(claim.name.clone()));
        path.extend(operands);
        let exact = self.exact();
        let key = super::super::derived_node_key(
            &self.package_name,
            NodeTag::Claim,
            FORM,
            path,
            ordinal,
            exact.bounds(),
            exact.storage(),
        )
        .map_err(super::stopped(&at))?;
        match self.graph.nodes.entry(key.clone()) {
            hash_map::Entry::Vacant(slot) => {
                slot.insert(SemanticNode {
                    key: key.clone(),
                    recursion: None,
                    nominal: None,
                    content: NodeContent {
                        node_tag: NodeTag::Claim,
                        semantic_form: FORM,
                        semantic_type: None,
                        declaration: None,
                        owner: None,
                        owner_model: None,
                        body: BodyTerm::aggregate(Vec::new()),
                    },
                });
            }
            hash_map::Entry::Occupied(_) => {
                return Err(stage_fault(&at, "probabilistic-claim-key-is-unheld"));
            }
        }
        let claim_record = self.selected_record(key.clone().into(), OccurrenceRole::Claim, &at)?;
        Ok((key, claim_record))
    }
}

impl Lowering<'_> {
    /// FSpec FR-640 `reward`: the clause function of `reward`'s expression,
    /// owned by the operation member it is declared on (FR-094), with a
    /// parameter for each of the operation's parameters in declared order,
    /// the random ones included. A reward whose operation names no declaring
    /// object type lowers to nothing, and emission refuses it with its locus.
    ///
    /// The function's clause kind is `reward` (FSpec FR-322): a precondition
    /// consumer never reads it as a guard and no `operation_bodies` row is
    /// demanded for the operation. Rewards are lowered after every other
    /// clause function and rank by (operation key, reward name) (FR-640
    /// "Reward identity"). A reward on a source-declared operation is a
    /// `SourceOwner` declaration `[type, operation, "reward", name]`.
    fn reward_function(
        &mut self,
        reward: &RewardDraft,
    ) -> Result<Option<LoweredReward>, SemanticCheckRefusal> {
        let at = reward.declaration_location();
        self.poll(&at)?;
        let operation = reward.operation();
        let Some(declaring) = operation.declaring_key() else {
            return Ok(None);
        };
        let declaring_node = self.model_node(declaring, &at)?;
        self.record_generated(declaring_node.clone(), &at)?;
        let source_declaration = if operation.model().is_empty() {
            let type_name =
                crate::model::intake::type_identity_segment(&declaring.package, &declaring.node)
                    .ok_or_else(|| stage_fault(&at, "reward-source-type-is-named"))?;
            Some(vec![
                type_name.to_owned(),
                operation.name().to_owned(),
                "reward".to_owned(),
                reward.name().to_owned(),
            ])
        } else {
            None
        };
        let clause = ModelClause {
            declaration: operation.key().clone(),
            kind: DeclaredClauseKind::Reward,
            source_declaration,
        };
        let location = reward.evaluation_location();
        let name = format!("{}::{}", operation.name(), reward.name());
        let input = FunctionInput {
            name: &name,
            kind: fsl_forms::DeclarationKind::Function,
            location: &location,
            parameters: reward.parameters(),
            parameter_spans: None,
            result: reward.value_type(),
            body: reward.expression(),
            body_slots: reward.slot_names(),
            measure: None,
            measure_slots: &[],
            population_targets: &[],
            result_population_target: None,
            clause: Some(&clause),
        };
        // No function-table slot belongs to a reward.
        let index = self.functions.len();
        let NodeRef::Admitted(function) = self.function(index, &input)? else {
            return Err(stage_fault(&at, "reward-function-is-keyed"));
        };
        let operand = self
            .function_body_operand(&function)
            .map_err(super::stopped(&at))?
            .ok_or_else(|| stage_fault(&at, "reward-function-has-a-body"))?;
        Ok(Some(LoweredReward {
            declaring: declaring_node,
            function,
            operand,
        }))
    }

    /// The operand that names what the function node `function` computes:
    /// the key of the node its `body` binding references, which is keyed by
    /// that expression's content, or a literal body's text. The expression
    /// was lowered once, under the lowering's own charge, so this reads one
    /// binding and walks nothing.
    #[ix_trace_rs::string_edge]
    fn function_body_operand(
        &self,
        function: &NodeKey,
    ) -> Result<Option<PathSegment>, filament_exact::Stop> {
        let Some(BodyTerm::Aggregate(aggregate)) =
            self.graph.nodes.get(function).map(|node| node.body())
        else {
            return Ok(None);
        };
        aggregate
            .members
            .iter()
            .find_map(|member| {
                let MemberTerm::Binding(Binding { name, value, .. }) = member else {
                    return None;
                };
                if name != FUNCTION_BODY {
                    return None;
                }
                match value {
                    BindingValue::Leaf(LeafTerm::Reference {
                        target: NodeRef::Admitted(key),
                    }) => Some(Ok(PathSegment::Node(key.clone()))),
                    BindingValue::Leaf(LeafTerm::Literal { value, .. }) => {
                        Some(literal_operand_text(value, self.exact()).map(PathSegment::Text))
                    }
                    _ => None,
                }
            })
            .transpose()
    }
}

/// What a claim's statement is lowered against: the binders its predicates
/// see, the Boolean type node, the claim's location and the units its
/// quantities are in.
struct StatementCx<'c> {
    claim: &'c ClaimDraft,
    scope: &'c [Binder],
    boolean: &'c NodeKey,
    at: &'c Location,
    reward_unit: Option<&'c NodeKey>,
}

#[derive(Clone, Default)]
struct ClaimUses {
    direct: Vec<(UseSlot, Option<usize>)>,
    formula: Option<usize>,
}

/// The type of a bound's value (FSpec FR-640 "Exact-value positions").
enum Threshold {
    Rational,
    Integer,
    Quantity(NodeKey),
}

impl Lowering<'_> {
    /// The builtin scalar type node `form`, located at the claim, which the
    /// claim's body reads but its S3 node does not yet reference.
    fn claim_scalar(
        &mut self,
        form: &'static str,
        at: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let key = self.scalar(form, at)?;
        self.record_generated(key.clone(), at)?;
        Ok(key)
    }

    /// The `value`/`parameter` node of a claim's `over`, and the binders its
    /// predicates see: `over` at slot 0, then the trigger.
    fn claim_scope(
        &mut self,
        claim: &ClaimDraft,
    ) -> Result<(Option<NodeKey>, Vec<Binder>), SemanticCheckRefusal> {
        let mut scope = Vec::new();
        let over = match &claim.over {
            None => None,
            Some(over) => {
                let at = claim.over_location();
                let semantic_type = self.binder_type(&over.value_type, None, &at)?;
                let parameter = self.parameter(&over.name, 0, semantic_type.clone(), &at)?;
                self.record(semantic_type.clone(), OccurrenceRole::Type, at)?;
                scope.push(Binder {
                    slot: 0,
                    parameter: parameter.clone().into(),
                    semantic_type: semantic_type.into(),
                });
                Some(parameter)
            }
        };
        Ok((over, scope))
    }

    /// The unit node a quantity bound of the reward whose function is
    /// `function` is in, or `None` for an integer reward.
    #[ix_trace_rs::string_edge]
    fn reward_unit(&self, function: &NodeKey) -> Option<NodeKey> {
        let nodes = &self.graph.nodes;
        let value_type = nodes
            .get(function)?
            .content
            .semantic_type
            .as_ref()?
            .admitted()?
            .clone();
        let node = nodes.get(&value_type)?;
        match node.content.semantic_form {
            "unit" | "compound_unit" => Some(value_type),
            "carried_quantity" | "bounded_quantity" => {
                let BodyTerm::Aggregate(aggregate) = &node.content.body else {
                    return None;
                };
                aggregate.members.iter().find_map(|member| {
                    let MemberTerm::Binding(Binding { name, value, .. }) = member else {
                        return None;
                    };
                    match value {
                        BindingValue::Leaf(leaf) if name == "unit" => {
                            leaf.reference_target()?.admitted().cloned()
                        }
                        _ => None,
                    }
                })
            }
            _ => None,
        }
    }

    /// The claim's `form`, `over`, `activation` and `confidence` bindings as
    /// a statement, lowering the predicates, formula and trigger it reads.
    #[implements("FR-531-AC-65")]
    fn claim_statement(
        &mut self,
        claim: &ClaimDraft,
        over: Option<&NodeKey>,
        mut scope: Vec<Binder>,
        reward_unit: Option<&NodeKey>,
    ) -> Result<(Statement, ClaimUses), SemanticCheckRefusal> {
        let at = claim.declaration_location();
        let boolean = self.type_node(&ValueType::Boolean, &at)?;
        let trigger = match &claim.activation {
            ActivationDraft::Origin => None,
            ActivationDraft::Each {
                binder, value_type, ..
            } => {
                let trigger_at = claim.declaration_location();
                let semantic_type = self.binder_type(value_type, None, &trigger_at)?;
                let level = scope.len();
                let parameter =
                    self.parameter(binder, level, semantic_type.clone(), &trigger_at)?;
                self.record(semantic_type.clone(), OccurrenceRole::Type, trigger_at)?;
                scope.push(Binder {
                    slot: level,
                    parameter: parameter.clone().into(),
                    semantic_type: semantic_type.into(),
                });
                Some(parameter)
            }
        };
        let cx = StatementCx {
            claim,
            scope: &scope,
            boolean: &boolean,
            at: &at,
            reward_unit,
        };
        let mut uses = ClaimUses::default();
        let form = self.form_statement(&cx, &mut uses)?;
        let over = over.map_or_else(
            || Statement::Aggregate(Vec::new()),
            |over| Statement::Ref(over.clone()),
        );
        let activation = match (&claim.activation, trigger) {
            (
                ActivationDraft::Each {
                    guard,
                    guard_slot_names,
                    ..
                },
                Some(trigger),
            ) => {
                let guard = match guard {
                    Some(guard) => {
                        let mut binders = Binders::new(guard_slot_names, &scope);
                        let term = self.captured_expression(guard.root(), &mut binders)?;
                        uses.direct.push((UseSlot::ActivationGuard, term.edge));
                        self.statement_ref(term.term, &cx)?
                    }
                    None => {
                        uses.direct.push((UseSlot::ActivationGuard, None));
                        self.true_literal(&cx)?
                    }
                };
                Statement::Aggregate(vec![
                    ("kind", Statement::Text("each".into())),
                    ("trigger", Statement::Ref(trigger)),
                    ("guard", guard),
                ])
            }
            _ => Statement::Aggregate(vec![("kind", Statement::Text("origin".into()))]),
        };
        let confidence = match &claim.confidence {
            None => Statement::Aggregate(Vec::new()),
            Some(confidence) => {
                let rational = self.claim_scalar("rational", &at)?;
                let exact = self.exact();
                let spell = |value| {
                    Statement::rational(rational.clone(), value, exact.bounds(), exact.storage())
                        .map_err(super::stopped(&at))
                };
                Statement::Aggregate(vec![
                    ("alpha", spell(confidence.alpha())?),
                    ("beta", spell(confidence.beta())?),
                    ("indifference", spell(confidence.indifference())?),
                ])
            }
        };
        Ok((
            Statement::Aggregate(vec![
                ("form", form),
                ("over", over),
                ("activation", activation),
                ("confidence", confidence),
            ]),
            uses,
        ))
    }

    /// The `value`/`literal` node of the Boolean constant `true`.
    fn true_literal(&mut self, cx: &StatementCx<'_>) -> Result<Statement, SemanticCheckRefusal> {
        let key = self.insert(
            cx.at,
            NodeTag::Value,
            "literal",
            Some(cx.boolean.clone()),
            None,
            BodyTerm::literal(cx.boolean.clone(), LiteralValue::Boolean(true)),
        )?;
        self.record(key.clone(), OccurrenceRole::Expression, cx.at.clone())?;
        Ok(Statement::Ref(key))
    }

    /// The reference to the node of a lowered Boolean `term`: the node it is,
    /// or the `value`/`literal` node of a constant.
    fn statement_ref(
        &mut self,
        term: LeafTerm,
        cx: &StatementCx<'_>,
    ) -> Result<Statement, SemanticCheckRefusal> {
        if let Some(target) = term.reference_target() {
            return target
                .admitted()
                .cloned()
                .map(Statement::Ref)
                .ok_or_else(|| stage_fault(cx.at, "claim-predicate-is-keyed"));
        }
        let key = self.insert(
            cx.at,
            NodeTag::Value,
            "literal",
            Some(cx.boolean.clone()),
            None,
            BodyTerm::Leaf(term),
        )?;
        self.record(key.clone(), OccurrenceRole::Expression, cx.at.clone())?;
        Ok(Statement::Ref(key))
    }

    /// The reference to the node of `predicate`.
    ///
    /// A claim predicate that reads a clock (FSpec FR-322 "Clock-reading
    /// predicate expression") lowers to its `clock_predicate` expression
    /// node: `parts`, one aggregate for each part holding the `predicate`
    /// binding (the node of its data predicate, or of the literal `true`)
    /// and a reference to each of its `clock_constraint` nodes. A part's
    /// constraints are listed in the order of [`ClockConstraintOrder`],
    /// which the package writer sorts them by, and the parts by their key
    /// nodes in turn, so the node holds the key the writer gives it.
    #[implements("FR-254-AC-14")]
    fn predicate_statement(
        &mut self,
        predicate: &PredicateDraft,
        cx: &StatementCx<'_>,
    ) -> Result<Statement, SemanticCheckRefusal> {
        fold(
            &mut PredicateWalk {
                marker: std::marker::PhantomData,
                lowering: self,
                cx,
            },
            PredicateNode::Predicate(predicate),
        )
    }

    fn bound_statement(
        &mut self,
        bound: &Bound,
        threshold: &Threshold,
        cx: &StatementCx<'_>,
    ) -> Result<Statement, SemanticCheckRefusal> {
        let (direction, value) = match bound {
            Bound::AtLeast(value) => ("at_least", value),
            Bound::AtMost(value) => ("at_most", value),
        };
        let value = match threshold {
            Threshold::Rational => {
                let ty = self.claim_scalar("rational", cx.at)?;
                let exact = self.exact();
                Statement::rational(ty, value, exact.bounds(), exact.storage())
                    .map_err(super::stopped(cx.at))?
            }
            Threshold::Integer => Statement::Exact {
                kind: "integer",
                ty: self.claim_scalar("integer", cx.at)?,
                text: self
                    .exact()
                    .text(value.numerator())
                    .map_err(super::stopped(cx.at))?,
            },
            Threshold::Quantity(unit) => {
                let exact = self.exact();
                Statement::quantity(unit.clone(), value, exact.bounds(), exact.storage())
                    .map_err(super::stopped(cx.at))?
            }
        };
        Ok(Statement::Aggregate(vec![
            ("direction", Statement::Text(direction.into())),
            ("value", value),
        ]))
    }

    /// A window of `ticks` steps, or `timed` in the model's time unit.
    fn window_statement(
        &mut self,
        ticks: u64,
        timed: Option<&Rational>,
        cx: &StatementCx<'_>,
    ) -> Result<Statement, SemanticCheckRefusal> {
        match (timed, cx.claim.time_unit.clone()) {
            (Some(timed), Some(unit)) => {
                let exact = self.exact();
                Statement::quantity(unit, timed, exact.bounds(), exact.storage())
                    .map_err(super::stopped(cx.at))
            }
            // FSpec FR-640 rule 7.3: a window over a timed subject is a time
            // quantity, so a step count there has no spelling.
            (None, Some(_)) => Err(stage_fault(cx.at, "step-window-on-a-timed-subject")),
            _ => Ok(Statement::integer(
                self.claim_scalar("integer", cx.at)?,
                ticks,
            )),
        }
    }

    /// The `weighting` binding of a measure weighted by `weight` (FR-498):
    /// `none`, `reward` (the claim's `reward` binding names the reward) or
    /// `delay` (FR-186 delay weighting, which reads the subject's delays and
    /// no reward).
    fn weighting_statement(weight: Option<&Weighting>) -> Statement {
        let kind = match weight {
            None => "none",
            Some(Weighting::Reward(_)) => "reward",
            Some(Weighting::Delay) => "delay",
        };
        Statement::Aggregate(vec![("kind", Statement::Text(kind.into()))])
    }

    fn fraction_statement(
        &mut self,
        fraction: &FractionDraft,
        cx: &StatementCx<'_>,
    ) -> Result<Statement, SemanticCheckRefusal> {
        let predicate = self.predicate_statement(&fraction.predicate, cx)?;
        let window = self.window_statement(fraction.window, fraction.timed_window.as_ref(), cx)?;
        Ok(Statement::Aggregate(vec![
            ("kind", Statement::Text("fraction".into())),
            ("predicate", predicate),
            ("window", window),
            (
                "weighting",
                Self::weighting_statement(fraction.weight.as_ref()),
            ),
        ]))
    }

    /// The statement of `measure` and the type of a bound on it.
    fn measure_statement(
        &mut self,
        measure: &MeasureDraft,
        cx: &StatementCx<'_>,
    ) -> Result<(Statement, Threshold), SemanticCheckRefusal> {
        let time = || {
            cx.claim
                .time_unit
                .clone()
                .ok_or_else(|| stage_fault(cx.at, "elapsed-claim-has-a-time-unit"))
        };
        let threshold = match measure {
            MeasureDraft::Accumulate { .. } => cx.reward_unit.map_or(Threshold::Rational, |unit| {
                Threshold::Quantity(unit.clone())
            }),
            MeasureDraft::Steps { .. } => Threshold::Integer,
            MeasureDraft::Elapsed { .. } => Threshold::Quantity(time()?),
            MeasureDraft::Fraction(_) => Threshold::Rational,
        };
        let statement = match measure {
            MeasureDraft::Accumulate {
                from,
                until,
                within,
                timed_within,
                ..
            }
            | MeasureDraft::Steps {
                from,
                until,
                within,
                timed_within,
            } => {
                let kind = if matches!(measure, MeasureDraft::Steps { .. }) {
                    "steps"
                } else {
                    "accumulate"
                };
                let from = self.predicate_statement(from, cx)?;
                let until = self.predicate_statement(until, cx)?;
                let within = self.window_statement(*within, timed_within.as_ref(), cx)?;
                Statement::Aggregate(vec![
                    ("kind", Statement::Text(kind.into())),
                    ("from", from),
                    ("until", until),
                    ("within", within),
                ])
            }
            MeasureDraft::Elapsed {
                from,
                until,
                within,
                ..
            } => {
                let from = self.predicate_statement(from, cx)?;
                let until = self.predicate_statement(until, cx)?;
                let exact = self.exact();
                let within = Statement::quantity(time()?, within, exact.bounds(), exact.storage())
                    .map_err(super::stopped(cx.at))?;
                Statement::Aggregate(vec![
                    ("kind", Statement::Text("elapsed".into())),
                    ("from", from),
                    ("until", until),
                    ("within", within),
                ])
            }
            MeasureDraft::Fraction(fraction) => self.fraction_statement(fraction, cx)?,
        };
        Ok((statement, threshold))
    }

    #[implements("FR-531-AC-65")]
    fn form_statement(
        &mut self,
        cx: &StatementCx<'_>,
        uses: &mut ClaimUses,
    ) -> Result<Statement, SemanticCheckRefusal> {
        let kind = |name: &str| ("kind", Statement::Text(name.to_owned()));
        let reward = || {
            cx.reward_unit.map_or(Threshold::Rational, |unit| {
                Threshold::Quantity(unit.clone())
            })
        };
        Ok(match &cx.claim.form {
            ProbFormDraft::Probability { bound, event } => {
                let event = match event {
                    EventDraft::Formula { formula, .. } => {
                        let (root, nodes, capture) = self.formula_statement(formula, cx)?;
                        uses.formula = Some(capture);
                        Statement::Aggregate(vec![
                            kind("formula"),
                            ("formula", Statement::Formula { root, nodes }),
                        ])
                    }
                    EventDraft::Compare { measure, bound } => {
                        let (measure, threshold) = self.measure_statement(measure, cx)?;
                        let bound = self.bound_statement(bound, &threshold, cx)?;
                        Statement::Aggregate(vec![
                            kind("compare"),
                            ("measure", measure),
                            ("bound", bound),
                        ])
                    }
                };
                let bound = self.bound_statement(bound, &Threshold::Rational, cx)?;
                Statement::Aggregate(vec![
                    kind("probability"),
                    ("event", event),
                    ("bound", bound),
                ])
            }
            ProbFormDraft::Quantile {
                q,
                measure,
                threshold,
            } => {
                let ty = self.claim_scalar("rational", cx.at)?;
                let exact = self.exact();
                let level = Statement::rational(ty, q, exact.bounds(), exact.storage())
                    .map_err(super::stopped(cx.at))?;
                let (measure, kind_of) = self.measure_statement(measure, cx)?;
                let bound = self.bound_statement(threshold, &kind_of, cx)?;
                Statement::Aggregate(vec![
                    kind("quantile"),
                    ("level", level),
                    ("measure", measure),
                    ("bound", bound),
                ])
            }
            ProbFormDraft::MeanOfFraction { bound, fraction } => {
                let measure = self.fraction_statement(fraction, cx)?;
                let bound = self.bound_statement(bound, &Threshold::Rational, cx)?;
                Statement::Aggregate(vec![
                    kind("mean_of_fraction"),
                    ("measure", measure),
                    ("bound", bound),
                ])
            }
            ProbFormDraft::LongRunFraction {
                bound,
                predicate,
                weight,
            } => {
                let predicate = self.predicate_statement(predicate, cx)?;
                let bound = self.bound_statement(bound, &Threshold::Rational, cx)?;
                Statement::Aggregate(vec![
                    kind("long_run_fraction"),
                    ("predicate", predicate),
                    ("weighting", Self::weighting_statement(weight.as_ref())),
                    ("bound", bound),
                ])
            }
            ProbFormDraft::Reach { bound, target } => {
                let target = match target {
                    ReachDraft::Eventually(predicate) | ReachDraft::Always(predicate) => {
                        let name = if matches!(target, ReachDraft::Always(_)) {
                            "always"
                        } else {
                            "eventually"
                        };
                        let predicate = self.predicate_statement(predicate, cx)?;
                        Statement::Aggregate(vec![kind(name), ("predicate", predicate)])
                    }
                    ReachDraft::Until(left, right) => {
                        let left = self.predicate_statement(left, cx)?;
                        let right = self.predicate_statement(right, cx)?;
                        Statement::Aggregate(vec![kind("until"), ("left", left), ("right", right)])
                    }
                };
                let bound = self.bound_statement(bound, &Threshold::Rational, cx)?;
                Statement::Aggregate(vec![kind("reach"), ("target", target), ("bound", bound)])
            }
            ProbFormDraft::ExpectedReward { bound, until, .. } => {
                let until = self.predicate_statement(until, cx)?;
                let bound = self.bound_statement(bound, &reward(), cx)?;
                Statement::Aggregate(vec![
                    kind("expected_reward"),
                    ("until", until),
                    ("bound", bound),
                ])
            }
            ProbFormDraft::MeanTime { bound, until } => {
                let unit = cx
                    .claim
                    .time_unit
                    .clone()
                    .ok_or_else(|| stage_fault(cx.at, "elapsed-claim-has-a-time-unit"))?;
                let until = self.predicate_statement(until, cx)?;
                let bound = self.bound_statement(bound, &Threshold::Quantity(unit), cx)?;
                Statement::Aggregate(vec![
                    kind("expected_elapsed"),
                    ("until", until),
                    ("bound", bound),
                ])
            }
        })
    }

    /// The `temporal`/`formula` node of an event formula, its `holds` atoms
    /// lowered in the claim's binders.
    #[implements("FR-531-AC-65")]
    fn formula_statement(
        &mut self,
        formula: &TemporalFormulaDraft,
        cx: &StatementCx<'_>,
    ) -> Result<(NodeKey, Vec<NodeKey>, usize), SemanticCheckRefusal> {
        let conditions: BTreeMap<usize, FormulaCondition<'_>> = formula
            .conditions()
            .iter()
            .map(|(index, predicate)| {
                let root = predicate.body().ok_or_else(|| {
                    stage_fault(cx.at, "a-package-predicate-has-no-source-body-to-lower")
                })?;
                Ok((
                    *index,
                    FormulaCondition {
                        root,
                        slot_names: predicate.slot_names(),
                    },
                ))
            })
            .collect::<Result<_, SemanticCheckRefusal>>()?;
        let aggregates = BTreeMap::new();
        let at = cx.at.clone();
        self.captured_temporal_formula_nodes(
            &FormulaInput {
                formula: formula.formula(),
                node_site: &|node| {
                    // An interval-bearing operator is located at its own
                    // application (FSpec FR-322 "Authored temporal interval
                    // members"); every other node at the claim.
                    let written = formula.formula().nodes().get(node).is_some_and(|node| {
                        matches!(
                            node,
                            filament_checked::model::temporal::FormulaNode::Unary {
                                interval: Some(_),
                                ..
                            } | filament_checked::model::temporal::FormulaNode::Binary {
                                interval: Some(_),
                                ..
                            }
                        )
                    });
                    if written {
                        cx.claim.application_location(node)
                    } else {
                        at.clone()
                    }
                },
                conditions: &conditions,
                aggregates: &aggregates,
                root_site: cx.at,
                tick_intervals: false,
                interval_site: Some(&|node| cx.claim.interval_location(node)),
                written_interval: None,
            },
            cx.boolean.clone(),
            cx.scope,
        )
    }
}

/// The rank of a clock comparison in a constraint's order key: `<`, `<=`,
/// `=`, `>=`, `>` are 0 to 4, the order the package's `ClockComparison`
/// declares.
const fn clock_comparison_rank(op: ClockOp) -> u64 {
    match op {
        ClockOp::Less => 0,
        ClockOp::LessOrEqual => 1,
        ClockOp::Equal => 2,
        ClockOp::GreaterOrEqual => 3,
        ClockOp::Greater => 4,
    }
}

/// A place step as the constraint order key reads it: a field named by a
/// position is a tuple step, as the `clock_place` node writes it.
fn place_step_order(
    step: &ClockPlaceStep,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<ClockStepOrder, filament_exact::Stop> {
    let count = |value: u64| exact.of_integer(&filament_exact::Integer::from(value));
    Ok(match step {
        ClockPlaceStep::Field(name) => match name.parse::<u64>() {
            Ok(position) => ClockStepOrder::Tuple(count(position)?),
            Err(_) => ClockStepOrder::Field(name.as_str().into()),
        },
        ClockPlaceStep::Union(case) => ClockStepOrder::Union(case.as_str().into()),
        ClockPlaceStep::Slot(shape) => ClockStepOrder::Slot {
            collection: collection_kind(*shape).into(),
            minimum: count((*shape).min())?,
            maximum: match (*shape).max() {
                None => SlotMaximum::Unbounded,
                Some(maximum) => SlotMaximum::Bounded(count(maximum)?),
            },
        },
    })
}

/// A node of the walk of [`Lowering::predicate_statement`]: a claim
/// predicate, the clock parts of one, or the literal `true` that stands for
/// a part with no data predicate.
#[derive(Clone, Copy)]
enum PredicateNode<'p> {
    Predicate(&'p PredicateDraft),
    True,
}

/// The walk of [`Lowering::predicate_statement`] and
/// [`Lowering::clock_predicate_statement`] on the heap stack of [`fold`]: a
/// clock-reading predicate's parts are entered in order, each part's data
/// predicate (or `true`) as a child, and that part's constraints are lowered
/// when its data is done, before the next part is entered, so nodes are
/// inserted in the order the recursive body inserted them.
struct PredicateWalk<'w, 'l, 'p> {
    marker: std::marker::PhantomData<&'p ()>,
    lowering: &'w mut Lowering<'l>,
    cx: &'w StatementCx<'w>,
}

/// An open clock-reading predicate: what the parts lower against, and the
/// parts lowered so far.
struct OpenParts<'p> {
    parts: &'p [ClockPartDraft],
    fields: Vec<ClockFieldDraft>,
    owner: NodeKey,
    unit: NodeKey,
    lowered: Vec<(NodeKey, Vec<NodeKey>)>,
}

impl<'p> Fold for PredicateWalk<'_, '_, 'p> {
    type Node = PredicateNode<'p>;
    type Frame = OpenParts<'p>;
    type Out = Statement;
    type Err = SemanticCheckRefusal;

    fn enter(
        &mut self,
        node: PredicateNode<'p>,
        kids: &mut Kids<'_, '_, PredicateNode<'p>>,
    ) -> Result<Entered<OpenParts<'p>, Statement>, SemanticCheckRefusal> {
        let cx = self.cx;
        let parts = match node {
            PredicateNode::True => {
                let truth = LeafTerm::literal(cx.boolean.clone(), LiteralValue::Boolean(true));
                return self.lowering.statement_ref(truth, cx).map(Entered::Done);
            }
            PredicateNode::Predicate(predicate) => match predicate.clock_parts() {
                Some(parts) => parts,
                None => {
                    let mut binders = Binders::new(predicate.slot_names(), cx.scope);
                    let body = predicate.body().ok_or_else(|| {
                        stage_fault(cx.at, "a-package-predicate-has-no-source-body-to-lower")
                    })?;
                    let term = self.lowering.expression(body, &mut binders)?;
                    return self.lowering.statement_ref(term, cx).map(Entered::Done);
                }
            },
        };
        let broken = |rule: &'static str| stage_fault(cx.at, rule);
        let subject = &cx.claim.subject;
        let fields = self
            .lowering
            .models
            .iter()
            .find(|model| {
                model.alias() == Some(subject.alias.as_str())
                    && model.selection().identity == subject.package.identity
            })
            .map(clock_fields)
            .ok_or_else(|| broken("clock-predicate-subject-model-is-admitted"))?;
        let owner = cx
            .claim
            .over
            .as_ref()
            .and_then(|_| cx.scope.first())
            .and_then(|binder| binder.parameter.admitted().cloned())
            .ok_or_else(|| broken("clock-predicate-has-an-over-parameter"))?;
        let unit = cx
            .claim
            .time_unit
            .clone()
            .ok_or_else(|| broken("clock-predicate-claim-has-a-time-unit"))?;
        kids.extend(parts.iter().map(|part| match part.data() {
            Some(data) => PredicateNode::Predicate(data),
            None => PredicateNode::True,
        }));
        Ok(Entered::Open(OpenParts {
            parts,
            fields,
            owner,
            unit,
            lowered: Vec::new(),
        }))
    }

    fn after_child(
        &mut self,
        open: &mut OpenParts<'p>,
        data: &Statement,
    ) -> Result<Flow, SemanticCheckRefusal> {
        let cx = self.cx;
        let broken = |rule: &'static str| stage_fault(cx.at, rule);
        let part = &open.parts[open.lowered.len()];
        let Statement::Ref(key) = &data else {
            return Err(broken("claim-predicate-is-keyed"));
        };
        let data = key.clone();
        let mut constraints: Vec<(ClockConstraintOrder, NodeKey)> = Vec::new();
        for (constraint, site) in part.clocks() {
            let field = open
                .fields
                .get(constraint.clock().index())
                .ok_or_else(|| broken("clock-predicate-constraint-names-a-clock"))?;
            let input = ClaimConstraintInput {
                declaring: field.owner(),
                path: field.path(),
                owner: open.owner.clone(),
                comparison: constraint.op(),
                bound: constraint.bound(),
                unit: open.unit.clone(),
                span: site
                    .source_span()
                    .ok_or_else(|| broken("clock-predicate-constraint-is-written"))?,
            };
            let exact = self.lowering.exact();
            let stopped = super::stopped(cx.at);
            let order = ClockConstraintOrder::new(
                field
                    .path()
                    .iter()
                    .map(|step| place_step_order(step, exact))
                    .collect::<Result<_, _>>()
                    .map_err(&stopped)?,
                clock_comparison_rank(constraint.op()),
                exact.copy_rational(constraint.bound()).map_err(&stopped)?,
            );
            constraints.push((order, self.lowering.claim_constraint(&input, cx.at)?));
        }
        let exact = self.lowering.exact();
        sort_clock_constraints(&mut constraints, exact.bounds(), exact.storage())
            .map_err(super::stopped(cx.at))?;
        constraints.dedup_by(|left, right| left.1 == right.1);
        open.lowered.push((
            data.clone(),
            constraints.into_iter().map(|(_, key)| key).collect(),
        ));
        Ok(Flow::Continue)
    }

    fn exit(
        &mut self,
        open: OpenParts<'p>,
        _: &mut [Statement],
    ) -> Result<Statement, SemanticCheckRefusal> {
        let cx = self.cx;
        let mut lowered = open.lowered;
        // Parts ascend by their key nodes in turn, a prefix first, as the
        // package writer orders them.
        let part_keys = |(data, constraints): &(NodeKey, Vec<NodeKey>)| {
            std::iter::once(data.clone())
                .chain(constraints.iter().cloned())
                .collect::<Vec<_>>()
        };
        lowered.sort_by(|left, right| clock_part_order(&part_keys(left), &part_keys(right)));
        lowered.dedup();
        let mut members = Vec::with_capacity(lowered.len());
        for (data, constraints) in lowered {
            let predicate =
                GroupMember::Binding(Binding::new("predicate", LeafTerm::reference(data)));
            members.push(TupleMember::Group(GroupTerm::new(
                std::iter::once(predicate)
                    .chain(
                        constraints
                            .into_iter()
                            .map(|key| GroupMember::Leaf(LeafTerm::reference(key))),
                    )
                    .collect(),
            )));
        }
        let key = self.lowering.insert(
            cx.at,
            NodeTag::Expression,
            "clock_predicate",
            Some(cx.boolean.clone()),
            None,
            BodyTerm::aggregate(vec![MemberTerm::binding(
                "parts",
                BindingValue::Tuple(TupleTerm::new(members)),
            )]),
        )?;
        self.lowering
            .record(key.clone(), OccurrenceRole::Expression, cx.at.clone())?;
        Ok(Statement::Ref(key))
    }
}

#[cfg(test)]
mod stack_safe_tests {
    use super::super::test_support::fixture_key;
    use super::super::{DeclarationOccurrences, SourceOwner};
    use super::*;
    use crate::check::family::fixtures::{empty_scope, root_location};
    use crate::check::probabilistic::{
        OverBinding, PackageProbabilityClaimBody, PackageProbabilityClaimForm,
    };
    use crate::check::{AdmittedModel, OccurrenceKey};
    use crate::model::accounting::ModelNormalizationLimits;
    use crate::model::domain_package::DomainPackage;
    use crate::model::domain_package::{
        DomainPackageRecord, FieldMemberRecord, Multiplicity, ObjectTypeRecord, ValueTypeRef,
    };
    use crate::model::normalize::{normalize, NormalizeOutcome};
    use crate::small_stack::on_small_stack;
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use filament_checked::model::probabilistic::{ModelSubjectRef, ProbScheduler};
    use filament_checked::model::timed::ClockId;
    use filament_exact::{Origin, Role};
    use filament_semantic_value::selection::DefinitionRef;
    use ix_trace_rs::trace;
    use std::collections::BTreeSet;

    /// The old recursive bodies of [`Lowering::predicate_statement`] and
    /// [`Lowering::clock_predicate_statement`], the oracle of the walk.
    impl Lowering<'_> {
        fn predicate_statement_recursive(
            &mut self,
            predicate: &PredicateDraft,
            cx: &StatementCx<'_>,
        ) -> Result<Statement, SemanticCheckRefusal> {
            if let Some(parts) = predicate.clock_parts() {
                return self.clock_predicate_statement_recursive(parts, cx);
            }
            let mut binders = Binders::new(predicate.slot_names(), cx.scope);
            let body = predicate.body().ok_or_else(|| {
                stage_fault(cx.at, "a-package-predicate-has-no-source-body-to-lower")
            })?;
            let term = self.expression(body, &mut binders)?;
            self.statement_ref(term, cx)
        }

        fn clock_predicate_statement_recursive(
            &mut self,
            parts: &[ClockPartDraft],
            cx: &StatementCx<'_>,
        ) -> Result<Statement, SemanticCheckRefusal> {
            let broken = |rule: &'static str| stage_fault(cx.at, rule);
            let subject = &cx.claim.subject;
            let fields = self
                .models
                .iter()
                .find(|model| {
                    model.alias() == Some(subject.alias.as_str())
                        && model.selection().identity == subject.package.identity
                })
                .map(clock_fields)
                .ok_or_else(|| broken("clock-predicate-subject-model-is-admitted"))?;
            let owner = cx
                .claim
                .over
                .as_ref()
                .and_then(|_| cx.scope.first())
                .and_then(|binder| binder.parameter.admitted().cloned())
                .ok_or_else(|| broken("clock-predicate-has-an-over-parameter"))?;
            let unit = cx
                .claim
                .time_unit
                .clone()
                .ok_or_else(|| broken("clock-predicate-claim-has-a-time-unit"))?;
            let mut lowered: Vec<(NodeKey, Vec<NodeKey>)> = Vec::new();
            for part in parts {
                let data = match part.data() {
                    Some(data) => self.predicate_statement_recursive(data, cx)?,
                    None => self.statement_ref(
                        LeafTerm::literal(cx.boolean.clone(), LiteralValue::Boolean(true)),
                        cx,
                    )?,
                };
                let Statement::Ref(key) = &data else {
                    return Err(broken("claim-predicate-is-keyed"));
                };
                let data = key.clone();
                let mut constraints: Vec<(ClockConstraintOrder, NodeKey)> = Vec::new();
                for (constraint, site) in part.clocks() {
                    let field = fields
                        .get(constraint.clock().index())
                        .ok_or_else(|| broken("clock-predicate-constraint-names-a-clock"))?;
                    let input = ClaimConstraintInput {
                        declaring: field.owner(),
                        path: field.path(),
                        owner: owner.clone(),
                        comparison: constraint.op(),
                        bound: constraint.bound(),
                        unit: unit.clone(),
                        span: site
                            .source_span()
                            .ok_or_else(|| broken("clock-predicate-constraint-is-written"))?,
                    };
                    let order = ClockConstraintOrder::new(
                        field.path().iter().map(place_step_order).collect(),
                        clock_comparison_rank(constraint.op()),
                        constraint.bound().clone(),
                    );
                    constraints.push((order, self.claim_constraint(&input, cx.at)?));
                }
                constraints.sort();
                constraints.dedup_by(|left, right| left.1 == right.1);
                lowered.push((data, constraints.into_iter().map(|(_, key)| key).collect()));
            }
            let part_keys = |(data, constraints): &(NodeKey, Vec<NodeKey>)| {
                std::iter::once(data.clone())
                    .chain(constraints.iter().cloned())
                    .collect::<Vec<_>>()
            };
            lowered.sort_by(|left, right| clock_part_order(&part_keys(left), &part_keys(right)));
            lowered.dedup();
            let mut members = Vec::with_capacity(lowered.len());
            for (data, constraints) in lowered {
                let predicate =
                    GroupMember::Binding(Binding::new("predicate", LeafTerm::reference(data)));
                members.push(TupleMember::Group(GroupTerm::new(
                    std::iter::once(predicate)
                        .chain(
                            constraints
                                .into_iter()
                                .map(|key| GroupMember::Leaf(LeafTerm::reference(key))),
                        )
                        .collect(),
                )));
            }
            let key = self.insert(
                cx.at,
                NodeTag::Expression,
                "clock_predicate",
                Some(cx.boolean.clone()),
                None,
                BodyTerm::aggregate(vec![MemberTerm::binding(
                    "parts",
                    BindingValue::Tuple(TupleTerm::new(members)),
                )]),
            )?;
            self.record(key.clone(), OccurrenceRole::Expression, cx.at.clone())?;
            Ok(Statement::Ref(key))
        }
    }

    /// One part of a clock predicate: a nested data predicate (`None` is
    /// `true`) and its atomic clock constraints, each `(clock, op, bound)`.
    #[derive(Clone, Debug)]
    struct Part {
        data: Option<Shape>,
        clocks: Vec<(usize, ClockOp, i64)>,
    }

    /// A claim predicate: a data predicate over a source-checked body (which
    /// lowers), an admitted package predicate (which has no source body to
    /// lower, so refuses), or a clock-reading one whose parts each hold a
    /// nested predicate or none (`true`) and clock constraints.
    #[derive(Clone, Debug)]
    enum Shape {
        Data,
        Package,
        Clocked(Vec<Part>),
    }

    fn occurrence() -> OccurrenceKey {
        OccurrenceKey::new(fixture_key("claim"), Origin::new(Role::new("claim"), 0))
    }

    fn constraint(
        &(clock, op, bound): &(usize, ClockOp, i64),
    ) -> filament_checked::model::timed::CheckedClockConstraint {
        filament_checked::construct::checked_clock_constraint(
            ClockId::from_index(clock),
            Vec::new(),
            Vec::new(),
            None,
            op,
            Rational::from_integer(filament_exact::Integer::from(bound)),
            None,
        )
    }

    /// The checked body of a closed Boolean function, the body of every
    /// data predicate (built once for each test thread).
    fn data_body() -> filament_checked::CheckedBody {
        thread_local! {
            static BODY: filament_checked::CheckedBody = {
                let parser = fsl_cst::ParserContext::new();
                let text = "language \"ix:native\" edition \"1-draft\";\n\
                     profile v = \"filament.value.complete/v1\";\n\
                     function f using v(): Boolean pure { true and false }";
                let parsed = fsl_cst::parse(
                    &parser,
                    fsl_foundation::SourceIdentity::new("predicate", "unit"),
                    "unit.native",
                    text.as_bytes(),
                    fsl_cst::SyntaxLimits::default(),
                )
                .expect("the source parses");
                let unit = fsl_forms::build_unit(&parsed).expect("the forms build");
                let graph = crate::check::PackageDeclarations::assemble(
                    parsed.source().reference().clone(),
                    "fixture".to_owned(),
                    unit,
                    crate::model::intake::SelectedModels::default(),
                    Vec::new(),
                )
                .expect("the source assembles")
                .check(
                    filament_semantic_value::checking::CheckMode::Linked,
                    filament_semantic_value::checking::CheckingLimits::default(),
                    &crate::check::test_support::ZeroRewardEvaluator,
                )
                .expect("the source checks");
                graph.checked().functions().function_state(0).expect("f").body().body().clone()
            };
        }
        BODY.with(Clone::clone)
    }

    fn predicate(shape: &Shape) -> PredicateDraft {
        match shape {
            Shape::Data => PredicateDraft::of_source_body(data_body(), 0),
            Shape::Package => PredicateDraft::of_package(occurrence(), fixture_key("predicate"), 0),
            Shape::Clocked(parts) => PredicateDraft::clocked(
                0,
                parts
                    .iter()
                    .map(|part| {
                        (
                            part.data.as_ref().map(predicate),
                            part.clocks.iter().map(constraint).collect(),
                        )
                    })
                    .collect(),
            ),
        }
    }

    /// Whether a part of `shape` (or of a predicate below it) holds a
    /// constraint on one of the model's two clocks.
    fn constrained(shape: &Shape) -> bool {
        match shape {
            Shape::Data | Shape::Package => false,
            Shape::Clocked(parts) => parts.iter().any(|part| {
                part.clocks.iter().any(|(clock, _, _)| *clock < 2)
                    || part.data.as_ref().is_some_and(constrained)
            }),
        }
    }

    /// The constraint lists a part may hold: none; one; three out of order
    /// over two clocks (the walk sorts them by place, then comparison, then
    /// bound); a repeated one (deduplicated); one on a clock the model does
    /// not have (refused); and one of each comparison (ranked).
    fn clock_menu() -> Vec<Vec<(usize, ClockOp, i64)>> {
        vec![
            vec![],
            vec![(0, ClockOp::GreaterOrEqual, 1)],
            vec![
                (1, ClockOp::LessOrEqual, 2),
                (0, ClockOp::GreaterOrEqual, 5),
                (0, ClockOp::GreaterOrEqual, 3),
            ],
            vec![
                (0, ClockOp::GreaterOrEqual, 1),
                (0, ClockOp::GreaterOrEqual, 1),
            ],
            vec![(2, ClockOp::Equal, 1)],
            vec![
                (0, ClockOp::Less, 2),
                (0, ClockOp::Greater, 2),
                (0, ClockOp::Equal, 2),
                (0, ClockOp::LessOrEqual, 2),
            ],
        ]
    }

    /// Every shape of nesting up to `depth`, with parts of up to two.
    fn shapes(depth: usize) -> Vec<Shape> {
        let mut found = vec![Shape::Data, Shape::Package, Shape::Clocked(vec![])];
        let datas: Vec<Option<Shape>> = if depth == 0 {
            vec![None, Some(Shape::Data), Some(Shape::Package)]
        } else {
            let inner = shapes(depth - 1);
            let step = (inner.len() / 8).max(1);
            std::iter::once(None)
                .chain([Some(Shape::Data)])
                .chain(inner.iter().step_by(step).take(8).cloned().map(Some))
                .collect()
        };
        let parts: Vec<Part> = datas
            .iter()
            .flat_map(|data| {
                clock_menu().into_iter().map(|clocks| Part {
                    data: data.clone(),
                    clocks,
                })
            })
            .collect();
        for first in &parts {
            found.push(Shape::Clocked(vec![first.clone()]));
            for second in parts.iter().take(10) {
                found.push(Shape::Clocked(vec![first.clone(), second.clone()]));
            }
        }
        found
    }

    /// What of the claim's context is present.
    #[derive(Clone, Copy, Debug)]
    struct Context {
        model: bool,
        over: bool,
        unit: bool,
        /// Whether the model's clock places are lowered first (so that a
        /// constraint finds its place).
        places: bool,
    }

    const FULL: Context = Context {
        model: true,
        over: true,
        unit: true,
        places: true,
    };

    fn declared(label: &str) -> DeclarationKey {
        DeclarationKey::fixture(label)
    }

    /// An admitted model of one object type `R` with two clock fields, the
    /// places `R/c0` and `R/c1`.
    fn admitted_model() -> AdmittedModel {
        let object = declared("R");
        let mut records = vec![DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: object.clone(),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        })];
        for index in 0..2 {
            records.push(DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: declared(&format!("R/c{index}")),
                owner: object.clone(),
                value_type: ValueTypeRef::Clock,
                multiplicity: Multiplicity {
                    lower: 1,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
                presence: filament_exact::Presence::Required,
                subsets: Vec::new(),
                redefines: None,
                position: index,
            }));
        }
        let package = DomainPackage::new(
            DomainPackageRef {
                identity: "test/orders".to_owned(),
            },
            records,
        );
        let NormalizeOutcome::Completed(view) =
            normalize(&package, ModelNormalizationLimits::UNLIMITED)
        else {
            panic!("the package normalizes");
        };
        AdmittedModel::new(&package, &view)
            .expect("the view is the package's own")
            .with_alias("m")
    }

    fn claim(context: Context) -> ClaimDraft {
        let mut claim = ClaimDraft::of_package_claim(PackageProbabilityClaimForm {
            occurrence: occurrence(),
            name: "C".to_owned(),
            span: fsl_foundation::Span { start: 0, end: 0 },
            declaration_index: 0,
            subject: ModelSubjectRef {
                alias: "m".to_owned(),
                package: DomainPackageRef {
                    identity: "test/orders".to_owned(),
                },
            },
            profile: DefinitionRef::new("authority", "profile").expect("a definition"),
            scheduler: ProbScheduler::Every,
            fairness: Vec::new(),
            fairness_declaring: Vec::new(),
            over: None,
            over_node: None,
            time_unit: None,
            activation: None,
            confidence: None,
            form: PackageProbabilityClaimBody::MeanTime {
                until: fixture_key("until"),
                slots: 0,
                bound: Bound::AtLeast(Rational::from_integer(filament_exact::Integer::from(1_i64))),
            },
        });
        if context.over {
            claim.over = Some(OverBinding {
                name: "c".to_owned(),
                value_type: ValueType::Boolean,
                node: None,
            });
        }
        if context.unit {
            claim.time_unit = Some(fixture_key("unit"));
        }
        claim
    }

    /// Lower `shape` against a fresh lowering, by the walk or by the old
    /// recursive body: the node it refers to (or the refusal's text), and
    /// every node the lowering holds afterwards, which is the log of what
    /// was inserted.
    fn lowered(
        checked: &PredicateDraft,
        context: Context,
        walk: bool,
    ) -> (Result<NodeKey, String>, BTreeSet<NodeKey>) {
        let scope = empty_scope();
        let owner = SourceOwner::new("test", "owner").expect("a source owner");
        let models = if context.model {
            vec![admitted_model()]
        } else {
            Vec::new()
        };
        let mut occurrences = DeclarationOccurrences::default();
        let mut exec = crate::check::stage_exec::StageExec::roomy();
        let mut lowering = Lowering::new_with_source_owners(
            &scope,
            &owner,
            &std::collections::BTreeMap::new(),
            &models,
            &[],
            scope.types().units().clone(),
            None,
            0,
            &mut occurrences,
            &mut exec,
            "test-package",
        );
        let at = root_location();
        let boolean = lowering
            .type_node(&ValueType::Boolean, &at)
            .expect("the Boolean type lowers");
        if context.places && context.model {
            let fields = clock_fields(&models[0]);
            lowering
                .clock_places(&fields, fixture_key("model"), &at)
                .expect("the model's clock places lower");
        }
        let claim = claim(context);
        let binders = vec![Binder {
            slot: 0,
            parameter: fixture_key("over").into(),
            semantic_type: fixture_key("over-type").into(),
        }];
        let cx = StatementCx {
            claim: &claim,
            scope: &binders,
            boolean: &boolean,
            at: &at,
            reward_unit: None,
        };
        let outcome = if walk {
            lowering.predicate_statement(checked, &cx)
        } else {
            lowering.predicate_statement_recursive(checked, &cx)
        };
        let outcome = match outcome {
            Ok(Statement::Ref(ref key)) => Ok(key.clone()),
            Ok(_) => panic!("a claim predicate lowers to a reference"),
            Err(refusal) => Err(format!("{refusal:?}")),
        };
        let nodes = lowering.graph.nodes.keys().cloned().collect();
        (outcome, nodes)
    }

    /// FR-254-AC-14: the walk of `predicate_statement` lowers every clock
    /// predicate of nesting up to three to the node, the refusal and the
    /// inserted nodes of the recursive body. The parts carry clock
    /// constraints on the model's two clocks (listed out of order, repeated,
    /// one of each comparison, one on a clock the model lacks), and the
    /// model, the `over` parameter, the time unit and the lowered clock
    /// places are each present and absent in turn (the first refusal wins,
    /// after the nodes lowered before it). A data predicate lowers a
    /// source-checked closed Boolean body, where the old body and the walk
    /// alike insert its nodes and refer to the result.
    #[trace("FR-254-AC-14")]
    #[test]
    fn stack_safe_predicate_statement_matches_recursive() {
        let all = shapes(2);
        let (mut keyed, mut refused, mut constraining) = (0_usize, 0_usize, 0_usize);
        for context in [
            FULL,
            Context {
                model: false,
                ..FULL
            },
            Context {
                over: false,
                ..FULL
            },
            Context {
                unit: false,
                ..FULL
            },
            Context {
                places: false,
                ..FULL
            },
        ] {
            for shape in &all {
                let checked = predicate(shape);
                let walked = lowered(&checked, context, true);
                assert_eq!(
                    walked,
                    lowered(&checked, context, false),
                    "{shape:?} {context:?}"
                );
                if walked.0.is_ok() {
                    keyed += 1;
                    constraining += usize::from(constrained(shape));
                } else {
                    refused += 1;
                }
            }
        }
        assert!(
            keyed > 50 && refused > 100 && constraining > 50,
            "{keyed} {refused} {constraining}"
        );
    }

    /// FR-254-AC-14: a clock predicate whose first part holds the next one,
    /// 10,000 deep (the last part `true`), lowers on a 512 KiB stack.
    #[trace("FR-254-AC-14")]
    #[test]
    fn stack_safe_predicate_statement_deep() {
        const DEPTH: usize = 10_000;
        on_small_stack(|| {
            // Built in a loop; dropped by the predicate's iterative drop.
            let mut checked = PredicateDraft::clocked(0, vec![(None, Vec::new())]);
            for _ in 0..DEPTH {
                checked = PredicateDraft::clocked(0, vec![(Some(checked), Vec::new())]);
            }
            let (outcome, nodes) = lowered(&checked, FULL, true);
            outcome.expect("the nesting lowers");
            assert!(nodes.len() > DEPTH);
        });
    }
}
