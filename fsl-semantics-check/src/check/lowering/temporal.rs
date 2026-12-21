// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-337: the `temporal`/`temporal_clause` node each emitted temporal
//! clause lowers to, with the `temporal`/`formula` node of each formula
//! node and the `temporal`/`fairness` node of each fairness set member
//! (FSpec FR-370).
//!
//! The clause node's body is one `filament.op.temporal.clause` application
//! carrying the clause's `temporal_profile` law and the six arguments over,
//! clock, activation, captures, fairness and formula. Each temporal
//! operator is an application of its own `filament.op.temporal.*` identity,
//! its operands references to their own formula nodes, so every body stays
//! in FR-322's flat body grammar whatever the formula's depth; a `holds`
//! atom's operand is its condition, lowered as FR-093 lowers a Boolean
//! expression. Every node is keyed by FR-322's application-node rule over
//! its content alone: the clause's name enters no key, so two structurally
//! equal clauses share one node and differ only in their `claim`
//! occurrence (FR-337 "Outputs").
//!
//! A clause names no position of its own beyond its declaration, so each
//! node is located at an `Origin::TypeDeclaration` site of the clause
//! ([`temporal_site`]): the clause's name for its `claim`, the `over`
//! parameter's name, each formula node's span, each fairness constraint's
//! span, and each `holds` condition's own expression tree.

use std::collections::BTreeMap;

use filament_checked::node::{CheckedLiteral, NodeKind};
use filament_contract_model::CheckedUseLocationSlot as UseSlot;
use filament_exact::{Integer, NodeKey, Rational, Stop, Value, ValueType};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use ix_trace_rs::implements;

use super::use_capture::{CapturedLeaf, FormulaPart};
use super::{fault, require_admitted, Binder, Binders, Lowering};
use crate::check::exact_ops::Exact;
use crate::check::family::OccurrenceRole;
use crate::check::node_key::{
    Binding, BodyTerm, GroupMember, GroupTerm, LawRole, LeafTerm, LiteralValue, MemberTerm,
    NodeTag, Operation, OperationLaw,
};
use crate::check::refusal::{KeyFault, SemanticCheckRefusal};
use crate::check::source_facts::TemporalClauseFacts;
use crate::check::temporal_clause::condition::{family, Family, TypedCondition, TypedConditions};
use crate::check::temporal_clause::{CheckedFairnessMember, TimeNominalNode, TimeNominalOrigin};
use crate::value::member::{FairnessTarget, Member, TimedMember};
use filament_checked::model::protocol::CheckedProtocolTarget;
use filament_checked::model::semantic_graph::Operator;
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::AggregateKind;
use filament_checked::model::temporal::BinaryTemporal;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::{
    AggregateWindow, CheckedAggregate, CheckedFormula, CheckedTemporalClause, FormulaNode,
    UnaryTemporal,
};
use filament_checked::CheckedNode;

type CapturedAggregate = (MemberTerm, Vec<(FormulaPart, Option<usize>)>);

/// The stage name this module's faults report.
const STAGE: &str = "lowering.temporal";

/// One place of a temporal clause an occurrence or a refusal is located at.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TemporalSite {
    /// The clause's declared name: its `claim` occurrence.
    Claim,
    /// The `over` parameter's name.
    Over,
    /// The `on each` trigger binder's name.
    Trigger,
    /// The `on each` activation's `when` guard: its expression tree.
    Guard,
    /// The capture at this index: its declared name.
    Capture(usize),
    /// The initializer of the capture at this index: its expression tree.
    CaptureValue(usize),
    /// The formula node at this arena index: its span.
    Node(usize),
    /// The written interval of the operator at this formula arena index: the
    /// span of its whole bracketed interval.
    Interval(usize),
    /// The condition of the `holds` atom at this formula arena index: its
    /// expression tree.
    Condition(usize),
    /// The written fairness constraint at this index: its span.
    Fairness(usize),
    /// One expression of the window aggregate atom at this formula arena
    /// index: its expression tree.
    Aggregate(usize, AggregatePart),
}

/// One written expression of a window aggregate atom.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AggregatePart {
    /// The `of` value expression.
    Value,
    /// The `where holds(...)` filter.
    Filter,
    /// The `fraction holds(P)` predicate.
    Predicate,
    /// The threshold.
    Threshold,
}

impl AggregatePart {
    /// The part's site spelling.
    const fn spelling(self) -> &'static str {
        match self {
            Self::Value => "value",
            Self::Filter => "filter",
            Self::Predicate => "predicate",
            Self::Threshold => "threshold",
        }
    }
}

/// The `Origin::TypeDeclaration` name of `site` of the temporal clause at
/// `clause`, its index among the unit's temporal clauses. Spaced, so it
/// names no declared type.
pub(crate) fn temporal_site(clause: usize, site: TemporalSite) -> String {
    match site {
        TemporalSite::Claim => format!("temporal {clause}"),
        TemporalSite::Over => format!("temporal {clause} over"),
        TemporalSite::Trigger => format!("temporal {clause} trigger"),
        TemporalSite::Guard => format!("temporal {clause} guard"),
        TemporalSite::Capture(index) => format!("temporal {clause} capture {index}"),
        TemporalSite::CaptureValue(index) => format!("temporal {clause} capture {index} value"),
        TemporalSite::Node(node) => format!("temporal {clause} node {node}"),
        TemporalSite::Interval(node) => format!("temporal {clause} interval {node}"),
        TemporalSite::Condition(node) => format!("temporal {clause} holds {node}"),
        TemporalSite::Fairness(index) => format!("temporal {clause} fair {index}"),
        TemporalSite::Aggregate(node, part) => {
            format!("temporal {clause} aggregate {node} {}", part.spelling())
        }
    }
}

/// The root location of `site` of the temporal clause at `clause`.
pub(crate) fn temporal_location(clause: usize, site: TemporalSite) -> Location {
    Location::root(Origin::TypeDeclaration {
        name: temporal_site(clause, site),
    })
}

/// One emitted temporal clause, as lowering reads it.
pub(crate) struct TemporalClauseInput<'a> {
    /// The clause's index among the unit's temporal clauses.
    pub(crate) index: usize,
    /// The checked clause.
    pub(crate) clause: &'a CheckedTemporalClause,
    /// What the checker keeps beside the clause.
    pub(crate) facts: &'a TemporalClauseFacts,
    /// Each `holds` atom's typed condition, by its formula node's index, and
    /// the activation's typed guard.
    pub(crate) conditions: &'a TypedConditions,
}

/// A `holds` atom's checked condition and the name each of its slots was
/// bound under.
pub(super) struct FormulaCondition<'c> {
    /// The checked Boolean condition.
    pub(super) root: CheckedNode<'c>,
    /// The name each slot of the condition was bound under.
    pub(super) slot_names: &'c [String],
}

/// `typed` as the formula reads it.
fn condition(typed: &TypedCondition) -> FormulaCondition<'_> {
    FormulaCondition {
        root: typed.body.root(),
        slot_names: &typed.slot_names,
    }
}

/// A window aggregate atom's checked term and its typed expressions
/// (FR-337-AC-15).
pub(super) struct FormulaAggregate<'c> {
    /// The checked term: kind, window, `min_count` and comparison.
    pub(super) term: &'c CheckedAggregate,
    /// The nominal nodes of a `duration` window's unit, its closure.
    pub(super) nominal_nodes: &'c [TimeNominalNode],
    /// The `of` value expression.
    pub(super) value: Option<FormulaCondition<'c>>,
    /// The `where holds(...)` filter.
    pub(super) filter: Option<FormulaCondition<'c>>,
    /// The `fraction holds(P)` predicate.
    pub(super) predicate: Option<FormulaCondition<'c>>,
    /// The converted threshold.
    pub(super) threshold: FormulaCondition<'c>,
}

/// A temporal formula to key (FR-337, FR-488 "The body"): the formula, the
/// site each node is located at, and the typed condition of each `holds`
/// atom and the term of each window aggregate atom by its arena index.
pub(super) struct FormulaInput<'a, 'c> {
    /// The checked formula.
    pub(super) formula: &'a CheckedFormula,
    /// The site of the formula node at an arena index.
    pub(super) node_site: &'a dyn Fn(usize) -> Location,
    /// Each `holds` atom's condition, by arena index.
    pub(super) conditions: &'a BTreeMap<usize, FormulaCondition<'c>>,
    /// Each window aggregate atom, by arena index.
    pub(super) aggregates: &'a BTreeMap<usize, FormulaAggregate<'c>>,
    /// Where a fault of the formula as a whole is located.
    pub(super) root_site: &'a Location,
    /// Whether the clause's intervals count ticks of its clock unit (the
    /// finite-window profile): checked as closed integral timed intervals,
    /// written as FR-370 step intervals.
    pub(super) tick_intervals: bool,
    /// The site of the written interval of the operator at an arena index,
    /// when this formula's intervals are retained as authored provenance
    /// (FSpec FR-322 "Authored temporal interval members").
    pub(super) interval_site: Option<&'a dyn Fn(usize) -> Location>,
    /// Whether the source wrote an interval on the operator at an arena
    /// index, even one normalized away; `None` reads the checked node.
    pub(super) written_interval: Option<&'a dyn Fn(usize) -> bool>,
}

/// A lowered temporal clause's keys.
#[derive(Clone, Debug)]
pub(crate) struct LoweredTemporalClause {
    /// The `temporal`/`temporal_clause` node: the clause's identity.
    pub(crate) key: super::NodeRef,
    /// The `over` parameter's `value`/`parameter` node.
    pub(crate) over: NodeKey,
    /// Every parameter node of the clause in the order of its parameters:
    /// `over`, the trigger binder of an `on each` activation, then each
    /// capture.
    pub(crate) parameters: Vec<NodeKey>,
    /// The `Boolean` scalar type node: the clause's semantic type.
    pub(crate) boolean: NodeKey,
    /// The actual lowered key of each formula arena node.
    pub(crate) formula_nodes: Vec<NodeKey>,
}

impl Lowering<'_> {
    /// The `temporal`/`fairness` node of one fairness member (FSpec FR-370),
    /// with its `expression` occurrence at `location`. FR-337 mints a
    /// clause's fairness argument through it and FR-488 a quantifier's
    /// references, so a constraint both name is one node.
    #[implements("FR-212-AC-3")]
    pub(super) fn fairness_node(
        &mut self,
        kind: filament_semantic_value::fairness::FairnessKind,
        granularity: filament_semantic_value::fairness::FairnessGranularity,
        target: FairnessTarget,
        boolean: &NodeKey,
        location: &Location,
    ) -> Result<super::NodeRef, SemanticCheckRefusal> {
        let key = self.insert_ref(
            location,
            NodeTag::Temporal,
            "fairness",
            Some(boolean.clone().into()),
            None,
            BodyTerm::application(
                Operator::TemporalFairness,
                Operation {
                    member: Some(Member::Fairness {
                        kind,
                        granularity,
                        target,
                    }),
                    ..Operation::plain("filament.op.temporal.fair")
                },
                boolean.clone(),
                Vec::new(),
            ),
        )?;
        self.record(key.clone(), OccurrenceRole::Expression, location.clone())?;
        Ok(key)
    }

    /// Lower and key the temporal clause `input`, recording its one `claim`
    /// occurrence at its declared name, an `expression` occurrence of each
    /// formula and fairness node, and the `over` parameter's occurrences.
    #[implements("FR-531-AC-65", "FR-212-AC-3")]
    pub(crate) fn temporal_clause(
        &mut self,
        input: &TemporalClauseInput<'_>,
    ) -> Result<LoweredTemporalClause, SemanticCheckRefusal> {
        let clause = input.clause;
        let facts = input.facts;
        let at = |site| temporal_location(input.index, site);
        let claim = at(TemporalSite::Claim);
        let boolean = self.type_node(&ValueType::Boolean, &claim)?;

        let over_at = at(TemporalSite::Over);
        let (over_name, over_type) = clause.over();
        let over_type = self.binder_type(over_type, None, &over_at)?;
        let over = self.parameter(over_name, 0, over_type.clone(), &over_at)?;
        self.record(over_type.clone(), OccurrenceRole::Type, over_at)?;
        let scope = [Binder {
            slot: 0,
            parameter: over.clone().into(),
            semantic_type: over_type.clone().into(),
        }];

        // FR-337 "`on each` activation at S4" and "Captures at S4": the
        // trigger binder is the level-1 parameter node typed as `over` is,
        // and each capture the next level, typed by its declared type.
        let mut parameters = vec![over.clone()];
        let mut scope = scope.to_vec();
        let trigger = match clause.trigger() {
            None => None,
            Some((trigger_name, _)) => {
                let trigger_at = at(TemporalSite::Trigger);
                let trigger = self.parameter(trigger_name, 1, over_type.clone(), &trigger_at)?;
                self.record(over_type.clone(), OccurrenceRole::Type, trigger_at)?;
                parameters.push(trigger.clone());
                scope.push(Binder {
                    slot: 1,
                    parameter: trigger.clone().into(),
                    semantic_type: over_type.into(),
                });
                Some(trigger)
            }
        };
        let guard_scope = scope.clone();
        let first_capture = scope.len();
        let mut capture_terms = Vec::with_capacity(clause.captures().len());
        let mut use_roots = Vec::new();
        for (index, (name, declared)) in clause.captures().iter().enumerate() {
            let at_name = at(TemporalSite::Capture(index));
            let initializer = input
                .conditions
                .captures
                .get(index)
                .ok_or_else(|| stage_fault(&at_name, "capture-initializer-typed"))?;
            let mut binders = Binders::new(&initializer.slot_names, &scope);
            let term = self.captured_expression(initializer.body.root(), &mut binders)?;
            use_roots.push((
                UseSlot::Capture {
                    index: u64::try_from(index)
                        .map_err(|_| stage_fault(&at_name, "capture-index-fits"))?,
                },
                term.edge,
            ));
            let declared = self.binder_type(declared, None, &at_name)?;
            let level = first_capture + index;
            let capture = self.parameter(name, level, declared.clone(), &at_name)?;
            self.record(declared.clone(), OccurrenceRole::Type, at_name)?;
            capture_terms.push(GroupMember::Binding(Binding::new(name, term.term)));
            parameters.push(capture.clone());
            scope.push(Binder {
                slot: level,
                parameter: capture.into(),
                semantic_type: declared.into(),
            });
        }

        let conditions: BTreeMap<usize, FormulaCondition<'_>> = input
            .conditions
            .holds
            .iter()
            .map(|(index, condition)| {
                (
                    *index,
                    FormulaCondition {
                        root: condition.body.root(),
                        slot_names: &condition.slot_names,
                    },
                )
            })
            .collect();
        let mut aggregates: BTreeMap<usize, FormulaAggregate<'_>> = BTreeMap::new();
        for (index, typed) in &input.conditions.aggregates {
            let term = clause.aggregates().get(index).ok_or_else(|| {
                stage_fault(
                    &temporal_location(input.index, TemporalSite::Node(*index)),
                    "aggregate-term-checked",
                )
            })?;
            aggregates.insert(
                *index,
                FormulaAggregate {
                    term,
                    nominal_nodes: input.facts.window_nominal_nodes(*index),
                    value: typed.value.as_ref().map(condition),
                    filter: typed.filter.as_ref().map(condition),
                    predicate: typed.predicate.as_ref().map(condition),
                    threshold: condition(&typed.threshold),
                },
            );
        }
        let (formula, formula_nodes, formula_capture) = self.captured_temporal_formula_nodes(
            &FormulaInput {
                formula: clause.formula(),
                node_site: &|node| temporal_location(input.index, TemporalSite::Node(node)),
                conditions: &conditions,
                aggregates: &aggregates,
                root_site: &claim,
                tick_intervals: clause.profile()
                    == filament_checked::model::temporal::TemporalProfile::TimestampedEventFiniteWindow,
                interval_site: Some(&|node| {
                    temporal_location(input.index, TemporalSite::Interval(node))
                }),
                written_interval: Some(&|node| {
                    facts
                        .operators()
                        .iter()
                        .any(|operator| operator.node.index() == node && operator.written_interval)
                }),
            },
            boolean.clone(),
            &scope,
        )?;

        if clause.fairness().len() != facts.fairness_sources().len()
            || facts.fairness_order().len()
                != clause.fairness().len() + clause.protocol_fairness().len()
        {
            return Err(stage_fault(&claim, "fairness-member-has-a-source"));
        }
        let mut fairness = Vec::with_capacity(clause.fairness().len());
        let protocol_fairness = clause.protocol_fairness();
        for member in facts.fairness_order() {
            let (kind, granularity, target, source) = match *member {
                CheckedFairnessMember::Operation(index) => {
                    let constraint = clause
                        .fairness()
                        .get(index)
                        .ok_or_else(|| stage_fault(&claim, "operation-fairness-index-valid"))?;
                    let source = *facts
                        .fairness_sources()
                        .get(index)
                        .ok_or_else(|| stage_fault(&claim, "operation-fairness-source-valid"))?;
                    let location = at(TemporalSite::Fairness(source));
                    let operation = constraint.operation();
                    let declaration = self.object_node(operation.declaring_type(), &location)?;
                    let name = self.stage_identifier(
                        operation.name(),
                        &location,
                        "fairness-operation-named",
                    )?;
                    (
                        constraint.kind(),
                        constraint.granularity(),
                        FairnessTarget::Operation { declaration, name },
                        source,
                    )
                }
                CheckedFairnessMember::Protocol { member, source } => {
                    let constraint = protocol_fairness
                        .get(member)
                        .ok_or_else(|| stage_fault(&claim, "protocol-fairness-index-valid"))?;
                    let location = at(TemporalSite::Fairness(source));
                    let members = self
                        .protocol_members
                        .get(constraint.protocol())
                        .ok_or_else(|| {
                            stage_fault(&location, "protocol-fairness-target-lowered")
                        })?;
                    let target = match constraint.target() {
                        CheckedProtocolTarget::Root => FairnessTarget::ProtocolRoot {
                            node: members.clause.clone(),
                        },
                        CheckedProtocolTarget::AttemptNode { node } => {
                            FairnessTarget::AttemptNode {
                                node: members
                                    .nodes
                                    .get(node)
                                    .cloned()
                                    .ok_or_else(|| {
                                        stage_fault(&location, "attempt-fairness-node-emitted")
                                    })
                                    .and_then(|node| require_admitted(node, &location))?,
                            }
                        }
                        CheckedProtocolTarget::Branch { parallel, branch } => {
                            FairnessTarget::ParallelBranch {
                                parallel: members
                                    .nodes
                                    .get(parallel)
                                    .cloned()
                                    .ok_or_else(|| {
                                        stage_fault(&location, "branch-fairness-node-emitted")
                                    })
                                    .and_then(|node| require_admitted(node, &location))?,
                                branch: self.stage_identifier(
                                    branch,
                                    &location,
                                    "branch-fairness-label-valid",
                                )?,
                            }
                        }
                        CheckedProtocolTarget::CompensationTemplate { index } => {
                            FairnessTarget::CompensationTemplate {
                                node: members.compensations.get(index).cloned().ok_or_else(
                                    || stage_fault(&location, "compensation-fairness-node-emitted"),
                                )?,
                            }
                        }
                    };
                    (constraint.kind(), constraint.granularity(), target, source)
                }
            };
            let location = at(TemporalSite::Fairness(source));
            let key = self.fairness_node(kind, granularity, target, &boolean, &location)?;
            fairness.push(key);
        }

        let law = OperationLaw {
            role: LawRole::TemporalProfile,
            definition: crate::check::temporal_profile_definition(clause.profile()),
        };
        let mut activation = Vec::new();
        match trigger {
            None => {
                let kind = self.text_literal("origin", &claim)?;
                activation.push(GroupMember::Binding(Binding::new("kind", kind)));
            }
            Some(trigger) => {
                let kind = self.text_literal("each", &claim)?;
                activation.push(GroupMember::Binding(Binding::new("kind", kind)));
                activation.push(GroupMember::Binding(Binding::new(
                    "trigger",
                    LeafTerm::reference(trigger),
                )));
                if let Some(guard) = &input.conditions.guard {
                    let mut binders = Binders::new(&guard.slot_names, &guard_scope);
                    let term = self.captured_expression(guard.body.root(), &mut binders)?;
                    use_roots.push((UseSlot::ActivationGuard, term.edge));
                    activation.push(GroupMember::Binding(Binding::new("guard", term.term)));
                }
            }
        }
        let clock = self.text_literal(clause.clock(), &claim)?;
        // FSpec FR-370: over, clock, activation, captures, fairness and
        // formula, in that order. An `on origin` activation binds `kind`
        // only, and a clause with no capture binds the empty aggregate.
        let key = self.insert_ref(
            &claim,
            NodeTag::Temporal,
            "temporal_clause",
            Some(boolean.clone().into()),
            None,
            BodyTerm::application(
                Operator::Temporal,
                Operation {
                    laws: vec![law],
                    ..Operation::plain("filament.op.temporal.clause")
                },
                boolean.clone(),
                vec![
                    MemberTerm::reference(over.clone()),
                    MemberTerm::Leaf(clock),
                    MemberTerm::Group(GroupTerm::new(activation)),
                    MemberTerm::Group(GroupTerm::new(capture_terms)),
                    MemberTerm::Group(GroupTerm::references_nodes(fairness)),
                    MemberTerm::reference(formula),
                ],
            ),
        )?;
        let claim_record = self.selected_record(key.clone(), OccurrenceRole::Claim, &claim)?;
        self.capture_owner(claim_record, use_roots, Some(formula_capture), &claim)?;
        let populations = match &clause.over().1 {
            ValueType::Reference(object) => super::super::state_clause::populations_overlapping(
                self.models,
                object.clone(),
                self.scope.types(),
                self.exact(),
            )
            .map_err(super::stopped(&at(TemporalSite::Over)))?,
            _ => Vec::new(),
        };
        self.clause_population_domains(&claim, claim_record, true, populations, None)?;
        if self.scope.authoring.is_some() {
            let declaration = |slot| match (slot, clause.trigger().is_some()) {
                (0, _) => at(TemporalSite::Over),
                (1, true) => at(TemporalSite::Trigger),
                (slot, has_trigger) => {
                    at(TemporalSite::Capture(slot - 1 - usize::from(has_trigger)))
                }
            };
            for (slot, node) in parameters.iter().enumerate() {
                self.authoring_formal(&declaration(slot), slot, node, claim_record);
            }
            for body in input.conditions.all() {
                self.authoring_body(
                    body.body.root().location(),
                    claim_record,
                    (0..parameters.len()).map(|slot| {
                        super::super::authoring::binding_site(&declaration(slot), slot)
                    }),
                );
            }
        }
        Ok(LoweredTemporalClause {
            key,
            over,
            parameters,
            boolean,
            formula_nodes,
        })
    }

    /// Key source formula operands before their operators, retaining each
    /// original selected occurrence and ordered edge alongside the keys.
    #[implements("FR-531-AC-65")]
    pub(super) fn captured_temporal_formula_nodes(
        &mut self,
        input: &FormulaInput<'_, '_>,
        boolean: NodeKey,
        scope: &[Binder],
    ) -> Result<(NodeKey, Vec<NodeKey>, usize), SemanticCheckRefusal> {
        let formula = input.formula;
        let mut keys: Vec<Option<NodeKey>> = vec![None; formula.nodes().len()];
        let mut captures = vec![None; formula.nodes().len()];
        for (index, node) in formula.nodes().iter().enumerate().rev() {
            let location = (input.node_site)(index);
            let mut parts = Vec::new();
            let operand = |id: FormulaNodeId| -> Result<MemberTerm, SemanticCheckRefusal> {
                keys.get(id.index())
                    .cloned()
                    .flatten()
                    .map(MemberTerm::reference)
                    .ok_or_else(|| stage_fault(&location, "operand-keyed-first"))
            };
            let (identity, member, arguments) = match node {
                FormulaNode::Constant(true) => ("filament.op.temporal.true", None, Vec::new()),
                FormulaNode::Constant(false) => ("filament.op.temporal.false", None, Vec::new()),
                FormulaNode::Holds => {
                    let condition = input
                        .conditions
                        .get(&index)
                        .ok_or_else(|| stage_fault(&location, "holds-condition-typed"))?;
                    let mut binders = Binders::new(condition.slot_names, scope);
                    let operand = self.captured_expression(condition.root, &mut binders)?;
                    parts.push((FormulaPart::Holds, operand.edge));
                    (
                        "filament.op.temporal.holds",
                        None,
                        vec![MemberTerm::Leaf(operand.term)],
                    )
                }
                FormulaNode::Aggregate => {
                    let aggregate = input
                        .aggregates
                        .get(&index)
                        .ok_or_else(|| stage_fault(&location, "aggregate-term-typed"))?;
                    let (argument, captured_parts) =
                        self.aggregate_argument(aggregate, scope, &location)?;
                    parts = captured_parts;
                    ("filament.op.temporal.aggregate", None, vec![argument])
                }
                FormulaNode::Not(only) => ("filament.op.temporal.not", None, vec![operand(*only)?]),
                FormulaNode::And(left, right) => (
                    "filament.op.temporal.and",
                    None,
                    vec![operand(*left)?, operand(*right)?],
                ),
                FormulaNode::Or(left, right) => (
                    "filament.op.temporal.or",
                    None,
                    vec![operand(*left)?, operand(*right)?],
                ),
                FormulaNode::Implies(left, right) => (
                    "filament.op.temporal.implies",
                    None,
                    vec![operand(*left)?, operand(*right)?],
                ),
                FormulaNode::Unary {
                    operator,
                    interval,
                    operand: only,
                } => (
                    unary_identity(*operator),
                    Some(
                        temporal_interval(interval.as_ref(), input.tick_intervals, self.exact())
                            .map_err(|failure| failure.refusal(&location))?,
                    ),
                    vec![operand(*only)?],
                ),
                FormulaNode::Binary {
                    operator,
                    interval,
                    left,
                    right,
                } => (
                    binary_identity(*operator),
                    Some(
                        temporal_interval(interval.as_ref(), input.tick_intervals, self.exact())
                            .map_err(|failure| failure.refusal(&location))?,
                    ),
                    vec![operand(*left)?, operand(*right)?],
                ),
            };
            let key = self.insert(
                &location,
                NodeTag::Temporal,
                "formula",
                Some(boolean.clone()),
                None,
                BodyTerm::application(
                    Operator::TemporalFormula,
                    Operation {
                        member,
                        ..Operation::plain(identity)
                    },
                    boolean.clone(),
                    arguments,
                ),
            )?;
            let selected =
                self.selected_record(key.clone().into(), OccurrenceRole::Expression, &location)?;
            let children = node
                .operands()
                .map(|id| {
                    captures
                        .get(id.index())
                        .copied()
                        .flatten()
                        .ok_or_else(|| stage_fault(&location, "operand-capture-keyed-first"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let capture = self.captured_edge(Some(selected), children, parts, &location)?;
            let written = match input.written_interval {
                Some(written) => written(index),
                None => matches!(
                    node,
                    FormulaNode::Unary {
                        interval: Some(_),
                        ..
                    } | FormulaNode::Binary {
                        interval: Some(_),
                        ..
                    }
                ),
            };
            if let (Some(interval_site), true) = (input.interval_site, written) {
                self.poll(&location)?;
                let site = interval_site(index);
                let source_ordinal = u64::try_from(index)
                    .map_err(|_| stage_fault(&location, "interval-ordinal-fits"))?;
                self.use_captures.edges[capture].interval =
                    Some(super::use_capture::IntervalCapture {
                        location: site.clone(),
                    });
                self.use_captures
                    .operator_intervals
                    .insert(location.clone(), (site, source_ordinal));
            }
            captures[index] = Some(capture);
            if let Some(slot) = keys.get_mut(index) {
                *slot = Some(key);
            }
        }
        let root = keys
            .get(formula.root().index())
            .cloned()
            .flatten()
            .ok_or_else(|| stage_fault(input.root_site, "formula-root-keyed"))?;
        let capture = captures
            .get(formula.root().index())
            .copied()
            .flatten()
            .ok_or_else(|| stage_fault(input.root_site, "formula-root-captured"))?;
        Ok((root, keys.into_iter().flatten().collect(), capture))
    }

    /// FR-337-AC-15, FSpec FR-370 "Window aggregate atom": the one argument
    /// of a `filament.op.temporal.aggregate` application, an aggregate of the
    /// bindings `kind`, `q` (a `quantile` only), `predicate` (a `fraction`
    /// only), `value` (a `sum`, `min`, `max` or `quantile` only), `filter`
    /// (when written), `window_kind`, `lower`, `upper`, `min_count`,
    /// `comparison` and `threshold`, in that order. Each expression is lowered
    /// in the clause's binder scope and bound as a reference to its node; a
    /// literal threshold is bound as a literal of the aggregate's result
    /// family.
    #[implements("FR-531-AC-65")]
    fn aggregate_argument(
        &mut self,
        aggregate: &FormulaAggregate<'_>,
        scope: &[Binder],
        location: &Location,
    ) -> Result<CapturedAggregate, SemanticCheckRefusal> {
        let term = aggregate.term;
        let mut parts = Vec::new();
        let mut members = vec![(
            "kind",
            self.text_literal(crate::check::aggregate_spelling(term.kind()), location)?,
        )];
        if let AggregateKind::Quantile(level) = term.kind() {
            members.push(("q", self.rational_literal(level, location)?));
        }
        if let Some(predicate) = &aggregate.predicate {
            let value = self.captured_condition_term(predicate, scope)?;
            parts.push((FormulaPart::Predicate, value.edge));
            members.push(("predicate", value.term));
        }
        if let Some(value) = &aggregate.value {
            let value = self.captured_condition_term(value, scope)?;
            parts.push((FormulaPart::Value, value.edge));
            members.push(("value", value.term));
        }
        if let Some(filter) = &aggregate.filter {
            let value = self.captured_condition_term(filter, scope)?;
            parts.push((FormulaPart::Filter, value.edge));
            members.push(("filter", value.term));
        }
        let (window_kind, lower, upper) = match term.window() {
            AggregateWindow::Positions { lower, upper } => (
                "positions",
                self.integer_literal(Integer::from(*lower), location)?,
                self.integer_literal(Integer::from(*upper), location)?,
            ),
            AggregateWindow::Duration(window) => {
                let (lower, upper, unit) = (window.lower(), window.upper(), window.unit());
                let nominal_nodes = aggregate.nominal_nodes;
                // A source unit is a node of the unit graph lowering holds;
                // a model-owned unit and its closure are written by the
                // emitter (FR-322 "Model-owned members").
                let model_owned = nominal_nodes.iter().any(|node| {
                    node.key == *unit && matches!(node.origin, TimeNominalOrigin::Model(_))
                });
                if !model_owned {
                    self.unit_nodes(unit.clone(), location)?;
                }
                let exact = self.exact();
                let copy = |bound: &Rational| {
                    exact
                        .copy_rational(bound)
                        .and_then(|bound| exact.retain(bound))
                        .map_err(super::stopped(location))
                };
                (
                    "duration",
                    LeafTerm::literal(unit.clone(), LiteralValue::Quantity(copy(lower)?)),
                    LeafTerm::literal(unit.clone(), LiteralValue::Quantity(copy(upper)?)),
                )
            }
        };
        members.push(("window_kind", self.text_literal(window_kind, location)?));
        members.push(("lower", lower));
        members.push(("upper", upper));
        members.push((
            "min_count",
            self.integer_literal(Integer::from(term.min_count()), location)?,
        ));
        members.push((
            "comparison",
            self.text_literal(comparison_spelling(term.comparison()), location)?,
        ));
        let threshold = match self.threshold_literal(aggregate, location)? {
            Some(literal) => CapturedLeaf::atomic(literal),
            None => self.captured_condition_term(&aggregate.threshold, scope)?,
        };
        parts.push((FormulaPart::Threshold, threshold.edge));
        members.push(("threshold", threshold.term));
        Ok((
            MemberTerm::Group(GroupTerm::new(
                members
                    .into_iter()
                    .map(|(name, value)| GroupMember::Binding(Binding::new(name, value)))
                    .collect(),
            )),
            parts,
        ))
    }

    /// A threshold written as a literal, as a literal of the aggregate's
    /// result family (FSpec FR-370): `integer` for `count`, `rational` for
    /// `fraction`, otherwise the value's family, an integer literal written
    /// as the rational of its value where a rational is required. `None` for
    /// a threshold that is not a literal, bound as a reference to its node.
    fn threshold_literal(
        &mut self,
        aggregate: &FormulaAggregate<'_>,
        location: &Location,
    ) -> Result<Option<LeafTerm>, SemanticCheckRefusal> {
        let root = aggregate.threshold.root;
        let NodeKind::Literal(CheckedLiteral(literal)) = root.kind() else {
            return Ok(None);
        };
        let rational = match aggregate.term.kind() {
            AggregateKind::Count => false,
            AggregateKind::Fraction => true,
            AggregateKind::Sum
            | AggregateKind::Min
            | AggregateKind::Max
            | AggregateKind::Quantile(_) => aggregate
                .value
                .as_ref()
                .is_some_and(|value| family(value.root.value_type()) == Some(Family::Rational)),
        };
        let term = match literal {
            Value::Integer(value) if rational => {
                let value = self
                    .exact()
                    .of_integer(value)
                    .map_err(super::stopped(location))?;
                self.owned_rational_literal(value, location)?
            }
            Value::Integer(value) => {
                let value = self.exact().copy(value).map_err(super::stopped(location))?;
                self.integer_literal(value, location)?
            }
            Value::Rational(value) => self.rational_literal(value, location)?,
            Value::Quantity(quantity) => {
                let unit = match root.value_type() {
                    ValueType::Quantity(unit) => self.quantity_type(unit.clone(), location)?,
                    _ => return Ok(None),
                };
                let exact = self.exact();
                let magnitude = exact
                    .copy_rational(quantity.magnitude())
                    .and_then(|magnitude| exact.retain(magnitude))
                    .map_err(super::stopped(location))?;
                LeafTerm::literal(unit, LiteralValue::Quantity(magnitude))
            }
            _ => return Ok(None),
        };
        Ok(Some(term))
    }

    /// `condition` lowered in the clause's binder scope `scope`.
    #[implements("FR-531-AC-65")]
    fn captured_condition_term(
        &mut self,
        condition: &FormulaCondition<'_>,
        scope: &[Binder],
    ) -> Result<CapturedLeaf, SemanticCheckRefusal> {
        let mut binders = Binders::new(condition.slot_names, scope);
        self.captured_expression(condition.root, &mut binders)
    }

    /// An exact rational literal typed at the builtin `Rational` node, a
    /// copy of `value` under the stage's bounds.
    pub(super) fn rational_literal(
        &mut self,
        value: &Rational,
        location: &Location,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        let value = self
            .exact()
            .copy_rational(value)
            .map_err(super::stopped(location))?;
        self.owned_rational_literal(value, location)
    }

    /// The exact rational literal `value` typed at the builtin `Rational`
    /// node.
    fn owned_rational_literal(
        &mut self,
        value: Rational,
        location: &Location,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        let rational = self.scalar("rational", location)?;
        let value = self
            .exact()
            .retain(value)
            .map_err(super::stopped(location))?;
        Ok(LeafTerm::literal(rational, LiteralValue::Rational(value)))
    }
}

/// An aggregate comparison's FR-337-AC-15 wire spelling.
const fn comparison_spelling(comparison: ClockOp) -> &'static str {
    match comparison {
        ClockOp::Less => "<",
        ClockOp::LessOrEqual => "<=",
        ClockOp::Equal => "=",
        ClockOp::GreaterOrEqual => ">=",
        ClockOp::Greater => ">",
    }
}

/// A unary temporal operator's own `filament.op.temporal.*` identity.
const fn unary_identity(operator: UnaryTemporal) -> &'static str {
    match operator {
        UnaryTemporal::Eventually => "filament.op.temporal.eventually",
        UnaryTemporal::Always => "filament.op.temporal.always",
        UnaryTemporal::Once => "filament.op.temporal.once",
        UnaryTemporal::Historically => "filament.op.temporal.historically",
    }
}

/// A binary temporal operator's own `filament.op.temporal.*` identity.
const fn binary_identity(operator: BinaryTemporal) -> &'static str {
    match operator {
        BinaryTemporal::Until => "filament.op.temporal.until",
        BinaryTemporal::Release => "filament.op.temporal.release",
        BinaryTemporal::Since => "filament.op.temporal.since",
        BinaryTemporal::Triggered => "filament.op.temporal.triggered",
    }
}

/// A broken invariant of this lowering, never a refusal of the input.
pub(super) fn stage_fault(location: &Location, invariant: &'static str) -> SemanticCheckRefusal {
    fault(
        location,
        KeyFault::StageFault(filament_semantic_value::catalog::InternalFault::new(
            STAGE, invariant,
        )),
    )
}

/// A timed interval in a clause of the finite-window profile.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.invariant())]
struct TickProfileTimedInterval;

impl TickProfileTimedInterval {
    /// The invariant the finite-window check broke.
    const fn invariant(self) -> &'static str {
        "finite-window-interval-is-a-tick-interval"
    }
}

/// Why a checked operator's interval has no FR-370 wire form.
#[derive(Debug)]
enum IntervalFailure {
    /// A timed interval in a finite-window clause.
    TickProfile(TickProfileTimedInterval),
    /// The kernel stopped copying the interval's bounds.
    Stopped(Stop),
}

impl IntervalFailure {
    /// The refusal of the operator at `location`.
    fn refusal(self, location: &Location) -> SemanticCheckRefusal {
        match self {
            Self::TickProfile(fault) => stage_fault(location, fault.invariant()),
            Self::Stopped(stop) => crate::check::stage_exec::stop_refusal(location, &stop),
        }
    }
}

/// A checked operator's interval in the FR-370 wire form. A timed interval
/// in a clause of the finite-window profile breaks an invariant of that
/// profile's check (FR-326: only integral closed tick intervals) and is a
/// fault, never written as a rational (FR-337).
fn temporal_interval(
    interval: Option<&CheckedInterval>,
    ticks: bool,
    exact: Exact<'_>,
) -> Result<Member, IntervalFailure> {
    Ok(match interval {
        None => Member::TemporalInterval { interval: None },
        Some(CheckedInterval::Steps(interval)) => Member::TemporalInterval {
            interval: Some(*interval),
        },
        Some(CheckedInterval::Timed(_)) if ticks => {
            return Err(IntervalFailure::TickProfile(TickProfileTimedInterval));
        }
        Some(CheckedInterval::Timed(interval)) => {
            timed_member(interval, exact).map_err(IntervalFailure::Stopped)?
        }
    })
}

/// A timed interval in its rational wire form, its bounds copied under
/// `exact`.
fn timed_member(
    interval: &filament_semantic_value::bound::TimedInterval,
    exact: Exact<'_>,
) -> Result<Member, Stop> {
    let lower = exact.copy_rational(interval.lower())?;
    let upper = interval
        .upper()
        .map(|upper| exact.copy_rational(upper))
        .transpose()?;
    Ok(Member::TimedInterval(Box::new(TimedMember::new(
        lower,
        interval.lower_closed(),
        upper,
        interval.upper_closed(),
        exact.bounds(),
        exact.storage(),
    )?)))
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tick_interval_tests {
    use filament_exact::{Integer, Rational};

    use super::*;
    use crate::check::test_exact::{bounds, exact, storage};

    fn rational(numerator: i64, denominator: i64) -> Rational {
        exact()
            .ratio(&Integer::from(numerator), &Integer::from(denominator))
            .expect("a denominator")
    }

    fn timed(lower: Rational, upper: Rational, upper_closed: bool) -> CheckedInterval {
        CheckedInterval::Timed(
            filament_semantic_value::bound::TimedInterval::new(
                lower,
                true,
                upper,
                upper_closed,
                bounds(),
                storage(),
            )
            .expect("a valid interval"),
        )
    }

    /// FR-337-AC-24: a step interval is written as the FR-370 step interval;
    /// a timed interval in a finite-window clause, integral and closed or
    /// not, is a fault, not a rational timed member.
    #[ix_trace_rs::trace("TC-524", "FR-337-AC-24")]
    #[test]
    fn a_tick_interval_is_a_step_interval_and_a_timed_one_is_a_fault() {
        let step = filament_semantic_value::bound::TemporalInterval::new(
            0,
            filament_semantic_value::bound::TemporalUpper::Finite(5),
        )
        .expect("an ordered interval");
        assert!(matches!(
            temporal_interval(Some(&CheckedInterval::Steps(step)), true, exact()),
            Ok(Member::TemporalInterval { interval: Some(written) }) if written == step
        ));
        for interval in [
            timed(rational(0, 1), rational(5, 1), true),
            timed(rational(1, 2), rational(3, 2), true),
            timed(rational(0, 1), rational(5, 1), false),
        ] {
            assert!(
                matches!(
                    temporal_interval(Some(&interval), true, exact()),
                    Err(IntervalFailure::TickProfile(TickProfileTimedInterval))
                ),
                "{interval:?}"
            );
        }
        // The timed profile keeps its rational wire form.
        assert!(matches!(
            temporal_interval(
                Some(&timed(rational(1, 2), rational(3, 2), true)),
                false,
                exact()
            ),
            Ok(Member::TimedInterval(_))
        ));
    }
}
