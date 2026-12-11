// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051's export of one timed reachability question to a TChecker system,
//! for an external tool used as a test oracle only: one process, one location
//! for each data valuation the data steps reach, and the checked timed
//! model's guards, zero resets and invariants over its clocks. Every construct
//! the system cannot state with the model's meaning is refused by name.

use filament_checked::model::state_clause::CheckedStateClause;
use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::state_graph::CheckedStatePredicateView;
use filament_checked::model::state_graph::StateGraphFormView;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::UnaryTemporal;
use filament_checked::model::timed::CheckedClockConstraint;
use filament_checked::model::timed::CheckedTimedModel;
use filament_checked::model::timed::CheckedTimedPredicate;
use std::collections::BTreeMap;
use std::fmt::Write as _;

use filament_checked::model::task::ClockOp;
use filament_checked::node::NodeKind;
use filament_exact::Value;
use filament_semantic_value::temporal::StateClauseKind;

use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

use crate::interpreter::{
    evaluate_boolean, operation_frame_allows_transition, ReferenceFiniteState,
};
use crate::model::{data_states, ReferenceObject, ReferenceOperation};
use crate::ReferenceRefusal;

/// The data valuations the data steps are searched over.
const MAX_DATA_STATES: usize = 4096;

/// The one label a reachability question names.
const LABEL: &str = "target";

fn refuse(construct: impl Into<String>) -> ReferenceRefusal {
    ReferenceRefusal {
        construct: construct.into(),
    }
}

/// The claim whose reachability question is exported.
#[derive(Clone, Copy)]
pub enum ReferenceTimedClaim<'claim> {
    /// A clause safety `always holds(P)`: the claim is false exactly when a
    /// state where `P` is false is reachable.
    Safety(&'claim CheckedTemporalClauseNode),
    /// `possible P`: the claim is true exactly when a state where `P` holds is
    /// reachable.
    Possible(&'claim CheckedStateGraphClaim),
}

/// One exported system with the label whose reachability answers the claim.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReferenceTcheckerExport {
    /// The system file's text.
    pub system: String,
    /// The label to ask reachability of.
    pub label: &'static str,
    /// The number of locations.
    pub locations: usize,
    /// The number of edges.
    pub edges: usize,
}

/// Whether the body reads a clock place of `model`.
fn reads_clock(model: &CheckedTimedModel, clause: &CheckedStateClause) -> bool {
    let mut pending = vec![clause.body().root()];
    while let Some(node) = pending.pop() {
        if matches!(
            node.kind(),
            NodeKind::Attribute { field, .. }
                if model.clocks().iter().any(|clock| clock.name() == field.name)
        ) {
            return true;
        }
        pending.extend(node.children());
    }
    false
}

/// A clock's name and the constraint on it, as the system writes it.
fn constraint(
    model: &CheckedTimedModel,
    constraint: &CheckedClockConstraint,
) -> Result<String, ReferenceRefusal> {
    if !constraint.via().is_empty()
        || !constraint.slots().is_empty()
        || constraint.parameter().is_some()
    {
        return Err(refuse("clock collection or clock parameter"));
    }
    if !constraint.bound().is_integer() {
        return Err(refuse("non-integer clock constant"));
    }
    let clock = model
        .clocks()
        .get(constraint.clock().index())
        .ok_or_else(|| refuse("clock constraint outside the model's clocks"))?;
    let operator = match constraint.op() {
        ClockOp::Less => "<",
        ClockOp::LessOrEqual => "<=",
        ClockOp::Equal => "==",
        ClockOp::GreaterOrEqual => ">=",
        ClockOp::Greater => ">",
    };
    Ok(format!(
        "{}{operator}{}",
        clock.name(),
        constraint.bound().numerator()
    ))
}

/// One operation's data clauses, guard text and reset text.
struct Operation<'graph> {
    name: &'graph str,
    receiver: Value,
    preconditions: Vec<&'graph CheckedStateClause>,
    postconditions: Vec<&'graph CheckedStateClause>,
    /// The data side of each timed guard that reads both data and a clock: it
    /// gates which data valuations have the edge, the clock side is the edge's
    /// `provided`.
    data_guards: Vec<&'graph CheckedTimedPredicate>,
    /// Whether any postcondition, data or clock, is written: without one the
    /// operation leaves the data as it is.
    written: bool,
    guard: Vec<String>,
    resets: Vec<String>,
}

fn operation<'graph>(
    graph: &'graph SourceCheckedGraph,
    model: &'graph CheckedTimedModel,
    object: &ReferenceObject,
    operation: &'graph ReferenceOperation,
) -> Result<Operation<'graph>, ReferenceRefusal> {
    let name = operation.operation.as_str();
    if operation.receiver != object.id {
        return Err(refuse("operation receiver is not the object of the model"));
    }
    let clauses: Vec<_> = graph
        .checked()
        .state_clauses()
        .iter()
        .filter(|clause| {
            clause
                .operation()
                .is_some_and(|item| item.declaration().name() == name)
        })
        .collect();
    if clauses.is_empty() {
        return Err(refuse("operation without checked clauses"));
    }
    if clauses.iter().any(|clause| {
        clause
            .operation()
            .is_some_and(|item| !item.declaration().parameters().is_empty())
    }) {
        return Err(refuse("operation parameter"));
    }
    let data_of = |kind| {
        clauses
            .iter()
            .copied()
            .filter(|clause| clause.kind() == kind && !reads_clock(model, clause))
            .collect::<Vec<_>>()
    };
    let mut guard = Vec::new();
    let mut data_guards = Vec::new();
    for declared in model
        .guards()
        .iter()
        .filter(|guard| guard.operation().declaration().name() == name)
    {
        let [part] = declared.parts() else {
            return Err(refuse("disjunctive timed guard"));
        };
        if !part.presences().is_empty()
            || !part.element_presences().is_empty()
            || !part.elements().is_empty()
        {
            return Err(refuse("clock collection or clock parameter"));
        }
        if !part.families().is_empty() {
            return Err(refuse("quantified clock family"));
        }
        data_guards.extend(part.data());
        for item in part.clocks() {
            guard.push(constraint(model, item)?);
        }
    }
    let mut resets = Vec::new();
    for reset in model
        .resets()
        .iter()
        .filter(|reset| reset.operation().declaration().name() == name)
        .flat_map(|declared| declared.resets())
    {
        if !reset.value().is_zero() || reset.parameter().is_some() || reset.selection().is_some() {
            return Err(refuse("nonzero or selected clock reset"));
        }
        let clock = model
            .clocks()
            .get(reset.clock().index())
            .ok_or_else(|| refuse("clock reset outside the model's clocks"))?;
        resets.push(format!("{}=0", clock.name()));
    }
    Ok(Operation {
        name,
        receiver: object.reference.clone(),
        preconditions: data_of(StateClauseKind::Precondition),
        postconditions: data_of(StateClauseKind::Postcondition),
        data_guards,
        written: clauses
            .iter()
            .any(|clause| clause.kind() == StateClauseKind::Postcondition),
        guard,
        resets,
    })
}

/// Whether the claim's target holds at `state`: for a safety claim, the state
/// violates it.
fn is_target(
    graph: &SourceCheckedGraph,
    claim: ReferenceTimedClaim<'_>,
    instance: &Value,
    state: &ReferenceFiniteState,
) -> Result<bool, ReferenceRefusal> {
    let locals = std::slice::from_ref(instance);
    match claim {
        ReferenceTimedClaim::Possible(claim) => match claim.form().view() {
            StateGraphFormView::Possible { target } => match target.view() {
                CheckedStatePredicateView::Checked(body) => {
                    evaluate_boolean(graph, body.body(), locals, state, state)
                }
                _ => Err(refuse("state-graph claim other than possible")),
            },
            _ => Err(refuse("state-graph claim other than possible")),
        },
        ReferenceTimedClaim::Safety(clause) => {
            const SHAPE: &str = "temporal claim other than always holds(P)";
            let formula = clause.clause().formula();
            let FormulaNode::Unary {
                operator: UnaryTemporal::Always,
                interval: None,
                operand,
            } = &formula.nodes()[formula.root().index()]
            else {
                return Err(refuse(SHAPE));
            };
            let (condition, _) = clause
                .conditions()
                .get(&operand.index())
                .ok_or_else(|| refuse(SHAPE))?;
            Ok(!evaluate_boolean(
                graph,
                condition.root(),
                locals,
                state,
                state,
            )?)
        }
    }
}

/// The invariant constraints that apply at the data valuation `state`.
fn invariants(
    graph: &SourceCheckedGraph,
    model: &CheckedTimedModel,
    receiver: &Value,
    state: &ReferenceFiniteState,
) -> Result<Vec<String>, ReferenceRefusal> {
    let mut applying = Vec::new();
    for invariant in model.invariants() {
        // Several alternatives arise only from a `when` predicate that reads
        // `Option<Clock>` presences; no timed fixture has one, so this
        // refusal has no test.
        let [alternative] = invariant.alternatives() else {
            return Err(refuse("disjunctive time invariant"));
        };
        if !alternative.presences().is_empty() {
            return Err(refuse("clock collection or clock parameter"));
        }
        let when = alternative
            .predicate()
            .body()
            .ok_or_else(|| refuse("time invariant without a source predicate"))?
            .root();
        if !evaluate_boolean(graph, when, std::slice::from_ref(receiver), state, state)? {
            continue;
        }
        for item in invariant.bounds() {
            applying.push(constraint(model, item)?);
        }
    }
    Ok(applying)
}

/// Exports the reachability question of `claim` over `object` from `initial`,
/// whose clocks all start at zero. `instance` is the value of the claim's
/// `over` parameter.
#[implements("FR-1051-AC-29")]
pub fn export_tchecker(
    graph: &SourceCheckedGraph,
    claim: ReferenceTimedClaim<'_>,
    object: &ReferenceObject,
    operations: &[ReferenceOperation],
    initial: &ReferenceFiniteState,
    instance: &Value,
) -> Result<ReferenceTcheckerExport, ReferenceRefusal> {
    if !graph.checked().task_sets().task_sets().is_empty() {
        return Err(refuse("task set"));
    }
    if !graph.hybrid_models().is_empty() {
        return Err(refuse("hybrid model"));
    }
    let [model] = graph.checked().timed_models() else {
        return Err(refuse("other than one timed model"));
    };
    if !model.urgency().is_empty() {
        return Err(refuse("urgent operation"));
    }
    let operations = operations
        .iter()
        .map(|item| operation(graph, model, object, item))
        .collect::<Result<Vec<_>, _>>()?;
    let valuations = data_states(graph, std::slice::from_ref(object), true)?;
    if valuations.len() > MAX_DATA_STATES {
        return Err(refuse("timed export over more than 4096 valuations"));
    }
    let start = valuations
        .iter()
        .position(|state| state.same_valuation(initial))
        .ok_or_else(|| refuse("initial valuation outside the declared domains"))?;

    let mut order = vec![start];
    let mut index = BTreeMap::from([(start, 0_usize)]);
    let mut edges = Vec::new();
    let mut next = 0;
    while next < order.len() {
        let source = &valuations[order[next]];
        for operation in &operations {
            let locals = std::slice::from_ref(&operation.receiver);
            let mut enabled = true;
            for clause in &operation.preconditions {
                enabled &= evaluate_boolean(graph, clause.body().root(), locals, source, source)?;
            }
            for predicate in &operation.data_guards {
                let body = predicate
                    .body()
                    .ok_or_else(|| refuse("timed guard without a source predicate"))?
                    .root();
                enabled &= evaluate_boolean(graph, body, locals, source, source)?;
            }
            if !enabled {
                continue;
            }
            for (target, after) in valuations.iter().enumerate() {
                let mut accepted = operation.written || after.same_valuation(source);
                for clause in &operation.postconditions {
                    accepted &=
                        evaluate_boolean(graph, clause.body().root(), locals, source, after)?;
                }
                accepted = accepted
                    && operation_frame_allows_transition(
                        graph,
                        operation.name,
                        locals,
                        source,
                        after,
                    )?;
                if !accepted {
                    continue;
                }
                let to = *index.entry(target).or_insert_with(|| {
                    order.push(target);
                    order.len() - 1
                });
                edges.push((next, to, operation));
            }
        }
        next += 1;
    }

    let mut system = String::new();
    // Writing to a `String` cannot fail.
    for (location, valuation) in order.iter().enumerate() {
        let fields: Vec<String> = valuations[*valuation]
            .entries()
            .map(|((object, field), value)| {
                let value = match value {
                    Value::Boolean(value) => value.to_string(),
                    Value::Integer(value) => value.to_string(),
                    _ => "?".to_owned(),
                };
                format!("{object}.{field}={value}")
            })
            .collect();
        let _ = writeln!(system, "# l{location}: {}", fields.join(" "));
    }
    let _ = writeln!(system, "system:oracle");
    for operation in &operations {
        let _ = writeln!(system, "event:{}", operation.name);
    }
    let _ = writeln!(system, "process:model");
    for clock in model.clocks() {
        let _ = writeln!(system, "clock:1:{}", clock.name());
    }
    let receiver = &object.reference;
    let mut labelled = false;
    for (location, valuation) in order.iter().enumerate() {
        let state = &valuations[*valuation];
        let mut attributes = Vec::new();
        if location == 0 {
            attributes.push("initial: ".to_owned());
        }
        let applying = invariants(graph, model, receiver, state)?;
        if !applying.is_empty() {
            attributes.push(format!("invariant: {}", applying.join(" && ")));
        }
        if is_target(graph, claim, instance, state)? {
            labelled = true;
            attributes.push(format!("labels: {LABEL}"));
        }
        let _ = write!(system, "location:model:l{location}");
        if !attributes.is_empty() {
            let _ = write!(system, "{{{}}}", attributes.join(" : "));
        }
        let _ = writeln!(system);
    }
    if !labelled {
        return Err(refuse("target label on no state"));
    }
    for (from, to, operation) in &edges {
        let mut attributes = Vec::new();
        if !operation.guard.is_empty() {
            attributes.push(format!("provided: {}", operation.guard.join(" && ")));
        }
        if !operation.resets.is_empty() {
            attributes.push(format!("do: {}", operation.resets.join("; ")));
        }
        let _ = write!(system, "edge:model:l{from}:l{to}:{}", operation.name);
        if !attributes.is_empty() {
            let _ = write!(system, "{{{}}}", attributes.join(" : "));
        }
        let _ = writeln!(system);
    }
    Ok(ReferenceTcheckerExport {
        system,
        label: LABEL,
        locations: order.len(),
        edges: edges.len(),
    })
}
