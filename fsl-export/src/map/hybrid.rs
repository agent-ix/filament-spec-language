// SPDX-License-Identifier: AGPL-3.0-or-later
//! The discrete TLA+ skeleton of an unrepresented hybrid claim.

use super::{internal, lower, mangle, ClauseFact, ExportError, Graph, Result, Target, Unlowered};
use filament_contract_model::{
    CheckedBindingNameKind, CheckedNodeKind, CheckedTerm, LiteralKind, ScalarTypeForm,
    TemporalForm, ValueForm,
};
use filament_walk::{walk, Children, Walk};
use ix_trace_rs::implements;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::ControlFlow;

pub(super) enum Skeleton {
    Absent,
    Assembled(String, Vec<Value>, u64),
    Unlowered(Unlowered),
}

/// Read the selected model through its admitted, typed body references.
/// Predicates remain graph nodes until the existing iterative text emitter
/// writes them; no owned expression tree or second work tariff is created.
#[implements(
    "FSpec-FR-811-AC-7",
    "FSpec-FR-812-AC-7",
    "FR-1035-AC-2",
    "FSpec-FR-193-AC-11"
)]
pub(super) fn lower(
    graph: &Graph<'_>,
    position: usize,
    requested: &[String],
    module: &str,
    closure: &BTreeSet<usize>,
    clauses: &[ClauseFact],
) -> Result<Skeleton> {
    let model = &graph.node(position).body;
    let model_name = name(graph, position)?;
    let modes = references(graph, required(model, "modes")?)?;
    let mut variables = BTreeMap::new();
    let mut variable_order = Vec::new();
    let mut fields = BTreeMap::new();
    for entry in members(required(model, "variables")?)? {
        let parameter = reference(graph, required(entry, "parameter")?)?;
        let parameter_name = text(required(&graph.node(parameter).body, "name")?)?;
        let name = mangle("v_", &format!("{model_name}::{parameter_name}"));
        variables.insert(parameter, name.clone());
        fields.insert(parameter, mangle("fld_", parameter_name));
        variable_order.push(name);
    }
    let primed = variables
        .iter()
        .map(|(position, name)| (*position, format!("{name}'")))
        .collect();
    let mode_variable = mangle("mode_", &model_name);
    let mut output = Definitions {
        graph,
        text: Vec::new(),
        names: Vec::new(),
    };
    let mode_names = modes
        .iter()
        .map(|&position| name(graph, position).map(|name| format!("\"{name}\"")))
        .collect::<Result<Vec<_>>>()?;
    output.push(
        position,
        "Modes",
        format!("Modes == {{{}}}", mode_names.join(", ")),
    )?;
    let all_variables = std::iter::once(mode_variable.clone())
        .chain(variable_order.iter().cloned())
        .collect::<Vec<_>>();
    output.push(
        position,
        &mode_variable,
        format!("VARIABLES {}", all_variables.join(", ")),
    )?;
    for (&parameter, variable) in &variables {
        output.map_existing(parameter, variable, None)?;
    }
    for &position in closure {
        let builtin = match graph.package.node_kind(&graph.node(position).node_id) {
            Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Boolean)) => Some("BOOLEAN"),
            Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Rational)) => Some("Real"),
            Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Integer)) => Some("Int"),
            _ => None,
        };
        if let Some(builtin) = builtin {
            output.map_existing(position, builtin, None)?;
        }
    }
    let symbolic_variables = fields
        .iter()
        .map(|(&position, field)| (position, format!("s.{field}")))
        .collect();
    let mut symbols = BTreeMap::new();
    for position in order(graph, closure, NodeFamily::Expression)? {
        let body = match expression(graph, position, &symbolic_variables, &symbols, "s") {
            Ok(body) => body,
            Err(refusal) => return stopped(graph, position, requested, refusal),
        };
        let symbol = format!("F_hybrid_{position}");
        output.push(position, &symbol, format!("{symbol}(s) == {body}"))?;
        symbols.insert(position, symbol);
    }
    if let Some(stopped) = define_mode_transitions(
        graph,
        position,
        model,
        requested,
        &model_name,
        &modes,
        &variables,
        &variable_order,
        &fields,
        &primed,
        &symbols,
        &mode_variable,
        &mut output,
    )? {
        return Ok(stopped);
    }
    for position in order(graph, closure, NodeFamily::Formula)? {
        let symbol = format!("F_hybrid_{position}");
        let body = match formula(graph, position, &symbols, &fields) {
            Ok(body) => body,
            Err(refusal) => return stopped(graph, position, requested, refusal),
        };
        output.push(position, &symbol, format!("{symbol}(b, i, D) == {body}"))?;
        symbols.insert(position, symbol);
    }
    for &position in closure {
        if graph.package.node_kind(&graph.node(position).node_id)
            != Some(CheckedNodeKind::Temporal(TemporalForm::TemporalClause))
        {
            continue;
        }
        let CheckedTerm::Application { arguments, .. } = &graph.node(position).body else {
            return Err(internal("a hybrid claim has no application"));
        };
        let [over, clock, activation, captures, fairness, formula] = arguments.as_slice() else {
            return Err(internal("a hybrid claim has no declared subjects"));
        };
        if text(required(activation, "kind")?)? != "origin"
            || !members(captures)?.is_empty()
            || !members(fairness)?.is_empty()
        {
            return unsupported(
                graph,
                position,
                requested,
                "this build does not lower hybrid activation, capture or fairness predicates",
            );
        }
        let domain = match text(clock)? {
            "model-time" => "Real",
            "model-steps" => "Nat",
            _ => {
                return unsupported(
                    graph,
                    position,
                    requested,
                    "this build does not lower this hybrid clock",
                )
            }
        };
        let clause = clauses
            .iter()
            .find(|clause| {
                clause
                    .obligation
                    .as_ref()
                    .and_then(|key| graph.by_key.get(key))
                    .copied()
                    == Some(position)
            })
            .map(|clause| clause.name.as_str())
            .ok_or_else(|| internal("a hybrid claim has no authored name"))?;
        let over = reference(graph, over)?;
        let parameter = mangle("o_", text(required(&graph.node(over).body, "name")?)?);
        let symbol = mangle("c_", clause);
        let root = reference(graph, formula)?;
        let formula = symbols
            .get(&root)
            .ok_or_else(|| internal("a hybrid claim formula has no definition"))?;
        output.push(
            position,
            &symbol,
            format!("{symbol}({parameter}) == {formula}({parameter}, 0, {domain})"),
        )?;
        let (binding, _) = graph.locate(position)?;
        output.map_existing(over, &parameter, Some(&binding))?;
    }
    let flows = graph.flows(closure)?;
    for &position in closure {
        let (node, _) = graph.locate(position)?;
        if !flows.contains(&position) && !output.names.iter().any(|entry| entry["node"] == node) {
            return unsupported(
                graph,
                position,
                requested,
                "this build does not lower this node of the selected hybrid closure",
            );
        }
    }
    let definitions =
        u64::try_from(output.text.len()).map_err(|_| internal("too many hybrid definitions"))?;
    let text = format!(
        "---- MODULE {module} ----\nEXTENDS Reals\n\n{}\n\n====\n",
        output.text.join("\n\n")
    );
    // Scalar target names can cover several native nodes. Preserve those
    // source identities while ordering binding sites canonically.
    output.names.sort_by(|left, right| {
        left["name"]
            .as_str()
            .cmp(&right["name"].as_str())
            .then_with(|| left["binding"].as_str().cmp(&right["binding"].as_str()))
            .then_with(|| left["node"].as_str().cmp(&right["node"].as_str()))
    });
    output.names.dedup();
    Ok(Skeleton::Assembled(text, output.names, definitions))
}

#[implements("FR-1015-AC-19")]
fn define_mode_transitions(
    graph: &Graph<'_>,
    position: usize,
    model: &CheckedTerm,
    requested: &[String],
    model_name: &str,
    modes: &[usize],
    variables: &BTreeMap<usize, String>,
    variable_order: &[String],
    fields: &BTreeMap<usize, String>,
    primed: &BTreeMap<usize, String>,
    symbols: &BTreeMap<usize, String>,
    mode_variable: &str,
    output: &mut Definitions<'_, '_>,
) -> Result<Option<Skeleton>> {
    let current = state(fields, variables);
    let next = state(fields, primed);
    let render = |position| expression(graph, position, variables, symbols, &current);
    let mut invariants = BTreeMap::new();
    for &mode in modes {
        let invariant = match render(reference(
            graph,
            required(&graph.node(mode).body, "invariant")?,
        )?) {
            Ok(text) => text,
            Err(refusal) => return stopped(graph, mode, requested, refusal).map(Some),
        };
        let symbol = mangle("inv_", &format!("{model_name}::{}", name(graph, mode)?));
        output.push(mode, &symbol, format!("{symbol} == {invariant}"))?;
        invariants.insert(mode, symbol);
    }
    let mut initial = Vec::new();
    if let Some(entries) = binding(model, "initial") {
        for entry in members(entries)? {
            let mode = *modes
                .get(number(required(entry, "mode")?)?)
                .ok_or_else(|| internal("a hybrid initial entry has no mode"))?;
            let condition = match render(reference(graph, required(entry, "condition")?)?) {
                Ok(text) => text,
                Err(refusal) => return stopped(graph, position, requested, refusal).map(Some),
            };
            initial.push(format!(
                "({mode_variable} = \"{}\" /\\ {condition} /\\ {})",
                name(graph, mode)?,
                invariants[&mode]
            ));
        }
    } else {
        let mode = *modes
            .first()
            .ok_or_else(|| internal("a hybrid model has no modes"))?;
        initial.push(format!(
            "({mode_variable} = \"{}\" /\\ TRUE /\\ {})",
            name(graph, mode)?,
            invariants[&mode]
        ));
    }
    output.push(
        position,
        "Init",
        format!("Init == {}", initial.join(" \\/ ")),
    )?;
    for &mode in modes {
        let mode_name = name(graph, mode)?;
        let body = &graph.node(mode).body;
        let invariant_name = &invariants[&mode];
        for (index, rate) in references(graph, required(body, "rates")?)?
            .into_iter()
            .enumerate()
        {
            let variable = variable_order
                .get(index)
                .ok_or_else(|| internal("a hybrid rate has no variable"))?;
            let suffix = variable
                .strip_prefix(&mangle("v_", &format!("{model_name}::")))
                .ok_or_else(|| internal("a hybrid variable has no model prefix"))?;
            let name = format!(
                "{}{}",
                mangle("flow_", &format!("{model_name}::{mode_name}::")),
                suffix
            );
            let relation = format!("F_{name}");
            output.push(rate, &relation, format!("CONSTANT {relation}(_, _, _, _)"))?;
            let rate_variables = fields
                .iter()
                .map(|(&position, field)| (position, format!("pre.{field}")))
                .collect();
            let rate_value = match expression(graph, rate, &rate_variables, &symbols, "pre") {
                Ok(text) => text,
                Err(refusal) => return stopped(graph, rate, requested, refusal).map(Some),
            };
            output.push(
                rate,
                &name,
                format!("{name}(pre, post, dt) == {relation}(pre, post, dt, {rate_value})"),
            )?;
        }
        for (index, transition) in references(graph, required(body, "transitions")?)?
            .into_iter()
            .enumerate()
        {
            let body = &graph.node(transition).body;
            let target = *modes
                .get(number(required(body, "target")?)?)
                .ok_or_else(|| internal("a hybrid jump has no target mode"))?;
            let guard = match render(reference(graph, required(body, "guard")?)?) {
                Ok(text) => text,
                Err(refusal) => return stopped(graph, transition, requested, refusal).map(Some),
            };
            let mut parts = vec![
                format!("{mode_variable} = \"{mode_name}\""),
                invariant_name.clone(),
                guard,
                format!("{mode_variable}' = \"{}\"", name(graph, target)?),
            ];
            let mut reset_variables = BTreeSet::new();
            for reset in members(required(body, "resets")?)? {
                let index = number(required(reset, "variable")?)?;
                let variable = variable_order
                    .get(index)
                    .ok_or_else(|| internal("a hybrid reset has no variable"))?;
                let value = match render(reference(graph, required(reset, "value")?)?) {
                    Ok(text) => text,
                    Err(refusal) => {
                        return stopped(graph, transition, requested, refusal).map(Some)
                    }
                };
                let relation = match binding(reset, "relation").map(text).transpose()? {
                    None => "=",
                    Some("ne") => "/=",
                    Some("lt") => "<",
                    Some("le") => "<=",
                    Some("ge") => ">=",
                    Some("gt") => ">",
                    Some(_) => return Err(internal("a hybrid reset has an unknown relation")),
                };
                reset_variables.insert(index);
                parts.push(format!("{variable}' {relation} {value}"));
            }
            let unchanged = variable_order
                .iter()
                .enumerate()
                .filter(|(index, _)| !reset_variables.contains(index))
                .map(|(_, name)| name.as_str())
                .collect::<Vec<_>>();
            if !unchanged.is_empty() {
                parts.push(format!("UNCHANGED <<{}>>", unchanged.join(", ")));
            }
            let target_invariant = match expression(
                graph,
                reference(graph, required(&graph.node(target).body, "invariant")?)?,
                &primed,
                &symbols,
                &next,
            ) {
                Ok(text) => text,
                Err(refusal) => return stopped(graph, transition, requested, refusal).map(Some),
            };
            parts.push(target_invariant);
            let name = mangle("jump_", &format!("{model_name}::{mode_name}::{index}"));
            output.push(
                transition,
                &name,
                format!("{name} ==\n  /\\ {}", parts.join("\n  /\\ ")),
            )?;
        }
    }
    Ok(None)
}

#[implements("FR-1015-AC-19")]
fn stopped(
    graph: &Graph<'_>,
    position: usize,
    requested: &[String],
    refusal: lower::Refusal,
) -> Result<Skeleton> {
    let obligation = requested
        .first()
        .ok_or_else(|| internal("a hybrid export has no obligation"))?;
    let position = refusal.node.unwrap_or(position);
    Ok(Skeleton::Unlowered(graph.unlowered(
        obligation,
        position,
        None,
        &refusal.detail,
        refusal.construct == "checked package",
    )?))
}

fn binding<'t>(term: &'t CheckedTerm, name: &str) -> Option<&'t CheckedTerm> {
    let CheckedTerm::Aggregate { members, .. } = term else {
        return None;
    };
    members.iter().find_map(|term| match term {
        CheckedTerm::Binding {
            name: bound, value, ..
        } if matches!(bound.kind(), CheckedBindingNameKind::Other(bound) if bound == name) => {
            Some(value.as_ref())
        }
        _ => None,
    })
}

fn required<'t>(term: &'t CheckedTerm, name: &str) -> Result<&'t CheckedTerm> {
    binding(term, name).ok_or_else(|| internal("a hybrid declaration lacks a required binding"))
}

fn members(term: &CheckedTerm) -> Result<&[CheckedTerm]> {
    match term {
        CheckedTerm::Aggregate { members, .. } => Ok(members),
        _ => Err(internal("a hybrid member list is not an aggregate")),
    }
}

fn text(term: &CheckedTerm) -> Result<&str> {
    match term {
        CheckedTerm::Literal { value, .. } => value
            .as_str()
            .ok_or_else(|| internal("a hybrid member is not text")),
        _ => Err(internal("a hybrid text member is not a literal")),
    }
}

fn number(term: &CheckedTerm) -> Result<usize> {
    text(term)?
        .parse()
        .map_err(|_| internal("a hybrid member is not an index"))
}

fn reference(graph: &Graph<'_>, term: &CheckedTerm) -> Result<usize> {
    match term {
        CheckedTerm::Reference { target } => graph
            .position(target)
            .ok_or_else(|| internal("a hybrid reference names no node")),
        _ => Err(internal("a hybrid member is not a reference")),
    }
}

fn references(graph: &Graph<'_>, term: &CheckedTerm) -> Result<Vec<usize>> {
    members(term)?
        .iter()
        .map(|term| reference(graph, term))
        .collect()
}

fn name(graph: &Graph<'_>, position: usize) -> Result<String> {
    graph
        .node(position)
        .declaration
        .as_ref()
        .and_then(|declaration| declaration.qualified_name.last())
        .map(ToString::to_string)
        .ok_or_else(|| internal("a hybrid declaration has no name"))
}

struct Definitions<'a, 'p> {
    graph: &'a Graph<'p>,
    text: Vec<String>,
    names: Vec<Value>,
}

impl Definitions<'_, '_> {
    #[implements("FSpec-FR-814-AC-6")]
    fn push(&mut self, position: usize, name: &str, body: String) -> Result<()> {
        let comment = lower::comment(self.graph, position, Target::Tla)
            .map_err(|_| internal("a hybrid definition has no source comment"))?;
        self.map_existing(position, name, None)?;
        self.text.push(format!("{comment}\n{body}"));
        Ok(())
    }

    #[implements("FSpec-FR-811-AC-7")]
    fn map_existing(&mut self, position: usize, name: &str, binding: Option<&str>) -> Result<()> {
        let (node, _) = self.graph.locate(position)?;
        let region =
            lower::source_region(self.graph, position).map(|(_, start, end)| json!([start, end]));
        let mut entry = json!({"name": name, "node": node, "region": region});
        if let Some(binding) = binding {
            entry["binding"] = json!(binding);
        }
        self.names.push(entry);
        Ok(())
    }
}

fn state(fields: &BTreeMap<usize, String>, variables: &BTreeMap<usize, String>) -> String {
    format!(
        "[{}]",
        fields
            .iter()
            .map(|(position, field)| format!("{field} |-> {}", variables[position]))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn unsupported(
    graph: &Graph<'_>,
    position: usize,
    requested: &[String],
    detail: &str,
) -> Result<Skeleton> {
    let obligation = requested
        .first()
        .ok_or_else(|| internal("a hybrid export has no obligation"))?;
    Ok(Skeleton::Unlowered(
        graph.unlowered(obligation, position, None, detail, false)?,
    ))
}

#[derive(Clone, Copy)]
enum NodeFamily {
    Expression,
    Formula,
}

impl NodeFamily {
    fn contains(self, graph: &Graph<'_>, position: usize) -> bool {
        let kind = graph.package.node_kind(&graph.node(position).node_id);
        match self {
            Self::Expression => matches!(
                kind,
                Some(CheckedNodeKind::Expression(_))
                    | Some(CheckedNodeKind::Value(ValueForm::Literal))
            ),
            Self::Formula => kind == Some(CheckedNodeKind::Temporal(TemporalForm::Formula)),
        }
    }
}

/// Visit each admitted DAG node once and put its operands before its named
/// definition. The existing export meter already owns the closure charges.
#[implements("FR-356-AC-10")]
fn order(graph: &Graph<'_>, closure: &BTreeSet<usize>, family: NodeFamily) -> Result<Vec<usize>> {
    struct Order<'g, 'p> {
        graph: &'g Graph<'p>,
        family: NodeFamily,
        seen: BTreeSet<usize>,
        nodes: Vec<usize>,
    }
    impl Walk for Order<'_, '_> {
        type Node = usize;
        type Frame = Option<usize>;
        type Stop = ExportError;

        #[implements("FR-356-AC-10")]
        fn enter(
            &mut self,
            position: usize,
            children: &mut Children<'_, usize>,
        ) -> ControlFlow<ExportError, Option<usize>> {
            if !self.family.contains(self.graph, position) || !self.seen.insert(position) {
                return ControlFlow::Continue(None);
            }
            if let CheckedTerm::Application { arguments, .. } = &self.graph.node(position).body {
                for argument in arguments {
                    match reference(self.graph, argument) {
                        Ok(operand) => children.push(operand),
                        Err(error) => return ControlFlow::Break(error),
                    }
                }
            }
            ControlFlow::Continue(Some(position))
        }

        #[implements("FR-356-AC-10")]
        fn exit(&mut self, position: Option<usize>) -> ControlFlow<ExportError> {
            if let Some(position) = position {
                self.nodes.push(position);
            }
            ControlFlow::Continue(())
        }
    }
    let mut visitor = Order {
        graph,
        family,
        seen: BTreeSet::new(),
        nodes: Vec::new(),
    };
    for &position in closure {
        if let ControlFlow::Break(error) = walk(&mut visitor, position) {
            return Err(error);
        }
    }
    Ok(visitor.nodes)
}

/// A formula remains a predicate over a supplied hybrid state function.
/// This introduces no transition system, executable Spec or flow theorem.
#[implements("FSpec-FR-811-AC-7")]
fn formula(
    graph: &Graph<'_>,
    position: usize,
    symbols: &BTreeMap<usize, String>,
    fields: &BTreeMap<usize, String>,
) -> std::result::Result<String, lower::Refusal> {
    let refusal = |detail: &str| lower::Refusal {
        construct: graph.construct(position),
        detail: detail.to_owned(),
        node: Some(position),
        obligation: None,
    };
    let CheckedTerm::Application {
        operation,
        arguments,
        ..
    } = &graph.node(position).body
    else {
        return Err(refusal("a hybrid formula has no operation"));
    };
    let record = serde_json::to_value(operation)
        .map_err(|_| refusal("a hybrid formula operation does not serialize"))?;
    if record
        .get("member")
        .and_then(|member| member.get("interval"))
        .is_some_and(|interval| !interval.is_null())
    {
        return Err(refusal(
            "this build does not lower an interval in a hybrid formula",
        ));
    }
    let operands = arguments
        .iter()
        .map(|term| reference(graph, term).map_err(|_| refusal("a formula operand names no node")))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let call = |position: usize, time: &str| {
        symbols
            .get(&position)
            .map(|symbol| format!("{symbol}(b, {time}, D)"))
            .ok_or_else(|| refusal("a formula operand has no definition"))
    };
    match (operation.identity(), operands.as_slice()) {
        (Some("filament.op.temporal.true"), []) => Ok("TRUE".to_owned()),
        (Some("filament.op.temporal.false"), []) => Ok("FALSE".to_owned()),
        (Some("filament.op.temporal.holds"), [expression]) => {
            if let Some(field) = fields.get(expression) {
                Ok(format!("b[i].{field}"))
            } else {
                symbols
                    .get(expression)
                    .map(|symbol| format!("{symbol}(b[i])"))
                    .ok_or_else(|| refusal("the hybrid atom has no definition"))
            }
        }
        (Some("filament.op.temporal.not"), [inner]) => Ok(format!("~({})", call(*inner, "i")?)),
        (Some(identity), [left, right]) => {
            let operator = match identity {
                "filament.op.temporal.and" => "/\\",
                "filament.op.temporal.or" => "\\/",
                "filament.op.temporal.implies" => "=>",
                _ => {
                    return Err(refusal(
                        "this build does not lower this hybrid formula operator",
                    ))
                }
            };
            Ok(format!(
                "({} {operator} {})",
                call(*left, "i")?,
                call(*right, "i")?
            ))
        }
        (Some(identity), [inner]) => {
            let (quantifier, range, connective) = match identity {
                "filament.op.temporal.always" => ("\\A", "i <= t", "=>"),
                "filament.op.temporal.eventually" => ("\\E", "i <= t", "/\\"),
                "filament.op.temporal.historically" => ("\\A", "0 <= t /\\ t <= i", "=>"),
                "filament.op.temporal.once" => ("\\E", "0 <= t /\\ t <= i", "/\\"),
                _ => {
                    return Err(refusal(
                        "this build does not lower this hybrid formula operator",
                    ))
                }
            };
            Ok(format!(
                "({quantifier} t \\in D : ({range}) {connective} {})",
                call(*inner, "t")?
            ))
        }
        _ => Err(refusal(
            "this build does not lower this hybrid formula operator",
        )),
    }
}

/// Format borrowed graph nodes through the same iterative emitter as the
/// state and temporal mappers.
#[implements("FSpec-FR-812-AC-7", "FR-1015-AC-19")]
fn expression(
    graph: &Graph<'_>,
    root: usize,
    variables: &BTreeMap<usize, String>,
    symbols: &BTreeMap<usize, String>,
    state: &str,
) -> std::result::Result<String, lower::Refusal> {
    use lower::Piece;
    lower::render(root, |position, out| {
        let refusal = |detail: &str| lower::Refusal {
            construct: graph.construct(position),
            detail: detail.to_owned(),
            node: Some(position),
            obligation: None,
        };
        if let Some(variable) = variables.get(&position) {
            out.push(Piece::text(variable.clone()));
            return Ok(());
        }
        if let Some(symbol) = symbols.get(&position) {
            out.push(Piece::text(format!("{symbol}({state})")));
            return Ok(());
        }
        match &graph.node(position).body {
            CheckedTerm::Literal {
                value_kind: LiteralKind::Rational,
                value,
                ..
            } => {
                let value = value
                    .as_str()
                    .ok_or_else(|| refusal("a rational has no canonical spelling"))?;
                out.push(Piece::text(format!("({})", value.replace('/', " / "))));
            }
            CheckedTerm::Literal {
                value_kind: LiteralKind::Boolean,
                value,
                ..
            } => {
                let value = value
                    .as_bool()
                    .ok_or_else(|| refusal("a Boolean has no value"))?;
                out.push(Piece::text(if value { "TRUE" } else { "FALSE" }));
            }
            CheckedTerm::Application {
                operation,
                arguments,
                ..
            } => {
                let identity = operation
                    .identity()
                    .ok_or_else(|| refusal("a hybrid application has no operation"))?;
                let mut operands = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    operands.push(
                        reference(graph, argument)
                            .map_err(|_| refusal("an operand names no node"))?,
                    );
                }
                match (identity, operands.as_slice()) {
                    ("filament.op.rational.negate", [inner])
                    | ("filament.op.boolean.not", [inner]) => {
                        out.extend([
                            Piece::text(if identity == "filament.op.boolean.not" {
                                "~("
                            } else {
                                "-("
                            }),
                            Piece::Node(*inner),
                            Piece::text(")"),
                        ]);
                    }
                    ("filament.op.control.if", [condition, yes, no]) => {
                        out.extend([
                            Piece::text("(IF "),
                            Piece::Node(*condition),
                            Piece::text(" THEN "),
                            Piece::Node(*yes),
                            Piece::text(" ELSE "),
                            Piece::Node(*no),
                            Piece::text(")"),
                        ]);
                    }
                    (_, [left, right]) => {
                        let operator = match identity {
                            "filament.op.rational.add" => " + ",
                            "filament.op.rational.sub" => " - ",
                            "filament.op.rational.mul" => " * ",
                            "filament.op.rational.eq" => " = ",
                            "filament.op.rational.ne" => " /= ",
                            "filament.op.rational.lt" => " < ",
                            "filament.op.rational.le" => " <= ",
                            "filament.op.rational.ge" => " >= ",
                            "filament.op.rational.gt" => " > ",
                            "filament.op.boolean.and" => " /\\ ",
                            "filament.op.boolean.or" => " \\/ ",
                            "filament.op.boolean.implies" => " => ",
                            _ => {
                                return Err(refusal(
                                    "this build does not lower this hybrid predicate operation",
                                ))
                            }
                        };
                        out.extend([
                            Piece::text("("),
                            Piece::Node(*left),
                            Piece::text(operator),
                            Piece::Node(*right),
                            Piece::text(")"),
                        ]);
                    }
                    _ => {
                        return Err(refusal(
                            "this build does not lower this hybrid predicate operation",
                        ))
                    }
                }
            }
            _ => {
                return Err(refusal(
                    "this build does not lower this hybrid predicate node",
                ))
            }
        }
        Ok(())
    })
}
