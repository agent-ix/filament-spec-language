// SPDX-License-Identifier: AGPL-3.0-or-later
//! The discrete TLA+ skeleton of an unrepresented hybrid claim.

use super::{internal, lower, mangle, Graph, Result, Target, Unlowered};
use filament_contract_model::{CheckedBindingNameKind, CheckedTerm, LiteralKind};
use ix_trace_rs::implements;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub(super) enum Skeleton {
    Absent,
    Assembled(String, Vec<Value>, u64),
    Unlowered(Unlowered),
}

/// Read the selected model through its admitted, typed body references.
/// Predicates remain graph nodes until the existing iterative text emitter
/// writes them; no owned expression tree or second work tariff is created.
#[implements("FSpec-FR-811-AC-7", "FSpec-FR-812-AC-7", "FR-1035-AC-2")]
pub(super) fn lower(
    graph: &Graph<'_>,
    position: usize,
    requested: &[String],
    module: &str,
) -> Result<Skeleton> {
    let model = &graph.node(position).body;
    let model_name = name(graph, position)?;
    let modes = references(graph, required(model, "modes")?)?;
    let mut variables = BTreeMap::new();
    let mut variable_order = Vec::new();
    for entry in members(required(model, "variables")?)? {
        let parameter = reference(graph, required(entry, "parameter")?)?;
        let parameter_name = text(required(&graph.node(parameter).body, "name")?)?;
        let name = mangle("v_", &format!("{model_name}::{parameter_name}"));
        variables.insert(parameter, name.clone());
        variable_order.push(name);
    }
    let primed = variables
        .iter()
        .map(|(position, name)| (*position, format!("{name}'")))
        .collect();
    let mode_variable = mangle("mode_", &model_name);
    let render = |position| expression(graph, position, &variables);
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
    let mut initial = Vec::new();
    if let Some(entries) = binding(model, "initial") {
        for entry in members(entries)? {
            let mode = *modes
                .get(number(required(entry, "mode")?)?)
                .ok_or_else(|| internal("a hybrid initial entry has no mode"))?;
            let condition = match render(reference(graph, required(entry, "condition")?)?) {
                Ok(text) => text,
                Err(refusal) => return stopped(graph, position, requested, refusal),
            };
            initial.push(format!(
                "({mode_variable} = \"{}\" /\\ {condition})",
                name(graph, mode)?
            ));
        }
    } else {
        let mode = *modes
            .first()
            .ok_or_else(|| internal("a hybrid model has no modes"))?;
        initial.push(format!(
            "({mode_variable} = \"{}\" /\\ TRUE)",
            name(graph, mode)?
        ));
    }
    output.push(
        position,
        "Init",
        format!("Init == {}", initial.join(" \\/ ")),
    )?;
    for &mode in &modes {
        let mode_name = name(graph, mode)?;
        let body = &graph.node(mode).body;
        let invariant = match render(reference(graph, required(body, "invariant")?)?) {
            Ok(text) => text,
            Err(refusal) => return stopped(graph, mode, requested, refusal),
        };
        let invariant_name = mangle("inv_", &format!("{model_name}::{mode_name}"));
        output.push(
            mode,
            &invariant_name,
            format!("{invariant_name} == {invariant}"),
        )?;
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
            output.push(rate, &name, format!("CONSTANT {name}(_, _, _)"))?;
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
                Err(refusal) => return stopped(graph, transition, requested, refusal),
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
                    Err(refusal) => return stopped(graph, transition, requested, refusal),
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
            ) {
                Ok(text) => text,
                Err(refusal) => return stopped(graph, transition, requested, refusal),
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
    let definitions =
        u64::try_from(output.text.len()).map_err(|_| internal("too many hybrid definitions"))?;
    let text = format!(
        "---- MODULE {module} ----\nEXTENDS Reals\n\n{}\n\n====\n",
        output.text.join("\n\n")
    );
    Ok(Skeleton::Assembled(text, output.names, definitions))
}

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
        let (node, _) = self.graph.locate(position)?;
        let region =
            lower::source_region(self.graph, position).map(|(_, start, end)| json!([start, end]));
        self.names
            .push(json!({"name": name, "node": node, "region": region}));
        self.text.push(format!("{comment}\n{body}"));
        Ok(())
    }
}

/// Format borrowed graph nodes through the same iterative emitter as the
/// state and temporal mappers.
#[implements("FSpec-FR-812-AC-7")]
fn expression(
    graph: &Graph<'_>,
    root: usize,
    variables: &BTreeMap<usize, String>,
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
