// SPDX-License-Identifier: AGPL-3.0-or-later
//! The discrete TLA+ and Lean skeleton of an unrepresented hybrid claim:
//! modes, jumps, invariants and `Init`, with each flow equation an
//! uninterpreted relation (FSpec FR-651, FR-811 "Representable nodes").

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
    Assembled(Body),
    Unlowered(Unlowered),
}

/// The definitions of one hybrid skeleton, before they become a module of
/// their own or join the module of the other lowered obligations.
pub(super) struct Body {
    target: Target,
    /// The Lean namespace that keeps a joined skeleton's names apart.
    scope: String,
    definitions: Vec<String>,
    names: Vec<Value>,
    /// The target's own names the skeleton maps a type to and does not
    /// define, such as `Real` or `Prop`.
    builtins: BTreeSet<&'static str>,
}

/// One assembled module: its text, its name map and its definition count.
pub(super) type Module = (String, Vec<Value>, u64);

impl Body {
    fn count(&self) -> Result<u64> {
        u64::try_from(self.definitions.len()).map_err(|_| internal("too many hybrid definitions"))
    }

    /// The skeleton as the whole module `module`.
    #[implements("FSpec-FR-811-AC-7")]
    pub(super) fn module(mut self, module: &str) -> Result<Module> {
        let count = self.count()?;
        let definitions = self.definitions.join("\n\n");
        let text = match self.target {
            Target::Tla => {
                format!("---- MODULE {module} ----\nEXTENDS Reals\n\n{definitions}\n\n====\n")
            }
            Target::Lean => format!("namespace {module}\n\n{definitions}\n\nend {module}\n"),
        };
        sort_names(&mut self.names)?;
        Ok((text, self.names, count))
    }

    /// The skeleton written into `lowered`, the module of the obligations
    /// the target can state, before its footer. A TLA+ module gains the
    /// `Reals` module; `shift` returns how far every byte after its header
    /// moved, for the caller's output regions. A Lean skeleton keeps its
    /// own namespace, and each global name it defines is mapped by its name
    /// in the enclosing module, `<scope>.<name>`. A bound name (an entry
    /// with `binding`, such as a claim's behaviour parameter) is local to
    /// its definition and keeps the spelling the text gives it.
    #[implements("FSpec-FR-811-AC-7")]
    #[ix_trace_rs::string_edge]
    pub(super) fn join(self, lowered: Module, shift: &mut usize) -> Result<Module> {
        let count = self.count()?;
        let (mut text, mut names, definitions) = lowered;
        let definitions = definitions
            .checked_add(count)
            .ok_or_else(|| internal("too many export definitions"))?;
        let body = self.definitions.join("\n\n");
        *shift = 0;
        match self.target {
            Target::Tla => {
                let footer = text
                    .rfind("\n====\n")
                    .ok_or_else(|| internal("a lowered TLA+ module has no footer"))?;
                text.insert_str(footer, &format!("\n{body}\n"));
                let (header, rest) = text
                    .split_once('\n')
                    .ok_or_else(|| internal("a lowered TLA+ module has no header line"))?;
                let (extends, rest) = rest
                    .split_once('\n')
                    .ok_or_else(|| internal("a lowered TLA+ module has no EXTENDS line"))?;
                if !extends.contains("Reals") {
                    const REALS: &str = ", Reals";
                    text = format!("{header}\n{extends}{REALS}\n{rest}");
                    *shift = REALS.len();
                }
                names.extend(self.names);
            }
            Target::Lean => {
                let footer = text
                    .rfind("\nend ")
                    .ok_or_else(|| internal("a lowered Lean file has no footer"))?;
                let scope = &self.scope;
                text.insert_str(
                    footer,
                    &format!("\nnamespace {scope}\n\n{body}\n\nend {scope}\n"),
                );
                for mut entry in self.names {
                    let name = entry
                        .get("name")
                        .and_then(Value::as_str)
                        .ok_or_else(|| internal("a hybrid name entry has no name"))?;
                    let bound = entry.get("binding").is_some();
                    if !bound && !self.builtins.contains(name) {
                        let scoped = json!(format!("{scope}.{name}"));
                        if let Some(object) = entry.as_object_mut() {
                            object.insert("name".to_owned(), scoped);
                        }
                    }
                    names.push(entry);
                }
            }
        }
        sort_names(&mut names)?;
        Ok((text, names, definitions))
    }
}

/// Order name entries by name, then binding site, then node, and keep
/// each once. A consumer keys an entry by its name and binding (FSpec
/// FR-817), so two entries that share both and name different nodes or
/// regions are a mapper failure, never one of them dropped.
#[implements("FSpec-FR-817-AC-19")]
fn sort_names(names: &mut Vec<Value>) -> Result<()> {
    names.sort_by(|left, right| {
        left["name"]
            .as_str()
            .cmp(&right["name"].as_str())
            .then_with(|| left["binding"].as_str().cmp(&right["binding"].as_str()))
            .then_with(|| left["node"].as_str().cmp(&right["node"].as_str()))
    });
    names.dedup();
    for pair in names.windows(2) {
        if let [left, right] = pair {
            let key = |entry: &Value| (entry.get("name").cloned(), entry.get("binding").cloned());
            if key(left) == key(right) {
                return Err(ExportError::Mapper {
                    construct: left
                        .get("name")
                        .and_then(Value::as_str)
                        .unwrap_or_default()
                        .to_owned(),
                    reason: format!(
                        "two name_map entries share the name and binding of {left} and {right}"
                    ),
                });
            }
        }
    }
    Ok(())
}

/// How one target spells the skeleton's state, values and connectives.
#[derive(Clone, Copy)]
struct Syntax(Target);

impl Syntax {
    fn lean(self) -> bool {
        self.0 == Target::Lean
    }

    /// The state a symbol reads: TLA+ passes a record of the named
    /// variables, Lean the state value itself.
    fn state(
        self,
        fields: &BTreeMap<usize, String>,
        variables: &BTreeMap<usize, String>,
        lean: &str,
    ) -> String {
        if self.lean() {
            lean.to_owned()
        } else {
            state(fields, variables)
        }
    }

    /// A call of the unary symbol `symbol` on `argument`.
    fn call(self, symbol: &str, argument: &str) -> String {
        if self.lean() {
            format!("({symbol} {argument})")
        } else {
            format!("{symbol}({argument})")
        }
    }

    /// The target type of a hybrid scalar type node.
    fn scalar(self, form: ScalarTypeForm) -> Option<&'static str> {
        match (form, self.0) {
            (ScalarTypeForm::Boolean, Target::Tla) => Some("BOOLEAN"),
            (ScalarTypeForm::Rational, Target::Tla) => Some("Real"),
            (ScalarTypeForm::Integer, Target::Tla) => Some("Int"),
            (ScalarTypeForm::Boolean, Target::Lean) => Some("Prop"),
            (ScalarTypeForm::Rational, Target::Lean) => Some("Q"),
            (ScalarTypeForm::Integer, Target::Lean) => Some("Int"),
            _ => None,
        }
    }
}

/// The scalar type form of the value at `position`, when it has one.
fn scalar_form(graph: &Graph<'_>, position: usize) -> Option<ScalarTypeForm> {
    let semantic = graph.position(&graph.node(position).semantic_type)?;
    match graph.package.node_kind(&graph.node(semantic).node_id) {
        Some(CheckedNodeKind::ScalarType(form)) => Some(form),
        _ => None,
    }
}

/// The Lean core definitions of exact rationals and of the time order a
/// formula quantifies over, so the skeleton needs no library (FSpec FR-651).
/// `Q` is the representation of the model's rational type (FSpec FR-812),
/// named once, by that type's own `name_map` entry. A pair is a rational
/// only under `Q_wf`, a positive denominator in lowest terms; every state,
/// step and time the skeleton reads is guarded by it, so `Q.mk 0 0` or an
/// unreduced pair never satisfies `Init`, a jump, a flow or a claim.
const LEAN_RATIONALS: [(Option<&str>, &str); 13] = [
    (None, "structure Q where\n  num : Int\n  den : Nat\nderiving DecidableEq"),
    (
        Some("Q_wf"),
        "def Q_wf (x : Q) : Prop := 0 < x.den /\\ x.num.natAbs.gcd x.den = 1",
    ),
    (
        Some("Q_normalize"),
        "def Q_normalize (n : Int) (d : Nat) : Q :=\n  let g := n.natAbs.gcd d\n  Q.mk (n / Int.ofNat g) (d / g)",
    ),
    (
        Some("Q_add"),
        "def Q_add (a b : Q) : Q :=\n  Q_normalize (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den * b.den)",
    ),
    (
        Some("Q_sub"),
        "def Q_sub (a b : Q) : Q :=\n  Q_normalize (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) (a.den * b.den)",
    ),
    (
        Some("Q_mul"),
        "def Q_mul (a b : Q) : Q :=\n  Q_normalize (a.num * b.num) (a.den * b.den)",
    ),
    (Some("Q_neg"), "def Q_neg (a : Q) : Q :=\n  Q.mk (-a.num) a.den"),
    (
        Some("Q_le"),
        "def Q_le (a b : Q) : Prop := a.num * Int.ofNat b.den <= b.num * Int.ofNat a.den",
    ),
    (
        Some("Q_lt"),
        "def Q_lt (a b : Q) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den",
    ),
    (
        Some("Q_eq"),
        "def Q_eq (a b : Q) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den",
    ),
    (None, "instance : LE Q where\n  le := Q_le"),
    (None, "instance : OfNat Q 0 where\n  ofNat := Q.mk 0 1"),
    (
        Some("Q_choose"),
        "noncomputable def Q_choose (c : Prop) (a b : Q) : Q :=\n  @ite Q c (Classical.propDecidable c) a b",
    ),
];

/// Read the selected model through its admitted, typed body references.
/// Predicates remain graph nodes until the existing iterative text emitter
/// writes them; no owned expression tree or second work tariff is created.
/// `joined` names the skeleton apart from the other obligations' module.
#[implements(
    "FSpec-FR-811-AC-7",
    "FSpec-FR-812-AC-7",
    "FR-1035-AC-2",
    "FSpec-FR-193-AC-11"
)]
#[ix_trace_rs::string_edge]
pub(super) fn lower(
    graph: &Graph<'_>,
    position: usize,
    requested: &[String],
    target: Target,
    joined: bool,
    closure: &BTreeSet<usize>,
    clauses: &[ClauseFact],
) -> Result<Skeleton> {
    let syntax = Syntax(target);
    let model = &graph.node(position).body;
    let model_name = name(graph, position)?;
    let modes = references(graph, required(model, "modes")?)?;
    let mut variables = BTreeMap::new();
    let mut variable_order = Vec::new();
    let mut fields = BTreeMap::new();
    let mut lean_fields = Vec::new();
    for entry in members(required(model, "variables")?)? {
        let parameter = reference(graph, required(entry, "parameter")?)?;
        let parameter_name = text(required(&graph.node(parameter).body, "name")?)?;
        let name = mangle("v_", &format!("{model_name}::{parameter_name}"));
        if syntax.lean() {
            if scalar_form(graph, parameter) != Some(ScalarTypeForm::Rational) {
                return unsupported(
                    graph,
                    parameter,
                    requested,
                    "this build writes only rational hybrid variables to Lean",
                );
            }
            lean_fields.push(format!("  {name} : Q"));
            variables.insert(parameter, format!("s.{name}"));
            fields.insert(parameter, name.clone());
        } else {
            variables.insert(parameter, name.clone());
            fields.insert(parameter, mangle("fld_", parameter_name));
        }
        variable_order.push(name);
    }
    let primed = variables
        .iter()
        .map(|(position, name)| {
            let primed = match name.strip_prefix("s.") {
                Some(field) if syntax.lean() => format!("s'.{field}"),
                _ => format!("{name}'"),
            };
            (*position, primed)
        })
        .collect();
    let mode_variable = mangle("mode_", &model_name);
    let mut output = Definitions {
        graph,
        target,
        text: Vec::new(),
        names: Vec::new(),
        builtins: BTreeSet::new(),
    };
    if syntax.lean() {
        for (name, body) in LEAN_RATIONALS {
            match name {
                Some(name) => output.push(position, name, body.to_owned())?,
                None => output.push_unnamed(position, body.to_owned())?,
            }
        }
    }
    let mode_names = modes
        .iter()
        .map(|&position| name(graph, position).map(|name| format!("\"{name}\"")))
        .collect::<Result<Vec<_>>>()?;
    let modes_name = if joined && !syntax.lean() {
        mangle("Modes_", &model_name)
    } else {
        "Modes".to_owned()
    };
    let modes_body = if syntax.lean() {
        format!(
            "def {modes_name} : List String := [{}]",
            mode_names.join(", ")
        )
    } else {
        format!("{modes_name} == {{{}}}", mode_names.join(", "))
    };
    output.push(position, &modes_name, modes_body)?;
    let state_body = if syntax.lean() {
        let mut lines = vec![format!("  {mode_variable} : String")];
        lines.extend(lean_fields);
        format!("structure State where\n{}", lines.join("\n"))
    } else {
        let all_variables = std::iter::once(mode_variable.clone())
            .chain(variable_order.iter().cloned())
            .collect::<Vec<_>>();
        format!("VARIABLES {}", all_variables.join(", "))
    };
    output.push(position, &mode_variable, state_body)?;
    for (&parameter, variable) in &variables {
        let name = variable.strip_prefix("s.").unwrap_or(variable);
        output.map_existing(parameter, name, None)?;
    }
    if syntax.lean() {
        // Every rational field is guarded: a state is one of the model's
        // only when each of its rationals is in lowest terms, in the
        // order `State` declares them.
        let guards = variable_order
            .iter()
            .map(|field| format!("Q_wf s.{field}"))
            .collect::<Vec<_>>();
        output.push(
            position,
            "State_wf",
            format!(
                "def State_wf (s : State) : Prop :=\n  {}",
                if guards.is_empty() {
                    "True".to_owned()
                } else {
                    guards.join(" /\\ ")
                }
            ),
        )?;
    }
    for &position in closure {
        let form = match graph.package.node_kind(&graph.node(position).node_id) {
            Some(CheckedNodeKind::ScalarType(form)) => form,
            _ => continue,
        };
        match (form, target) {
            // Lean defines `Q` itself: it is named by the rational type.
            (ScalarTypeForm::Rational, Target::Lean) => output.map_existing(position, "Q", None)?,
            _ => {
                if let Some(builtin) = syntax.scalar(form) {
                    output.map_builtin(position, builtin)?;
                }
            }
        }
    }
    let symbolic_variables = fields
        .iter()
        .map(|(&position, field)| (position, format!("s.{field}")))
        .collect();
    let mut symbols = BTreeMap::new();
    for position in order(graph, closure, NodeFamily::Expression)? {
        let body = match expression(graph, position, &symbolic_variables, &symbols, "s", syntax) {
            Ok(body) => body,
            Err(refusal) => return stopped(graph, position, requested, refusal),
        };
        let symbol = format!("F_hybrid_{position}");
        let definition = if syntax.lean() {
            // Lean receives only the propositions and exact rationals its
            // `Q` operations read; a rational may select through the
            // noncomputable `Q_choose`, and the definition is never run.
            let (value_type, keyword) =
                match scalar_form(graph, position) {
                    Some(ScalarTypeForm::Boolean) => ("Prop", "def"),
                    Some(ScalarTypeForm::Rational) => ("Q", "noncomputable def"),
                    _ => return unsupported(
                        graph,
                        position,
                        requested,
                        "this build writes only Boolean and rational hybrid expressions to Lean",
                    ),
                };
            format!("{keyword} {symbol} (s : State) : {value_type} :=\n  {body}")
        } else {
            format!("{symbol}(s) == {body}")
        };
        output.push(position, &symbol, definition)?;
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
        joined,
        syntax,
        &mut output,
    )? {
        return Ok(stopped);
    }
    for position in order(graph, closure, NodeFamily::Formula)? {
        let symbol = format!("F_hybrid_{position}");
        let body = match formula(graph, position, &symbols, &fields, syntax) {
            Ok(body) => body,
            Err(refusal) => return stopped(graph, position, requested, refusal),
        };
        let definition = if syntax.lean() {
            format!("def {symbol} {{T : Type}} [LE T] [OfNat T 0] (W : T -> Prop) (b : T -> State) (i : T) : Prop :=\n  {body}")
        } else {
            format!("{symbol}(b, i, D) == {body}")
        };
        output.push(position, &symbol, definition)?;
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
        let domain = match (text(clock)?, target) {
            ("model-time", Target::Tla) => "Real",
            ("model-steps", Target::Tla) => "Nat",
            ("model-time", Target::Lean) => "Q",
            ("model-steps", Target::Lean) => "Nat",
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
        let definition = if syntax.lean() {
            {
                // A behaviour is read only at well-formed times, and the claim
                // holds of it only when every such state is well formed.
                let wf = if domain == "Q" {
                    "Q_wf"
                } else {
                    "(fun _ => True)"
                };
                format!("def {symbol} ({parameter} : {domain} -> State) : Prop :=\n  (forall t, {wf} t -> State_wf ({parameter} t)) -> {formula} {wf} {parameter} 0")
            }
        } else {
            format!("{symbol}({parameter}) == {formula}({parameter}, 0, {domain})")
        };
        output.push(position, &symbol, definition)?;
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
    Ok(Skeleton::Assembled(Body {
        target,
        scope: mangle("H_", &model_name),
        definitions: output.text,
        names: output.names,
        builtins: output.builtins,
    }))
}

#[implements("FR-1015-AC-19", "FSpec-FR-811-AC-7")]
#[allow(clippy::too_many_arguments)]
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
    joined: bool,
    syntax: Syntax,
    output: &mut Definitions<'_, '_>,
) -> Result<Option<Skeleton>> {
    let lean = syntax.lean();
    let current = syntax.state(fields, variables, "s");
    let next = syntax.state(fields, primed, "s'");
    let render = |position| expression(graph, position, variables, symbols, &current, syntax);
    let (mode_now, mode_next) = if lean {
        (format!("s.{mode_variable}"), format!("s'.{mode_variable}"))
    } else {
        (mode_variable.to_owned(), format!("{mode_variable}'"))
    };
    let (and, conjunction) = if lean {
        (" /\\ ", " /\\\n  ")
    } else {
        (" /\\ ", "\n  /\\ ")
    };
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
        let definition = if lean {
            format!("def {symbol} (s : State) : Prop :=\n  {invariant}")
        } else {
            format!("{symbol} == {invariant}")
        };
        output.push(mode, &symbol, definition)?;
        let reference = if lean {
            format!("({symbol} s)")
        } else {
            symbol
        };
        invariants.insert(mode, reference);
    }
    let true_text = if lean { "True" } else { "TRUE" };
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
                "({mode_now} = \"{}\"{and}{condition}{and}{})",
                name(graph, mode)?,
                invariants[&mode]
            ));
        }
    } else {
        let mode = *modes
            .first()
            .ok_or_else(|| internal("a hybrid model has no modes"))?;
        initial.push(format!(
            "({mode_now} = \"{}\"{and}{true_text}{and}{})",
            name(graph, mode)?,
            invariants[&mode]
        ));
    }
    let init_name = if joined && !lean {
        mangle("Init_", model_name)
    } else {
        "Init".to_owned()
    };
    let init = if lean {
        format!(
            "def {init_name} (s : State) : Prop :=\n  State_wf s /\\ ({})",
            initial.join(" \\/ ")
        )
    } else {
        format!("{init_name} == {}", initial.join(" \\/ "))
    };
    output.push(position, &init_name, init)?;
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
            let relation_body = if lean {
                format!("def {relation} : Type := State -> State -> Q -> Q -> Prop")
            } else {
                format!("CONSTANT {relation}(_, _, _, _)")
            };
            output.push(rate, &relation, relation_body)?;
            let rate_variables = fields
                .iter()
                .map(|(&position, field)| (position, format!("pre.{field}")))
                .collect();
            let rate_value = match expression(graph, rate, &rate_variables, symbols, "pre", syntax)
            {
                Ok(text) => text,
                Err(refusal) => return stopped(graph, rate, requested, refusal).map(Some),
            };
            let flow = if lean {
                format!("def {name} (R : {relation}) (pre post : State) (dt : Q) : Prop :=\n  State_wf pre /\\ State_wf post /\\ Q_wf dt /\\\n  R pre post dt {rate_value}")
            } else {
                format!("{name}(pre, post, dt) == {relation}(pre, post, dt, {rate_value})")
            };
            output.push(rate, &name, flow)?;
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
            let mut parts = Vec::new();
            if lean {
                parts.extend(["State_wf s".to_owned(), "State_wf s'".to_owned()]);
            }
            parts.extend([
                format!("{mode_now} = \"{mode_name}\""),
                invariant_name.clone(),
                guard,
                format!("{mode_next} = \"{}\"", name(graph, target)?),
            ]);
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
                let relation = binding(reset, "relation").map(text).transpose()?;
                reset_variables.insert(index);
                parts.push(if lean {
                    let after = format!("s'.{variable}");
                    match relation {
                        None => format!("(Q_eq {after} {value})"),
                        Some("ne") => format!("(Not (Q_eq {after} {value}))"),
                        Some("lt") => format!("(Q_lt {after} {value})"),
                        Some("le") => format!("(Q_le {after} {value})"),
                        Some("ge") => format!("(Q_le {value} {after})"),
                        Some("gt") => format!("(Q_lt {value} {after})"),
                        Some(_) => return Err(internal("a hybrid reset has an unknown relation")),
                    }
                } else {
                    let relation = match relation {
                        None => "=",
                        Some("ne") => "/=",
                        Some("lt") => "<",
                        Some("le") => "<=",
                        Some("ge") => ">=",
                        Some("gt") => ">",
                        Some(_) => return Err(internal("a hybrid reset has an unknown relation")),
                    };
                    format!("{variable}' {relation} {value}")
                });
            }
            let unchanged = variable_order
                .iter()
                .enumerate()
                .filter(|(index, _)| !reset_variables.contains(index))
                .map(|(_, name)| name.as_str())
                .collect::<Vec<_>>();
            if lean {
                parts.extend(unchanged.iter().map(|name| format!("s'.{name} = s.{name}")));
            } else if !unchanged.is_empty() {
                parts.push(format!("UNCHANGED <<{}>>", unchanged.join(", ")));
            }
            let target_invariant = match expression(
                graph,
                reference(graph, required(&graph.node(target).body, "invariant")?)?,
                primed,
                symbols,
                &next,
                syntax,
            ) {
                Ok(text) => text,
                Err(refusal) => return stopped(graph, transition, requested, refusal).map(Some),
            };
            parts.push(target_invariant);
            let name = mangle("jump_", &format!("{model_name}::{mode_name}::{index}"));
            let jump = if lean {
                format!(
                    "def {name} (s s' : State) : Prop :=\n  {}",
                    parts.join(conjunction)
                )
            } else {
                format!("{name} ==\n  /\\ {}", parts.join(conjunction))
            };
            output.push(transition, &name, jump)?;
        }
    }
    Ok(None)
}

#[implements("FR-1015-AC-19")]
#[ix_trace_rs::string_edge]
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
    target: Target,
    text: Vec<String>,
    names: Vec<Value>,
    builtins: BTreeSet<&'static str>,
}

impl Definitions<'_, '_> {
    #[implements("FSpec-FR-814-AC-6")]
    fn push(&mut self, position: usize, name: &str, body: String) -> Result<()> {
        self.map_existing(position, name, None)?;
        self.push_unnamed(position, body)
    }

    /// A definition that introduces no name of its own, such as a Lean
    /// instance, still carries its source comment.
    #[implements("FSpec-FR-814-AC-6")]
    fn push_unnamed(&mut self, position: usize, body: String) -> Result<()> {
        let comment = lower::comment(self.graph, position, self.target)
            .map_err(|_| internal("a hybrid definition has no source comment"))?;
        self.text.push(format!("{comment}\n{body}"));
        Ok(())
    }

    /// Map the type node at `position` to the target's own `builtin`.
    #[implements("FSpec-FR-811-AC-7")]
    fn map_builtin(&mut self, position: usize, builtin: &'static str) -> Result<()> {
        self.builtins.insert(builtin);
        self.map_existing(position, builtin, None)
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
#[ix_trace_rs::string_edge]
fn formula(
    graph: &Graph<'_>,
    position: usize,
    symbols: &BTreeMap<usize, String>,
    fields: &BTreeMap<usize, String>,
    syntax: Syntax,
) -> std::result::Result<String, lower::Refusal> {
    let lean = syntax.lean();
    let refusal = |detail: &str| lower::Refusal {
        construct: graph.construct(position),
        detail: detail.to_owned(),
        node: Some(position),
        obligation: None,
        stop: None,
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
            .map(|symbol| {
                if lean {
                    format!("({symbol} W b {time})")
                } else {
                    format!("{symbol}(b, {time}, D)")
                }
            })
            .ok_or_else(|| refusal("a formula operand has no definition"))
    };
    let now = if lean { "(b i)" } else { "b[i]" };
    match (operation.identity(), operands.as_slice()) {
        (Some("filament.op.temporal.true"), []) => {
            Ok(if lean { "True" } else { "TRUE" }.to_owned())
        }
        (Some("filament.op.temporal.false"), []) => {
            Ok(if lean { "False" } else { "FALSE" }.to_owned())
        }
        (Some("filament.op.temporal.holds"), [expression]) => {
            if let Some(field) = fields.get(expression) {
                Ok(format!("{now}.{field}"))
            } else {
                symbols
                    .get(expression)
                    .map(|symbol| syntax.call(symbol, now))
                    .ok_or_else(|| refusal("the hybrid atom has no definition"))
            }
        }
        (Some("filament.op.temporal.not"), [inner]) => {
            let inner = call(*inner, "i")?;
            Ok(if lean {
                format!("(Not {inner})")
            } else {
                format!("~({inner})")
            })
        }
        (Some(identity), [left, right]) => {
            let operator = match (identity, lean) {
                ("filament.op.temporal.and", _) => "/\\",
                ("filament.op.temporal.or", _) => "\\/",
                ("filament.op.temporal.implies", false) => "=>",
                ("filament.op.temporal.implies", true) => "->",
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
            let inner = call(*inner, "t")?;
            if lean {
                let (quantifier, range, connective) = match identity {
                    "filament.op.temporal.always" => ("forall", "i <= t", "->"),
                    "filament.op.temporal.eventually" => ("exists", "i <= t", "/\\"),
                    "filament.op.temporal.historically" => ("forall", "0 <= t /\\ t <= i", "->"),
                    "filament.op.temporal.once" => ("exists", "0 <= t /\\ t <= i", "/\\"),
                    _ => {
                        return Err(refusal(
                            "this build does not lower this hybrid formula operator",
                        ))
                    }
                };
                // A Lean behaviour is read only at the times `W` admits.
                return Ok(format!(
                    "({quantifier} t, (W t /\\ {range}) {connective} {inner})"
                ));
            }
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
                "({quantifier} t \\in D : ({range}) {connective} {inner})"
            ))
        }
        _ => Err(refusal(
            "this build does not lower this hybrid formula operator",
        )),
    }
}

/// The Lean spelling of one binary hybrid predicate operation over exact
/// rationals or propositions: its prefix, infix and suffix.
#[ix_trace_rs::string_edge]
fn lean_binary(identity: &str) -> Option<(&'static str, &'static str, &'static str)> {
    Some(match identity {
        "filament.op.rational.add" => ("(Q_add ", " ", ")"),
        "filament.op.rational.sub" => ("(Q_sub ", " ", ")"),
        "filament.op.rational.mul" => ("(Q_mul ", " ", ")"),
        "filament.op.rational.eq" => ("(Q_eq ", " ", ")"),
        "filament.op.rational.ne" => ("(Not (Q_eq ", " ", "))"),
        "filament.op.rational.lt" => ("(Q_lt ", " ", ")"),
        "filament.op.rational.le" => ("(Q_le ", " ", ")"),
        "filament.op.boolean.and" => ("(", " /\\ ", ")"),
        "filament.op.boolean.or" => ("(", " \\/ ", ")"),
        "filament.op.boolean.implies" => ("(", " -> ", ")"),
        _ => return None,
    })
}

/// Format borrowed graph nodes through the same iterative emitter as the
/// state and temporal mappers.
#[implements("FSpec-FR-812-AC-7", "FR-1015-AC-19")]
#[ix_trace_rs::string_edge]
fn expression(
    graph: &Graph<'_>,
    root: usize,
    variables: &BTreeMap<usize, String>,
    symbols: &BTreeMap<usize, String>,
    state: &str,
    syntax: Syntax,
) -> std::result::Result<String, lower::Refusal> {
    use lower::Piece;
    let lean = syntax.lean();
    lower::render(root, |position, out| {
        let refusal = |detail: &str| lower::Refusal {
            construct: graph.construct(position),
            detail: detail.to_owned(),
            node: Some(position),
            obligation: None,
            stop: None,
        };
        if let Some(variable) = variables.get(&position) {
            out.push(Piece::text(variable.clone()));
            return Ok(());
        }
        if let Some(symbol) = symbols.get(&position) {
            out.push(Piece::text(syntax.call(symbol, state)));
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
                if lean {
                    let (numerator, denominator) = value.split_once('/').unwrap_or((value, "1"));
                    out.push(Piece::text(format!("(Q.mk ({numerator}) {denominator})")));
                } else {
                    out.push(Piece::text(format!("({})", value.replace('/', " / "))));
                }
            }
            CheckedTerm::Literal {
                value_kind: LiteralKind::Boolean,
                value,
                ..
            } => {
                let value = value
                    .as_bool()
                    .ok_or_else(|| refusal("a Boolean has no value"))?;
                out.push(Piece::text(match (value, lean) {
                    (true, false) => "TRUE",
                    (false, false) => "FALSE",
                    (true, true) => "True",
                    (false, true) => "False",
                }));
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
                        let open = match (identity == "filament.op.boolean.not", lean) {
                            (true, false) => "~(",
                            (false, false) => "-(",
                            (true, true) => "(Not ",
                            (false, true) => "(Q_neg ",
                        };
                        out.extend([Piece::text(open), Piece::Node(*inner), Piece::text(")")]);
                    }
                    ("filament.op.control.if", [condition, yes, no]) => {
                        if lean {
                            out.extend([
                                Piece::text("(Q_choose "),
                                Piece::Node(*condition),
                                Piece::text(" "),
                                Piece::Node(*yes),
                                Piece::text(" "),
                                Piece::Node(*no),
                                Piece::text(")"),
                            ]);
                        } else {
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
                    }
                    (_, [left, right]) if lean => {
                        // `>=` and `>` swap their operands into `Q_le` and `Q_lt`.
                        let (pieces, swap) = match identity {
                            "filament.op.rational.ge" => (("(Q_le ", " ", ")"), true),
                            "filament.op.rational.gt" => (("(Q_lt ", " ", ")"), true),
                            _ => (
                                lean_binary(identity).ok_or_else(|| {
                                    refusal(
                                        "this build does not lower this hybrid predicate operation",
                                    )
                                })?,
                                false,
                            ),
                        };
                        let (first, second) = if swap {
                            (*right, *left)
                        } else {
                            (*left, *right)
                        };
                        out.extend([
                            Piece::text(pieces.0),
                            Piece::Node(first),
                            Piece::text(pieces.1),
                            Piece::Node(second),
                            Piece::text(pieces.2),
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
