// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-preserving hybrid plan candidate construction and rendering.

use filament_exact::{Integer, Rational};
use fsl_model_intake::hybrid::{HybridForm, SynthesisForm};
use fsl_semantics::check::HybridPlanGoal;
use ix_trace_rs::implements;

use crate::hybrid_plan_adapter as adapter;

/// One transition and exact dwell in a candidate hybrid schedule.
#[derive(Clone, Debug)]
pub struct ScheduledTransition {
    /// Mode at the start of the transition.
    source_mode: usize,
    /// Transition index within `source_mode`.
    transition: usize,
    /// Human readable operation label.
    operation: String,
    /// Exact dwell before taking the transition.
    dwell: Rational,
}

impl ScheduledTransition {
    /// Construct one scheduled transition for the adapter's source rendering.
    pub(crate) fn new(
        source_mode: usize,
        transition: usize,
        operation: String,
        dwell: Rational,
    ) -> Self {
        Self {
            source_mode,
            transition,
            operation,
            dwell,
        }
    }

    /// Operation label for the transition.
    pub fn operation(&self) -> &str {
        &self.operation
    }
    /// Exact dwell before taking the transition.
    pub fn dwell(&self) -> &Rational {
        &self.dwell
    }
}

struct CandidateModelNames<'a> {
    clock: &'a str,
    elapsed: &'a str,
    step: &'a str,
    goal_flag: &'a str,
    layer_prefix: &'a str,
    goal_marker: usize,
}

/// Replace the original declaration by FR-819's scheduled model and append
/// the single bounded FR-193 item that checks its guards, completion and goal.
#[implements("FSpec-FR-819-AC-1")]
pub(crate) fn candidate_source(
    source: &str,
    model: &HybridForm,
    checked_model: &fsl_semantics::check::CheckedHybridModel,
    checked_graph: &fsl_semantics::check::SourceCheckedGraph,
    synthesis: &SynthesisForm,
    schedule: &[ScheduledTransition],
    goal: &HybridPlanGoal,
) -> Option<String> {
    let start_mode = initial_modes(model)?;
    if start_mode.len() != 1 {
        return None;
    }
    let mut mode = *start_mode.first()?;
    let mut horizon = Rational::from_integer(Integer::zero());
    for step in schedule {
        if step.source_mode != mode
            || step.dwell < Rational::from_integer(Integer::zero())
            || step.dwell == Rational::from_integer(Integer::zero())
        {
            return None;
        }
        let transition = model
            .modes
            .get(step.source_mode)?
            .transitions
            .get(step.transition)?;
        mode = adapter::mode_index(model, &transition.target.name)?;
        horizon = horizon.add(&step.dwell);
    }
    let terminal_mode = mode;
    let (clock, elapsed, step_counter, goal_flag, layer_prefix) = adapter::fresh_names(source);
    let generated = render_model(
        source,
        model,
        schedule,
        CandidateModelNames {
            clock: &clock,
            elapsed: &elapsed,
            step: &step_counter,
            goal_flag: &goal_flag,
            layer_prefix: &layer_prefix,
            goal_marker: usize::from(adapter::goal_matches(
                adapter::goal_mode(goal),
                terminal_mode,
            )) * 2,
        },
    )?;
    let mut output = adapter::replace_model(source, model, &generated)?;
    let name = adapter::fresh_claim_name(&output, &synthesis.name.name);
    let goal_text = match goal {
        HybridPlanGoal::FinalMode { .. } => format!("h.{goal_flag} >= 1"),
        HybridPlanGoal::Continuous(expression) => {
            checked_term_text(expression, checked_model, checked_graph)?
        }
    };
    // The selected transition in the generated model carries the authored
    // guard and exact scheduled clock/counter constraints. FR-193 checks that
    // guard together with the reset image and target invariant on the
    // provider's accepted flowpipe certificate. Repeating the guard as a
    // temporal implication would ask interval boxes to retain correlations
    // between the clock and authored variables at a boundary.
    let schedule_claim = format!(
        "(h.{step_counter} = {} implies ({goal_text}))",
        schedule.len()
    );
    let horizon_bounds = adapter::temporal_interval_bounds(&horizon);
    output.push_str(&format!(
        "\ntemporal {name} using {} over (h: {}) clock \"model-time\" on origin {{ always [{horizon_bounds}] holds({schedule_claim}) and eventually [{horizon_bounds}] holds(h.{step_counter} = {}) }}\n",
        model.profile.alias, model.name.name,
        schedule.len(),
    ));
    Some(output)
}

/// Build an FR-652 claim over the original hybrid model as an overapproximation
/// of all dwell-grid schedules: every scheduled run is an original-model run.
#[implements("FSpec-FR-819-AC-2")]
pub fn infeasibility_source(
    source: &str,
    model: &HybridForm,
    synthesis: &SynthesisForm,
    goal: &HybridPlanGoal,
) -> Option<String> {
    let goal = match goal {
        HybridPlanGoal::FinalMode {
            mode: target_mode,
            equal,
        } => {
            let goal_flag = fresh_mode_goal_name(source);
            let initials = adapter::initial_entries(source, model)?;
            let mut generated = format!(
                "hybrid {} using {} {{\n  initial {{\n",
                model.name.name, model.profile.alias
            );
            // The 2/0 margin survives outward-rounded intervals; zero flow
            // and transition resets keep the marker bound to the mode.
            for (mode, condition) in initials {
                let marker = usize::from((mode == target_mode.get()) == *equal) * 2;
                generated.push_str(&format!(
                    "    mode {} when {{ ({condition}) and {goal_flag} = {marker} }};\n",
                    model.modes.get(mode)?.name.name
                ));
            }
            generated.push_str("  }\n");
            for mode in &model.modes {
                let invariant = adapter::source_expression(source, &mode.invariant)?;
                generated.push_str(&format!(
                    "  mode {} invariant {{ {invariant} }} flow {{\n",
                    mode.name.name
                ));
                for equation in &mode.equations {
                    generated.push_str(&format!(
                        "    {}\n",
                        adapter::source_slice(source, equation.span)?
                    ));
                }
                generated.push_str(&format!("    {goal_flag}' = 0;\n  }}\n"));
                for transition in &mode.transitions {
                    let guard = adapter::source_expression(source, &transition.guard)?;
                    let reset = adapter::source_expression(source, &transition.reset)?;
                    let target = adapter::mode_index(model, &transition.target.name)?;
                    let marker = usize::from((target == target_mode.get()) == *equal) * 2;
                    generated.push_str(&format!(
                        "  transition to {} when {{ ({guard}) }} reset {{ ({reset}) and {goal_flag} = {marker} }};\n",
                        transition.target.name
                    ));
                }
            }
            generated.push_str("}\n");
            let output = adapter::replace_model(source, model, &generated)?;
            let claim = adapter::fresh_claim_name(&output, &synthesis.name.name);
            let output = format!(
                "{output}\ntemporal {claim} using {} over (h: {}) clock \"model-time\" on origin {{ always holds(not (h.{goal_flag} >= 1)) }}\n",
                model.profile.alias, model.name.name
            );
            return Some(output);
        }
        HybridPlanGoal::Continuous(_) => {
            let expression = adapter::source_expression(source, &synthesis.satisfies)?;
            expression.replace(&format!("{}.final.", synthesis.name.name), "h.")
        }
    };
    let claim = adapter::fresh_claim_name(source, &synthesis.name.name);
    Some(format!(
        "{source}\ntemporal {claim} using {} over (h: {}) clock \"model-time\" on origin {{ always holds(not ({goal})) }}\n",
        model.profile.alias, model.name.name
    ))
}

#[implements("FSpec-FR-819-AC-2")]
fn fresh_mode_goal_name(source: &str) -> String {
    for suffix in 0_u64.. {
        let name = format!("fslPlanInfeasibleModeGoal{suffix}");
        if !source.contains(&name) {
            return name;
        }
    }
    unreachable!("a fresh generated identifier exists")
}

#[implements("FSpec-FR-819-AC-1")]
fn render_model(
    source: &str,
    model: &HybridForm,
    schedule: &[ScheduledTransition],
    names: CandidateModelNames<'_>,
) -> Option<String> {
    let CandidateModelNames {
        clock,
        elapsed,
        step: step_counter,
        goal_flag,
        layer_prefix,
        goal_marker,
    } = names;
    let mut output = format!(
        "hybrid {} using {} {{\n",
        model.name.name, model.profile.alias
    );
    let initials = adapter::initial_entries(source, model)?;
    let initial_goal_marker = if schedule.is_empty() { goal_marker } else { 0 };
    output.push_str("  initial {\n");
    for (mode_index, condition) in initials {
        output.push_str(&format!(
            "    mode {} when {{ ({condition}) and {clock} = 0 and {elapsed} = 0 and {step_counter} = 0 and {goal_flag} = {initial_goal_marker} }};\n",
            candidate_mode_name(
                layer_prefix,
                0,
                schedule.len(),
                &model.modes.get(mode_index)?.name.name,
            )
        ));
    }
    output.push_str("  }\n");
    let variables = model
        .modes
        .iter()
        .flat_map(|mode| {
            mode.equations
                .iter()
                .map(|equation| equation.variable.name.as_str())
        })
        .collect::<std::collections::BTreeSet<_>>();
    for (mode_position, mode) in model.modes.iter().enumerate() {
        let original_invariant = adapter::source_expression(source, &mode.invariant)?;
        let source_mode = mode.name.name.as_str();
        for position in 0..=schedule.len() {
            let layer_name =
                candidate_mode_name(layer_prefix, position, schedule.len(), source_mode);
            let terminal = position == schedule.len();
            let mut invariant =
                format!("({original_invariant}) and {clock} >= 0 and {step_counter} = {position}");
            if let Some(step) = schedule
                .get(position)
                .filter(|step| step.source_mode == mode_position)
            {
                invariant.push_str(&format!(
                    " and {clock} <= {}",
                    adapter::rational_text(&step.dwell)
                ));
            }
            output.push_str(&format!(
                "  mode {layer_name} invariant {{ {invariant} }} flow {{\n"
            ));
            if terminal {
                for variable in &variables {
                    output.push_str(&format!("    {variable}' = 0;\n"));
                }
                output.push_str(&format!(
                    "    {clock}' = 0; {elapsed}' = 0; {step_counter}' = 0; {goal_flag}' = 0;\n  }}\n",
                ));
                continue;
            }
            for equation in &mode.equations {
                output.push_str(&format!(
                    "    {}\n",
                    adapter::source_slice(source, equation.span)?
                ));
            }
            output.push_str(&format!(
                "    {clock}' = 1; {elapsed}' = 1; {step_counter}' = 0; {goal_flag}' = 0;\n  }}\n"
            ));
            let Some(step) = schedule
                .get(position)
                .filter(|step| step.source_mode == mode_position)
            else {
                continue;
            };
            let transition = mode.transitions.get(step.transition)?;
            let guard = adapter::source_expression(source, &transition.guard)?;
            let reset = adapter::source_expression(source, &transition.reset)?;
            let target = candidate_mode_name(
                layer_prefix,
                position + 1,
                schedule.len(),
                &transition.target.name,
            );
            let reset_goal_marker = if position + 1 == schedule.len() {
                goal_marker
            } else {
                0
            };
            output.push_str(&format!(
                "  transition to {target} when {{ ({guard}) and {step_counter} = {position} and {clock} = {} }} reset {{ ({reset}) and {clock} = 0 and {step_counter} = {} and {goal_flag} = {reset_goal_marker} }};\n",
                adapter::rational_text(&step.dwell),
                position + 1,
            ));
        }
    }
    output.push_str("}\n");
    Some(output)
}

#[implements("FSpec-FR-819-AC-1")]
fn candidate_layer_name(prefix: &str, position: usize, mode: &str) -> String {
    format!("{prefix}Layer{position}{mode}")
}

#[implements("FSpec-FR-819-AC-1")]
fn candidate_mode_name(prefix: &str, position: usize, length: usize, mode: &str) -> String {
    if position == length {
        mode.to_owned()
    } else {
        candidate_layer_name(prefix, position, mode)
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn initial_modes(model: &HybridForm) -> Option<Vec<usize>> {
    match &model.initial {
        Some(initial) => initial
            .entries
            .iter()
            .map(|entry| adapter::mode_index(model, &entry.mode.name))
            .collect(),
        None if model.modes.is_empty() => None,
        None => Some(vec![0]),
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn checked_term_text(
    term: &fsl_semantics::check::HybridTerm,
    model: &fsl_semantics::check::CheckedHybridModel,
    graph: &fsl_semantics::check::SourceCheckedGraph,
) -> Option<String> {
    use fsl_semantics::check::{ArithmeticOp, CompareOp, HybridTerm, LogicOp};

    let binary = |operator: &str, left: &HybridTerm, right: &HybridTerm| {
        Some(format!(
            "({} {operator} {})",
            checked_term_text(left, model, graph)?,
            checked_term_text(right, model, graph)?,
        ))
    };
    match term {
        HybridTerm::Variable(index) => Some(format!(
            "h.{}",
            model.variables.get(index.get())?.name.as_str()
        )),
        HybridTerm::ActivationVariable(_) | HybridTerm::Capture(_) => None,
        HybridTerm::Constant(value) => Some(adapter::rational_text(value)),
        HybridTerm::Boolean(value) => Some(value.to_string()),
        HybridTerm::Negate(inner) => {
            Some(format!("(-{})", checked_term_text(inner, model, graph)?))
        }
        HybridTerm::Not(inner) => {
            Some(format!("not ({})", checked_term_text(inner, model, graph)?))
        }
        HybridTerm::Arithmetic(operator, left, right) => binary(
            match operator {
                ArithmeticOp::Add => "+",
                ArithmeticOp::Sub => "-",
                ArithmeticOp::Mul => "*",
                ArithmeticOp::Div => "/",
            },
            left,
            right,
        ),
        HybridTerm::Compare(operator, left, right) => binary(
            match operator {
                CompareOp::Eq => "=",
                CompareOp::Ne => "!=",
                CompareOp::Lt => "<",
                CompareOp::Le => "<=",
                CompareOp::Gt => ">",
                CompareOp::Ge => ">=",
            },
            left,
            right,
        ),
        HybridTerm::Logic(operator, left, right) => binary(
            match operator {
                LogicOp::And => "and",
                LogicOp::Or => "or",
                LogicOp::Implies => "implies",
            },
            left,
            right,
        ),
        HybridTerm::Conditional(condition, yes, no) => Some(format!(
            "if ({}) then ({}) else ({})",
            checked_term_text(condition, model, graph)?,
            checked_term_text(yes, model, graph)?,
            checked_term_text(no, model, graph)?,
        )),
        HybridTerm::Call(function, arguments) => {
            let name = graph
                .checked()
                .functions()
                .function_state(function.get())?
                .name();
            let arguments = arguments
                .iter()
                .map(|argument| checked_term_text(argument, model, graph))
                .collect::<Option<Vec<_>>>()?;
            Some(format!("{}({})", name, arguments.join(", ")))
        }
    }
}
