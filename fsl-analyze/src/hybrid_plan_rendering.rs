// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-preserving hybrid plan candidate construction and rendering.

use filament_exact::Rational;
use fsl_model_intake::hybrid::{HybridForm, SynthesisForm};
use fsl_semantics::check::HybridPlanGoal;
use ix_trace_rs::implements;

use crate::hybrid_plan_adapter as adapter;

/// One transition and exact dwell in a candidate hybrid schedule.
#[derive(Debug)]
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
/// `horizon` is the exact sum of the schedule's dwells.
#[implements("FSpec-FR-819-AC-1")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn candidate_source(
    source: &str,
    model: &HybridForm,
    checked_model: &fsl_semantics::check::CheckedHybridModel,
    checked_graph: &fsl_semantics::check::SourceCheckedGraph,
    synthesis: &SynthesisForm,
    schedule: &[ScheduledTransition],
    horizon: &Rational,
    goal: &HybridPlanGoal,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<String>, filament_exact::Stop> {
    let Some(start_mode) = initial_modes(model, bounds)? else {
        return Ok(None);
    };
    if start_mode.len() != 1 {
        return Ok(None);
    }
    let Some(&mut_mode) = start_mode.first() else {
        return Ok(None);
    };
    let mut mode = mut_mode;
    for step in schedule {
        bounds.poll()?;
        if step.source_mode != mode || step.dwell.is_zero() || step.dwell.numerator().is_negative()
        {
            return Ok(None);
        }
        let Some(source_mode) = model.modes.get(step.source_mode) else {
            return Ok(None);
        };
        let transition = source_mode.transitions.get(step.transition);
        let Some(transition) = transition else {
            return Ok(None);
        };
        let Some(target_mode) =
            adapter::mode_index_with_bounds(model, &transition.target.name, bounds)?
        else {
            return Ok(None);
        };
        mode = target_mode;
    }
    let terminal_mode = mode;
    let (clock, elapsed, step_counter, goal_flag, layer_prefix) =
        adapter::fresh_names(source, bounds)?;
    let Some(generated) = render_model(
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
        bounds,
        storage,
    )?
    else {
        return Ok(None);
    };
    let Some(mut output) = adapter::replace_model(source, model, &generated) else {
        return Ok(None);
    };
    let name = adapter::fresh_claim_name(&output, &synthesis.name.name, bounds)?;
    let goal_text = match goal {
        HybridPlanGoal::FinalMode { .. } => format!("h.{goal_flag} >= 1"),
        HybridPlanGoal::Continuous(expression) => {
            match checked_term_text(expression, checked_model, checked_graph, bounds, storage)? {
                Some(text) => text,
                None => return Ok(None),
            }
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
    let horizon_bounds = adapter::temporal_interval_bounds(horizon, bounds, storage)?;
    output.push_str(&format!(
        "\ntemporal {name} using {} over (h: {}) clock \"model-time\" on origin {{ always [{horizon_bounds}] holds({schedule_claim}) and eventually [{horizon_bounds}] holds(h.{step_counter} = {}) }}\n",
        model.profile.alias, model.name.name,
        schedule.len(),
    ));
    Ok(Some(output))
}

/// Build an FR-652 claim over the original hybrid model as an overapproximation
/// of all dwell-grid schedules: every scheduled run is an original-model run.
#[implements("FSpec-FR-819-AC-2")]
pub fn infeasibility_source(
    source: &str,
    model: &HybridForm,
    synthesis: &SynthesisForm,
    goal: &HybridPlanGoal,
    bounds: &filament_exact::Bounds,
) -> Result<Option<String>, filament_exact::Stop> {
    let claim = match goal {
        HybridPlanGoal::FinalMode {
            mode: target_mode,
            equal,
        } => {
            let goal_flag = fresh_mode_goal_name(source, bounds)?;
            let Some(initials) = adapter::initial_entries(source, model, bounds)? else {
                return Ok(None);
            };
            let mut generated = format!(
                "hybrid {} using {} {{\n  initial {{\n",
                model.name.name, model.profile.alias
            );
            // The 2/0 margin survives outward-rounded intervals; zero flow
            // and transition resets keep the marker bound to the mode.
            for (mode, condition) in initials {
                bounds.poll()?;
                let mode_index = mode;
                let Some(mode) = model.modes.get(mode_index) else {
                    return Ok(None);
                };
                let marker = usize::from((mode_index == target_mode.get()) == *equal) * 2;
                generated.push_str(&format!(
                    "    mode {} when {{ ({condition}) and {goal_flag} = {marker} }};\n",
                    mode.name.name
                ));
            }
            generated.push_str("  }\n");
            for mode in &model.modes {
                bounds.poll()?;
                let Some(invariant) = adapter::source_expression(source, &mode.invariant) else {
                    return Ok(None);
                };
                generated.push_str(&format!(
                    "  mode {} invariant {{ {invariant} }} flow {{\n",
                    mode.name.name
                ));
                for equation in &mode.equations {
                    bounds.poll()?;
                    let Some(equation) = adapter::source_slice(source, equation.span) else {
                        return Ok(None);
                    };
                    generated.push_str(&format!("    {}\n", equation));
                }
                generated.push_str(&format!("    {goal_flag}' = 0;\n  }}\n"));
                for transition in &mode.transitions {
                    bounds.poll()?;
                    let Some(guard) = adapter::source_expression(source, &transition.guard) else {
                        return Ok(None);
                    };
                    let Some(reset) = adapter::source_expression(source, &transition.reset) else {
                        return Ok(None);
                    };
                    let mut target = None;
                    for (index, candidate) in model.modes.iter().enumerate() {
                        bounds.poll()?;
                        if candidate.name.name == transition.target.name {
                            target = Some(index);
                            break;
                        }
                    }
                    let Some(target) = target else {
                        return Ok(None);
                    };
                    let marker = usize::from((target == target_mode.get()) == *equal) * 2;
                    generated.push_str(&format!(
                        "  transition to {} when {{ ({guard}) }} reset {{ ({reset}) and {goal_flag} = {marker} }};\n",
                        transition.target.name
                    ));
                }
            }
            generated.push_str("}\n");
            let Some(output) = adapter::replace_model(source, model, &generated) else {
                return Ok(None);
            };
            let claim = adapter::fresh_claim_name(&output, &synthesis.name.name, bounds)?;
            let output = format!(
                "{output}\ntemporal {claim} using {} over (h: {}) clock \"model-time\" on origin {{ always holds(not (h.{goal_flag} >= 1)) }}\n",
                model.profile.alias, model.name.name
            );
            return Ok(Some(output));
        }
        HybridPlanGoal::Continuous(_) => {
            let Some(expression) = adapter::source_expression(source, &synthesis.satisfies) else {
                return Ok(None);
            };
            replace_bounded(
                expression,
                &format!("{}.final.", synthesis.name.name),
                "h.",
                bounds,
            )?
        }
    };
    let claim = adapter::fresh_claim_name(source, &synthesis.name.name, bounds)?;
    Ok(Some(format!(
        "{source}\ntemporal {claim} using {} over (h: {}) clock \"model-time\" on origin {{ always holds(not ({goal})) }}\n",
        model.profile.alias, model.name.name
    )))
}

#[implements("FSpec-FR-819-AC-2")]
fn fresh_mode_goal_name(
    source: &str,
    bounds: &filament_exact::Bounds,
) -> Result<String, filament_exact::Stop> {
    for suffix in 0_u64.. {
        bounds.poll()?;
        let name = format!("fslPlanInfeasibleModeGoal{suffix}");
        if !adapter::source_contains_bounded(source, &name, bounds)? {
            return Ok(name);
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
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<String>, filament_exact::Stop> {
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
    let Some(initials) = adapter::initial_entries(source, model, bounds)? else {
        return Ok(None);
    };
    let initial_goal_marker = if schedule.is_empty() { goal_marker } else { 0 };
    output.push_str("  initial {\n");
    for (mode_index, condition) in initials {
        bounds.poll()?;
        let Some(mode) = model.modes.get(mode_index) else {
            return Ok(None);
        };
        output.push_str(&format!(
            "    mode {} when {{ ({condition}) and {clock} = 0 and {elapsed} = 0 and {step_counter} = 0 and {goal_flag} = {initial_goal_marker} }};\n",
            candidate_mode_name(
                layer_prefix,
                0,
                schedule.len(),
                &mode.name.name,
            )
        ));
    }
    output.push_str("  }\n");
    let mut variables = std::collections::BTreeSet::new();
    for mode in &model.modes {
        bounds.poll()?;
        for equation in &mode.equations {
            bounds.poll()?;
            variables.insert(equation.variable.name.as_str());
        }
    }
    for (mode_position, mode) in model.modes.iter().enumerate() {
        bounds.poll()?;
        let Some(original_invariant) = adapter::source_expression(source, &mode.invariant) else {
            return Ok(None);
        };
        let source_mode = mode.name.name.as_str();
        for position in 0..=schedule.len() {
            bounds.poll()?;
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
                    adapter::rational_text(&step.dwell, bounds, storage)?
                ));
            }
            output.push_str(&format!(
                "  mode {layer_name} invariant {{ {invariant} }} flow {{\n"
            ));
            if terminal {
                for variable in &variables {
                    bounds.poll()?;
                    output.push_str(&format!("    {variable}' = 0;\n"));
                }
                output.push_str(&format!(
                    "    {clock}' = 0; {elapsed}' = 0; {step_counter}' = 0; {goal_flag}' = 0;\n  }}\n",
                ));
                continue;
            }
            for equation in &mode.equations {
                bounds.poll()?;
                let Some(equation_text) = adapter::source_slice(source, equation.span) else {
                    return Ok(None);
                };
                output.push_str(&format!("    {equation_text}\n"));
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
            let Some(transition) = mode.transitions.get(step.transition) else {
                return Ok(None);
            };
            let Some(guard) = adapter::source_expression(source, &transition.guard) else {
                return Ok(None);
            };
            let Some(reset) = adapter::source_expression(source, &transition.reset) else {
                return Ok(None);
            };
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
                adapter::rational_text(&step.dwell, bounds, storage)?,
                position + 1,
            ));
        }
    }
    output.push_str("}\n");
    Ok(Some(output))
}

/// Replace a source fragment while polling through its full byte span.
fn replace_bounded(
    source: &str,
    needle: &str,
    replacement: &str,
    bounds: &filament_exact::Bounds,
) -> Result<String, filament_exact::Stop> {
    bounds.poll()?;
    if needle.is_empty() {
        return Ok(source.to_owned());
    }

    let source_bytes = source.as_bytes();
    let needle_bytes = needle.as_bytes();
    let mut output = String::with_capacity(source.len());
    let mut copied_until = 0;
    let mut cursor = 0;
    while cursor + needle_bytes.len() <= source_bytes.len() {
        bounds.poll()?;
        if source_bytes[cursor..cursor + needle_bytes.len()] == *needle_bytes {
            output.push_str(&source[copied_until..cursor]);
            output.push_str(replacement);
            cursor += needle_bytes.len();
            copied_until = cursor;
        } else {
            cursor += 1;
        }
    }
    bounds.poll()?;
    output.push_str(&source[copied_until..]);
    Ok(output)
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
fn initial_modes(
    model: &HybridForm,
    bounds: &filament_exact::Bounds,
) -> Result<Option<Vec<usize>>, filament_exact::Stop> {
    match &model.initial {
        Some(initial) => {
            let mut modes = Vec::with_capacity(initial.entries.len());
            for entry in &initial.entries {
                bounds.poll()?;
                let Some(mode) = adapter::mode_index_with_bounds(model, &entry.mode.name, bounds)?
                else {
                    return Ok(None);
                };
                modes.push(mode);
            }
            Ok(Some(modes))
        }
        None if model.modes.is_empty() => Ok(None),
        None => {
            bounds.poll()?;
            Ok(Some(vec![0]))
        }
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn checked_term_text(
    term: &fsl_semantics::check::HybridTerm,
    model: &fsl_semantics::check::CheckedHybridModel,
    graph: &fsl_semantics::check::SourceCheckedGraph,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<String>, filament_exact::Stop> {
    bounds.poll()?;
    use fsl_semantics::check::{ArithmeticOp, CompareOp, HybridTerm, LogicOp};

    let binary = |operator: &str, left: &HybridTerm, right: &HybridTerm| {
        let (Some(left), Some(right)) = (
            checked_term_text(left, model, graph, bounds, storage)?,
            checked_term_text(right, model, graph, bounds, storage)?,
        ) else {
            return Ok(None);
        };
        Ok(Some(format!("({} {operator} {})", left, right,)))
    };
    match term {
        HybridTerm::Variable(index) => match model.variables.get(index.get()) {
            Some(variable) => Ok(Some(format!("h.{}", variable.name.as_str()))),
            None => Ok(None),
        },
        HybridTerm::ActivationVariable(_) | HybridTerm::Capture(_) => Ok(None),
        HybridTerm::Constant(value) => Ok(Some(adapter::rational_text(value, bounds, storage)?)),
        HybridTerm::Boolean(value) => Ok(Some(value.to_string())),
        HybridTerm::Negate(inner) => Ok(checked_term_text(inner, model, graph, bounds, storage)?
            .map(|inner| format!("(-{inner})"))),
        HybridTerm::Not(inner) => Ok(checked_term_text(inner, model, graph, bounds, storage)?
            .map(|inner| format!("not ({inner})"))),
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
        HybridTerm::Conditional(condition, yes, no) => {
            let (Some(condition), Some(yes), Some(no)) = (
                checked_term_text(condition, model, graph, bounds, storage)?,
                checked_term_text(yes, model, graph, bounds, storage)?,
                checked_term_text(no, model, graph, bounds, storage)?,
            ) else {
                return Ok(None);
            };
            Ok(Some(format!("if ({condition}) then ({yes}) else ({no})")))
        }
        HybridTerm::Call(function, arguments) => {
            let Some(function) = graph.checked().functions().function_state(function.get()) else {
                return Ok(None);
            };
            let name = function.name();
            let arguments = arguments
                .iter()
                .map(|argument| checked_term_text(argument, model, graph, bounds, storage))
                .collect::<Result<Vec<_>, _>>()?;
            let Some(arguments) = arguments.into_iter().collect::<Option<Vec<_>>>() else {
                return Ok(None);
            };
            Ok(Some(format!("{}({})", name, arguments.join(", "))))
        }
    }
}
