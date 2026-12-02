// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-819: source-derived hybrid models for native plan proofs.

use filament_exact::{Integer, Rational};
use fsl_forms::{ExpressionForm, HybridForm, SynthesisForm};
use fsl_semantics::check::HybridPlanGoal;
use ix_trace_rs::{implements, trace};

/// One transition and exact dwell in a candidate hybrid schedule.
#[derive(Clone, Debug)]
pub(super) struct ScheduledTransition {
    pub(super) source_mode: usize,
    pub(super) transition: usize,
    pub(super) dwell: Rational,
}

/// Replace the original declaration by a model whose only transitions are
/// the selected schedule, then append its exact-time hybrid claim.
#[implements("FSpec-FR-819-AC-1")]
pub(super) fn candidate_source(
    source: &str,
    model: &HybridForm,
    synthesis: &SynthesisForm,
    schedule: &[ScheduledTransition],
    goal: &HybridPlanGoal,
) -> Option<String> {
    let start_mode = initial_modes(model)?;
    if start_mode.len() != 1 {
        return None;
    }
    let mut mode = start_mode[0];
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
        mode = mode_index(model, &transition.target.name)?;
        horizon = horizon.add(&step.dwell);
    }
    let (clock, stage, goal_flag) = fresh_names(source);
    let target_mode = match goal {
        HybridPlanGoal::FinalMode { mode, .. } => Some(mode.get()),
        HybridPlanGoal::Continuous(_) => None,
    };
    let generated = render_model(
        source,
        model,
        schedule,
        &clock,
        &stage,
        &goal_flag,
        target_mode,
    )?;
    let mut output = replace_model(source, model, &generated)?;
    let name = fresh_claim_name(&output, &synthesis.name.name);
    let goal_text = match goal {
        HybridPlanGoal::FinalMode { mode: _, equal } => {
            let expected = if *equal { 1 } else { 0 };
            format!("{goal_flag} = {expected}")
        }
        HybridPlanGoal::Continuous(_) => {
            let expression = source_expression(source, &synthesis.satisfies)?;
            let prefix = format!("{}.final.", synthesis.name.name);
            expression.replace(&prefix, "h.")
        }
    };
    let time = rational_text(&horizon);
    output.push_str(&format!(
        "\ntemporal {name} using {} over (h: {}) clock \"model-time\" on origin {{ eventually [{time}, {time}] holds({goal_text}) }}\n",
        model.profile.alias, model.name.name
    ));
    Some(output)
}

fn render_model(
    source: &str,
    model: &HybridForm,
    schedule: &[ScheduledTransition],
    clock: &str,
    stage: &str,
    goal_flag: &str,
    target_mode: Option<usize>,
) -> Option<String> {
    let mut output = format!(
        "hybrid {} using {} {{\n",
        model.name.name, model.profile.alias
    );
    let initials = initial_entries(source, model)?;
    output.push_str("  initial {\n");
    for (mode_index, condition) in initials {
        let marker = usize::from(target_mode == Some(mode_index));
        output.push_str(&format!(
            "    mode {} when {{ ({condition}) and {clock} = 0 and {stage} = 0 and {goal_flag} = {marker} }};\n",
            model.modes[mode_index].name.name
        ));
    }
    output.push_str("  }\n");
    for (mode_position, mode) in model.modes.iter().enumerate() {
        let original_invariant = source_expression(source, &mode.invariant)?;
        let cases = schedule
            .iter()
            .enumerate()
            .filter(|(_, step)| step.source_mode == mode_position)
            .map(|(position, step)| {
                format!(
                    "({stage} = {position} implies {clock} <= {})",
                    rational_text(&step.dwell)
                )
            })
            .collect::<Vec<_>>();
        let stage_bounds = if cases.is_empty() {
            format!("{stage} <= {} and {clock} >= 0", schedule.len())
        } else {
            format!(
                "{stage} <= {} and {clock} >= 0 and {}",
                schedule.len(),
                cases.join(" and ")
            )
        };
        output.push_str(&format!(
            "  mode {} invariant {{ ({original_invariant}) and ({stage_bounds}) }} flow {{\n",
            mode.name.name
        ));
        for equation in &mode.equations {
            output.push_str(&format!("    {}\n", source_slice(source, equation.span)?));
        }
        output.push_str(&format!(
            "    {clock}' = 1; {stage}' = 0; {goal_flag}' = 0;\n  }}\n"
        ));
        for (position, step) in schedule
            .iter()
            .enumerate()
            .filter(|(_, step)| step.source_mode == mode_position)
        {
            let transition = mode.transitions.get(step.transition)?;
            let guard = source_expression(source, &transition.guard)?;
            let reset = source_expression(source, &transition.reset)?;
            output.push_str(&format!(
                "  transition to {} when {{ ({guard}) and {stage} = {position} and {clock} = {} }} reset {{ ({reset}) and {clock} = 0 and {stage} = {} and {goal_flag} = {} }};\n",
                transition.target.name,
                rational_text(&step.dwell),
                position + 1,
                usize::from(target_mode == Some(mode_index(model, &transition.target.name)?))
            ));
        }
    }
    output.push_str("}\n");
    Some(output)
}

fn initial_modes(model: &HybridForm) -> Option<Vec<usize>> {
    match &model.initial {
        Some(initial) => initial
            .entries
            .iter()
            .map(|entry| mode_index(model, &entry.mode.name))
            .collect(),
        None if model.modes.is_empty() => None,
        None => Some(vec![0]),
    }
}

fn initial_entries<'a>(source: &'a str, model: &'a HybridForm) -> Option<Vec<(usize, &'a str)>> {
    match &model.initial {
        Some(initial) => initial
            .entries
            .iter()
            .map(|entry| {
                Some((
                    mode_index(model, &entry.mode.name)?,
                    source_expression(source, &entry.condition)?,
                ))
            })
            .collect(),
        None if model.modes.is_empty() => None,
        None => Some(vec![(0, "true")]),
    }
}

fn mode_index(model: &HybridForm, name: &str) -> Option<usize> {
    model.modes.iter().position(|mode| mode.name.name == name)
}

fn fresh_names(source: &str) -> (String, String, String) {
    for suffix in 0_u64.. {
        let clock = format!("FslPlanClock{suffix}");
        let stage = format!("FslPlanStage{suffix}");
        let goal = format!("FslPlanGoal{suffix}");
        if !source.contains(&clock) && !source.contains(&stage) && !source.contains(&goal) {
            return (clock, stage, goal);
        }
    }
    unreachable!("a fresh generated identifier exists")
}

fn fresh_claim_name(source: &str, synthesis_name: &str) -> String {
    for suffix in 0_u64.. {
        let name = format!("FslPlanClaim{suffix}");
        if name != synthesis_name && !source.contains(&name) {
            return name;
        }
    }
    unreachable!("a fresh generated declaration name exists")
}

fn rational_text(value: &Rational) -> String {
    if value.denominator().to_string() == "1" {
        value.numerator().to_string()
    } else {
        format!("{}/{}", value.numerator(), value.denominator())
    }
}

fn source_expression<'a>(source: &'a str, expression: &ExpressionForm) -> Option<&'a str> {
    let span = expression.spans.span(expression.spans.root())?;
    source.get(span.start..span.end)
}

fn source_slice(source: &str, span: fsl_foundation::Span) -> Option<&str> {
    source.get(span.start..span.end)
}

fn replace_model(source: &str, model: &HybridForm, generated: &str) -> Option<String> {
    let span = model.span;
    let mut output = String::with_capacity(source.len().saturating_add(generated.len()));
    output.push_str(source.get(..span.start)?);
    output.push_str(generated);
    output.push_str(source.get(span.end..)?);
    Some(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_forms::DeclarationForm;
    use fsl_foundation::SourceIdentity;

    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile p = \"filament.temporal.infinite-trace/v1\";\n\
        hybrid Tank using p {\n\
          initial { mode Fill when { h = 0 }; }\n\
          mode Fill invariant { h <= 10 } flow { h' = 1; }\n\
            transition to Drain when { h >= 8 } reset { h = h };\n\
          mode Drain invariant { h >= 0 } flow { h' = -2; }\n\
        }\n\
        type Lengths = Int[0, 1];\n\
        synthesis Reach using p grammar Tank domain Lengths satisfies { Reach.final.mode = Tank::Mode::Drain };\n";

    #[trace("FSpec-TC-1966", "FSpec-FR-819-AC-1")]
    #[test]
    fn candidate_model_keeps_authored_dynamics_and_exact_delay() {
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("agent-ix", "test:hybrid-plan-source"),
            "program.native",
            SOURCE.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .expect("the hybrid source parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the source forms");
        let model = unit
            .forms()
            .iter()
            .find_map(|form| match form.form() {
                DeclarationForm::Hybrid(model) => Some(model.as_ref()),
                _ => None,
            })
            .expect("the source declares a hybrid model");
        let synthesis = unit
            .forms()
            .iter()
            .find_map(|form| match form.form() {
                DeclarationForm::Synthesis(synthesis) => Some(synthesis.as_ref()),
                _ => None,
            })
            .expect("the source declares the hybrid plan");
        let generated_text = candidate_source(
            SOURCE,
            model,
            synthesis,
            &[ScheduledTransition {
                source_mode: 0,
                transition: 0,
                dwell: Rational::from_integer(Integer::from(8_i64)),
            }],
            &HybridPlanGoal::FinalMode {
                mode: fsl_semantics::check::ModeIndex::new(1),
                equal: true,
            },
        )
        .expect("the generated schedule is well formed");
        let generated = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("agent-ix", "test:hybrid-plan-generated"),
            "generated.native",
            generated_text.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .expect("the scheduled source parses");
        assert!(
            generated.is_admissible(),
            "{:?}\n--- generated source ---\n{}",
            generated.diagnostics(),
            generated_text
        );
        let generated = fsl_forms::build_unit(&generated).expect("S2 reads the scheduled source");
        assert!(generated.forms().iter().any(|form| {
            matches!(form.form(), DeclarationForm::Temporal(temporal) if temporal.name.name == "FslPlanClaim0")
        }));
        assert!(generated_text.contains("FslPlanClock0' = 1"));
        assert!(generated_text.contains("FslPlanStage0 = 1"));
        assert!(generated_text.contains("h' = 1"));
    }
}
