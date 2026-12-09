// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked hybrid-plan derivation and source-preserving rendering adapters.

use filament_exact::{Integer, Rational};
use fsl_forms::{BinaryOperator, ExprNode, ExpressionForm, HybridForm};
use fsl_semantics::check::HybridPlanGoal;
use ix_trace_rs::implements;

/// Why preparation could not produce an exact one-step hybrid candidate.
pub use fsl_hybrid_reference::ScheduleFailure;

/// Derive a checked one-step candidate through the hybrid reference provider.
#[implements("FR-1021-AC-3", "FR-1021-AC-4", "FR-276-AC-7")]
pub fn one_step_schedule(
    graph: &fsl_semantics::CheckedGraph,
    model: &fsl_semantics::check::CheckedHybridModel,
    goal: fsl_semantics::check::ModeIndex,
    grid: &Rational,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::HybridPlanSchedule, ScheduleFailure> {
    fsl_hybrid_reference::one_step_schedule(graph, model, goal, grid, cancel)
}

/// Derive the target mode and equality direction of a checked final-mode goal.
#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
pub fn goal_mode(goal: &HybridPlanGoal) -> Option<(usize, bool)> {
    match goal {
        HybridPlanGoal::FinalMode { mode, equal } => Some((mode.get(), *equal)),
        HybridPlanGoal::Continuous(_) => None,
    }
}

/// Check whether a mode satisfies the checked final-mode goal.
#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
pub fn goal_matches(target: Option<(usize, bool)>, mode: usize) -> bool {
    target.is_some_and(|(target_mode, equal)| (target_mode == mode) == equal)
}

/// Derive a finite dwell horizon from a single transition and exact checked
/// initial value, rate, and invariant bound.
#[implements("FSpec-FR-819-AC-1")]
pub fn path_dwell_horizon(
    source: &str,
    model: &HybridForm,
    initial_mode: usize,
    path: &[(usize, usize)],
) -> Option<Rational> {
    let [only_step] = path else {
        return None;
    };
    if only_step.0 != initial_mode {
        return None;
    }
    let entries = initial_entries(source, model)?;
    if entries.len() != 1 || entries[0].0 != initial_mode {
        return None;
    }
    let mode = model.modes.get(initial_mode)?;
    for equation in &mode.equations {
        let variable = equation.variable.name.as_str();
        let initial = model.initial.as_ref()?.entries.first()?;
        let start = equality_value(&initial.condition, variable)?;
        let rate = exact_literal(&equation.rate)?;
        let zero = Rational::from_integer(Integer::zero());
        if rate == zero {
            continue;
        }
        let bound = invariant_bound(&mode.invariant, variable, rate > zero)?;
        let duration = if rate > zero {
            bound.sub(&start).div(&rate)?
        } else {
            start.sub(&bound).div(&rate.neg())?
        };
        if duration >= zero {
            return Some(duration);
        }
    }
    None
}

/// Resolve the checked initial conditions to their source model mode names.
#[implements("FSpec-FR-819-AC-1")]
pub fn initial_entries<'a>(
    source: &'a str,
    model: &'a HybridForm,
) -> Option<Vec<(usize, &'a str)>> {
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

/// Resolve a checked hybrid mode name to its stable model position.
#[implements("FSpec-FR-819-AC-1")]
pub fn mode_index(model: &HybridForm, name: &str) -> Option<usize> {
    model.modes.iter().position(|mode| mode.name.name == name)
}

fn equality_value(expression: &ExpressionForm, variable: &str) -> Option<Rational> {
    fn find(root: fsl_forms::ExprRef<'_>, variable: &str) -> Option<Rational> {
        let ExprNode::Binary {
            operator,
            left,
            right,
        } = root.node()
        else {
            return None;
        };
        if *operator == BinaryOperator::And {
            return find(root.at(*left), variable).or_else(|| find(root.at(*right), variable));
        }
        if *operator != BinaryOperator::Equal {
            return None;
        }
        if expression_name(root.at(*left)) == Some(variable) {
            return exact_literal_ref(root.at(*right));
        }
        if expression_name(root.at(*right)) == Some(variable) {
            return exact_literal_ref(root.at(*left));
        }
        None
    }
    find(expression.expression.root(), variable)
}

fn invariant_bound(expression: &ExpressionForm, variable: &str, upper: bool) -> Option<Rational> {
    fn find(root: fsl_forms::ExprRef<'_>, variable: &str, upper: bool) -> Option<Rational> {
        let ExprNode::Binary {
            operator,
            left,
            right,
        } = root.node()
        else {
            return None;
        };
        if *operator == BinaryOperator::And {
            return find(root.at(*left), variable, upper)
                .or_else(|| find(root.at(*right), variable, upper));
        }
        let accepted = if upper {
            matches!(operator, BinaryOperator::Less | BinaryOperator::LessOrEqual)
        } else {
            matches!(
                operator,
                BinaryOperator::Greater | BinaryOperator::GreaterOrEqual
            )
        };
        if !accepted {
            return None;
        }
        if expression_name(root.at(*left)) == Some(variable) {
            return exact_literal_ref(root.at(*right));
        }
        None
    }
    find(expression.expression.root(), variable, upper)
}

fn exact_literal(expression: &ExpressionForm) -> Option<Rational> {
    exact_literal_ref(expression.expression.root())
}

fn exact_literal_ref(expression: fsl_forms::ExprRef<'_>) -> Option<Rational> {
    match expression.node() {
        ExprNode::Integer(value) => Some(Rational::from_integer(value.clone())),
        ExprNode::Rational(numerator, denominator) => {
            Rational::new(numerator.clone(), denominator.clone()).ok()
        }
        ExprNode::Negate(inner) => Some(exact_literal_ref(expression.at(*inner))?.neg()),
        _ => None,
    }
}

fn expression_name(expression: fsl_forms::ExprRef<'_>) -> Option<&str> {
    match expression.node() {
        ExprNode::Name(name) => Some(name.name.as_str()),
        _ => None,
    }
}

/// Produce a collision-free sequence of generated hybrid identifiers.
#[implements("FSpec-FR-819-AC-1")]
pub fn fresh_names(source: &str) -> (String, String, String, String, String) {
    for suffix in 0_u64.. {
        let names = (
            format!("fslPlanClock{suffix}"),
            format!("fslPlanElapsed{suffix}"),
            format!("fslPlanStep{suffix}"),
            format!("fslPlanGoal{suffix}"),
            format!("FslPlanCandidate{suffix}"),
        );
        if [&names.0, &names.1, &names.2, &names.3, &names.4]
            .into_iter()
            .all(|name| !source.contains(name))
        {
            return names;
        }
    }
    unreachable!("a fresh generated identifier set exists")
}

/// Produce a collision-free temporal claim name.
#[implements("FSpec-FR-819-AC-1")]
pub fn fresh_claim_name(source: &str, synthesis_name: &str) -> String {
    for suffix in 0_u64.. {
        let name = format!("FslPlanClaim{suffix}");
        if name != synthesis_name && !source.contains(&name) {
            return name;
        }
    }
    unreachable!("a fresh generated identifier exists")
}

/// Render an exact rational as a canonical source literal.
#[implements("FSpec-FR-819-AC-1")]
pub fn rational_text(value: &Rational) -> String {
    if value.denominator().to_string() == "1" {
        value.numerator().to_string()
    } else {
        format!("rational({}, {})", value.numerator(), value.denominator())
    }
}

/// Render a rational as the temporal interval bound used by generated plans.
#[implements("FSpec-FR-819-AC-1")]
pub fn temporal_interval_bounds(value: &Rational) -> String {
    if value.denominator().to_string() == "1" {
        format!("0, {}", rational_text(value))
    } else {
        format!("rational(0, 1) s, {} s", rational_text(value))
    }
}

/// Return the source text corresponding to a checked expression.
#[implements("FSpec-FR-819-AC-1")]
pub fn source_expression<'a>(source: &'a str, expression: &ExpressionForm) -> Option<&'a str> {
    let span = expression.spans.span(expression.spans.root())?;
    source.get(span.start..span.end)
}

/// Return the source text corresponding to a checked source span.
#[implements("FSpec-FR-819-AC-1")]
pub fn source_slice(source: &str, span: fsl_foundation::Span) -> Option<&str> {
    source.get(span.start..span.end)
}

/// Replace the checked model span with generated source while retaining both
/// surrounding source sections.
#[implements("FSpec-FR-819-AC-1")]
pub fn replace_model(source: &str, model: &HybridForm, generated: &str) -> Option<String> {
    let span = model.span;
    let mut output = String::with_capacity(source.len().saturating_add(generated.len()));
    output.push_str(source.get(..span.start)?);
    output.push_str(generated);
    output.push_str(source.get(span.end..)?);
    Some(output)
}

/// Enumerate positive dwell vectors in stable lexicographic order.
pub struct DwellVectors {
    values: Vec<u64>,
    total: u64,
    empty_pending: bool,
    done: bool,
}

impl DwellVectors {
    /// Start enumerating positive vectors of `length` summing to `total`.
    #[implements("FR-1011-AC-1")]
    pub fn new(length: usize, total: u64) -> Self {
        if length == 0 {
            return Self {
                values: Vec::new(),
                total,
                empty_pending: total == 0,
                done: total != 0,
            };
        }
        let length_u64 = u64::try_from(length).unwrap_or(u64::MAX);
        if total < length_u64 {
            return Self {
                values: Vec::new(),
                total,
                empty_pending: false,
                done: true,
            };
        }
        let mut values = vec![1; length];
        values[length - 1] = total - (length_u64 - 1);
        Self {
            values,
            total,
            empty_pending: false,
            done: false,
        }
    }

    /// Whether one or more vectors remain to be read.
    #[implements("FR-1011-AC-1")]
    pub fn has_next(&self) -> bool {
        self.empty_pending || !self.done
    }

    fn advance(&mut self) -> bool {
        let length = self.values.len();
        for index in (0..length.saturating_sub(1)).rev() {
            let prefix = self.values[..index].iter().copied().sum::<u64>();
            let remaining_slots = u64::try_from(length - index - 1).unwrap_or(u64::MAX);
            let maximum = self.total - prefix - remaining_slots;
            if self.values[index] < maximum {
                self.values[index] += 1;
                let remaining = self.total - self.values[..=index].iter().copied().sum::<u64>();
                self.values[index + 1..].fill(1);
                let last = self.values.len() - 1;
                self.values[last] = remaining - (remaining_slots - 1);
                return true;
            }
        }
        false
    }
}

impl Iterator for DwellVectors {
    type Item = Vec<u64>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.empty_pending {
            self.empty_pending = false;
            self.done = true;
            return Some(Vec::new());
        }
        if self.done {
            return None;
        }
        let current = self.values.clone();
        self.done = !self.advance();
        Some(current)
    }
}

#[cfg(test)]
mod tests {
    use super::DwellVectors;
    use ix_trace_rs::trace;

    #[trace("FR-1011-AC-1", "FSpec-FR-819-AC-1")]
    #[test]
    fn dwell_vectors_are_lazy_and_keep_canonical_composition_order() {
        assert_eq!(
            DwellVectors::new(2, 4).collect::<Vec<_>>(),
            vec![vec![1, 3], vec![2, 2], vec![3, 1]]
        );
        assert_eq!(DwellVectors::new(2, 1).next(), None);
        assert_eq!(
            DwellVectors::new(0, 0).collect::<Vec<_>>(),
            vec![Vec::<u64>::new()]
        );
    }
}
