// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-819: the checked source identity and terminal goal of a hybrid
//! plan synthesis. Hybrid real variables stay in the hybrid term language;
//! they are not assigned finite `ValueType::Rational` domains.

use filament_exact::{IntegerInterval, Stop};
use fsl_forms::{BinaryOperator, ExprId, ExprNode, Expression, HybridForm, SynthesisForm};
use ix_trace_rs::implements;

use super::exact_ops::Exact;
use super::hybrid::{
    CheckedHybridModel, HybridDeclaration, HybridModelIndex, HybridTerm, ModeIndex,
};
use super::refusal::{CheckingLimitKind, CheckingStage, StageLimitCause};
use super::{CheckCause, Scope, SemanticCheckRefusal};

/// A checked terminal condition for a hybrid plan.
#[derive(Debug, Eq, PartialEq)]
pub enum HybridPlanGoal {
    /// The scheduled path ends in this declared mode.
    FinalMode {
        /// The target mode's position in its checked declaration.
        mode: ModeIndex,
        /// Whether the authored predicate requires equality or inequality.
        equal: bool,
    },
    /// A Boolean hybrid-term expression over the plan's terminal continuous
    /// variables.
    Continuous(HybridTerm),
}

/// A source synthesis whose grammar names a checked hybrid declaration.
#[derive(Debug, Eq, PartialEq)]
pub struct CheckedHybridSynthesis {
    source_index: usize,
    form: SynthesisForm,
    model_form: HybridForm,
    source_reference: Option<fsl_foundation::source::provenance::RawSourceRef>,
    model: HybridModelIndex,
    lengths: IntegerInterval,
    goal: HybridPlanGoal,
}

impl CheckedHybridSynthesis {
    /// The authored synthesis name.
    pub fn name(&self) -> &str {
        &self.form.name.name
    }

    /// The source-order position used for diagnostics and package metadata.
    pub fn source_index(&self) -> usize {
        self.source_index
    }

    /// The complete authored declaration span.
    pub fn span(&self) -> fsl_foundation::Span {
        self.form.span
    }

    /// The declared hybrid model's index in the checked graph.
    pub fn model(&self) -> HybridModelIndex {
        self.model
    }

    /// The finite, nonnegative plan-length interval.
    pub fn lengths(&self) -> &IntegerInterval {
        &self.lengths
    }

    /// The checked terminal goal.
    pub fn goal(&self) -> &HybridPlanGoal {
        &self.goal
    }

    /// The original S2 form, retained for source spans and generated-item
    /// diagnostics.
    pub fn form(&self) -> &SynthesisForm {
        &self.form
    }

    /// The original hybrid declaration form, retained to derive a scheduled
    /// model from the same authored source expressions.
    pub fn model_form(&self) -> &HybridForm {
        &self.model_form
    }

    /// The source that owns the plan declaration, when the package retained
    /// its source provenance.
    pub fn source_reference(&self) -> Option<&fsl_foundation::source::provenance::RawSourceRef> {
        self.source_reference.as_ref()
    }
}

/// Check synthesis declarations whose grammar names a checked hybrid model.
///
/// This runs after the ordinary hybrid-model checker, so the plan binds to
/// its accepted mode and variable identities without moving the package's S3
/// stage order.
#[implements("FSpec-FR-819-AC-1")]
pub(crate) fn check_forms(
    forms: &[SynthesisForm],
    inputs: &SynthesisInputs<'_>,
    nodes_used: &mut u64,
) -> Result<Vec<CheckedHybridSynthesis>, Vec<SemanticCheckRefusal>> {
    let SynthesisInputs {
        declarations,
        models,
        index,
        scope,
        source_owners,
        node_limit,
        exact,
    } = inputs;
    let mut checked = Vec::new();
    for (source_index, form) in forms.iter().enumerate() {
        let Some(declaration) = declarations
            .iter()
            .find(|declaration| declaration.form.name.name == form.grammar.name)
        else {
            continue;
        };
        let Some(model_index) = index.get(&declaration.form.name.name).copied() else {
            // The model's own refusal is already part of S3's result.
            continue;
        };
        let Some(model) = models.get(model_index.get()) else {
            return Err(vec![internal_refusal(
                source_index,
                form,
                "hybrid-plan-model-index",
            )]);
        };
        let location = super::lowering::synthesis_location(source_index, &form.name.name);
        if form.profile.alias != declaration.form.profile.alias {
            return Err(vec![SemanticCheckRefusal {
                location,
                cause: Box::new(CheckCause::PlanUnsupported {
                    form: "hybrid plan and hybrid model must select the same profile".to_owned(),
                    span: form.profile.span,
                }),
            }]);
        }
        let unit = source_owners.get(&form.name.name);
        let [domain] = scope.named_types(unit, &form.domain.name) else {
            return Err(vec![SemanticCheckRefusal {
                location,
                cause: Box::new(CheckCause::MissingQualifiedName(form.domain.clone())),
            }]);
        };
        let filament_exact::ValueType::Int(lengths) = domain else {
            return Err(vec![SemanticCheckRefusal::ill_typed(
                &location,
                filament_exact::IllTypedCause::TypeMismatch,
            )]);
        };
        if lengths.lower().is_negative() {
            return Err(vec![SemanticCheckRefusal::ill_typed(
                &location,
                filament_exact::IllTypedCause::TypeMismatch,
            )]);
        }
        let goal = check_goal(&form.satisfies, &form.name.name, model, *exact)
            .map_err(|stop| vec![super::stage_exec::stop_refusal(&location, &stop)])?;
        let goal = goal.ok_or_else(|| {
            vec![SemanticCheckRefusal {
                location: super::lowering::synthesis_satisfies_location(
                    source_index,
                    &form.name.name,
                ),
                cause: Box::new(CheckCause::PlanUnsupported {
                    form: "hybrid plan goal must compare the final mode or terminal continuous variables".to_owned(),
                    span: form.satisfies_span,
                }),
            }]
        })?;
        let goal_nodes = goal_node_count(&goal);
        let reached = u128::from(*nodes_used) + u128::from(goal_nodes);
        if reached > u128::from(*node_limit) {
            return Err(vec![SemanticCheckRefusal {
                location: super::lowering::synthesis_satisfies_location(
                    source_index,
                    &form.name.name,
                ),
                cause: Box::new(CheckCause::ResourceExhausted(Box::new(StageLimitCause {
                    stage: CheckingStage::Typing,
                    kind: CheckingLimitKind::Nodes,
                    limit: *node_limit,
                    actual: reached,
                    region: None,
                }))),
            }]);
        }
        *nodes_used = u64::try_from(reached).unwrap_or(u64::MAX);
        checked.push(CheckedHybridSynthesis {
            source_index,
            form: form.clone(),
            model_form: declaration.form.clone(),
            source_reference: unit.cloned(),
            model: model_index,
            lengths: lengths
                .checked_copy(exact.bounds(), exact.storage())
                .map_err(|stop| vec![super::stage_exec::stop_refusal(&location, &stop)])?,
            goal,
        });
    }
    Ok(checked)
}

/// Shared inputs for checking hybrid synthesis forms against checked models.
pub(crate) struct SynthesisInputs<'a> {
    pub(crate) declarations: &'a [HybridDeclaration],
    pub(crate) models: &'a [CheckedHybridModel],
    pub(crate) index: &'a std::collections::BTreeMap<String, HybridModelIndex>,
    pub(crate) scope: &'a Scope,
    pub(crate) source_owners:
        &'a std::collections::BTreeMap<String, fsl_foundation::source::provenance::RawSourceRef>,
    pub(crate) node_limit: u64,
    /// The bounds and storage the plan length and goal constants are copied
    /// and built under.
    pub(crate) exact: Exact<'a>,
}

#[implements("FSpec-FR-819-AC-1")]
fn goal_node_count(goal: &HybridPlanGoal) -> u64 {
    match goal {
        HybridPlanGoal::FinalMode { .. } => 1,
        HybridPlanGoal::Continuous(term) => {
            let mut count = 0_u64;
            let mut pending = vec![term];
            while let Some(term) = pending.pop() {
                count = count.saturating_add(1);
                match term {
                    HybridTerm::Variable(_)
                    | HybridTerm::ActivationVariable(_)
                    | HybridTerm::Capture(_)
                    | HybridTerm::Constant(_)
                    | HybridTerm::Boolean(_) => {}
                    HybridTerm::Negate(child) | HybridTerm::Not(child) => pending.push(child),
                    HybridTerm::Arithmetic(_, left, right)
                    | HybridTerm::Compare(_, left, right)
                    | HybridTerm::Logic(_, left, right) => {
                        pending.push(right);
                        pending.push(left);
                    }
                    HybridTerm::Conditional(condition, yes, no) => {
                        pending.push(no);
                        pending.push(yes);
                        pending.push(condition);
                    }
                    HybridTerm::Call(_, arguments) => pending.extend(arguments),
                }
            }
            count
        }
    }
}

/// Check the terminal goal shapes supported by this source plan adapter;
/// `None` for an unsupported shape. Constants are built under `exact`.
#[implements("FSpec-FR-819-AC-1")]
fn check_goal(
    form: &fsl_forms::ExpressionForm,
    candidate: &str,
    model: &CheckedHybridModel,
    exact: Exact<'_>,
) -> Result<Option<HybridPlanGoal>, Stop> {
    let expression = &form.expression;
    let root = expression.root_id();
    let ExprNode::Binary {
        operator,
        left,
        right,
    } = expression.at(root).node()
    else {
        return Ok(None);
    };
    let continuous = || -> Result<Option<HybridPlanGoal>, Stop> {
        Ok(continuous_goal(
            expression, *left, *right, *operator, candidate, model, exact,
        )?
        .map(HybridPlanGoal::Continuous))
    };
    let equal = match operator {
        BinaryOperator::Equal => true,
        BinaryOperator::NotEqual => false,
        _ => return continuous(),
    };
    if let Some(mode) = mode_goal(expression, *left, *right, candidate, model) {
        return Ok(Some(HybridPlanGoal::FinalMode { mode, equal }));
    }
    if let Some(mode) = mode_goal(expression, *right, *left, candidate, model) {
        return Ok(Some(HybridPlanGoal::FinalMode { mode, equal }));
    }
    continuous()
}

#[implements("FSpec-FR-819-AC-1")]
fn mode_goal(
    expression: &Expression,
    state: ExprId,
    member: ExprId,
    candidate: &str,
    model: &CheckedHybridModel,
) -> Option<ModeIndex> {
    let state = field_path(expression, state)?;
    if state.as_slice() != [candidate, "final", "mode"] {
        return None;
    }
    let member = expression.at(member).node();
    let ExprNode::Name(member) = member else {
        return None;
    };
    let mut segments = member.name.split("::");
    if segments.next()? != model.name.as_str() || segments.next()? != "Mode" {
        return None;
    }
    let mode_name = segments.next()?;
    if segments.next().is_some() {
        return None;
    }
    model
        .modes
        .iter()
        .position(|mode| mode.name.as_str() == mode_name)
        .map(ModeIndex::new)
}

#[implements("FSpec-FR-819-AC-1")]
fn continuous_goal(
    expression: &Expression,
    left: ExprId,
    right: ExprId,
    operator: BinaryOperator,
    candidate: &str,
    model: &CheckedHybridModel,
    exact: Exact<'_>,
) -> Result<Option<HybridTerm>, Stop> {
    let operator = match operator {
        BinaryOperator::Equal => super::hybrid::CompareOp::Eq,
        BinaryOperator::NotEqual => super::hybrid::CompareOp::Ne,
        BinaryOperator::Less => super::hybrid::CompareOp::Lt,
        BinaryOperator::LessOrEqual => super::hybrid::CompareOp::Le,
        BinaryOperator::Greater => super::hybrid::CompareOp::Gt,
        BinaryOperator::GreaterOrEqual => super::hybrid::CompareOp::Ge,
        _ => return Ok(None),
    };
    let Some(left) = real_term(expression, left, candidate, model, exact)? else {
        return Ok(None);
    };
    let Some(right) = real_term(expression, right, candidate, model, exact)? else {
        return Ok(None);
    };
    Ok(Some(HybridTerm::Compare(
        operator,
        Box::new(left),
        Box::new(right),
    )))
}

/// The real term `id` denotes, `None` for an unsupported shape; a constant
/// is built under `exact`.
#[implements("FSpec-FR-819-AC-1")]
fn real_term(
    expression: &Expression,
    id: ExprId,
    candidate: &str,
    model: &CheckedHybridModel,
    exact: Exact<'_>,
) -> Result<Option<HybridTerm>, Stop> {
    let term = |id| real_term(expression, id, candidate, model, exact);
    Ok(match expression.at(id).node() {
        ExprNode::Integer(value) => {
            let value = value.to_integer(exact.bounds(), exact.storage())?;
            Some(HybridTerm::Constant(exact.of_integer(&value)?))
        }
        ExprNode::Rational(numerator, denominator) => {
            let numerator = numerator.to_integer(exact.bounds(), exact.storage())?;
            let denominator = denominator.to_integer(exact.bounds(), exact.storage())?;
            if denominator.is_zero() {
                None
            } else {
                Some(HybridTerm::Constant(exact.ratio(&numerator, &denominator)?))
            }
        }
        ExprNode::Field { .. } => {
            let Some(path) = field_path(expression, id) else {
                return Ok(None);
            };
            let [name, final_state, variable] = path.as_slice() else {
                return Ok(None);
            };
            if *name != candidate || *final_state != "final" {
                return Ok(None);
            }
            model
                .variables
                .iter()
                .position(|declared| declared.name.as_str() == *variable)
                .map(|index| HybridTerm::Variable(super::hybrid::VariableIndex::new(index)))
        }
        ExprNode::Negate(operand) => {
            term(*operand)?.map(|operand| HybridTerm::Negate(Box::new(operand)))
        }
        ExprNode::Binary {
            operator,
            left,
            right,
        } => {
            let operator = match operator {
                BinaryOperator::Add => super::hybrid::ArithmeticOp::Add,
                BinaryOperator::Subtract => super::hybrid::ArithmeticOp::Sub,
                BinaryOperator::Multiply => super::hybrid::ArithmeticOp::Mul,
                BinaryOperator::Divide => super::hybrid::ArithmeticOp::Div,
                _ => return Ok(None),
            };
            let (Some(left), Some(right)) = (term(*left)?, term(*right)?) else {
                return Ok(None);
            };
            Some(HybridTerm::Arithmetic(
                operator,
                Box::new(left),
                Box::new(right),
            ))
        }
        _ => None,
    })
}

#[implements("FSpec-FR-819-AC-1")]
fn field_path(expression: &Expression, mut id: ExprId) -> Option<Vec<&str>> {
    let mut fields = Vec::new();
    loop {
        match expression.at(id).node() {
            ExprNode::Field { operand, field, .. } => {
                fields.push(field.as_str());
                id = *operand;
            }
            ExprNode::Name(name) => {
                fields.push(name.name.as_str());
                fields.reverse();
                return Some(fields);
            }
            _ => return None,
        }
    }
}

fn internal_refusal(
    source_index: usize,
    form: &SynthesisForm,
    fault: &'static str,
) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: super::lowering::synthesis_location(source_index, &form.name.name),
        cause: Box::new(CheckCause::InternalFault(Box::new(
            super::refusal::KeyFault::StageFault(
                filament_semantic_value::catalog::InternalFault::new("S3", fault),
            ),
        ))),
    }
}
