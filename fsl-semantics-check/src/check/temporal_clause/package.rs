// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: the package route's temporal clause records (FR-400).
//!
//! A checked package carries a clause as `PackageClauseForm`; these free
//! functions rebuild the provider's `CheckedTemporalClause` from it as S3
//! builds it from source, with the FSL-only facts beside it.

use super::*;
use filament_checked::construct;
use filament_checked::model::temporal::ModelTimeBinding;

/// Rebuild the shared package formula arena without retaining source bodies,
/// its intervals copied under `exact`.
pub(crate) fn package_formula(
    formula: &[PackageFormulaNode],
    exact: Exact<'_>,
) -> Result<(CheckedFormula, Vec<CheckedOperator>), PackageClauseRefusal> {
    package_formula_with_provision(formula, &mut UnmeteredFormula { exact })
}

/// The span of each `holds` and aggregate atom of a package formula, by
/// arena index.
pub(crate) fn package_atom_spans(formula: &[PackageFormulaNode]) -> BTreeMap<usize, Span> {
    formula
        .iter()
        .enumerate()
        .filter_map(|(position, node)| match node {
            PackageFormulaNode::Holds { span } | PackageFormulaNode::Aggregate { span, .. } => {
                Some((position, *span))
            }
            _ => None,
        })
        .collect()
}

#[implements("FR-531-AC-76")]
pub(super) fn package_formula_with_provision<P: FormulaProvision>(
    formula: &[PackageFormulaNode],
    provision: &mut P,
) -> Result<(CheckedFormula, Vec<CheckedOperator>), P::Error> {
    // Preserve an earlier denial even for an empty formula, before reserving.
    provision.work(None)?;
    let mut nodes = Vec::new();
    provision.room(&mut nodes, formula.len(), None)?;
    let mut operators = Vec::new();
    for (index, node) in formula.iter().enumerate() {
        provision.work(Some(index))?;
        let id = |operand: &usize| FormulaNodeId::from_arena_index(*operand);
        let (checked, operator) = match node {
            PackageFormulaNode::Constant(value) => (FormulaNode::Constant(*value), None),
            PackageFormulaNode::Holds { .. } => (FormulaNode::Holds, None),
            PackageFormulaNode::Aggregate { .. } => (FormulaNode::Aggregate, None),
            PackageFormulaNode::Not(only) => {
                (FormulaNode::Not(id(only)), Some(TemporalOperator::Not))
            }
            PackageFormulaNode::And(left, right) => (
                FormulaNode::And(id(left), id(right)),
                Some(TemporalOperator::And),
            ),
            PackageFormulaNode::Or(left, right) => (
                FormulaNode::Or(id(left), id(right)),
                Some(TemporalOperator::Or),
            ),
            PackageFormulaNode::Implies(left, right) => (
                FormulaNode::Implies(id(left), id(right)),
                Some(TemporalOperator::Implies),
            ),
            PackageFormulaNode::Unary {
                operator,
                interval,
                operand,
            } => (
                FormulaNode::Unary {
                    operator: *operator,
                    interval: provision.interval(interval.as_ref(), index)?,
                    operand: id(operand),
                },
                Some(match operator {
                    UnaryTemporal::Eventually => TemporalOperator::Eventually,
                    UnaryTemporal::Always => TemporalOperator::Always,
                    UnaryTemporal::Once => TemporalOperator::Once,
                    UnaryTemporal::Historically => TemporalOperator::Historically,
                }),
            ),
            PackageFormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => (
                FormulaNode::Binary {
                    operator: *operator,
                    interval: provision.interval(interval.as_ref(), index)?,
                    left: id(left),
                    right: id(right),
                },
                Some(match operator {
                    BinaryTemporal::Until => TemporalOperator::Until,
                    BinaryTemporal::Release => TemporalOperator::Release,
                    BinaryTemporal::Since => TemporalOperator::Since,
                    BinaryTemporal::Triggered => TemporalOperator::Triggered,
                }),
            ),
        };
        for operand in checked.operands() {
            provision.work(Some(index))?;
            if operand.index() <= index || operand.index() >= formula.len() {
                return Err(PackageClauseRefusal::Arena.into());
            }
        }
        if let Some(operator) = operator {
            provision.room(&mut operators, 1, Some(index))?;
            let interval = match &checked {
                FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } => {
                    provision.interval(interval.as_ref(), index)?
                }
                _ => None,
            };
            operators.push(CheckedOperator {
                node: TemporalNodeId::from_index(index),
                operator,
                written_interval: interval.is_some(),
                interval,
            });
        }
        nodes.push(checked);
    }
    if nodes.is_empty() {
        return Err(PackageClauseRefusal::Arena.into());
    }
    Ok((
        construct::checked_formula(nodes, FormulaNodeId::from_arena_index(0)),
        operators,
    ))
}

/// The `model-time` binding of the model `model`, whose time source is
/// `source`, in `unit` (FR-233).
pub fn model_time_binding(model: String, source: TimeSourceKind, unit: String) -> ModelTimeBinding {
    construct::model_time_binding(model, source, unit)
}

/// Rebuild a timed model clause using its admitted model-time binding.
/// Trace-run forms remain independent of the model's clock selection.
///
/// # Errors
/// Returns the ordinary package-form refusal for malformed facts, a
/// mismatched profile or clock, or an unavailable punctual source span, and
/// the stop of rebuilding the clause under `bounds` and `storage`.
#[implements("FR-234-AC-1", "FR-234-AC-3", "FR-940-AC-6", "FSpec-FR-322-AC-664")]
pub fn package_model_time_clause(
    form: PackageClauseForm,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    position_limit: u64,
    binding: ModelTimeBinding,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ClauseCheck, PackageClauseRefusal> {
    if form.profile != TemporalProfile::Timed {
        return Err(PackageClauseRefusal::Profile(form.profile));
    }
    if form.clock != timed::MODEL_TIME || !matches!(form.over.1, ValueType::Reference(_)) {
        return Err(PackageClauseRefusal::ClockBinding);
    }
    let mut first_punctual = None;
    for (position, node) in form.formula.iter().enumerate() {
        let interval = match node {
            PackageFormulaNode::Unary { interval, .. }
            | PackageFormulaNode::Binary { interval, .. } => interval.as_ref(),
            _ => None,
        };
        if matches!(interval, Some(CheckedInterval::Timed(interval)) if interval.is_punctual()) {
            let source = form
                .temporal_intervals
                .get(position)
                .and_then(Option::as_ref)
                .ok_or(PackageClauseRefusal::Shape)?;
            if first_punctual
                .as_ref()
                .is_none_or(|(ordinal, _)| source.source_ordinal() < *ordinal)
            {
                let (start, end) = source.region();
                let span = Span {
                    start: usize::try_from(start).map_err(|_| PackageClauseRefusal::Shape)?,
                    end: usize::try_from(end).map_err(|_| PackageClauseRefusal::Shape)?,
                };
                first_punctual = Some((source.source_ordinal(), span));
            }
        }
    }
    package_clause_over(
        form,
        types,
        position_limit,
        Some((binding, first_punctual.map(|(_, span)| span))),
        Exact::new(bounds, storage),
    )
}

/// FR-940: the model-check form of a temporal clause a checked package
/// carries, rebuilt from `form` as S3 builds it from source: the same
/// operators, formula, claim, property form and clock binding, so the
/// model checker reads an equal clause on both routes. `types` is the
/// package's type environment and `position_limit` S3's domain limit.
///
/// Untimed formulas retain their step intervals and bounded horizon.
/// Record-trace aggregate atoms retain their formula uses; their admitted
/// arguments are read by the existing package window evaluator.
///
/// # Errors
///
/// [`PackageClauseRefusal`] as above.
pub fn package_clause(
    form: PackageClauseForm,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    position_limit: u64,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ClauseCheck, PackageClauseRefusal> {
    if form.profile == TemporalProfile::Timed {
        return Err(PackageClauseRefusal::Profile(form.profile));
    }
    package_run_clause(form, types, position_limit, bounds, storage)
}

/// Rebuild a clause for reference evaluation over supplied traces.
/// Timed intervals are admitted here; lowering keeps its untimed restriction.
///
/// # Errors
///
/// Returns the same malformed-arena and domain refusals as [`package_clause`].
#[implements("FR-531-AC-76", "FR-212-AC-3")]
pub fn package_run_clause(
    form: PackageClauseForm,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    position_limit: u64,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ClauseCheck, PackageClauseRefusal> {
    package_clause_over(
        form,
        types,
        position_limit,
        None,
        Exact::new(bounds, storage),
    )
}

/// The clause of `form`; with `model_time`, the clause bound to a model's
/// time (its binding and the span of its first unadmitted punctual interval).
/// The clause is rebuilt under `exact`.
fn package_clause_over(
    form: PackageClauseForm,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    position_limit: u64,
    model_time: Option<(ModelTimeBinding, Option<Span>)>,
    exact: Exact<'_>,
) -> Result<ClauseCheck, PackageClauseRefusal> {
    let bounded = form.profile.is_bounded();
    check_package_fairness(form.profile, &form.fairness)?;
    let (formula, operators) = package_formula(&form.formula, exact)?;
    let atom_spans = package_atom_spans(&form.formula);
    let aggregates = form
        .formula
        .into_iter()
        .enumerate()
        .filter_map(|(position, node)| match node {
            PackageFormulaNode::Aggregate { aggregate, .. } => Some((position, *aggregate)),
            _ => None,
        })
        .collect();
    let observed_root = form.profile == TemporalProfile::EventPositionFalseExtension
        && matches!(form.activation, Activation::Origin)
        && form.captures.is_empty()
        && super::bare_always_holds(&formula).is_some();
    let horizon = (bounded && !observed_root)
        .then(|| package_horizon(formula.nodes()))
        .transpose()?;
    let mut roots: Vec<&ValueType> = vec![&form.over.1];
    roots.extend(form.trigger.iter().map(|(_, value_type)| value_type));
    roots.extend(form.captures.iter().map(|(_, value_type)| value_type));
    let parameter_domains = classify_domains(
        &roots,
        types,
        position_limit,
        exact.bounds(),
        exact.storage(),
    )
    .map_err(|failure| match failure {
        ClassifyFailure::Stopped(stop) => PackageClauseRefusal::Stopped(stop),
        failure => PackageClauseRefusal::Domains(failure),
    })?;
    let model_subject = matches!(form.over.1, ValueType::Reference(_));
    if model_subject
        && formula
            .nodes()
            .iter()
            .any(|node| matches!(node, FormulaNode::Aggregate))
    {
        return Err(PackageClauseRefusal::Shape);
    }
    let property_form = property_form(form.profile, model_subject, &formula);
    let mut clock_binding =
        clock_binding(&form.package_name, &form.clock, MODEL_STEPS, None, exact)
            .map_err(PackageClauseRefusal::Stopped)?;
    let profile_ref = DefinitionRef::new(
        crate::check::profile::CLAUSE_PROFILE_AUTHORITY,
        form.profile.identity(),
    )
    .map_err(|_| PackageClauseRefusal::Profile(form.profile))?;
    let mut punctual = None;
    let mut time_binding = None;
    if let Some((binding, first_punctual)) = model_time {
        let form_of =
            TimedPropertyForm::of(&formula, form.activation, exact.bounds(), exact.storage())
                .map_err(PackageClauseRefusal::Stopped)?;
        let has_punctual = operators.iter().any(|operator| {
            matches!(&operator.interval, Some(CheckedInterval::Timed(interval)) if interval.is_punctual())
        });
        if has_punctual && !matches!(form_of, TimedPropertyForm::BoundedWindow { .. }) {
            punctual = first_punctual;
        }
        clock_binding = self::clock_binding(
            clock_binding.package(),
            &form.clock,
            timed::MODEL_TIME,
            Some(binding.unit()),
            exact,
        )
        .map_err(PackageClauseRefusal::Stopped)?;
        time_binding = Some(binding);
    }
    let fairness_order = form
        .fairness_order
        .into_iter()
        .map(|member| match member {
            PackageFairnessMember::Operation(member) => CheckedFairnessMember::Operation(member),
            PackageFairnessMember::Protocol { member, source } => {
                CheckedFairnessMember::Protocol { member, source }
            }
        })
        .collect();
    let facts = TemporalClauseFacts {
        span: form.span,
        profile_ref,
        operators,
        formula_spans: Vec::new(),
        atom_spans,
        first_fairness_span: None,
        fairness_sources: Vec::new(),
        fairness_order,
        protocol_fairness_spans: form.protocol_fairness.iter().map(|(_, span)| *span).collect(),
        timed: time_binding.is_some(),
        time_binding,
        role_unit: None,
        punctual,
        window_nominal_nodes: BTreeMap::new(),
        capture_parameters: Vec::new(),
    };
    let claim = construct::temporal_claim(
        view::domain_kinds_to_provider(parameter_domains),
        !bounded,
        form.populations
            .iter()
            .filter(|domain| domain.maximum().is_none())
            .map(view::provider_population)
            .collect(),
        form.fairness.iter().map(FairnessConstraint::kind).collect(),
        model_subject,
    );
    let capture_site = capture_site(form.activation, form.captures.len());
    let clause = construct::checked_temporal_clause(
        form.name,
        form.profile,
        form.over,
        form.clock,
        clock_binding,
        horizon,
        formula,
        form.activation,
        form.trigger,
        form.captures,
        form.fairness,
        form.protocol_fairness
            .into_iter()
            .map(|(constraint, _)| constraint)
            .collect(),
        claim,
        capture_site,
        aggregates,
        property_form,
        facts.time_binding.is_some(),
        exact.bounds(),
        exact.storage(),
    )
    .map_err(PackageClauseRefusal::Stopped)?;
    Ok((clause, facts))
}
