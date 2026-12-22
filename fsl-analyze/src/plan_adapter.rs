// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-805 and FR-800 to FR-804: adapt admitted command inputs to the
//! native plan search and return its typed result.

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::{IeeeWidth, Integer, Rational, ValueType};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelSimulationRequest;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::ident::PopulationName;
use fsl_package::CheckedPackage;
use fsl_replay::plan_certificate::{PlanStep, RetainedPlanSemanticIncomplete, RuleStop};
use fsl_semantics::check::CheckedSynthesis;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use crate::plan_search::{
    self, Direction, PlanCertificateChecker, PlanLengths, PlanResult, PlanSearchError,
    PlanSearchLimits,
};
use fsl_replay::plan_certificate::{CheckedPlanReader, PlanReaderError};

/// The typed form used to write an objective result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueForm {
    /// Integer result.
    Integer,
    /// Decimal result retaining the declared maximum scale.
    Decimal {
        /// The declared maximum number of fractional digits.
        scale: u32,
    },
    /// Normalized rational result.
    Rational,
    /// Quantity result with its source unit name.
    Quantity {
        /// The unit name as written in the source.
        unit: String,
    },
    /// IEEE result represented by exact interchange bits.
    Float {
        /// The IEEE 754 interchange width of the bits.
        width: IeeeWidth,
    },
}

impl ValueForm {
    /// Write a rational result in this form when exact representation exists.
    ///
    /// # Errors
    /// The kernel stop of the decimal shift under `bounds` and `storage`.
    pub fn write(
        &self,
        value: &Rational,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<Value>, filament_exact::Stop> {
        Ok(match self {
            Self::Integer => {
                if value.is_integer() {
                    Some(json!({
                        "type": "integer",
                        "value": integer_text(value.numerator(), bounds, storage)?
                    }))
                } else {
                    None
                }
            }
            Self::Decimal { scale } => {
                let unit = Rational::from_parts(&Integer::one(), &Integer::one(), bounds, storage)?;
                let step = unit.divided_by_power_of_ten(u64::from(*scale), bounds, storage)?;
                let shifted = match filament_exact::evaluate_rational_arithmetic(
                    filament_exact::RationalArithmetic::Divide(value, &step),
                    None,
                    bounds,
                    storage,
                ) {
                    filament_exact::Outcome::Completed(shifted) => shifted,
                    filament_exact::Outcome::Stopped(stop) => return Err(stop),
                };
                if shifted.is_integer() {
                    Some(json!({
                        "type": "decimal",
                        "coefficient": integer_text(shifted.numerator(), bounds, storage)?,
                        "scale": scale.to_string()
                    }))
                } else {
                    None
                }
            }
            Self::Rational => Some(rational(value, bounds, storage)?),
            Self::Quantity { unit } => {
                let mut written = rational(value, bounds, storage)?;
                written["unit"] = Value::String(unit.clone());
                Some(written)
            }
            Self::Float { width } => float_bits(value, *width),
        })
    }
}

/// The IEEE interchange bits an integral order key names, when in range.
fn float_bits(value: &Rational, width: IeeeWidth) -> Option<Value> {
    if !value.is_integer() {
        return None;
    }
    let key = value.numerator().to_u64()?;
    let bit_width = width.bits();
    let mask = if bit_width == 64 {
        u64::MAX
    } else {
        (1_u64 << bit_width) - 1
    };
    if key > mask {
        return None;
    }
    let sign = 1_u64 << (bit_width - 1);
    let bits = if key & sign != 0 {
        key ^ sign
    } else {
        !key & mask
    };
    let tag = match width {
        IeeeWidth::Binary32 => "float32",
        IeeeWidth::Binary64 => "float64",
    };
    Some(json!({
        "type": tag,
        "bits": format!("{:0width$x}", bits, width = (bit_width / 4) as usize),
    }))
}

fn rational(
    value: &Rational,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Value, filament_exact::Stop> {
    Ok(json!({
        "type": "rational",
        "numerator": integer_text(value.numerator(), bounds, storage)?,
        "denominator": integer_text(value.denominator(), bounds, storage)?
    }))
}

fn integer_text(
    value: &Integer,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<String, filament_exact::Stop> {
    Ok(value.to_decimal_text(bounds, storage)?.as_str().to_owned())
}

/// The selected objective and the form used to write its result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlanObjective {
    /// Optimization direction.
    direction: Direction,
    /// Authored objective source, or `length` when omitted.
    expression: String,
    /// Typed wire representation of objective values.
    form: ValueForm,
}

impl PlanObjective {
    /// Build the selected objective and output value form.
    pub fn new(direction: Direction, expression: impl Into<String>, form: ValueForm) -> Self {
        Self {
            direction,
            expression: expression.into(),
            form,
        }
    }

    /// Optimization direction.
    pub fn direction(&self) -> Direction {
        self.direction
    }

    /// Authored objective source, or `length` when omitted.
    pub fn expression(&self) -> &str {
        &self.expression
    }

    /// Typed wire representation of objective values.
    pub fn form(&self) -> &ValueForm {
        &self.form
    }
}

/// Why a checked objective cannot be represented for plan output.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PlanObjectiveError {
    /// The checked objective's quantity unit has no source name.
    UnitUnresolved,
    /// The checked timed plan is missing its time source.
    MissingTimeSource,
    /// The bounded source-unit identity read stopped.
    Stopped(filament_exact::Stop),
}

/// Why the checked synthesis domain cannot be used as a plan-length range.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanLengthsError {
    /// The checked domain is not a finite integer range.
    NonIntegerDomain,
    /// One endpoint does not fit in the plan search's 64-bit length type.
    OutOfRange,
    /// The checked range has no admissible lengths.
    Empty,
}

/// A failure while admitting the model and initial snapshot for plan search.
#[derive(Debug)]
pub enum PlanModelError {
    /// The checked grammar has no model alias.
    MissingModelAlias,
    /// The checked grammar's model was not admitted in the package.
    MissingModel,
    /// The checked plan shape or its source bound is inconsistent.
    InvalidCheckedPlan(&'static str),
    /// The initial state could not be expanded under the request limits.
    InitialExpansion(PlanSearchError<RuleStop>),
    /// The initial snapshot violates a declared population bound.
    PopulationOutOfBound {
        /// The bounded population's authored name.
        population: PopulationName,
        /// The observed number of instances.
        count: usize,
        /// The checked maximum.
        maximum: u64,
    },
    /// Model admission refused or could not complete.
    Admission(fsl_semantics::model::observation::AdmissionFailure),
}

/// Admit the selected plan model and verify its initial population bounds.
#[implements("FR-1012-AC-12")]
pub fn admit_plan_model<'a>(
    package: &'a CheckedPackage,
    synthesis: &CheckedSynthesis,
    request: ModelSimulationRequest<'a>,
    exec: &mut EvalContext<'_>,
) -> Result<ModelSystem<'a>, PlanModelError> {
    let model_alias = synthesis
        .grammar_model()
        .ok_or(PlanModelError::MissingModelAlias)?;
    let model_identity = package
        .checked()
        .model_package_identity(model_alias)
        .ok_or(PlanModelError::MissingModel)?;
    let system = ModelSystem::over_model(request, model_identity, exec)
        .map_err(PlanModelError::Admission)?;
    for bound in package.checked().population_bounds() {
        poll_plan_model(exec)?;
        if bound.model() != model_alias {
            continue;
        }
        let shape = synthesis
            .plan()
            .ok_or(PlanModelError::InvalidCheckedPlan("plan shape missing"))?
            .shape();
        let mut population = None;
        for candidate in shape.populations() {
            poll_plan_model(exec)?;
            if candidate.field() == bound.population().as_str() {
                population = Some(candidate);
                break;
            }
        }
        let population = population.ok_or(PlanModelError::InvalidCheckedPlan(
            "the checked population bound has no admitted plan population",
        ))?;
        for state in system.try_initial(exec).map_err(|stop| {
            PlanModelError::InitialExpansion(PlanSearchError::Expansion(Box::new(stop)))
        })? {
            poll_plan_model(exec)?;
            let count = state
                .state()
                .populations
                .get(population.key())
                .map_or(0, |objects| objects.len());
            if u64::try_from(count).unwrap_or(u64::MAX) > bound.maximum() {
                return Err(PlanModelError::PopulationOutOfBound {
                    population: PopulationName::decode(population.field().to_owned()),
                    count,
                    maximum: bound.maximum(),
                });
            }
        }
    }
    Ok(system)
}

/// Select and validate the temporal policies named by a plan request.
#[implements("FR-1012-AC-12")]
#[implements("FR-1012-AC-15")]
pub fn select_plan_policies<'a>(
    package: &'a CheckedPackage,
    synthesis: &CheckedSynthesis,
    lengths: PlanLengths,
    names: &[String],
    exec: &EvalContext<'_>,
) -> Result<Vec<&'a CheckedTemporalClauseNode>, PlanExecutionError> {
    select_plan_policies_with(package, synthesis, lengths, names, exec)
}

#[implements("FR-1011-AC-2", "FR-1012-AC-15")]
fn select_plan_policies_with<'a>(
    package: &'a CheckedPackage,
    synthesis: &CheckedSynthesis,
    lengths: PlanLengths,
    names: &[String],
    exec: &EvalContext<'_>,
) -> Result<Vec<&'a CheckedTemporalClauseNode>, PlanExecutionError> {
    let mut policies = Vec::new();
    if !names.is_empty() {
        poll_policy_selection(exec)?;
        fsl_eval::automaton::grow_policy_storage(&mut policies, names.len(), exec)
            .map_err(policy_selection_stop)?;
    }
    for (position, name) in names.iter().enumerate() {
        poll_policy_selection(exec)?;
        let refuse = |code, cause, reason| PlanExecutionError::Policy {
            position,
            name: name.clone(),
            code,
            cause,
            reason,
        };
        let mut selected = None;
        for node in package.checked().temporal_clauses() {
            poll_policy_selection(exec)?;
            if node.clause().name() == name {
                selected = Some(node);
                break;
            }
        }
        let node = selected.ok_or_else(|| {
            refuse(
                fsl_foundation::Code::MissingDeclaration,
                "missing-name",
                format!("no temporal clause is named `{name}`"),
            )
        })?;
        let same_model = match (&node.clause().over().1, synthesis.grammar()) {
            (ValueType::Reference(over), ValueType::Reference(grammar)) => {
                let graph = package.checker_record();
                graph
                    .checked()
                    .object_type_key(over)
                    .zip(graph.checked().object_type_key(grammar))
                    .is_some_and(|(over, grammar)| over.package == grammar.package)
            }
            _ => false,
        };
        if !same_model {
            return Err(refuse(
                fsl_foundation::Code::IllTyped,
                "type-mismatch",
                format!("the clause `{name}` is not over an object of the plan grammar's model"),
            ));
        }
        if !CheckedPlanReader::admits_policy(
            node.clause(),
            lengths.max() > 0,
            synthesis.plan_facts().and_then(|facts| facts.time_source()),
            exec,
        )
        .map_err(|stop| kernel_stop(exec, stop))?
        {
            return Err(refuse(
                fsl_foundation::Code::UnsupportedConstruct,
                "not-yet-implemented",
                format!("policy `{name}` has no independent plan consumer"),
            ));
        }
        policies.push(node);
    }
    Ok(policies)
}

#[implements("FR-1011-AC-2", "FR-1051-AC-4")]
fn poll_policy_selection(exec: &EvalContext<'_>) -> Result<(), PlanExecutionError> {
    exec.poll().map_err(|record| {
        PlanExecutionError::Search(PlanAdapterError::Search(PlanSearchError::RuleStopped(
            Box::new(RuleStop::from(record)),
        )))
    })
}

/// A kernel stop observed under `exec`, carried as the search's rule stop.
fn kernel_stop(exec: &EvalContext<'_>, stop: filament_exact::Stop) -> PlanExecutionError {
    PlanExecutionError::Search(PlanAdapterError::Search(PlanSearchError::RuleStopped(
        Box::new(RuleStop::from_stop(exec, stop)),
    )))
}

#[implements("FR-1011-AC-2")]
fn policy_selection_stop(original: fsl_eval::automaton::PolicyStateError) -> PlanExecutionError {
    PlanExecutionError::Search(PlanAdapterError::Search(PlanSearchError::RuleStopped(
        Box::new(RuleStop::NativePolicy(original)),
    )))
}

/// Refuse a selected policy whose model has an unlisted overlapping population.
#[implements("FR-1012-AC-12")]
pub fn check_plan_policy_populations(
    system: &ModelSystem<'_>,
    policies: &[&CheckedTemporalClauseNode],
    exec: &EvalContext<'_>,
) -> Result<(), PlanExecutionError> {
    for policy in policies {
        poll_policy_selection(exec)?;
        if let Some(population) = system
            .unlisted_population_overlapping(
                &policy.clause().over().1,
                exec.bounds(),
                exec.builder(),
            )
            .map_err(|stop| kernel_stop(exec, stop))?
        {
            let identity = if population.key.node.starts_with("ix://") {
                population.key.node.clone()
            } else {
                let package = population
                    .key
                    .package
                    .strip_prefix("ix://")
                    .unwrap_or(&population.key.package);
                format!("ix://{package}/{}", population.key.node)
            };
            return Err(PlanExecutionError::PolicyPopulation(identity));
        }
    }
    Ok(())
}

fn poll_plan_model(exec: &EvalContext<'_>) -> Result<(), PlanModelError> {
    exec.poll().map_err(|record| {
        PlanModelError::InitialExpansion(PlanSearchError::RuleStopped(Box::new(RuleStop::from(
            record,
        ))))
    })
}

/// Convert the checked synthesis domain to the search's bounded length range.
#[implements("FR-1012-AC-12")]
pub fn plan_lengths(checked: &CheckedSynthesis) -> Result<PlanLengths, PlanLengthsError> {
    let ValueType::Int(domain) = checked.domain() else {
        return Err(PlanLengthsError::NonIntegerDomain);
    };
    plan_length_range(domain)
}

/// Convert the admitted plan's original integer interval to step bounds.
pub fn plan_length_range(
    domain: &filament_exact::IntegerInterval,
) -> Result<PlanLengths, PlanLengthsError> {
    let lower = domain
        .lower()
        .to_u64()
        .ok_or(PlanLengthsError::OutOfRange)?;
    let upper = domain
        .upper()
        .to_u64()
        .ok_or(PlanLengthsError::OutOfRange)?;
    PlanLengths::new(lower, upper).ok_or(PlanLengthsError::Empty)
}

/// Derive the output form of a checked synthesis objective.
#[implements(
    "FSpec-FR-802-AC-3",
    "FSpec-FR-805-AC-7",
    "FSpec-FR-808-AC-1",
    "FSpec-FR-808-AC-2",
    "FSpec-FR-808-AC-3"
)]
#[implements("FR-1012-AC-19", "FSpec-FR-802-AC-6")]
pub fn objective(
    package: &CheckedPackage,
    package_name: &str,
    checked: &CheckedSynthesis,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<PlanObjective, PlanObjectiveError> {
    let (direction, expression, value_type) = match checked.objective() {
        None => (Direction::Minimize, "length", None),
        Some(body) => (
            match checked.objective_direction() {
                Some("maximize") => Direction::Maximize,
                _ => Direction::Minimize,
            },
            checked.objective_source().unwrap_or("length"),
            Some(body.root().value_type()),
        ),
    };
    let form = plan_objective_form(
        package.checker_record().scope().types(),
        package_name,
        value_type,
        bounds,
        storage,
    )?;
    Ok(PlanObjective::new(direction, expression, form))
}

/// Use the original package objective's type and authored expression text.
pub fn package_objective(
    package: &fsl_package::BarePackage<'_>,
    world: &fsl_package::BareWorld,
    synthesis: &fsl_package::BareSynthesis,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<PlanObjective, PlanObjectiveError> {
    use fsl_eval::value::plan_nodes::{PlanNode, ReaderNode};
    if !synthesis.belongs_to(package) || !world.belongs_to(package) {
        return Err(PlanObjectiveError::UnitUnresolved);
    }
    let Some(objective) = synthesis.objective() else {
        return Ok(PlanObjective::new(
            Direction::Minimize,
            "length",
            ValueForm::Integer,
        ));
    };
    let direction = if objective.maximizes() {
        Direction::Maximize
    } else {
        Direction::Minimize
    };
    let value_type = ReaderNode::root(objective.expression()).value_type();
    let form = plan_objective_form(
        world.types(),
        package.package().name(),
        Some(value_type),
        bounds,
        storage,
    )?;
    Ok(PlanObjective::new(direction, objective.text(), form))
}

fn plan_objective_form(
    types: &filament_semantic_value::declaration::TypeEnvironment,
    package_name: &str,
    value_type: Option<&ValueType>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ValueForm, PlanObjectiveError> {
    let form = match value_type {
        Some(ValueType::Decimal(decimal)) => ValueForm::Decimal {
            scale: decimal.max_scale(),
        },
        Some(ValueType::Rational(_)) => ValueForm::Rational,
        Some(ValueType::Float(float)) => ValueForm::Float {
            width: float.width(),
        },
        Some(ValueType::Quantity(unit)) => {
            quantity_value_form(types, package_name, unit, bounds, storage)?
        }
        Some(ValueType::BoundedQuantity(quantity)) => {
            quantity_value_form(types, package_name, quantity.unit(), bounds, storage)?
        }
        Some(ValueType::CarriedQuantity(quantity)) => {
            quantity_value_form(types, package_name, quantity.unit(), bounds, storage)?
        }
        _ => ValueForm::Integer,
    };
    Ok(form)
}

#[implements("FSpec-FR-802-AC-3", "FSpec-FR-805-AC-7")]
fn quantity_value_form(
    types: &filament_semantic_value::declaration::TypeEnvironment,
    package_name: &str,
    unit: &filament_exact::UnitId,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ValueForm, PlanObjectiveError> {
    let unit =
        fsl_semantics::model::observation::unit_name_of(types, package_name, unit, bounds, storage)
            .map_err(PlanObjectiveError::Stopped)?
            .ok_or(PlanObjectiveError::UnitUnresolved)?;
    Ok(ValueForm::Quantity { unit })
}

/// A failure while adapting a checked plan to the plan search.
#[derive(Debug, thiserror::Error)]
pub enum PlanAdapterError {
    /// The checked declaration or its rules could not be adapted.
    #[error(transparent)]
    Source(#[from] PlanReaderError),
    /// A checked plan expression faulted while search evaluated it.
    #[error("a checked plan expression faulted: {0}")]
    EvaluationFault(String),
    /// The search stopped without a settled plan result.
    #[error(transparent)]
    Search(#[from] PlanSearchError<RuleStop>),
}

/// Inputs the command edge has admitted before asking for a plan search.
struct PlanAdapterInput<'a> {
    /// The checked package carrying the declaration.
    package: &'a CheckedPackage,
    /// The selected declaration.
    synthesis: &'a CheckedSynthesis,
    /// The admitted initial model and snapshots.
    system: &'a ModelSystem<'a>,
    /// Temporal policies selected by the request.
    policies: Vec<&'a CheckedTemporalClauseNode>,
    /// The plan length range.
    lengths: PlanLengths,
    /// Plan search limits from the request.
    search_limits: PlanSearchLimits,
    /// Cancellation and deadline signal for this run.
    cancel: &'a filament_exact::Cancel,
    /// Test-only search fault injection.
    fault: Option<&'a plan_search::PlanFault>,
}

/// Build the checked source rules and run native plan search under `exec`.
#[implements("FSpec-FR-801", "FSpec-FR-804", "FR-1011-AC-1")]
fn search_plan<'a>(
    input: PlanAdapterInput<'a>,
    checker: &mut impl PlanCertificateChecker<RuleStop, RetainedPlanSemanticIncomplete>,
    exec: &mut EvalContext<'_>,
) -> Result<
    (
        CheckedPlanReader<'a>,
        PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>,
    ),
    PlanAdapterError,
> {
    let PlanAdapterInput {
        package,
        synthesis,
        system,
        policies,
        lengths,
        search_limits,
        cancel,
        fault,
    } = input;
    let mut rules = CheckedPlanReader::new(
        package,
        synthesis,
        system,
        policies,
        exec,
    )?;
    let result = search_with_reader(
        system,
        &mut rules,
        checker,
        plan_search::PlanSearchRequest {
            lengths,
            limits: search_limits,
            cancel,
            fault,
        },
        exec,
    )?;
    Ok((rules, result))
}

fn search_with_reader<'a, T: fsl_eval::value::PlanTerms<'a>>(
    system: &ModelSystem<'a>,
    rules: &mut CheckedPlanReader<'a, T>,
    checker: &mut impl PlanCertificateChecker<RuleStop, RetainedPlanSemanticIncomplete>,
    request: plan_search::PlanSearchRequest<'_>,
    exec: &mut EvalContext<'_>,
) -> Result<PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>, PlanAdapterError> {
    let result = plan_search::search(system, rules, checker, request, exec);
    if let Some(fault) = rules.fault() {
        return Err(PlanAdapterError::EvaluationFault(fault.to_owned()));
    }
    result.map_err(PlanAdapterError::from)
}

/// A validated request to admit a plan model and execute native plan search.
pub struct PlanExecutionInput<'a, 'c> {
    /// The checked package carrying the plan.
    package: &'a CheckedPackage,
    /// The selected checked declaration.
    synthesis: &'a CheckedSynthesis,
    /// The admitted model and initial observation inputs.
    model: ModelSimulationRequest<'a>,
    /// Requested temporal policy names, in request order.
    policies: &'a [String],
    /// The finite range of candidate plan lengths.
    lengths: PlanLengths,
    /// Search limits supplied by the caller.
    search_limits: PlanSearchLimits,
    /// Cancellation signal for this run.
    cancel: &'a filament_exact::Cancel,
    /// The execution context the source expressions evaluate under.
    exec: &'a mut EvalContext<'c>,
    /// Test-only search fault injection.
    fault: Option<&'a plan_search::PlanFault>,
}

impl<'a, 'c> PlanExecutionInput<'a, 'c> {
    /// Build the analysis input after request decoding and snapshot reading.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        package: &'a CheckedPackage,
        synthesis: &'a CheckedSynthesis,
        model: ModelSimulationRequest<'a>,
        policies: &'a [String],
        lengths: PlanLengths,
        search_limits: PlanSearchLimits,
        cancel: &'a filament_exact::Cancel,
        exec: &'a mut EvalContext<'c>,
        fault: Option<&'a plan_search::PlanFault>,
    ) -> Self {
        Self {
            package,
            synthesis,
            model,
            policies,
            lengths,
            search_limits,
            cancel,
            exec,
            fault,
        }
    }
}

/// Why plan model admission, policy selection, or search could not complete.
#[derive(Debug, thiserror::Error)]
pub enum PlanExecutionError {
    /// The initial model could not be admitted.
    #[error("plan model admission failed: {0:?}")]
    Model(PlanModelError),
    /// A named temporal policy is missing or unsupported.
    #[error("plan policy {name:?} at request position {position}: {reason}")]
    Policy {
        /// The request position of the refused policy.
        position: usize,
        /// The authored policy name.
        name: String,
        /// Stable diagnostic code.
        code: fsl_foundation::Code,
        /// Stable diagnostic cause.
        cause: &'static str,
        /// Explanation for the refusal.
        reason: String,
    },
    /// A selected policy overlaps an unlisted population.
    #[error("plan policy uses unlisted population {0}")]
    PolicyPopulation(String),
    /// The checked rules or search could not complete.
    #[error(transparent)]
    Search(#[from] PlanAdapterError),
}

impl From<PlanModelError> for PlanExecutionError {
    fn from(error: PlanModelError) -> Self {
        Self::Model(error)
    }
}

/// A failure while the analysis adapter executes or renders a plan.
#[derive(Debug)]
pub enum PlanRenderFailure<E> {
    /// Model admission, policy selection, or plan search failed.
    Analysis(Box<PlanExecutionError>),
    /// The caller could not render the settled plan.
    Render(E),
}

impl<E> PlanRenderFailure<E> {
    fn analysis(error: impl Into<PlanExecutionError>) -> Self {
        Self::Analysis(Box::new(error.into()))
    }
}

type RenderedPlanResult<T, E> = Result<
    (
        PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>,
        T,
    ),
    PlanRenderFailure<E>,
>;

/// Admit the plan model, validate policies, run native search, and render while
/// the admitted model and source rules remain available.
///
/// Request decoding and outcome rendering remain at the `fsl-command` edge.
#[implements("FR-1012-AC-12", "FR-1011-AC-1")]
#[implements("FR-1051-AC-4")]
pub fn execute_plan_with<T, E>(
    input: PlanExecutionInput<'_, '_>,
    render: impl FnOnce(
        &ModelSystem<'_>,
        &CheckedPlanReader<'_>,
        &PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>,
        &EvalContext<'_>,
    ) -> Result<T, E>,
) -> RenderedPlanResult<T, E> {
    let PlanExecutionInput {
        package,
        synthesis,
        model,
        policies: policy_names,
        lengths,
        search_limits,
        cancel,
        exec,
        fault,
    } = input;
    let subject = fsl_replay::checked_subject(&model, Vec::new()).ok_or_else(|| {
        PlanRenderFailure::analysis(PlanModelError::InvalidCheckedPlan("missing plan subject"))
    })?;
    let system =
        admit_plan_model(package, synthesis, model, exec).map_err(PlanRenderFailure::analysis)?;
    let (policies, reader_policies) = (|| {
        let policies =
            select_plan_policies_with(package, synthesis, lengths, policy_names, exec)?;
        check_plan_policy_populations(&system, &policies, exec)?;
        let mut reader_policies = Vec::new();
        fsl_eval::automaton::grow_policy_storage(&mut reader_policies, policies.len(), exec)
            .map_err(policy_selection_stop)?;
        for &node in &policies {
            poll_policy_selection(exec)?;
            reader_policies.push(node);
        }
        Ok((policies, reader_policies))
    })()
    .map_err(|error: PlanExecutionError| PlanRenderFailure::analysis(error))?;
    let selection = fsl_replay::SourcePlanSelection::new(package, synthesis, &policies);
    let mut checker = plan_search::CheckedPackagePlanCertificateChecker::new(
        subject,
        fsl_replay::PlanCertificateSelection::Source(selection),
        crate::plan_source::checker_stop_cause,
        fsl_replay::check_plan_certificate,
    );
    let (rules, result) = search_plan(
        PlanAdapterInput {
            package,
            synthesis,
            system: &system,
            policies: reader_policies,
            lengths,
            search_limits,
            cancel,
            fault,
        },
        &mut checker,
        exec,
    )
    .map_err(PlanRenderFailure::analysis)?;
    let rendered = render(&system, &rules, &result, &*exec).map_err(PlanRenderFailure::Render)?;
    Ok((result, rendered))
}

/// Run the same planner and independent checker over a strict package and
/// the plan declaration and policy occurrences the package actually owns.
#[allow(clippy::too_many_arguments)]
pub fn execute_package_plan_with<'a, T, E>(
    owner: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    declaration: &'a filament_contract_model::CheckedNodeId,
    name: &str,
    projected: &'a fsl_package::BareSynthesis,
    model: ModelSimulationRequest<'a>,
    policy_names: &[String],
    request: plan_search::PlanSearchRequest<'_>,
    exec: &mut EvalContext<'_>,
    render: impl for<'reader> FnOnce(
        &ModelSystem<'reader>,
        &CheckedPlanReader<'reader, &'reader fsl_package::BareSynthesis>,
        &PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>,
        &EvalContext<'_>,
    ) -> Result<T, E>,
) -> Result<
    (
        PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>,
        T,
    ),
    PlanRenderFailure<E>,
> {
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_eval::simulation::model::{ClauseSource, PendingPackageForm};
    let pending = |original| {
        PlanRenderFailure::analysis(PlanAdapterError::Search(PlanSearchError::PackageInput(
            Box::new(original),
        )))
    };
    let state_stop = |original: fsl_eval::automaton::PolicyStateError| {
        PlanRenderFailure::analysis(PlanAdapterError::Search(PlanSearchError::RuleStopped(
            Box::new(original.into()),
        )))
    };
    let subject = fsl_replay::checked_subject(&model, Vec::new()).ok_or_else(|| {
        PlanRenderFailure::analysis(PlanModelError::InvalidCheckedPlan(
            "missing package plan subject",
        ))
    })?;
    let view = owner
        .plan_view(projected, exec.bounds(), exec.builder())
        .map_err(pending)?;
    let system =
        ModelSystem::over_model(model, &view.domain_package().model_selection.identity, exec)
            .map_err(|original| PlanRenderFailure::analysis(PlanModelError::Admission(original)))?;
    let time = owner
        .plan_time_source(projected, exec.bounds(), exec.builder())
        .map_err(|stop| PlanRenderFailure::analysis(kernel_stop(exec, stop)))?;
    let plan = owner
        .admit_plan_shape(
            projected,
            view,
            &system,
            time,
            exec.bounds(),
            exec.builder(),
        )
        .map_err(pending)?;
    let bounds = projected.population_bounds();
    if !bounds.is_empty() {
        let initial = system.try_initial(exec).map_err(|original| {
            PlanRenderFailure::analysis(PlanModelError::InitialExpansion(
                PlanSearchError::Expansion(Box::new(original)),
            ))
        })?;
        if let Some((population, count, maximum)) = system
            .violated_plan_population_bound(plan.shape(), bounds, &initial, exec)
            .map_err(state_stop)?
        {
            return Err(PlanRenderFailure::analysis(
                PlanModelError::PopulationOutOfBound {
                    population: PopulationName::decode(population.field().to_owned()),
                    count,
                    maximum,
                },
            ));
        }
    }
    let bare = owner.package();
    let package = bare.package();
    let mut selected = Vec::new();
    let mut clauses = Vec::new();
    let mut policies = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut selected, policy_names.len(), exec)
        .map_err(state_stop)?;
    fsl_eval::automaton::grow_policy_storage(&mut clauses, policy_names.len(), exec)
        .map_err(state_stop)?;
    fsl_eval::automaton::grow_policy_storage(&mut policies, policy_names.len(), exec)
        .map_err(state_stop)?;
    for (position, name) in policy_names.iter().enumerate() {
        poll_policy_selection(exec).map_err(PlanRenderFailure::analysis)?;
        let mut matching = None;
        for row in package.temporal_clause_names().into_iter().flatten() {
            poll_policy_selection(exec).map_err(PlanRenderFailure::analysis)?;
            if row.name.as_ref() == name {
                if matching.is_some() {
                    matching = None;
                    break;
                }
                matching = Some(row);
            }
        }
        let row = matching.ok_or_else(|| {
            PlanRenderFailure::analysis(PlanExecutionError::Policy {
                position,
                name: name.clone(),
                code: fsl_foundation::Code::MissingDeclaration,
                cause: "missing-name",
                reason: format!("no temporal clause is named `{name}`"),
            })
        })?;
        let key = owner
            .prepare_node_key(bare, &row.declaration, exec.bounds(), exec.builder())
            .map_err(pending)?;
        let role =
            filament_exact::Role::construct("claim".to_owned(), exec.bounds(), exec.builder())
                .map_err(|stop| PlanRenderFailure::analysis(kernel_stop(exec, stop)))?;
        let origin =
            filament_exact::Origin::construct(role, row.occurrence, exec.bounds(), exec.builder())
                .map_err(|stop| PlanRenderFailure::analysis(kernel_stop(exec, stop)))?;
        let claim = OccurrenceKey::new(key, origin);
        let positions = filament_semantic_value::checking::CheckingLimits::default().nodes();
        let (clause, _) = owner
            .temporal_run_clause_with_source(&claim, positions, exec.bounds(), exec.builder())
            .map_err(|original| {
                PlanRenderFailure::analysis(PlanAdapterError::Search(
                    PlanSearchError::PackagePolicy(Box::new(original)),
                ))
            })?;
        if !owner
            .plan_policy_matches_model(view, &clause.over().1, exec.bounds(), exec.builder())
            .map_err(pending)?
        {
            return Err(PlanRenderFailure::analysis(PlanExecutionError::Policy {
                position,
                name: name.clone(),
                code: fsl_foundation::Code::IllTyped,
                cause: "type-mismatch",
                reason: format!(
                    "the clause `{name}` is not over an object of the plan grammar's model"
                ),
            }));
        }
        if !CheckedPlanReader::admits_policy(&clause, request.lengths.max() > 0, time, exec)
            .map_err(|stop| PlanRenderFailure::analysis(kernel_stop(exec, stop)))?
        {
            return Err(PlanRenderFailure::analysis(PlanExecutionError::Policy {
                position,
                name: name.clone(),
                code: fsl_foundation::Code::UnsupportedConstruct,
                cause: "not-yet-implemented",
                reason: format!("policy `{name}` has no independent plan consumer"),
            }));
        }
        let parameter = owner
            .plan_policy_parameter(&row.declaration, exec)
            .map_err(pending)?;
        selected.push((&row.declaration, claim));
        clauses.push((clause, parameter));
    }
    for (clause, _) in &clauses {
        poll_policy_selection(exec).map_err(PlanRenderFailure::analysis)?;
        if let Some(population) = system
            .unlisted_population_overlapping(&clause.over().1, exec.bounds(), exec.builder())
            .map_err(|stop| PlanRenderFailure::analysis(kernel_stop(exec, stop)))?
        {
            let identity = fsl_eval::simulation::model::declaration_identity_text(&population.key)
                .ok_or_else(|| pending(PendingPackageForm::InvalidBinding))?;
            return Err(PlanRenderFailure::analysis(
                PlanExecutionError::PolicyPopulation(identity),
            ));
        }
    }
    for ((_, claim), (clause, parameter)) in selected.iter().zip(&clauses) {
        poll_policy_selection(exec).map_err(PlanRenderFailure::analysis)?;
        policies.push(ClauseSource::Package {
            clause,
            key: claim.node(),
            use_claim: Some(claim),
            parameter: Some(parameter),
        });
    }
    let mut rules = CheckedPlanReader::in_package(
        owner, projected, name, plan, &system, policies, time, exec,
    )
    .map_err(|original| PlanRenderFailure::analysis(PlanAdapterError::Source(original)))?;
    let mut checker = plan_search::CheckedPackagePlanCertificateChecker::new(
        subject,
        fsl_replay::PlanCertificateSelection::Package {
            package: bare,
            declaration,
            policies: &selected,
        },
        crate::plan_source::checker_stop_cause,
        fsl_replay::check_plan_certificate,
    );
    let result = search_with_reader(&system, &mut rules, &mut checker, request, exec)
        .map_err(PlanRenderFailure::analysis)?;
    let rendered = render(&system, &rules, &result, &*exec).map_err(PlanRenderFailure::Render)?;
    Ok((result, rendered))
}
