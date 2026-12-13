// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-805 and FR-800 to FR-804: adapt admitted command inputs to the
//! native plan search and return its typed result.

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::{IeeeWidth, Integer, Rational, ScalarLimits, ValueType};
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
    pub fn write(&self, value: &Rational) -> Option<Value> {
        match self {
            Self::Integer => value
                .is_integer()
                .then(|| json!({"type": "integer", "value": value.numerator().to_string()})),
            Self::Decimal { scale } => {
                let shifted = value.mul(&Rational::from_integer(ten_to(*scale)));
                shifted.is_integer().then(|| {
                    json!({"type": "decimal", "coefficient": shifted.numerator().to_string(),
                        "scale": scale.to_string()})
                })
            }
            Self::Rational => Some(rational(value)),
            Self::Quantity { unit } => {
                let mut written = rational(value);
                written["unit"] = Value::String(unit.clone());
                Some(written)
            }
            Self::Float { width } => {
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
        }
    }
}

fn ten_to(exponent: u32) -> Integer {
    (0..exponent).fold(Integer::from(1_i64), |power, _| {
        power.mul(&Integer::from(10_i64))
    })
}

fn rational(value: &Rational) -> Value {
    json!({"type": "rational", "numerator": value.numerator().to_string(),
        "denominator": value.denominator().to_string()})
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
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanObjectiveError {
    /// The checked objective's quantity unit has no source name.
    UnitUnresolved,
    /// The checked timed plan is missing its time source.
    MissingTimeSource,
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
) -> Result<ModelSystem<'a>, PlanModelError> {
    let model_alias = synthesis
        .grammar_model()
        .ok_or(PlanModelError::MissingModelAlias)?;
    let model_identity = package
        .checked()
        .model_package_identity(model_alias)
        .ok_or(PlanModelError::MissingModel)?;
    let system =
        ModelSystem::over_model(request, model_identity).map_err(PlanModelError::Admission)?;
    for bound in package
        .checked()
        .population_bounds()
        .iter()
        .filter(|bound| bound.model() == model_alias)
    {
        let shape = synthesis
            .plan()
            .ok_or(PlanModelError::InvalidCheckedPlan("plan shape missing"))?
            .shape();
        let population = shape
            .populations()
            .iter()
            .find(|population| population.field() == bound.population().as_str())
            .ok_or(PlanModelError::InvalidCheckedPlan(
                "the checked population bound has no admitted plan population",
            ))?;
        for state in system.try_initial().map_err(|stop| {
            PlanModelError::InitialExpansion(PlanSearchError::Expansion(Box::new(stop)))
        })? {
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
pub fn select_plan_policies<'a>(
    package: &'a CheckedPackage,
    synthesis: &CheckedSynthesis,
    lengths: PlanLengths,
    names: &[String],
) -> Result<
    Vec<&'a CheckedTemporalClauseNode>,
    (usize, String, fsl_foundation::Code, &'static str, String),
> {
    let mut policies = Vec::with_capacity(names.len());
    for (position, name) in names.iter().enumerate() {
        let refuse = |code, cause, reason| (position, name.clone(), code, cause, reason);
        let node = package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.clause().name() == name)
            .ok_or_else(|| {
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
        if lengths.max() > 0 && !CheckedPlanReader::supports_positive_policy(node) {
            return Err(refuse(
                fsl_foundation::Code::UnsupportedConstruct,
                "not-yet-implemented",
                format!("positive-length policy `{name}` is outside the infinite-trace model-steps adapter"),
            ));
        }
        policies.push(node);
    }
    Ok(policies)
}

/// Refuse a selected policy whose model has an unlisted overlapping population.
#[implements("FR-1012-AC-12")]
pub fn check_plan_policy_populations(
    system: &ModelSystem<'_>,
    policies: &[&CheckedTemporalClauseNode],
) -> Result<(), String> {
    for policy in policies {
        if let Some(population) = system.unlisted_population_overlapping(&policy.clause().over().1)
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
            return Err(identity);
        }
    }
    Ok(())
}

/// Convert the checked synthesis domain to the search's bounded length range.
#[implements("FR-1012-AC-12")]
pub fn plan_lengths(checked: &CheckedSynthesis) -> Result<PlanLengths, PlanLengthsError> {
    let ValueType::Int(domain) = checked.domain() else {
        return Err(PlanLengthsError::NonIntegerDomain);
    };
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
pub fn objective(
    package: &CheckedPackage,
    package_name: &str,
    checked: &CheckedSynthesis,
) -> Result<PlanObjective, PlanObjectiveError> {
    let (direction, expression, value_type) = match checked.objective() {
        None => (Direction::Minimize, "length", None),
        Some(body) => (
            match checked.objective_direction() {
                Some("maximize") => Direction::Maximize,
                _ => Direction::Minimize,
            },
            checked.objective_source().unwrap_or("length"),
            Some(body.root().value_type().clone()),
        ),
    };
    let form = match &value_type {
        Some(ValueType::Decimal(decimal)) => ValueForm::Decimal {
            scale: decimal.max_scale(),
        },
        Some(ValueType::Rational(_)) => ValueForm::Rational,
        Some(ValueType::Float(float)) => ValueForm::Float {
            width: float.width(),
        },
        Some(ValueType::Quantity(unit)) => quantity_value_form(package, package_name, unit)?,
        Some(ValueType::BoundedQuantity(quantity)) => {
            quantity_value_form(package, package_name, quantity.unit())?
        }
        Some(ValueType::CarriedQuantity(quantity)) => {
            quantity_value_form(package, package_name, quantity.unit())?
        }
        None if checked
            .plan_facts()
            .is_some_and(|facts| facts.time_source().is_some()) =>
        {
            let source = checked
                .plan_facts()
                .and_then(|facts| facts.time_source())
                .ok_or(PlanObjectiveError::MissingTimeSource)?;
            ValueForm::Quantity {
                unit: source.unit.clone(),
            }
        }
        _ => ValueForm::Integer,
    };
    Ok(PlanObjective {
        direction,
        expression: expression.to_owned(),
        form,
    })
}

#[implements("FSpec-FR-802-AC-3", "FSpec-FR-805-AC-7")]
fn quantity_value_form(
    package: &CheckedPackage,
    package_name: &str,
    unit: &filament_exact::UnitId,
) -> Result<ValueForm, PlanObjectiveError> {
    fsl_semantics::model::observation::unit_name_of(
        package.checker_record().scope().types(),
        package_name,
        unit,
    )
    .map(|unit| ValueForm::Quantity { unit })
    .ok_or(PlanObjectiveError::UnitUnresolved)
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
pub struct PlanAdapterInput<'a> {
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
    /// Evaluation meter limits for source expressions.
    scalar_limits: ScalarLimits,
    /// Plan search limits from the request.
    search_limits: PlanSearchLimits,
    /// Cancellation and deadline signal for this run.
    cancel: &'a filament_exact::Cancel,
    /// Test-only search fault injection.
    fault: Option<&'a plan_search::PlanFault>,
}

impl<'a> PlanAdapterInput<'a> {
    /// Assemble the admitted package, request limits, and cancellation state for plan search.
    pub fn new(
        package: &'a CheckedPackage,
        synthesis: &'a CheckedSynthesis,
        system: &'a ModelSystem<'a>,
        policies: Vec<&'a CheckedTemporalClauseNode>,
        lengths: PlanLengths,
        scalar_limits: ScalarLimits,
        search_limits: PlanSearchLimits,
        cancel: &'a filament_exact::Cancel,
        fault: Option<&'a plan_search::PlanFault>,
    ) -> Self {
        Self {
            package,
            synthesis,
            system,
            policies,
            lengths,
            scalar_limits,
            search_limits,
            cancel,
            fault,
        }
    }
}

/// Build the checked source rules and run native plan search.
#[implements("FSpec-FR-801", "FSpec-FR-804", "FR-1011-AC-1")]
pub fn search_plan<'a>(
    input: PlanAdapterInput<'a>,
    checker: &mut impl PlanCertificateChecker<RuleStop, RetainedPlanSemanticIncomplete>,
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
        scalar_limits,
        search_limits,
        cancel,
        fault,
    } = input;
    let mut rules = CheckedPlanReader::new(package, synthesis, system, policies, scalar_limits)?;
    let result = plan_search::search(
        system,
        &mut rules,
        checker,
        plan_search::PlanSearchRequest {
            lengths,
            limits: search_limits,
            cancel,
            fault,
        },
    );
    if let Some(fault) = rules.fault() {
        return Err(PlanAdapterError::EvaluationFault(fault.to_owned()));
    }
    Ok((rules, result.map_err(PlanAdapterError::from)?))
}

/// A validated request to admit a plan model and execute native plan search.
pub struct PlanExecutionInput<'a> {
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
    /// Evaluation meter limits for source expressions.
    scalar_limits: ScalarLimits,
    /// Search limits supplied by the caller.
    search_limits: PlanSearchLimits,
    /// Cancellation signal for this run.
    cancel: &'a filament_exact::Cancel,
    /// Test-only search fault injection.
    fault: Option<&'a plan_search::PlanFault>,
}

impl<'a> PlanExecutionInput<'a> {
    /// Build the analysis input after request decoding and snapshot reading.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        package: &'a CheckedPackage,
        synthesis: &'a CheckedSynthesis,
        model: ModelSimulationRequest<'a>,
        policies: &'a [String],
        lengths: PlanLengths,
        scalar_limits: ScalarLimits,
        search_limits: PlanSearchLimits,
        cancel: &'a filament_exact::Cancel,
        fault: Option<&'a plan_search::PlanFault>,
    ) -> Self {
        Self {
            package,
            synthesis,
            model,
            policies,
            lengths,
            scalar_limits,
            search_limits,
            cancel,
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

/// Admit the plan model, validate policies, run native search, and render while
/// the admitted model and source rules remain available.
///
/// Request decoding and outcome rendering remain at the `fsl-command` edge.
#[implements("FR-1012-AC-12", "FR-1011-AC-1")]
#[implements("FR-1051-AC-4")]
pub fn execute_plan_with<T, E>(
    input: PlanExecutionInput<'_>,
    render: impl FnOnce(
        &ModelSystem<'_>,
        &CheckedPlanReader<'_>,
        &PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>,
    ) -> Result<T, E>,
) -> Result<
    (
        PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>,
        T,
    ),
    PlanRenderFailure<E>,
> {
    let PlanExecutionInput {
        package,
        synthesis,
        model,
        policies: policy_names,
        lengths,
        scalar_limits,
        search_limits,
        cancel,
        fault,
    } = input;
    let subject = fsl_replay::checked_subject(&model, Vec::new()).ok_or_else(|| {
        PlanRenderFailure::analysis(PlanModelError::InvalidCheckedPlan("missing plan subject"))
    })?;
    let system =
        admit_plan_model(package, synthesis, model).map_err(PlanRenderFailure::analysis)?;
    let policies = select_plan_policies(package, synthesis, lengths, policy_names).map_err(
        |(position, name, code, cause, reason)| {
            PlanRenderFailure::analysis(PlanExecutionError::Policy {
                position,
                name,
                code,
                cause,
                reason,
            })
        },
    )?;
    check_plan_policy_populations(&system, &policies)
        .map_err(PlanExecutionError::PolicyPopulation)
        .map_err(PlanRenderFailure::analysis)?;
    let mut checker = plan_search::CheckedPackagePlanCertificateChecker::new(
        subject,
        synthesis,
        policies.clone(),
        crate::plan_source::checker_stop_cause,
        fsl_replay::check_plan_certificate,
    );
    system.cancel_plan_with(cancel);
    let (rules, result) = search_plan(
        PlanAdapterInput::new(
            package,
            synthesis,
            &system,
            policies,
            lengths,
            scalar_limits,
            search_limits,
            cancel,
            fault,
        ),
        &mut checker,
    )
    .map_err(PlanRenderFailure::analysis)?;
    let rendered = render(&system, &rules, &result).map_err(PlanRenderFailure::Render)?;
    Ok((result, rendered))
}
