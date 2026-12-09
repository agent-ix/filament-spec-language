// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-805 and FR-800 to FR-804: adapt admitted command inputs to the
//! native plan search and return its typed result.

use filament_exact::{IeeeWidth, Integer, Rational, ScalarLimits, ValueType};
use fsl_eval::simulation::model::ModelSystem;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{CheckedSynthesis, TemporalClauseNode};
use ix_trace_rs::implements;
use serde_json::{json, Value};

use crate::plan_search::{
    self, Direction, PlanLengths, PlanResult, PlanSearchError, PlanSearchLimits,
};
use crate::plan_source::{PlanSourceError, SourcePlan};

/// The typed form used to write an objective result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueForm {
    /// Integer result.
    Integer,
    /// Decimal result retaining the declared maximum scale.
    Decimal { scale: u32 },
    /// Normalized rational result.
    Rational,
    /// Quantity result with its source unit name.
    Quantity { unit: String },
    /// IEEE result represented by exact interchange bits.
    Float { width: IeeeWidth },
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
    pub direction: Direction,
    /// Authored objective source, or `length` when omitted.
    pub expression: String,
    /// Typed wire representation of objective values.
    pub form: ValueForm,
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
            .plan()
            .is_some_and(|plan| plan.shape().time_source.is_some()) =>
        {
            let source = checked
                .plan()
                .and_then(|plan| plan.shape().time_source.as_ref())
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
        package.graph().scope().types(),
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
    Source(#[from] PlanSourceError),
    /// A checked plan expression faulted while search evaluated it.
    #[error("a checked plan expression faulted: {0}")]
    EvaluationFault(String),
    /// The search stopped without a settled plan result.
    #[error(transparent)]
    Search(#[from] PlanSearchError),
}

/// Inputs the command edge has admitted before asking for a plan search.
pub struct PlanAdapterInput<'a> {
    /// The checked package carrying the declaration.
    pub package: &'a CheckedPackage,
    /// The selected declaration.
    pub synthesis: &'a CheckedSynthesis,
    /// The admitted initial model and snapshots.
    pub system: &'a ModelSystem<'a>,
    /// Temporal policies selected by the request.
    pub policies: Vec<&'a TemporalClauseNode>,
    /// The plan length range.
    pub lengths: PlanLengths,
    /// Evaluation meter limits for source expressions.
    pub scalar_limits: ScalarLimits,
    /// Plan search limits from the request.
    pub search_limits: PlanSearchLimits,
    /// Cancellation and deadline signal for this run.
    pub cancel: &'a filament_exact::Cancel,
    /// Test-only search fault injection.
    pub fault: Option<&'a plan_search::PlanFault>,
}

/// The search result and the source rules the command renderer needs to
/// name each reported operation.
pub struct PlanAdapterOutput<'a> {
    /// The rules evaluated during search, retained for result rendering.
    pub rules: SourcePlan<'a>,
    /// The typed plan result.
    pub result: PlanResult,
}

/// Build the checked source rules and run native plan search.
#[implements("FSpec-FR-801", "FSpec-FR-804", "FR-1011-AC-1")]
pub fn search_plan(input: PlanAdapterInput<'_>) -> Result<PlanAdapterOutput<'_>, PlanAdapterError> {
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
    let mut rules = SourcePlan::new(package, synthesis, system, policies, scalar_limits)?;
    let result = plan_search::search(
        system,
        &mut rules,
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
    Ok(PlanAdapterOutput {
        rules,
        result: result.map_err(PlanAdapterError::from)?,
    })
}
