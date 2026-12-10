// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-805 and FR-1010: the strict reader of a plan request carried by
//! a `native-run/1` request's `synthesis` member, and the writer of the
//! `filament.plan-outcome/v1` document.
//!
//! The reader admits the closed member list before any search and names
//! the first defect by its RFC 6901 pointer, prefixed by the pointer of the
//! member that carries the plan request (`/request/synthesis` in a
//! `native-run/1` document). The writer writes every outcome member for
//! every status, `null` where the status gives it no value, with every
//! value in FSpec FR-181's typed value form.

use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroU64;

use filament_exact::{CancelCause, IeeeWidth, Integer, Rational};
use fsl_analyze::plan_search::{
    CertificateOutcome, Direction, PlanLimit, PlanResult, PlanSearchLimits, PlanStatus,
    PlanStopCause,
};
use fsl_foundation::AccountingSetting;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

/// The pointer of the `synthesis` member in a `native-run/1` document.
pub const NATIVE_RUN_POINTER: &str = "/request/synthesis";

/// An admitted plan request (FSpec FR-805 "Request").
#[derive(Clone, Debug, PartialEq)]
pub struct PlanRequest {
    /// The selected `synthesis` declaration; omitted, FSpec FR-823
    /// "Selection" picks the package's only one.
    pub declaration: Option<String>,
    /// The initial-state snapshot file of a state-model plan.
    pub initial: Option<String>,
    /// The policy clause names, in request order, each once.
    pub policy: Vec<String>,
    /// The planner limits in force, defaults filled.
    pub limits: PlanSearchLimits,
    /// The evaluation-meter overrides by counter.
    pub accounting: BTreeMap<AccountingSetting, NonZeroU64>,
    /// The I2 reader work bound the request states (`i2.work_units`); the
    /// published default applies when absent (FSpec FR-805-AC-13).
    pub i2_work_units: Option<NonZeroU64>,
    /// The wall-clock deadline in milliseconds.
    pub deadline_ms: Option<u64>,
    /// A hybrid plan's exact positive dwell grid (FSpec FR-819).
    pub dwell_grid: Option<Rational>,
}

/// FSpec FR-805's admission causes, all `invalid_runtime_input`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanRequestCause {
    /// The member is not a JSON object.
    MalformedJson,
    /// A required member is absent.
    MissingMember,
    /// A member outside the closed list.
    UnknownMember,
    /// A member of the wrong JSON kind.
    WrongValueKind,
    /// A duplicate policy name, a limit of zero or out of range, a
    /// negative deadline, or a dwell grid that is not positive.
    InvalidValue,
}

impl PlanRequestCause {
    /// The FR-272 cause name.
    pub const fn name(self) -> &'static str {
        match self {
            Self::MalformedJson => "malformed-json",
            Self::MissingMember => "missing-member",
            Self::UnknownMember => "unknown-member",
            Self::WrongValueKind => "wrong-value-kind",
            Self::InvalidValue => "invalid-value",
        }
    }
}

/// A located plan request refusal (FSpec FR-806); its category determines its exit.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("invalid_runtime_input/{}: {pointer}", cause.name())]
pub struct PlanRequestRefusal {
    /// The defect's pointer in the document the caller sent.
    pub pointer: String,
    /// The cause.
    pub cause: PlanRequestCause,
}

const MEMBERS: [&str; 8] = [
    "declaration",
    "initial",
    "policy",
    "limits",
    "accounting",
    "i2",
    "deadline_ms",
    "dwell_grid",
];

impl PlanRequest {
    /// Read `member`, the plan request object, whose own pointer in the
    /// caller's document is `pointer` (FSpec FR-805 "Request").
    ///
    /// # Errors
    /// [`PlanRequestRefusal`] at the first defect, in member order.
    #[implements("FSpec-FR-805-AC-13")]
    pub fn read(member: &Value, pointer: &str) -> Result<Self, PlanRequestRefusal> {
        let refuse = |path: &str, cause| PlanRequestRefusal {
            pointer: format!("{pointer}{path}"),
            cause,
        };
        let Value::Object(object) = member else {
            return Err(refuse("", PlanRequestCause::MalformedJson));
        };
        if let Some(unknown) = object.keys().find(|key| !MEMBERS.contains(&key.as_str())) {
            return Err(refuse(
                &format!("/{}", escape(unknown)),
                PlanRequestCause::UnknownMember,
            ));
        }
        let string = |name: &str| match object.get(name) {
            None => Ok(None),
            Some(Value::String(text)) => Ok(Some(text.clone())),
            Some(_) => Err(refuse(
                &format!("/{name}"),
                PlanRequestCause::WrongValueKind,
            )),
        };
        let declaration = string("declaration")?;
        let initial = string("initial")?;
        let policy = match object.get("policy") {
            None => Vec::new(),
            Some(Value::Array(names)) => {
                let mut seen = BTreeSet::new();
                let mut policy = Vec::with_capacity(names.len());
                for (index, name) in names.iter().enumerate() {
                    let Value::String(name) = name else {
                        return Err(refuse(
                            &format!("/policy/{index}"),
                            PlanRequestCause::WrongValueKind,
                        ));
                    };
                    if !seen.insert(name.clone()) {
                        return Err(refuse(
                            &format!("/policy/{index}"),
                            PlanRequestCause::InvalidValue,
                        ));
                    }
                    policy.push(name.clone());
                }
                policy
            }
            Some(_) => return Err(refuse("/policy", PlanRequestCause::WrongValueKind)),
        };
        let mut limits = PlanSearchLimits::default();
        match object.get("limits") {
            None => {}
            Some(Value::Object(members)) => {
                for (name, value) in members {
                    let path = format!("/limits/{}", escape(name));
                    let Some(limit) = PlanLimit::from_member(name) else {
                        return Err(refuse(&path, PlanRequestCause::UnknownMember));
                    };
                    limits.set(
                        limit,
                        positive(value).map_err(|cause| refuse(&path, cause))?,
                    );
                }
            }
            Some(_) => return Err(refuse("/limits", PlanRequestCause::WrongValueKind)),
        }
        let mut accounting = BTreeMap::new();
        match object.get("accounting") {
            None => {}
            Some(Value::Object(members)) => {
                for (name, value) in members {
                    let path = format!("/accounting/{}", escape(name));
                    let Some(setting) = AccountingSetting::from_counter(name) else {
                        return Err(refuse(&path, PlanRequestCause::UnknownMember));
                    };
                    accounting.insert(
                        setting,
                        positive(value).map_err(|cause| refuse(&path, cause))?,
                    );
                }
            }
            Some(_) => return Err(refuse("/accounting", PlanRequestCause::WrongValueKind)),
        }
        let i2_work_units = read_i2(object, pointer)?;
        let deadline_ms = match object.get("deadline_ms") {
            None => None,
            Some(Value::Number(number)) => match number.as_u64() {
                Some(value) => Some(value),
                None => return Err(refuse("/deadline_ms", PlanRequestCause::InvalidValue)),
            },
            Some(_) => return Err(refuse("/deadline_ms", PlanRequestCause::WrongValueKind)),
        };
        let dwell_grid = match object.get("dwell_grid") {
            None => None,
            Some(value) => {
                Some(exact_positive(value).map_err(|cause| refuse("/dwell_grid", cause))?)
            }
        };
        Ok(Self {
            declaration,
            initial,
            policy,
            limits,
            accounting,
            i2_work_units,
            deadline_ms,
            dwell_grid,
        })
    }

    /// Check the members the selected declaration's grammar requires: a
    /// state-model plan needs `initial` and admits no `dwell_grid`; a
    /// hybrid plan needs `dwell_grid` and admits no `initial` (FSpec
    /// FR-805, FR-819).
    ///
    /// # Errors
    /// [`PlanRequestRefusal`] naming the member.
    pub fn check_grammar(&self, hybrid: bool, pointer: &str) -> Result<(), PlanRequestRefusal> {
        let refuse = |member: &str, cause| {
            Err(PlanRequestRefusal {
                pointer: format!("{pointer}/{member}"),
                cause,
            })
        };
        match (hybrid, &self.initial, &self.dwell_grid) {
            (false, None, _) => refuse("initial", PlanRequestCause::MissingMember),
            (false, Some(_), Some(_)) => refuse("dwell_grid", PlanRequestCause::UnknownMember),
            (true, Some(_), _) => refuse("initial", PlanRequestCause::UnknownMember),
            (true, None, None) => refuse("dwell_grid", PlanRequestCause::MissingMember),
            (false, Some(_), None) | (true, None, Some(_)) => Ok(()),
        }
    }
}

/// An RFC 6901 reference token.
fn escape(token: &str) -> String {
    token.replace('~', "~0").replace('/', "~1")
}

/// Read the optional `i2` member: an object whose only member is `work_units`
/// (FSpec FR-805-AC-13), a positive integer bound on the I2 reader's work.
///
/// # Errors
/// [`PlanRequestRefusal`] at `<pointer>/i2` or the member's own pointer.
#[implements("FSpec-FR-805-AC-13")]
fn read_i2(
    object: &Map<String, Value>,
    pointer: &str,
) -> Result<Option<NonZeroU64>, PlanRequestRefusal> {
    let refuse = |path: String, cause| PlanRequestRefusal {
        pointer: format!("{pointer}{path}"),
        cause,
    };
    let Some(member) = object.get("i2") else {
        return Ok(None);
    };
    let Value::Object(members) = member else {
        return Err(refuse("/i2".to_owned(), PlanRequestCause::WrongValueKind));
    };
    if let Some(unknown) = members.keys().find(|key| key.as_str() != "work_units") {
        return Err(refuse(
            format!("/i2/{}", escape(unknown)),
            PlanRequestCause::UnknownMember,
        ));
    }
    members
        .get("work_units")
        .map(positive)
        .transpose()
        .map_err(|cause| refuse("/i2/work_units".to_owned(), cause))
}

/// A limit value: an unsigned 64-bit integer of at least 1 (FSpec FR-801
/// "Invalid values").
fn positive(value: &Value) -> Result<NonZeroU64, PlanRequestCause> {
    let Value::Number(number) = value else {
        return Err(PlanRequestCause::WrongValueKind);
    };
    number
        .as_u64()
        .and_then(NonZeroU64::new)
        .ok_or(PlanRequestCause::InvalidValue)
}

/// An exact positive rational in FSpec FR-181's typed `rational` or
/// `decimal` form (FSpec FR-805 `dwell_grid`).
fn exact_positive(value: &Value) -> Result<Rational, PlanRequestCause> {
    let Value::Object(object) = value else {
        return Err(PlanRequestCause::WrongValueKind);
    };
    let text = |name: &str| match object.get(name) {
        Some(Value::String(text)) => text.parse::<Integer>().ok(),
        _ => None,
    };
    let closed = |names: &[&str]| object.keys().all(|key| names.contains(&key.as_str()));
    let rational = match object.get("type").and_then(Value::as_str) {
        Some("rational") if closed(&["type", "numerator", "denominator"]) => {
            let (Some(numerator), Some(denominator)) = (text("numerator"), text("denominator"))
            else {
                return Err(PlanRequestCause::InvalidValue);
            };
            if denominator.is_zero() || denominator.is_negative() {
                return Err(PlanRequestCause::InvalidValue);
            }
            Rational::new(numerator, denominator).map_err(|_| PlanRequestCause::InvalidValue)?
        }
        Some("decimal") if closed(&["type", "coefficient", "scale"]) => {
            let (Some(coefficient), Some(scale)) = (text("coefficient"), text("scale")) else {
                return Err(PlanRequestCause::InvalidValue);
            };
            let scale: u64 = scale
                .to_string()
                .parse()
                .map_err(|_| PlanRequestCause::InvalidValue)?;
            Rational::from_integer(coefficient).divided_by_power_of_ten(scale)
        }
        _ => return Err(PlanRequestCause::WrongValueKind),
    };
    if rational.is_zero() || rational.numerator().is_negative() {
        return Err(PlanRequestCause::InvalidValue);
    }
    Ok(rational)
}

/// The FR-181 typed form an objective value is written in.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueForm {
    /// `{"type": "integer", "value": ...}`.
    Integer,
    /// `{"type": "decimal", "coefficient": ..., "scale": ...}` at `scale`.
    Decimal {
        /// The retained scale.
        scale: u32,
    },
    /// The normalized `{"type": "rational", ...}` form.
    Rational,
    /// The normalized rational form with its `unit`.
    Quantity {
        /// The unit symbol, e.g. `min`.
        unit: String,
    },
    /// The exact IEEE bits in their width's total-order value projection.
    Float {
        /// The binary32 or binary64 interchange width.
        width: IeeeWidth,
    },
}

impl ValueForm {
    /// `value` in this form; `None` for an integer or decimal form that
    /// cannot hold it exactly.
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

/// The objective as the outcome names it (FSpec FR-805 `objective`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlanObjective {
    /// `minimize` or `maximize`.
    pub direction: Direction,
    /// The objective's source text; `length` when the declaration has none.
    pub expression: String,
    /// The form its value is written in.
    pub form: ValueForm,
}

/// One plan step as the outcome writes it.
#[derive(Clone, Debug, PartialEq)]
pub struct RenderedStep {
    /// The operation's name.
    pub operation: String,
    /// `{parameter, value}` pairs in parameter order.
    pub arguments: Vec<(String, Value)>,
    /// The native FR-181 typed receiver, absent only for receiverless operations.
    pub receiver: Option<Value>,
    /// Canonical outcome ordinal, present only for multiple native outcomes.
    pub outcome_ordinal: Option<u64>,
    /// A timed model's exact delay, in its typed quantity form.
    pub delay: Option<Value>,
}

/// A reported plan as the outcome writes it.
#[derive(Clone, Debug, PartialEq)]
pub struct RenderedPlan {
    /// The steps, in plan order.
    pub steps: Vec<RenderedStep>,
    /// The `length + 1` states from the initial state.
    pub states: Vec<Value>,
}

/// FSpec FR-805 "Categories and exits": the exit of `status`.
#[implements("FR-1010-AC-4")]
pub const fn exit_code(status: PlanStatus) -> u8 {
    match status {
        PlanStatus::Optimal | PlanStatus::Feasible => 0,
        PlanStatus::Infeasible => 10,
        PlanStatus::Incomplete | PlanStatus::Inconclusive => 22,
    }
}

/// The exit of an `unsupported` plan outcome (FSpec FR-819).
pub const UNSUPPORTED_EXIT: u8 = 21;

#[implements("FR-1010-AC-4")]
const fn status_name(status: PlanStatus) -> &'static str {
    match status {
        PlanStatus::Optimal => "optimal",
        PlanStatus::Feasible => "feasible",
        PlanStatus::Infeasible => "infeasible",
        PlanStatus::Incomplete => "incomplete",
        PlanStatus::Inconclusive => "inconclusive",
    }
}

/// The identity members every outcome document carries.
#[derive(Clone, Copy, Debug)]
pub struct OutcomeHeader<'h> {
    /// The checked package identity.
    pub package: &'h str,
    /// The selected declaration.
    pub declaration: &'h str,
    /// The objective.
    pub objective: &'h PlanObjective,
    /// The limits in force.
    pub limits: &'h PlanSearchLimits,
}

/// Write `result` as a `filament.plan-outcome/v1` document, `plan` being
/// its reported plan rendered (FSpec FR-805 "Members by status").
///
/// # Errors
/// Returns the original native failure before writing a plan document.
#[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
#[implements("FR-262-AC-14")]
pub fn plan_outcome(
    header: OutcomeHeader<'_>,
    result: &mut PlanResult,
    plan: Option<&RenderedPlan>,
    mut output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
) -> Result<Value, fsl_analyze::plan_search::PlanSearchError> {
    if matches!(result.cause, Some(PlanStopCause::NativeFailure(_))) {
        if let Some(PlanStopCause::NativeFailure(original)) = result.cause.take() {
            return Err(*original);
        }
    }
    let reported = result.plan.is_some();
    let objective_value = result
        .objective
        .as_ref()
        .filter(|_| reported)
        .and_then(|value| header.objective.form.write(value));
    let mut objective = objective_member(header.objective, objective_value);
    if let Some(step) = result.negative_step {
        objective["negative_step"] = json!(step);
    }
    let certificate = result.certificate.as_ref().and_then(|report| {
        // An `incomplete` result keeps only a rejected closure certificate
        // (FSpec FR-805 "Members by status").
        if result.status == PlanStatus::Incomplete
            && !matches!(
                result.cause,
                Some(PlanStopCause::CertificateRejected { .. })
            )
        {
            return None;
        }
        let mut written = json!({"type": report.kind.name(), "entries": report.entries});
        match &report.outcome {
            CertificateOutcome::Accepted => written["outcome"] = json!("accepted"),
            CertificateOutcome::Rejected { rule, entry } => {
                written["outcome"] = json!("rejected");
                written["rule"] = json!(rule.name());
                written["entry"] = json!(entry);
            }
        }
        Some(written)
    });
    let certification = match (result.certified, reported) {
        (true, _) => json!("certified"),
        (false, true) => json!("uncertified"),
        (false, false) => Value::Null,
    };
    let plan_member = match plan.filter(|_| reported) {
        Some(plan) => json!({
            "length": plan.steps.len(),
            "steps": plan.steps.iter().enumerate().map(|(index, step)| {
                let mut written = json!({"index": index, "operation": step.operation,
                    "arguments": step.arguments.iter().map(|(parameter, value)|
                        json!({"parameter": parameter, "value": value})).collect::<Vec<_>>()});
                if let Some(receiver) = &step.receiver { written["receiver"] = receiver.clone(); }
                if let Some(ordinal) = step.outcome_ordinal { written["outcome_ordinal"] = json!(ordinal); }
                if let Some(delay) = &step.delay {
                    written["delay"] = delay.clone();
                }
                written
            }).collect::<Vec<_>>(),
            "states": plan.states,
        }),
        None => Value::Null,
    };
    let replay = match plan.filter(|_| reported) {
        Some(plan) => json!({"outcome": "reproduced", "steps": plan.steps.len()}),
        None => Value::Null,
    };
    let mut document = header_members(header, status_name(result.status), objective);
    document.insert("plan".to_owned(), plan_member);
    document.insert("replay".to_owned(), replay);
    document.insert("certificate".to_owned(), certificate.unwrap_or(Value::Null));
    document.insert("certification".to_owned(), certification);
    let bound = result.bound.as_ref().and_then(|bound| {
        header.objective.form.write(&bound.value).map(|value| {
            json!({
                "side": "lower",
                "value": value,
                "attained": bound.attained,
            })
        })
    });
    document.insert("bound".to_owned(), bound.unwrap_or(Value::Null));
    document.insert(
        "explored".to_owned(),
        json!({"states": result.explored.states, "work": result.explored.work,
            "nan_objectives": result.explored.nan_objectives,
            "undefined_objectives": result.explored.undefined_objectives}),
    );
    document.insert("limits".to_owned(), limits_member(header.limits));
    document.insert(
        "cause".to_owned(),
        result
            .cause
            .take()
            .map(|cause| cause_member(cause, output_owner.as_deref_mut()))
            .transpose()?
            .unwrap_or(Value::Null),
    );
    Ok(Value::Object(document))
}

/// Write an `unsupported` plan outcome with the FR-193 `cause`, every
/// no-plan member `null` and zero explored counts (FSpec FR-805, FR-819).
pub fn unsupported_outcome(header: OutcomeHeader<'_>, cause: Value) -> Value {
    let objective = objective_member(header.objective, None);
    let mut document = header_members(header, "unsupported", objective);
    for member in ["plan", "replay", "certificate", "certification", "bound"] {
        document.insert(member.to_owned(), Value::Null);
    }
    document.insert(
        "explored".to_owned(),
        json!({"states": 0, "work": 0, "nan_objectives": 0, "undefined_objectives": 0}),
    );
    document.insert("limits".to_owned(), limits_member(header.limits));
    document.insert("cause".to_owned(), cause);
    Value::Object(document)
}

fn objective_member(objective: &PlanObjective, value: Option<Value>) -> Value {
    json!({
        "direction": match objective.direction {
            Direction::Minimize => "minimize",
            Direction::Maximize => "maximize",
        },
        "expression": objective.expression,
        "value": value.unwrap_or(Value::Null),
    })
}

fn header_members(header: OutcomeHeader<'_>, status: &str, objective: Value) -> Map<String, Value> {
    let mut document = Map::new();
    document.insert("format".to_owned(), json!("filament.plan-outcome/v1"));
    document.insert("package".to_owned(), json!(header.package));
    document.insert("declaration".to_owned(), json!(header.declaration));
    document.insert("status".to_owned(), json!(status));
    document.insert("objective".to_owned(), objective);
    document
}

fn limits_member(limits: &PlanSearchLimits) -> Value {
    Value::Object(
        limits
            .by_setting()
            .into_iter()
            .map(|(setting, value)| (setting.to_owned(), json!(value)))
            .collect(),
    )
}

#[implements("FR-1010-AC-4", "FR-1021-AC-3")]
#[implements("FR-262-AC-14")]
fn cause_member(
    cause: PlanStopCause,
    mut output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
) -> Result<Value, fsl_analyze::plan_search::PlanSearchError> {
    Ok(match cause {
        PlanStopCause::NativeFailure(original) => return Err(*original),
        PlanStopCause::LimitReached {
            limit,
            value,
            setting,
        } => json!({"type": "limit-reached", "limit": limit, "value": value, "setting": setting}),
        PlanStopCause::Cancelled(source) => json!({"type": "cancelled", "source": match source {
            CancelCause::Requested => "requested",
            CancelCause::Deadline => "deadline",
        }}),
        PlanStopCause::GridExhausted { dwell_grid } => {
            json!({"type": "grid-exhausted", "dwell_grid": rational(&dwell_grid)})
        }
        PlanStopCause::CertificateRejected { rule, entry } => {
            json!({"type": "certificate-rejected", "rule": rule.name(), "entry": entry})
        }
        PlanStopCause::ContractUndefined { clause, .. } => {
            json!({"type": "contract-undefined", "clause": clause})
        }
        PlanStopCause::InvariantUndetermined { invariant, .. } => {
            json!({"type": "invariant-undetermined", "invariant": invariant})
        }
        PlanStopCause::FamilySemanticIncomplete(mut cause) => {
            let mut value = json!({
                "type": "family-semantic-incomplete",
                "code": cause.code,
                "cause": cause.cause,
            });
            let owner = output_owner
                .as_deref_mut()
                .ok_or(fsl_analyze::plan_search::PlanSearchError::IncompleteProjectionPending)?;
            let projection =
                cause.project_fields(&mut |request| owner.admit_value_funding(request));
            if let Err(failure) = projection {
                match failure {
                    fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Unavailable => {}
                    fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Pending => {
                        return Err(
                            fsl_analyze::plan_search::PlanSearchError::IncompleteProjectionPending,
                        );
                    }
                    fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Funding(
                        filament_exact::ValueFundingError::Policy(error),
                    ) => {
                        return Err(fsl_analyze::plan_search::PlanSearchError::Output(
                            fsl_replay::CauseCodecError::IncompleteProjectionAdmission(error),
                        ));
                    }
                    fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Funding(
                        filament_exact::ValueFundingError::Allocation { requested },
                    ) => {
                        return Err(fsl_analyze::plan_search::PlanSearchError::Output(
                            fsl_replay::CauseCodecError::IncompleteProjectionNative(
                                fsl_replay::IncompleteProjectionNativeFailure::Allocation {
                                    requested,
                                },
                            ),
                        ));
                    }
                    fsl_foundation::semantic_incomplete::IncompleteProjectionFailure::Funding(
                        filament_exact::ValueFundingError::Capacity { requested },
                    ) => {
                        return Err(fsl_analyze::plan_search::PlanSearchError::Output(
                            fsl_replay::CauseCodecError::IncompleteProjectionNative(
                                fsl_replay::IncompleteProjectionNativeFailure::Capacity {
                                    requested,
                                },
                            ),
                        ));
                    }
                }
            }
            let fields = match cause.projected_fields() {
                Ok(fields) => fields
                    .map(|fields| fsl_replay::projected_fields_json(fields, owner))
                    .transpose()?,
                Err(
                    fsl_foundation::semantic_incomplete::IncompleteProjectionState::Unavailable,
                ) => None,
                Err(fsl_foundation::semantic_incomplete::IncompleteProjectionState::Pending) => {
                    return Err(
                        fsl_analyze::plan_search::PlanSearchError::IncompleteProjectionPending,
                    )
                }
            };
            if let Some(fields) = fields {
                value["fields"] = fields;
            }
            if let Some(index) = cause.occurrence_index {
                value["occurrence_index"] = json!(index);
            }
            if let Some(path) = cause.source_value_path() {
                value["value_path"] =
                    fsl_replay::runtime_value_path_json(path, output_owner.as_deref_mut())?;
            }
            value
        }
        PlanStopCause::RetainedFamilySemanticIncomplete(cause) => {
            let cause = cause.cause();
            let owner = output_owner
                .as_deref_mut()
                .ok_or(fsl_analyze::plan_search::PlanSearchError::IncompleteProjectionPending)?;
            let mut value = json!({
                "type": "family-semantic-incomplete",
                "code": cause.code,
                "cause": cause.cause,
            });
            if let Some(fields) = fsl_replay::incomplete_fields_json(cause, owner)? {
                value["fields"] = fields;
            }
            if let Some(index) = cause.occurrence_index {
                value["occurrence_index"] = json!(index);
            }
            if let Some(path) = cause.source_value_path() {
                value["value_path"] = fsl_replay::runtime_value_path_json(path, Some(owner))?;
            }
            value
        }
        PlanStopCause::MeterIncomplete(incomplete) => json!({
            "type": "limit-reached",
            "limit": incomplete.limit_kind.as_str(),
            "value": incomplete.limit,
            "setting": format!("accounting.{}", incomplete.limit_kind.as_str()),
        }),
        PlanStopCause::Inconclusive(cause) => json!({"type": cause.as_str()}),
    })
}

#[cfg(test)]
mod tests {
    use super::{cause_member, PlanRequest, PlanRequestCause, ValueForm};
    use filament_exact::{IeeeValue, IeeeWidth, Integer, Rational};
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    /// The carrier boundary does not encode a native constructor failure as a plan limit.
    #[test]
    #[ix_trace_rs::trace("FR-262-AC-14")]
    fn native_plan_stop_returns_the_original_failure_before_json() {
        use fsl_analyze::plan_search::{PlanSearchError, PlanStopCause, RuleStop};
        let stop = fsl_eval::simulation::ExpansionStop::allocation(usize::MAX);
        let original = PlanSearchError::Expansion(Box::new(stop));
        assert!(matches!(
            cause_member(PlanStopCause::NativeFailure(Box::new(original)), None),
            Err(PlanSearchError::Expansion(_)),
        ));
        let original =
            PlanSearchError::RuleStopped(Box::new(RuleStop::NativeConstruction(Box::new(stop))));
        assert!(matches!(
            cause_member(PlanStopCause::NativeFailure(Box::new(original)), None),
            Err(PlanSearchError::RuleStopped(_)),
        ));
    }

    fn refusal(member: Value) -> (String, &'static str) {
        let refusal = PlanRequest::read(&member, "/request/synthesis").unwrap_err();
        (refusal.pointer, refusal.cause.name())
    }

    /// FSpec FR-805-AC-4, FR-801-AC-7 and FR-805-AC-8: each malformed member
    /// refuses at its pointer under the host member.
    #[test]
    fn malformed_members_refuse_at_their_pointer() {
        let base = |extra: Value| {
            let mut member = json!({"declaration": "Reach", "initial": "s.json"});
            for (key, value) in extra.as_object().unwrap() {
                member[key] = value.clone();
            }
            member
        };
        for (extra, pointer, cause) in [
            (
                json!({"strategy": "greedy"}),
                "/request/synthesis/strategy",
                "unknown-member",
            ),
            (
                json!({"replay_plan": []}),
                "/request/synthesis/replay_plan",
                "unknown-member",
            ),
            (
                json!({"engines": "x"}),
                "/request/synthesis/engines",
                "unknown-member",
            ),
            (
                json!({"policy": ["P", "P"]}),
                "/request/synthesis/policy/1",
                "invalid-value",
            ),
            (
                json!({"policy": "P"}),
                "/request/synthesis/policy",
                "wrong-value-kind",
            ),
            (
                json!({"limits": {"max_work": 0}}),
                "/request/synthesis/limits/max_work",
                "invalid-value",
            ),
            (
                json!({"limits": {"max_work": -1}}),
                "/request/synthesis/limits/max_work",
                "invalid-value",
            ),
            (
                json!({"limits": {"max_work": 1.5}}),
                "/request/synthesis/limits/max_work",
                "invalid-value",
            ),
            (
                json!({"limits": {"max_work": "10"}}),
                "/request/synthesis/limits/max_work",
                "wrong-value-kind",
            ),
            (
                json!({"limits": {"max_steps": 1}}),
                "/request/synthesis/limits/max_steps",
                "unknown-member",
            ),
            (
                json!({"accounting": {"steps": 1}}),
                "/request/synthesis/accounting/steps",
                "unknown-member",
            ),
            (
                json!({"dwell_grid": 1}),
                "/request/synthesis/dwell_grid",
                "wrong-value-kind",
            ),
            (
                json!({"dwell_grid": {"type": "rational", "numerator": "0", "denominator": "1"}}),
                "/request/synthesis/dwell_grid",
                "invalid-value",
            ),
            (
                json!({"deadline_ms": -1}),
                "/request/synthesis/deadline_ms",
                "invalid-value",
            ),
        ] {
            assert_eq!(
                refusal(base(extra.clone())),
                (pointer.to_owned(), cause),
                "{extra}"
            );
        }
        let above: Value = serde_json::from_str(
            r#"{"declaration": "Reach", "initial": "s.json", "limits": {"max_work": 18446744073709551616}}"#,
        )
        .unwrap();
        assert_eq!(
            refusal(above),
            (
                "/request/synthesis/limits/max_work".to_owned(),
                "invalid-value"
            )
        );
        assert_eq!(refusal(json!([])).1, PlanRequestCause::MalformedJson.name());
    }

    /// FSpec FR-805-AC-13: the `i2` member states the I2 reader's work bound;
    /// an absent member leaves it unstated, and each malformed form refuses at
    /// its own pointer, bare and under a host `synthesis` member.
    #[test]
    #[trace("FSpec-FR-805-AC-13")]
    fn the_i2_member_states_the_reader_work_bound_or_refuses() {
        let read = |member: Value, pointer: &str| {
            PlanRequest::read(&member, pointer)
                .map(|request| request.i2_work_units.map(std::num::NonZeroU64::get))
        };
        let base = |i2: Value| json!({"declaration": "Reach", "initial": "s.json", "i2": i2});
        assert_eq!(
            read(base(json!({"work_units": 2_000_000})), "/request/synthesis"),
            Ok(Some(2_000_000))
        );
        assert_eq!(
            read(json!({"declaration": "Reach", "initial": "s.json"}), ""),
            Ok(None)
        );
        for pointer in ["", "/request/synthesis"] {
            for (i2, path, cause) in [
                (json!({"nodes": 1}), "/i2/nodes", "unknown-member"),
                (json!({"work_units": 0}), "/i2/work_units", "invalid-value"),
                (
                    json!({"work_units": "5"}),
                    "/i2/work_units",
                    "wrong-value-kind",
                ),
                (json!([]), "/i2", "wrong-value-kind"),
            ] {
                let refusal = read(base(i2.clone()), pointer).unwrap_err();
                assert_eq!(
                    (refusal.pointer, refusal.cause.name()),
                    (format!("{pointer}{path}"), cause),
                    "{i2}"
                );
            }
        }
    }

    /// FR-090-AC-27: planning's stopped cause retains dynamic family strings,
    /// arbitrary fields and occurrence identity.
    #[test]
    #[trace("FR-090-AC-27")]
    fn family_incomplete_plan_stop_preserves_owned_snapshot() {
        #[derive(Debug)]
        struct DynamicFields;

        impl filament_semantic_value::incomplete::IncompleteCoded for DynamicFields {
            fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
                filament_semantic_value::catalog::CatalogCode::new(
                    "unavailable_observation",
                    "missing-required-valuation",
                )
            }

            fn project_incomplete_fields(
                &self,
                output: &mut filament_semantic_value::catalog::projection::FieldFormatter<'_>,
            ) -> Result<Option<()>, filament_semantic_value::catalog::projection::ProjectionFailure>
            {
                output.text("dynamic-key", "field-value")?;
                Ok(Some(()))
            }
        }
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 256,
                output_bytes: 4096,
            },
        );
        let value = cause_member(
            fsl_analyze::plan_search::PlanStopCause::FamilySemanticIncomplete(Box::new(
                fsl_foundation::semantic_incomplete::SemanticIncomplete {
                    code: "unavailable_observation".to_owned(),
                    cause: "missing-required-valuation".to_owned(),
                    fields: fsl_foundation::semantic_incomplete::IncompleteFields::Unprojected,
                    occurrence_index: Some(2),
                    value_path: None,
                    source: Some(Box::new(DynamicFields)),
                },
            )),
            Some(&mut owner),
        )
        .unwrap();
        assert_eq!(
            value,
            json!({
                "type": "family-semantic-incomplete",
                "code": "unavailable_observation",
                "cause": "missing-required-valuation",
                "fields": {"dynamic-key": "field-value"},
                "occurrence_index": 2,
            })
        );
        let meter_incomplete = filament_exact::Incomplete {
            limit_kind: filament_exact::LimitKind::ProjectionBytes,
            limit: 7,
            consumed: 7,
            next_charge: filament_exact::Integer::from(1_i64),
            charge_point: filament_exact::ChargePoint::FunctionCall,
        };
        assert_eq!(
            cause_member(
                fsl_analyze::plan_search::PlanStopCause::MeterIncomplete(meter_incomplete),
                Some(&mut owner),
            )
            .unwrap(),
            json!({
                "type": "limit-reached",
                "limit": "projection_bytes",
                "value": 7,
                "setting": "accounting.projection_bytes",
            })
        );
    }

    /// FSpec FR-801-AC-7: an override replaces only its member.
    #[test]
    fn a_limit_override_replaces_only_its_member() {
        let request = PlanRequest::read(
            &json!({"declaration": "Reach", "initial": "s.json", "limits": {"max_states": 500}}),
            "/request/synthesis",
        )
        .unwrap();
        let limits = request.limits.by_setting();
        assert_eq!(limits["plan_search.max_states"], 500);
        assert_eq!(limits["plan_search.max_work"], 100_000_000);
        assert_eq!(limits["plan_search.max_certificate_entries"], 16_777_216);
        assert_eq!(limits["plan_search.max_check_work"], 100_000_000);
        assert_eq!(limits["plan_search.max_state_key_bytes"], 1_048_576);
    }

    /// FSpec FR-805-AC-8: a half time unit is admitted exactly, and the
    /// grammar decides which of `initial` and `dwell_grid` is required.
    #[test]
    fn the_dwell_grid_is_exact_and_the_grammar_selects_its_members() {
        let hybrid = PlanRequest::read(
            &json!({"declaration": "Reach",
                "dwell_grid": {"type": "rational", "numerator": "1", "denominator": "2"}}),
            "/request/synthesis",
        )
        .unwrap();
        let half = Rational::new(Integer::from(1_i64), Integer::from(2_i64)).unwrap();
        assert_eq!(hybrid.dwell_grid, Some(half));
        assert!(hybrid.check_grammar(true, "/request/synthesis").is_ok());
        assert_eq!(
            hybrid
                .check_grammar(false, "/request/synthesis")
                .unwrap_err()
                .pointer,
            "/request/synthesis/initial"
        );
        let with_initial = PlanRequest::read(
            &json!({"declaration": "Reach", "initial": "s.json",
                "dwell_grid": {"type": "decimal", "coefficient": "5", "scale": "1"}}),
            "/request/synthesis",
        )
        .unwrap();
        let refusal = with_initial
            .check_grammar(true, "/request/synthesis")
            .unwrap_err();
        assert_eq!(refusal.pointer, "/request/synthesis/initial");
        assert_eq!(refusal.cause, PlanRequestCause::UnknownMember);
    }

    /// FSpec FR-805-AC-3 and AC-7: values are written in the typed form,
    /// never as JSON numbers.
    #[test]
    #[trace("FSpec-FR-802-AC-5", "FSpec-FR-805-AC-3")]
    fn objective_values_are_written_in_the_typed_form() {
        let tenth =
            |count: i64| Rational::new(Integer::from(count), Integer::from(10_i64)).unwrap();
        assert_eq!(
            ValueForm::Decimal { scale: 2 }.write(&tenth(3)),
            Some(json!({"type": "decimal", "coefficient": "30", "scale": "2"}))
        );
        assert_eq!(
            ValueForm::Integer.write(&Rational::from_integer(Integer::from(3_i64))),
            Some(json!({"type": "integer", "value": "3"}))
        );
        assert_eq!(
            ValueForm::Rational
                .write(&Rational::new(Integer::from(6_i64), Integer::from(8_i64)).unwrap()),
            Some(json!({"type": "rational", "numerator": "3", "denominator": "4"}))
        );
        assert_eq!(
            ValueForm::Quantity {
                unit: "min".to_owned()
            }
            .write(&Rational::from_integer(Integer::from(60_i64))),
            Some(json!({"type": "rational", "numerator": "60", "denominator": "1", "unit": "min"}))
        );
        assert_eq!(
            ValueForm::Float {
                width: IeeeWidth::Binary32
            }
            .write(&Rational::from_integer(Integer::from(
                IeeeValue::binary32(0x8000_0000).total_order_key(),
            ))),
            Some(json!({"type":"float32", "bits":"80000000"}))
        );
        assert_eq!(
            ValueForm::Float {
                width: IeeeWidth::Binary64
            }
            .write(&Rational::from_integer(Integer::from(
                IeeeValue::binary64(0).total_order_key(),
            ))),
            Some(json!({"type":"float64", "bits":"0000000000000000"}))
        );
    }
}
