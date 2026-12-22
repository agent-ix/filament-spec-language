// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-447 "Hybrid claims": the S3 check of a `temporal` clause whose `over`
//! parameter is typed by a `hybrid` declaration, in place of the
//! model-subject rules (FR-123, FR-233), with the meaning FSpec FR-193
//! "Hybrid claims" gives it.

use std::collections::BTreeMap;

use filament_exact::{
    evaluate_rational_arithmetic, finish_rational_arithmetic, order_numbers, Bounds, Identifier,
    OrderedOperands, OrderingOperator, Outcome, Rational, RationalArithmetic, SemanticStop,
    Stop as KernelStop, StorageBudget,
};
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::temporal::{TemporalNodeId, TemporalOperator};
use fsl_forms::{
    ActivationForm, ExprNode, ExpressionForm, FairnessConstraintForm, OperatorInterval,
    QuantityForm, TemporalClauseForm, TemporalFormulaForm, TemporalNodeForm, TimedUpper,
    TypeFormHead,
};
use fsl_foundation::selection::AuthoredProfileSelection;
use fsl_foundation::walk::{fold_reserved, Entered, Fold, Kids, StorageReservation};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::callee::{kind_of, Callees};
use super::cause::MalformedReason;
use super::model::into_refusal;
use super::term::{lower, ClaimNames, Env, Kind, StepCounter, Stop};
use super::{
    CheckedHybridClaim, CheckedHybridModel, HybridActivation, HybridCapture, HybridCause,
    HybridClock, HybridFairness, HybridFormula, HybridHorizon, HybridInterval, HybridModelIndex,
    HybridTerm, LogicOp, ModeIndex, TransitionIndex, VariableIndex,
};
use crate::check::exact_ops::Exact;
use crate::check::probabilistic::{exact_value, ExactFault};
use crate::check::refusal::{CheckingLimitKind, SemanticCheckRefusal, TimeUnitCause};
use crate::check::stage_exec::stop_refusal;
use crate::check::time_units::TimeUnits;
use crate::check::Scope;
use filament_checked::model::temporal::TemporalProfile;

/// A hybrid claim as the assembler hands it to the check: the `temporal`
/// clause S2 built, its whole-declaration span, and the profile selection its
/// `using` alias resolved to.
#[derive(Clone, Debug)]
pub struct HybridClaimDeclaration {
    /// The clause as S2 built it.
    pub form: TemporalClauseForm,
    /// The span of the whole declaration.
    pub span: Span,
    /// The unit's profile selection the `using` alias names.
    pub selection: AuthoredProfileSelection,
}

/// What the claims are checked against.
pub(in crate::check) struct ClaimInputs<'a> {
    /// The clean hybrid models, in source order.
    pub(in crate::check) models: &'a [CheckedHybridModel],
    /// Each clean model's position by declared name.
    pub(in crate::check) index: &'a BTreeMap<String, HybridModelIndex>,
    /// The type scope a capture's type resolves in.
    pub(in crate::check) scope: &'a Scope,
    /// The package's time units, for a timed interval's quantities.
    pub(in crate::check) units: &'a TimeUnits,
    /// The `s3.rational_bits` ceiling a quantity's magnitude is read under.
    pub(in crate::check) rational_bits: u64,
    /// The functions a term may call.
    pub(in crate::check) callees: &'a Callees<'a>,
    /// The package's node ceiling.
    pub(in crate::check) node_limit: u64,
    /// The stage's value limits and cancellation handle, under which interval
    /// bounds and horizons are computed.
    pub(in crate::check) bounds: &'a Bounds,
    /// The live byte owner of those computations.
    pub(in crate::check) storage: &'a StorageBudget,
}

/// What the check of a unit's hybrid claims produced.
pub(in crate::check) struct ClaimsChecked {
    /// The claims that checked clean, in source order.
    pub(in crate::check) claims: Vec<CheckedHybridClaim>,
    /// Every refusal, in source order.
    pub(in crate::check) refusals: Vec<SemanticCheckRefusal>,
}

/// Check each claim. A claim over a model that did not check clean is
/// skipped: the model's own refusals stand for it.
pub(in crate::check) fn check_claims(
    declarations: &[HybridClaimDeclaration],
    inputs: &ClaimInputs<'_>,
    nodes_used: &mut u64,
) -> ClaimsChecked {
    let mut checked = ClaimsChecked {
        claims: Vec::new(),
        refusals: Vec::new(),
    };
    let mut meter = StepCounter {
        used: nodes_used,
        limit: inputs.node_limit,
        exact: Exact::new(inputs.bounds, inputs.storage),
    };
    for declaration in declarations {
        let mut stops = Vec::new();
        let claim = match check_claim(declaration, inputs, &mut meter, &mut stops) {
            Ok(claim) => claim,
            Err(stop) => {
                // A kernel stop (cancellation or a value limit) ends the
                // check of every later claim too.
                checked.refusals.extend(stops.into_iter().map(into_refusal));
                checked
                    .refusals
                    .push(stop_refusal(&Location::root(Origin::Expression), &stop));
                break;
            }
        };
        // A node ceiling reached or a kernel stop met while lowering a term
        // ends the check of every later claim too.
        let limit_reached = stops
            .iter()
            .any(|stop| matches!(stop, Stop::Limit { .. } | Stop::Stopped(_)));
        let clean = stops.is_empty();
        checked.refusals.extend(stops.into_iter().map(into_refusal));
        if let (Some(claim), true) = (claim, clean) {
            checked.claims.push(claim);
        }
        if limit_reached {
            break;
        }
    }
    checked
}

fn cause(cause: HybridCause) -> Stop {
    Stop::Cause(cause)
}

/// The identifier `name` spells, else the `InvalidName` refusal.
fn identifier(
    name: &str,
    span: Span,
    exact: Exact<'_>,
    stops: &mut Vec<Stop>,
) -> Option<Identifier> {
    match Identifier::construct(name.to_owned(), exact.bounds(), exact.storage()) {
        Ok(identifier) => Some(identifier),
        Err(KernelStop::Semantic(SemanticStop::InvalidIdentifier)) => {
            stops.push(Stop::Cause(HybridCause::Malformed {
                reason: MalformedReason::InvalidName,
                span,
            }));
            None
        }
        Err(stop) => {
            stops.push(Stop::Stopped(stop));
            None
        }
    }
}

fn root_span(form: &ExpressionForm) -> Span {
    form.spans
        .span(form.spans.root())
        .unwrap_or(Span { start: 0, end: 0 })
}

/// `form` lowered to a term of `kind`, else the refusal its root gives.
fn typed(
    form: &ExpressionForm,
    kind: Kind,
    env: &Env<'_>,
    meter: &mut StepCounter<'_>,
    stops: &mut Vec<Stop>,
) -> Option<HybridTerm> {
    match lower(form, env, meter) {
        Ok(lowered) if lowered.kind == kind => Some(lowered.term),
        Ok(_) => {
            stops.push(cause(match kind {
                Kind::Boolean => HybridCause::NonBoolean {
                    span: root_span(form),
                },
                Kind::Real => HybridCause::TypeMismatch {
                    span: root_span(form),
                },
            }));
            None
        }
        Err(stop) => {
            stops.push(stop);
            None
        }
    }
}

/// The checked claim, `None` when it refused (its refusals are in `stops`).
///
/// # Errors
///
/// The kernel stop met while computing an interval bound or the horizon.
fn check_claim(
    declaration: &HybridClaimDeclaration,
    inputs: &ClaimInputs<'_>,
    meter: &mut StepCounter<'_>,
    stops: &mut Vec<Stop>,
) -> Result<Option<CheckedHybridClaim>, KernelStop> {
    let form = &declaration.form;
    let TypeFormHead::Name(model_name) = &form.over.value_type.head else {
        return Ok(None);
    };
    let Some(&model_index) = inputs.index.get(&model_name.name) else {
        return Ok(None);
    };
    let Some(model) = inputs.models.get(model_index.get()) else {
        return Ok(None);
    };

    let profile = match crate::check::temporal_profile_from_identity(
        &declaration.selection.selection.identity,
    ) {
        Some(profile) => profile,
        None => {
            stops.push(cause(HybridCause::NotTemporalProfile {
                alias: form.profile.alias.clone(),
                span: form.profile.span,
            }));
            return Ok(None);
        }
    };

    let clock = match &form.clock {
        None => Some(HybridClock::ModelTime),
        Some(written) => clock_of(
            &written.text,
            form.clock_clause_span.unwrap_or(written.span),
            stops,
        ),
    };

    let over = identifier(
        &form.over.name.name,
        form.over.name.span,
        meter.exact,
        stops,
    );

    let variables: BTreeMap<String, VariableIndex> = model
        .variables
        .iter()
        .enumerate()
        .map(|(position, variable)| {
            (
                variable.name.as_str().to_owned(),
                VariableIndex::new(position),
            )
        })
        .collect();
    let trigger = match &form.activation {
        ActivationForm::Origin => None,
        ActivationForm::Each { parameter, .. } => Some(parameter.name.name.as_str()),
    };

    // Activation: the `on each` parameter is typed by the `over`
    // parameter's declaration; its guard reads the model, the activation
    // position, and no capture.
    let activation = match &form.activation {
        ActivationForm::Origin => Some(HybridActivation::Origin),
        ActivationForm::Each { parameter, when } => {
            let same_model = matches!(
                &parameter.value_type.head,
                TypeFormHead::Name(named) if named == model_name
            );
            if !same_model {
                stops.push(cause(HybridCause::TypeMismatch {
                    span: parameter.value_type.span,
                }));
            }
            let guard = when.as_ref().map(|guard| {
                let names = ClaimNames {
                    over: &form.over.name.name,
                    trigger,
                    captures: &[],
                };
                let env = Env {
                    variables: &variables,
                    reset: false,
                    claim: Some(&names),
                    callees: inputs.callees,
                };
                typed(guard, Kind::Boolean, &env, meter, stops)
            });
            let parameter = identifier(
                &parameter.name.name,
                parameter.name.span,
                meter.exact,
                stops,
            );
            match (same_model, parameter, guard) {
                (true, Some(parameter), None) => Some(HybridActivation::Each {
                    parameter,
                    guard: None,
                }),
                (true, Some(parameter), Some(Some(guard))) => Some(HybridActivation::Each {
                    parameter,
                    guard: Some(guard),
                }),
                _ => None,
            }
        }
    };

    // Captures, in source order, each over the earlier ones.
    let mut captures: Vec<HybridCapture> = Vec::new();
    let mut capture_kinds: Vec<(String, Kind)> = Vec::new();
    let mut first_capture: BTreeMap<&str, Span> = BTreeMap::new();
    let mut captures_ok = true;
    for capture in &form.captures {
        let written = &capture.parameter;
        if let Some(first) = first_capture.get(written.name.name.as_str()) {
            stops.push(cause(HybridCause::DuplicateCapture {
                name: written.name.name.clone(),
                first: *first,
                span: written.name.span,
            }));
            captures_ok = false;
            continue;
        }
        first_capture.insert(written.name.name.as_str(), written.name.span);
        // The name joins the captures later initializers and the body read
        // even when its own type or value refuses, so one defect refuses
        // once.
        let position = capture_kinds.len();
        capture_kinds.push((written.name.name.clone(), Kind::Real));
        let resolved = crate::check::type_form::resolve_form(
            &inputs
                .scope
                .for_declaration(&form.name.name, Exact::new(inputs.bounds, inputs.storage)),
            &written.value_type,
        );
        let ty = match resolved {
            Ok(ty) => ty,
            Err(crate::check::type_form::TypeFormError {
                fault: crate::check::type_form::TypeFormFault::Stopped(stop),
                ..
            }) => return Err(stop),
            Err(error) => {
                stops.push(cause(HybridCause::CaptureType {
                    fault: error.fault,
                    span: error.span,
                }));
                captures_ok = false;
                continue;
            }
        };
        let Some(kind) = kind_of(&ty) else {
            stops.push(cause(HybridCause::TypeMismatch {
                span: written.value_type.span,
            }));
            captures_ok = false;
            continue;
        };
        if let Some(slot) = capture_kinds.get_mut(position) {
            slot.1 = kind;
        }
        let names = ClaimNames {
            over: &form.over.name.name,
            trigger,
            captures: &capture_kinds[..position],
        };
        let env = Env {
            variables: &variables,
            reset: false,
            claim: Some(&names),
            callees: inputs.callees,
        };
        let value = typed(&capture.value, kind, &env, meter, stops);
        let capture_name = identifier(&written.name.name, written.name.span, meter.exact, stops);
        match (value, capture_name) {
            (Some(value), Some(capture_name)) => captures.push(HybridCapture {
                name: capture_name,
                ty,
                value,
            }),
            _ => captures_ok = false,
        }
    }

    // Fairness.
    let bounded = profile.is_bounded();
    let fairness = fairness(&form.fairness, bounded, model, stops);

    // The formula, under the claim's clock and profile.
    let names = ClaimNames {
        over: &form.over.name.name,
        trigger,
        captures: &capture_kinds,
    };
    let env = Env {
        variables: &variables,
        reset: false,
        claim: Some(&names),
        callees: inputs.callees,
    };
    let lowered = match clock {
        Some(clock) => formula(
            &form.formula,
            &Reading {
                clock,
                profile,
                inputs,
            },
            &env,
            meter,
            stops,
        )?,
        None => None,
    };

    let (Some(clock), Some(activation), Some(over), Some(formula)) =
        (clock, activation, over, lowered)
    else {
        return Ok(None);
    };
    if !captures_ok {
        return Ok(None);
    }
    let horizon = match hybrid_horizon(&formula, clock, &activation, inputs.bounds, inputs.storage)?
    {
        Ok(horizon) => horizon,
        Err(HorizonOutOfRange) => {
            stops.push(cause(HybridCause::HorizonOutOfRange {
                span: declaration.span,
            }));
            return Ok(None);
        }
    };
    let Some(fairness) = fairness else {
        return Ok(None);
    };
    Ok(Some(CheckedHybridClaim {
        model: model_index,
        profile,
        over,
        clock,
        activation,
        captures,
        fairness,
        formula,
        horizon,
    }))
}

/// The clock a `clock "..."` string binds: `model-time` or `model-steps`
/// (FSpec FR-252). A model subject has only these two bindings.
#[ix_trace_rs::string_edge]
fn clock_of(text: &str, span: Span, stops: &mut Vec<Stop>) -> Option<HybridClock> {
    if text == "model-time" {
        Some(HybridClock::ModelTime)
    } else if text == "model-steps" {
        Some(HybridClock::ModelSteps)
    } else {
        stops.push(cause(HybridCause::UnsupportedClock { span }));
        None
    }
}

/// Splits a fairness name into its mode segment and the optional target
/// segment: `S` or `S::T`. `None` for a name of more than two segments.
#[ix_trace_rs::string_edge]
fn fairness_segments(name: &str) -> Option<(&str, Option<&str>)> {
    let mut segments = name.split("::");
    let mode = segments.next()?;
    let target = segments.next();
    if segments.next().is_some() {
        return None;
    }
    Some((mode, target))
}

/// The checked fairness set: each constraint once, in source order of first
/// occurrence (FR-447 "Hybrid claims"). `None` when any refused.
fn fairness(
    written: &[FairnessConstraintForm],
    bounded: bool,
    model: &CheckedHybridModel,
    stops: &mut Vec<Stop>,
) -> Option<Vec<HybridFairness>> {
    let mut checked: Vec<HybridFairness> = Vec::new();
    let mut ok = true;
    for constraint in written {
        if bounded {
            stops.push(cause(HybridCause::FairnessUnderBoundedProfile {
                span: constraint.span,
            }));
            ok = false;
            continue;
        }
        let missing = || {
            cause(HybridCause::MissingName {
                name: constraint.operation.name.clone(),
                span: constraint.operation.span,
            })
        };
        let resolved = fairness_segments(&constraint.operation.name).and_then(|(mode, target)| {
            let mode_index = model
                .modes
                .iter()
                .position(|candidate| candidate.name.as_str() == mode)?;
            let target = match target {
                Some(target) => Some(
                    model
                        .modes
                        .iter()
                        .position(|candidate| candidate.name.as_str() == target)?,
                ),
                None => None,
            };
            let transitions: Vec<(ModeIndex, TransitionIndex)> = model
                .modes
                .get(mode_index)?
                .transitions
                .iter()
                .enumerate()
                .filter(|(_, transition)| {
                    target.is_none_or(|target| transition.target.get() == target)
                })
                .map(|(position, _)| (ModeIndex::new(mode_index), TransitionIndex::new(position)))
                .collect();
            (!transitions.is_empty()).then_some((transitions, target.map(ModeIndex::new)))
        });
        let Some((transitions, named_target)) = resolved else {
            stops.push(missing());
            ok = false;
            continue;
        };
        let checked_constraint = HybridFairness {
            kind: constraint.kind.unwrap_or(FairnessKind::Weak),
            granularity: constraint.granularity.unwrap_or(FairnessGranularity::Whole),
            named_target,
            transitions,
        };
        if !checked.contains(&checked_constraint) {
            checked.push(checked_constraint);
        }
    }
    ok.then_some(checked)
}

/// How a claim's intervals and `holds` atoms are read.
struct Reading<'a> {
    clock: HybridClock,
    profile: TemporalProfile,
    inputs: &'a ClaimInputs<'a>,
}

/// One bound of a timed interval converted exactly to seconds.
fn quantity_seconds(quantity: &QuantityForm, reading: &Reading<'_>) -> Result<Rational, Stop> {
    let inputs = reading.inputs;
    let exact = Exact::new(inputs.bounds, inputs.storage);
    let magnitude = exact_value(&quantity.magnitude, inputs.rational_bits, exact).map_err(
        |fault| match fault {
            ExactFault::ZeroDenominator => cause(HybridCause::ZeroDenominator {
                span: quantity.magnitude.span,
            }),
            ExactFault::AboveCeiling { bits } => Stop::Limit {
                kind: CheckingLimitKind::RationalBits,
                limit: inputs.rational_bits,
                actual: u128::from(bits),
            },
            ExactFault::Stopped(stop) => Stop::Stopped(stop),
        },
    )?;
    let time_error = |reason| match reason {
        TimeUnitCause::Stopped(stop) => Stop::Stopped(stop),
        reason => cause(HybridCause::TimeQuantity {
            cause: Box::new(reason),
            span: quantity.unit.span,
        }),
    };
    // A hybrid model is a timed subject in unit second.
    let target = inputs
        .units
        .target(SECOND, exact)
        .map_err(time_error)?
        .ok_or_else(|| {
            cause(HybridCause::TypeMismatch {
                span: quantity.span,
            })
        })?;
    inputs
        .units
        .convert(&magnitude, &quantity.unit.name, &target, exact)
        .map_err(time_error)
}

/// The unit a hybrid model's time is counted in (FSpec FR-252: "a hybrid
/// model is a timed subject in unit second").
const SECOND: &str = "s";

/// The kernel value of a completed operation, else its stop.
fn completed<T>(outcome: Outcome<T>) -> Result<T, KernelStop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// The whole number `value` as an exact rational under the claim's bounds.
fn whole(value: u64, bounds: &Bounds, storage: &StorageBudget) -> Result<Rational, KernelStop> {
    completed(finish_rational_arithmetic(
        i128::from(value),
        1,
        None,
        bounds,
        storage,
    ))
}

/// An operator's interval, converted to exact bounds and checked against the
/// claim's clock and profile (FR-447 "Intervals"). The inner error is the
/// claim's refusal.
///
/// # Errors
///
/// The kernel stop met while building or ordering a bound.
fn interval(
    written: Option<&OperatorInterval>,
    operator_span: Span,
    reading: &Reading<'_>,
) -> Result<Result<Option<HybridInterval>, Stop>, KernelStop> {
    let (bounds, storage) = (reading.inputs.bounds, reading.inputs.storage);
    let fit = |span| {
        cause(HybridCause::ProfileFit {
            profile: reading.profile,
            span,
        })
    };
    let Some(written) = written else {
        // An operator with no interval is admitted only where the profile
        // admits an unbounded operator.
        return Ok(if reading.profile.is_bounded() {
            Err(fit(operator_span))
        } else {
            Ok(None)
        });
    };
    let (interval, span) = match written {
        OperatorInterval::Steps(steps) => {
            let upper = match steps.upper {
                fsl_forms::IntervalUpper::Finite(upper) => Some(whole(upper, bounds, storage)?),
                fsl_forms::IntervalUpper::Open => None,
            };
            (
                HybridInterval {
                    source: None,
                    lower: whole(steps.lower, bounds, storage)?,
                    lower_open: false,
                    upper_open: upper.is_none(),
                    upper,
                },
                steps.span,
            )
        }
        OperatorInterval::Timed(timed) => {
            if reading.clock == HybridClock::ModelSteps {
                return Ok(Err(cause(HybridCause::TypeMismatch { span: timed.span })));
            }
            let upper = match &timed.upper {
                TimedUpper::Finite(quantity) => match quantity_seconds(quantity, reading) {
                    Ok(upper) => Some(upper),
                    Err(stop) => return Ok(Err(stop)),
                },
                TimedUpper::Open => None,
            };
            let lower = match quantity_seconds(&timed.lower, reading) {
                Ok(lower) => lower,
                Err(stop) => return Ok(Err(stop)),
            };
            (
                HybridInterval {
                    source: None,
                    lower,
                    lower_open: !timed.lower_closed,
                    upper_open: upper.is_none() || !timed.upper_closed,
                    upper,
                },
                timed.span,
            )
        }
    };
    if let Some(upper) = &interval.upper {
        let inverted = completed(order_numbers(
            OrderingOperator::Greater,
            OrderedOperands::Rationals(&interval.lower, upper),
            bounds,
            storage,
        ))? || (interval.lower == *upper
            && (interval.lower_open || interval.upper_open));
        if inverted {
            return Ok(Err(cause(HybridCause::InvalidInterval { span })));
        }
    }
    let timed_profile = reading.profile == TemporalProfile::Timed;
    if !timed_profile {
        // An integer profile: whole bounds, both ends closed, and `*` only
        // where the profile admits an unbounded operator.
        let whole_bounds =
            interval.lower.is_integer() && interval.upper.as_ref().is_none_or(Rational::is_integer);
        let closed = !interval.lower_open && (interval.upper.is_none() || !interval.upper_open);
        let finite = interval.upper.is_some() || !reading.profile.is_bounded();
        if !(whole_bounds && closed && finite) {
            return Ok(Err(fit(span)));
        }
    }
    Ok(Ok(Some(interval)))
}

/// The claim's formula.
type Lowered = HybridFormula;

/// The lowered formula, `None` when it refused (its refusals are in `stops`).
///
/// # Errors
///
/// The kernel stop met while building an interval.
fn formula(
    form: &TemporalFormulaForm,
    reading: &Reading<'_>,
    env: &Env<'_>,
    meter: &mut StepCounter<'_>,
    stops: &mut Vec<Stop>,
) -> Result<Option<Lowered>, KernelStop> {
    let total = form.nodes().len();
    // An operator's operands follow it in the arena, so a descending pass
    // sees every operand before its operator.
    let mut built: Vec<Option<Lowered>> = (0..total).map(|_| None).collect();
    let mut ok = true;
    for (id, node) in form.iter().collect::<Vec<_>>().into_iter().rev() {
        let lowered = match node {
            TemporalNodeForm::Constant { value, .. } => {
                Some(HybridFormula::Holds(HybridTerm::Boolean(*value)))
            }
            TemporalNodeForm::Holds { condition, .. } => {
                if condition.expression.iter().any(|node| {
                    matches!(
                        node.node(),
                        ExprNode::Indexed { .. } | ExprNode::StepLabel { .. } | ExprNode::Stutter
                    )
                }) {
                    stops.push(cause(HybridCause::HyperExpression {
                        span: root_span(condition),
                    }));
                    None
                } else {
                    typed(condition, Kind::Boolean, env, meter, stops).map(HybridFormula::Holds)
                }
            }
            TemporalNodeForm::AggregateAtom(atom) => {
                stops.push(cause(HybridCause::HyperExpression { span: atom.span }));
                None
            }
            TemporalNodeForm::Operator(operator) => {
                let mut operands = Vec::with_capacity(operator.operands.len());
                for operand in &operator.operands {
                    operands.push(take(&mut built, *operand));
                }
                let interval =
                    interval(operator.interval.as_ref(), operator.operator_span, reading)?;
                let interval = match interval {
                    Ok(interval) => Some(interval.map(|mut interval| {
                        interval.source = Some(super::IntervalSource {
                            ordinal: id.index(),
                        });
                        interval
                    })),
                    Err(stop) => {
                        stops.push(stop);
                        None
                    }
                };
                match (interval, operands.into_iter().collect::<Option<Vec<_>>>()) {
                    (Some(interval), Some(operands)) => {
                        combine(operator.operator, interval, operands)
                    }
                    _ => None,
                }
            }
        };
        ok &= lowered.is_some();
        if let Some(slot) = built.get_mut(id.index()) {
            *slot = lowered;
        }
    }
    let root = take(&mut built, form.root());
    Ok(if ok { root } else { None })
}

fn take(built: &mut [Option<Lowered>], id: TemporalNodeId) -> Option<Lowered> {
    built.get_mut(id.index())?.take()
}

/// `operator` applied to its lowered `operands` (source order).
fn combine(
    operator: TemporalOperator,
    interval: Option<HybridInterval>,
    mut operands: Vec<Lowered>,
) -> Option<Lowered> {
    let right = if operands.len() == 2 {
        operands.pop()
    } else {
        None
    };
    let left = operands.pop()?;
    match (operator, right) {
        (TemporalOperator::Not, None) => Some(HybridFormula::Not(Box::new(left))),
        (TemporalOperator::And | TemporalOperator::Or | TemporalOperator::Implies, Some(right)) => {
            let op = match operator {
                TemporalOperator::And => LogicOp::And,
                TemporalOperator::Or => LogicOp::Or,
                _ => LogicOp::Implies,
            };
            Some(HybridFormula::Logic(op, Box::new(left), Box::new(right)))
        }
        (TemporalOperator::Always, None) => Some(HybridFormula::Always(interval, Box::new(left))),
        (TemporalOperator::Eventually, None) => {
            Some(HybridFormula::Eventually(interval, Box::new(left)))
        }
        (TemporalOperator::Historically, None) => {
            Some(HybridFormula::Historically(interval, Box::new(left)))
        }
        (TemporalOperator::Once, None) => Some(HybridFormula::Once(interval, Box::new(left))),
        (TemporalOperator::Until, Some(right)) => Some(HybridFormula::Until(
            interval,
            Box::new(left),
            Box::new(right),
        )),
        (TemporalOperator::Release, Some(right)) => Some(HybridFormula::Release(
            interval,
            Box::new(left),
            Box::new(right),
        )),
        (TemporalOperator::Since, Some(right)) => Some(HybridFormula::Since(
            interval,
            Box::new(left),
            Box::new(right),
        )),
        (TemporalOperator::Triggered, Some(right)) => Some(HybridFormula::Triggered(
            interval,
            Box::new(left),
            Box::new(right),
        )),
        _ => None,
    }
}

/// The horizon of a claim with `formula` under `clock` and `activation`
/// (FR-447 "Horizon"): the reach of the formula, in seconds under
/// `model-time` and in positions under `model-steps`, and `None` for an
/// `each` activation or an unbounded formula. FSL's I2 read derives the
/// horizon of a claim from its formula nodes by this one rule. The formula
/// walk reserves its frames from `storage`, and its exact arithmetic runs
/// under `bounds` and `storage`.
///
/// The inner error is [`HorizonOutOfRange`]: a `model-steps` reach that is
/// not a whole number of positions that fits a `u64`.
///
/// # Errors
///
/// The kernel stop of a cancellation, a value limit or a storage refusal.
#[implements("FR-447-AC-13", "FR-940-AC-67")]
pub fn hybrid_horizon(
    formula: &HybridFormula,
    clock: HybridClock,
    activation: &HybridActivation,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<Option<HybridHorizon>, HorizonOutOfRange>, KernelStop> {
    if matches!(activation, HybridActivation::Each { .. }) {
        return Ok(Ok(None));
    }
    let mut reservation = StorageReservation::new(bounds, storage);
    let reach = match fold_reserved(&mut Reach { bounds, storage }, formula, &mut reservation) {
        Ok(reach) => reach?,
        Err(_) => {
            return Err(reservation
                .take_stop()
                .expect("a refused walk reservation keeps its kernel stop"))
        }
    };
    bounds.poll()?;
    Ok(finish_horizon(reach, clock))
}

fn finish_horizon(
    reach: Option<Rational>,
    clock: HybridClock,
) -> Result<Option<HybridHorizon>, HorizonOutOfRange> {
    let Some(reach) = reach else {
        return Ok(None);
    };
    match clock {
        HybridClock::ModelTime => Ok(Some(HybridHorizon::Seconds(reach))),
        HybridClock::ModelSteps => match reach.numerator().to_u64() {
            Some(positions) if reach.is_integer() => Ok(Some(HybridHorizon::Positions(positions))),
            _ => Err(HorizonOutOfRange),
        },
    }
}

/// A `model-steps` horizon that is not a whole number of positions that
/// fits a `u64`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("the formula's reach is not a whole number of positions that fits a u64")]
pub struct HorizonOutOfRange;

/// The reach of `formula` (`None` when unbounded): `r(Holds)` is 0, a future
/// operator's reach is its interval's upper bound plus its operands', and a
/// past operator reads only earlier positions.
struct Reach<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl<'f> Fold for Reach<'f> {
    type Node = &'f HybridFormula;
    type Frame = &'f HybridFormula;
    type Out = Option<Rational>;
    type Err = KernelStop;

    fn enter(
        &mut self,
        node: Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, Self::Out>, Self::Err> {
        self.bounds.poll()?;
        match node {
            HybridFormula::Holds(_) => return Ok(Entered::Done(Some(self.zero()?))),
            HybridFormula::Not(operand)
            | HybridFormula::Always(_, operand)
            | HybridFormula::Eventually(_, operand)
            | HybridFormula::Historically(_, operand)
            | HybridFormula::Once(_, operand) => kids.push(operand),
            HybridFormula::Logic(_, left, right)
            | HybridFormula::Until(_, left, right)
            | HybridFormula::Release(_, left, right)
            | HybridFormula::Since(_, left, right)
            | HybridFormula::Triggered(_, left, right) => {
                if kids.try_push(left).is_ok() {
                    kids.push(right);
                }
            }
        }
        Ok(Entered::Open(node))
    }

    fn exit(
        &mut self,
        formula: Self::Frame,
        kids: &mut [Self::Out],
    ) -> Result<Self::Out, Self::Err> {
        let left = kids[0].take();
        match formula {
            HybridFormula::Not(_) => Ok(left),
            HybridFormula::Always(interval, _) | HybridFormula::Eventually(interval, _) => {
                self.future(interval, left)
            }
            HybridFormula::Historically(interval, _) | HybridFormula::Once(interval, _) => {
                self.past(interval, left)
            }
            HybridFormula::Logic(..) => self.greater(left, kids[1].take()),
            HybridFormula::Until(interval, ..) | HybridFormula::Release(interval, ..) => {
                self.future(interval, self.greater(left, kids[1].take())?)
            }
            HybridFormula::Since(interval, ..) | HybridFormula::Triggered(interval, ..) => {
                self.greater(left, self.past(interval, kids[1].take())?)
            }
            HybridFormula::Holds(_) => unreachable!("leaves are settled when entered"),
        }
    }
}

impl Reach<'_> {
    fn zero(&self) -> Result<Rational, KernelStop> {
        whole(0, self.bounds, self.storage)
    }

    fn greater(
        &self,
        left: Option<Rational>,
        right: Option<Rational>,
    ) -> Result<Option<Rational>, KernelStop> {
        let (Some(left), Some(right)) = (left, right) else {
            return Ok(None);
        };
        let left_greater = completed(order_numbers(
            OrderingOperator::Greater,
            OrderedOperands::Rationals(&left, &right),
            self.bounds,
            self.storage,
        ))?;
        Ok(Some(if left_greater { left } else { right }))
    }

    fn future(
        &self,
        interval: &Option<HybridInterval>,
        operand: Option<Rational>,
    ) -> Result<Option<Rational>, KernelStop> {
        let upper = interval
            .as_ref()
            .and_then(|interval| interval.upper.as_ref());
        let (Some(upper), Some(operand)) = (upper, operand) else {
            return Ok(None);
        };
        completed(evaluate_rational_arithmetic(
            RationalArithmetic::Add(upper, &operand),
            None,
            self.bounds,
            self.storage,
        ))
        .map(Some)
    }

    fn past(
        &self,
        interval: &Option<HybridInterval>,
        operand: Option<Rational>,
    ) -> Result<Option<Rational>, KernelStop> {
        let Some(operand) = operand else {
            return Ok(None);
        };
        let reach = match interval {
            Some(interval) => completed(evaluate_rational_arithmetic(
                RationalArithmetic::Subtract(&operand, &interval.lower),
                None,
                self.bounds,
                self.storage,
            ))?,
            None => operand,
        };
        self.greater(Some(self.zero()?), Some(reach))
    }
}
