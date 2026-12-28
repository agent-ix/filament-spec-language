// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-750's in-process hybrid provider seam. The trait, the typed request and
//! the answer live beside [`SolverResult`] so a provider crate below layer A
//! implements [`HybridProvider`] without depending on `fsl-analyze`.

use std::collections::BTreeMap;
use std::fmt;

use filament_exact::{Cancel, Integer, NodeKey, Rational};
use fsl_package_base::wire_id::WireGraph;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    CheckedHybridClaim, CheckedHybridModel, CompareOp, HybridTerm, LogicOp, ModeIndex,
    VariableIndex,
};
use ix_trace_rs::implements;
use serde_json::Value;

use super::{SolverBudget, SolverCoverage, SolverMethod, SolverOutcome, SolverResult, SolverStop};
use crate::hybrid_replay::{
    read_certificate, CertificateRefusal, Expect, HybridCertificate, HybridCounterexample,
    HybridInput, RefusalCode,
};
use crate::hybrid_replay::{wire_ratio, HybridCheck, HybridReplayRefusal, UnsupportedConstruct};
use crate::proof_result::plugin_read::{
    read_hybrid_counterexample_for, read_plugin_basis, read_plugin_hybrid_counterexample_over,
    read_plugin_inconclusive_cause_over,
};
use crate::proof_result::{InconclusiveCause, PluginResultRefusal, ProofBasis, ValueFault};

/// One hybrid item's solve request (FR-750): the checked claim and the model
/// it ranges over, the resolved `hybrid.limits`, the FSpec FR-331 `options`
/// and the request's deadline.
#[derive(Clone, Debug)]
pub struct HybridSolveRequest<'a> {
    /// The selected model and claim and their checked function access.
    pub input: HybridInput<'a>,
    /// The graph of the package emitted for this request, which spells and
    /// reads a `Locus` node id ([`HybridAnswer::read_entry`]).
    pub wire: &'a WireGraph,
    /// The limits the solver runs under: each member the request left unset
    /// already takes the serving descriptor's published bound.
    pub budget: SolverBudget,
    /// The item's FSpec FR-331 `options`, each a string; an absent option
    /// takes the descriptor's published default.
    pub options: BTreeMap<String, String>,
    /// The request's own deadline in milliseconds (`AnalyzeLimits.deadline`),
    /// `None` when the caller supplied none.
    pub deadline_ms: Option<u64>,
    /// The open-loop schedule a hybrid plan asks the provider to validate.
    /// Ordinary hybrid analysis leaves this absent. Its exact dwell times
    /// and elapsed horizon are carried as FR-331 Rational objects by
    /// [`HybridPlanSchedule::to_wire`].
    pub plan_schedule: Option<&'a HybridPlanSchedule>,
}

/// A plan-specific hybrid request (FSpec FR-819). Unlike an ordinary
/// temporal claim, its goal is the frozen terminal mode of the generated
/// elapsed-time/step monitor.
#[derive(Clone, Debug)]
pub struct HybridPlanSolveRequest<'a> {
    /// The checked package graph the provider reads.
    pub graph: &'a SourceCheckedGraph,
    /// The package wire identities for the same graph.
    pub wire: &'a WireGraph,
    /// The hybrid model selected by the synthesis grammar.
    pub model: &'a CheckedHybridModel,
    /// The checked identity whose satisfaction expression is the generated
    /// plan goal/policy. The hybrid plan route uses its generated temporal
    /// goal clause; finite-domain plan synthesis uses the synthesis node.
    pub synthesis: &'a NodeKey,
    /// The exact dwell and target-mode sequence being validated.
    pub schedule: &'a HybridPlanSchedule,
    /// The terminal mode required by the checked plan goal.
    pub goal_mode: ModeIndex,
    /// The limits published by the selected engine, resolved for this run.
    pub budget: SolverBudget,
    /// The engine defaults or request values for its declared options.
    pub options: BTreeMap<String, String>,
    /// The request's deadline in milliseconds.
    pub deadline_ms: Option<u64>,
}

/// What a provider established about one hybrid plan candidate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HybridPlanVerdict {
    /// A sound enclosure or exact execution certificate validates the plan.
    Validated,
    /// A sound proof establishes that no execution can satisfy the plan goal.
    Infeasible,
    /// The provider could not decide within its admitted class or bounds.
    Inconclusive,
    /// The request uses a construct outside the provider's admitted class.
    Unsupported(String),
}

/// A plan-specific provider response. `trace` is raw FSpec FR-193 wire so
/// FSL can reject malformed exact-time bounds before it considers the
/// candidate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridPlanAnswer {
    /// The provider's disposition.
    pub verdict: HybridPlanVerdict,
    /// The witness trace, if the provider reports one.
    pub trace: Option<Value>,
    /// The exact schedule proof, when the provider claims validation.
    pub exact_certificate: Option<HybridPlanCertificate>,
}

/// A proof path through a singleton-initial exact schedule. Continuous
/// states are recomputed from the checked model during admission, not trusted
/// from provider-supplied boxes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridPlanCertificate {
    /// The initial entry whose exact singleton state starts the path.
    pub initial_entry: usize,
    /// The transition index taken at each dwell boundary.
    pub transitions: Vec<usize>,
}

impl HybridPlanAnswer {
    /// An inconclusive plan response with no trace.
    pub const fn inconclusive() -> Self {
        Self {
            verdict: HybridPlanVerdict::Inconclusive,
            trace: None,
            exact_certificate: None,
        }
    }

    /// Read every exact-time rational bound in an FR-193 trace before any
    /// candidate validation. A malformed bound is `invalid_result` at its
    /// member, including a JSON string where a Rational object is required.
    #[implements("FR-1021-AC-3")]
    ///
    /// # Errors
    /// The kernel stop the read raised under the fixed wire limits; the
    /// inner result judges the bounds.
    pub fn check_trace_bounds(
        &self,
    ) -> Result<Result<(), CertificateRefusal>, filament_exact::Stop> {
        let Some(trace) = &self.trace else {
            return Ok(Ok(()));
        };
        match check_plan_trace_bounds(trace) {
            Ok(()) => Ok(Ok(())),
            Err(TraceFailure::Refused(refusal)) => Ok(Err(refusal)),
            Err(TraceFailure::Stopped(stop)) => Err(stop),
        }
    }

    /// Verify the exact schedule certificate against the request's checked
    /// model, goal and schedule. A `Validated` result without this proof is
    /// never accepted by FSL.
    #[implements("FR-1021-AC-3")]
    #[implements("FR-1021-AC-4")]
    #[implements("FR-1021-AC-5", "FR-1021-AC-6")]
    ///
    /// # Errors
    /// The check's stop: a bound, the cancellation, the storage budget or a
    /// host allocation. The inner result judges the certificate.
    pub fn check_exact_certificate(
        &self,
        request: &HybridPlanSolveRequest<'_>,
    ) -> PlanCertificateCheck {
        let Some(certificate) = self.exact_certificate.as_ref() else {
            return Ok(Err(CertificateRefusal {
                pointer: "/certificate".to_owned(),
                code: RefusalCode::MissingMember,
            }));
        };
        check_exact_hybrid_plan_certificate(
            request.graph,
            request.model,
            request.schedule,
            request.goal_mode,
            certificate,
        )
    }
}

/// The fixed bounds of a plan certificate check, which has no caller limits:
/// generous counts, the coefficient size of an exact rational plan and no
/// cancellation handle of its own.
fn plan_check_bounds() -> crate::hybrid_replay::HybridCheckBounds {
    use crate::hybrid_replay::{HybridCheckBounds, HybridCheckLimits};
    HybridCheckBounds::new(
        HybridCheckLimits {
            max_boxes: 1_000_000,
            max_constraints: 1_000_000,
            max_witnesses: 1_000_000,
            max_coefficient_bits: 1 << 20,
        },
        filament_exact::Cancel::new(),
    )
}

/// Why a plan certificate check ended: the certificate is refused, or the
/// check stopped (a bound, the cancellation, the storage budget or a host
/// allocation), which is carried and never judged.
enum PlanFailure {
    Refused(CertificateRefusal),
    Stopped(HybridReplayRefusal),
}

/// The outcome of a plan certificate check: the inner result judges the
/// certificate; the outer error is the check's stop.
pub type PlanCertificateCheck = Result<Result<(), CertificateRefusal>, HybridReplayRefusal>;

/// `refusal` met while checking the certificate at `pointer`: a stop is
/// carried, any other refusal of the checked model refuses the certificate.
fn judged(refusal: HybridReplayRefusal, pointer: &str) -> PlanFailure {
    match refusal {
        HybridReplayRefusal::Stopped { .. }
        | HybridReplayRefusal::Arithmetic(filament_exact::Stop::Physical(_)) => {
            PlanFailure::Stopped(refusal)
        }
        _ => PlanFailure::Refused(certificate_refusal(pointer)),
    }
}

/// [`judged`] for a model read's stop.
fn read_judged(stop: crate::hybrid_replay::ReadStop, pointer: &str) -> PlanFailure {
    match stop {
        crate::hybrid_replay::ReadStop::Fault(refusal) => judged(refusal, pointer),
    }
}

/// Read a genuinely singleton initial hull independently of candidate sampling.
/// Every coordinate must be finite and exact; the complete point must satisfy
/// the initial entry and its invariant.
#[implements("FR-1021-AC-3")]
#[implements("FR-1021-AC-4")]
#[implements("FR-1021-AC-6")]
fn exact_hybrid_plan_initial_state(
    graph: &SourceCheckedGraph,
    model: &CheckedHybridModel,
    entry: usize,
    meter: &HybridCheck<'_>,
) -> Result<Vec<Rational>, PlanFailure> {
    use crate::hybrid_replay::ModelReader as HybridModelReader;

    let pointer = "/certificate/initial_entry";
    let at = |stop| read_judged(stop, pointer);
    let refused = || PlanFailure::Refused(certificate_refusal(pointer));
    let mut reader = HybridModelReader::new(graph, model, meter).map_err(at)?;
    if entry >= reader.initial_entries() {
        return Err(refused());
    }
    let initial = reader
        .initial_hull(entry)
        .map_err(at)?
        .ok_or_else(refused)?;
    if !initial.defined {
        return Err(refused());
    }
    let mut point_values = Vec::new();
    meter
        .growth(&mut point_values, initial.hull.len())
        .map_err(|refusal| judged(refusal, pointer))?;
    for interval in &initial.hull {
        let value = point(interval).ok_or_else(refused)?;
        point_values.push(
            meter
                .copy(value)
                .map_err(|refusal| judged(refusal, pointer))?,
        );
    }
    if reader.satisfies_initial(entry, &point_values).map_err(at)? {
        Ok(point_values)
    } else {
        Err(refused())
    }
}

/// Why a trace's bounds were not read: a refusal, or a kernel stop.
enum TraceFailure {
    Refused(CertificateRefusal),
    Stopped(filament_exact::Stop),
}

type Trace<T> = Result<T, TraceFailure>;

fn trace_refusal(pointer: String, code: RefusalCode) -> TraceFailure {
    TraceFailure::Refused(CertificateRefusal { pointer, code })
}

fn trace_member<'a>(value: &'a Value, member: &str, pointer: &str) -> Trace<&'a Value> {
    let Value::Object(object) = value else {
        return Err(trace_refusal(
            pointer.to_owned(),
            RefusalCode::WrongValueKind,
        ));
    };
    object
        .get(member)
        .ok_or_else(|| trace_refusal(format!("{pointer}/{member}"), RefusalCode::MissingMember))
}

fn check_trace_rational(value: &Value, pointer: &str) -> Trace<()> {
    let Value::Object(object) = value else {
        return Err(trace_refusal(
            pointer.to_owned(),
            RefusalCode::WrongValueKind,
        ));
    };
    if object
        .keys()
        .any(|key| !matches!(key.as_str(), "numerator" | "denominator"))
    {
        return Err(trace_refusal(
            pointer.to_owned(),
            RefusalCode::UnknownMember,
        ));
    }
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    let integer = |member: &str| -> Trace<Integer> {
        let member_pointer = format!("{pointer}/{member}");
        match object.get(member) {
            None => Err(trace_refusal(member_pointer, RefusalCode::MissingMember)),
            Some(Value::String(text)) => match Integer::parse_canonical(text, bounds, storage) {
                Ok(value) => Ok(value),
                Err(filament_exact::Stop::Semantic(_)) => {
                    Err(trace_refusal(member_pointer, RefusalCode::InvalidValue))
                }
                Err(stop) => Err(TraceFailure::Stopped(stop)),
            },
            Some(_) => Err(trace_refusal(member_pointer, RefusalCode::WrongValueKind)),
        }
    };
    let numerator = integer("numerator")?;
    let denominator = integer("denominator")?;
    match wire_ratio(&numerator, &denominator) {
        Ok(Some(_)) => Ok(()),
        Ok(None) => Err(trace_refusal(pointer.to_owned(), RefusalCode::InvalidValue)),
        Err(stop) => Err(TraceFailure::Stopped(stop)),
    }
}

fn check_trace_interval(value: &Value, pointer: &str) -> Trace<()> {
    let lower = trace_member(value, "lower", pointer)?;
    check_trace_rational(lower, &format!("{pointer}/lower"))?;
    let upper = trace_member(value, "upper", pointer)?;
    check_trace_rational(upper, &format!("{pointer}/upper"))
}

fn check_trace_time(value: &Value, pointer: &str) -> Trace<()> {
    let time = trace_member(value, "time", pointer)?;
    check_trace_interval(time, &format!("{pointer}/time"))
}

fn check_plan_trace_bounds(trace: &Value) -> Trace<()> {
    let start = trace_member(trace, "start", "/trace")?;
    check_trace_time(start, "/trace/start")?;
    if let Some(jumps) = trace.get("jumps") {
        let Value::Array(jumps) = jumps else {
            return Err(trace_refusal(
                "/trace/jumps".to_owned(),
                RefusalCode::WrongValueKind,
            ));
        };
        for (index, jump) in jumps.iter().enumerate() {
            let pointer = format!("/trace/jumps/{index}");
            if let Some(before) = jump.get("before") {
                check_trace_time(before, &format!("{pointer}/before"))?;
            }
            let state = trace_member(jump, "state", &pointer)?;
            check_trace_time(state, &format!("{pointer}/state"))?;
        }
    }
    if let Some(end) = trace.get("end") {
        check_trace_time(end, "/trace/end")?;
    }
    if let Some(delta) = trace.get("delta") {
        check_trace_rational(delta, "/trace/delta")?;
    }
    Ok(())
}

#[implements("FR-1021-AC-4")]
fn certificate_refusal(pointer: &str) -> CertificateRefusal {
    CertificateRefusal {
        pointer: pointer.to_owned(),
        code: RefusalCode::InvalidValue,
    }
}

#[implements("FR-1021-AC-4")]
fn point(value: &crate::hybrid_replay::Interval) -> Option<&Rational> {
    match (&value.lower, &value.upper) {
        (Some(lower), Some(upper)) if lower == upper => Some(lower),
        _ => None,
    }
}

#[implements("FR-1021-AC-3", "FR-1021-AC-4")]
fn mode_at_boundary(
    guard: &HybridTerm,
    before: &crate::hybrid_replay::HybridBox,
    after: &crate::hybrid_replay::HybridBox,
    rates: &[Rational],
    dwell: &Rational,
    meter: &HybridCheck<'_>,
) -> Result<bool, HybridReplayRefusal> {
    if contains_unsupported_boundary_logic(guard) {
        return Ok(false);
    }
    let mut pending = vec![guard];
    while let Some(term) = pending.pop() {
        match term {
            HybridTerm::Logic(LogicOp::And, left, right) => {
                pending.push(right);
                pending.push(left);
            }
            HybridTerm::Compare(operator, left, right)
                if comparison_at_boundary(
                    (*operator, left, right),
                    before,
                    after,
                    rates,
                    dwell,
                    meter,
                )? =>
            {
                return Ok(true);
            }
            _ => {}
        }
    }
    Ok(false)
}

#[implements("FR-1021-AC-3")]
fn contains_unsupported_boundary_logic(term: &HybridTerm) -> bool {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        match term {
            HybridTerm::Logic(LogicOp::And, left, right) => {
                pending.push(left);
                pending.push(right);
            }
            HybridTerm::Logic(LogicOp::Or | LogicOp::Implies, _, _) => return true,
            HybridTerm::Compare(_, left, right) | HybridTerm::Arithmetic(_, left, right) => {
                pending.push(left);
                pending.push(right);
            }
            HybridTerm::Negate(child) | HybridTerm::Not(child) => pending.push(child),
            HybridTerm::Conditional(condition, when_true, when_false) => {
                pending.push(condition);
                pending.push(when_true);
                pending.push(when_false);
            }
            HybridTerm::Call(_, arguments) => pending.extend(arguments),
            HybridTerm::Variable(_)
            | HybridTerm::ActivationVariable(_)
            | HybridTerm::Capture(_)
            | HybridTerm::Constant(_)
            | HybridTerm::Boolean(_) => {}
        }
    }
    false
}

#[implements("FR-1021-AC-3")]
fn comparison_at_boundary(
    (operator, left, right): (CompareOp, &HybridTerm, &HybridTerm),
    before: &crate::hybrid_replay::HybridBox,
    after: &crate::hybrid_replay::HybridBox,
    rates: &[Rational],
    dwell: &Rational,
    meter: &HybridCheck<'_>,
) -> Result<bool, HybridReplayRefusal> {
    let (variable, constant, operator) = match (left, right) {
        (HybridTerm::Variable(variable), HybridTerm::Constant(constant)) => {
            (*variable, constant, operator)
        }
        (HybridTerm::Constant(constant), HybridTerm::Variable(variable)) => {
            let operator = match operator {
                CompareOp::Eq => CompareOp::Eq,
                CompareOp::Ne => CompareOp::Ne,
                CompareOp::Lt => CompareOp::Gt,
                CompareOp::Le => CompareOp::Ge,
                CompareOp::Ge => CompareOp::Le,
                CompareOp::Gt => CompareOp::Lt,
            };
            (*variable, constant, operator)
        }
        _ => return Ok(false),
    };
    let index = variable.get();
    let (Some(start), Some(end), Some(rate)) = (
        before.get(index).and_then(point),
        after.get(index).and_then(point),
        rates.get(index),
    ) else {
        return Ok(false);
    };
    if dwell.numerator().is_negative() || dwell.numerator().is_zero() {
        return Ok(false);
    }
    let integrated = meter.add(start, &meter.mul(rate, dwell)?)?;
    if &integrated != end {
        return Ok(false);
    }
    Ok(match operator {
        CompareOp::Ge => {
            !rate.numerator().is_negative()
                && !rate.numerator().is_zero()
                && meter.compare(start, constant)? == std::cmp::Ordering::Less
                && end == constant
        }
        CompareOp::Le => {
            rate.numerator().is_negative()
                && meter.compare(start, constant)? == std::cmp::Ordering::Greater
                && end == constant
        }
        CompareOp::Eq => end == constant && start != constant && !rate.numerator().is_zero(),
        CompareOp::Ne | CompareOp::Lt | CompareOp::Gt => false,
    })
}

#[implements("FR-1021-AC-3")]
/// Check an exact candidate schedule against its checked hybrid model.
///
/// Unlike [`HybridPlanAnswer::check_exact_certificate`], this entry point
/// accepts the certificate's checked inputs directly and does not require a
/// provider request or synthesis node identity.
#[implements("FR-1021-AC-4")]
#[implements("FR-1021-AC-5", "FR-1021-AC-6")]
pub fn check_exact_hybrid_plan_certificate(
    graph: &SourceCheckedGraph,
    model: &CheckedHybridModel,
    schedule: &HybridPlanSchedule,
    goal_mode: ModeIndex,
    certificate: &HybridPlanCertificate,
) -> PlanCertificateCheck {
    match plan_certificate(graph, model, schedule, goal_mode, certificate) {
        Ok(()) => Ok(Ok(())),
        Err(PlanFailure::Refused(refusal)) => Ok(Err(refusal)),
        Err(PlanFailure::Stopped(stop)) => Err(stop),
    }
}

fn plan_certificate(
    graph: &SourceCheckedGraph,
    model: &CheckedHybridModel,
    schedule: &HybridPlanSchedule,
    goal_mode: ModeIndex,
    certificate: &HybridPlanCertificate,
) -> Result<(), PlanFailure> {
    use crate::hybrid_replay::{
        box_advance, box_tube, HybridCheck, ModelReader as HybridModelReader, ReadStop, Tri,
    };

    let refuse = |pointer: &str| PlanFailure::Refused(certificate_refusal(pointer));
    if schedule.dwells.len() != schedule.target_modes.len()
        || schedule.dwells.len() != certificate.transitions.len()
        || schedule
            .dwells
            .iter()
            .any(|dwell| dwell.numerator().is_negative())
    {
        return Err(refuse("/certificate/schedule"));
    }
    // No caller bounds reach this check: see `plan_check_bounds`.
    let bounds = plan_check_bounds();
    let meter = HybridCheck::certificate(&bounds);
    let mut reader = HybridModelReader::new(graph, model, &meter)
        .map_err(|stop| read_judged(stop, "/certificate/model"))?;
    if reader.initial_entries() != 1 {
        return Err(refuse("/certificate/initial_entry"));
    }
    if certificate.initial_entry >= reader.initial_entries() {
        return Err(refuse("/certificate/initial_entry"));
    }
    let initial = exact_hybrid_plan_initial_state(graph, model, certificate.initial_entry, &meter)?;
    let mut state = Vec::new();
    meter
        .growth(&mut state, initial.len())
        .map_err(|refusal| judged(refusal, "/certificate/initial_entry"))?;
    for value in initial {
        state.push(
            crate::hybrid_replay::Interval::point(value, &meter)
                .map_err(|refusal| judged(refusal, "/certificate/initial_entry"))?,
        );
    }
    let mut mode = reader.initial_mode(certificate.initial_entry);

    for (step, (dwell, &transition)) in schedule
        .dwells
        .iter()
        .zip(&certificate.transitions)
        .enumerate()
    {
        let pointer = format!("/certificate/transitions/{step}");
        let at = |refusal| judged(refusal, &pointer);
        let read_at = |stop| read_judged(stop, &pointer);
        let target = schedule.target_modes[step].get();
        if transition >= reader.transitions(mode) || reader.target(mode, transition) != target {
            return Err(refuse(&pointer));
        }
        let rates = reader.rates(mode, &state).map_err(read_at)?;
        let mut exact_rates = Vec::new();
        meter.growth(&mut exact_rates, rates.len()).map_err(at)?;
        for rate in &rates {
            let value = point(rate).ok_or_else(|| refuse(&pointer))?;
            exact_rates.push(meter.copy(value).map_err(at)?);
        }
        let tube = box_tube(&state, dwell, &rates, &meter).map_err(at)?;
        let mut validate_tube = || -> Result<bool, ReadStop> {
            if !reader.flow_defined(mode, &tube)?
                || reader.invariant(mode, &tube)? != (Tri::True, true)
                || !reader.picard_holds(mode, &state, &tube, dwell)?
            {
                return Ok(false);
            }
            // Picard inclusion encloses the flow but does not make its derivative
            // constant. Exact advancement needs the same singleton rates over
            // the whole tube, rather than their values at the starting point.
            Ok(reader.rates(mode, &tube)? == rates)
        };
        if !validate_tube().map_err(read_at)? {
            return Err(refuse(&pointer));
        }
        let before = state;
        state = box_advance(&before, dwell, &rates, &meter).map_err(at)?;
        for other in 0..reader.transitions(mode) {
            if other == transition {
                continue;
            }
            if reader.guard_reading(mode, other, &tube).map_err(read_at)? != Tri::False {
                return Err(refuse(&pointer));
            }
        }
        let guard = &model.modes[mode].transitions[transition].guard;
        let at_boundary =
            mode_at_boundary(guard, &before, &state, &exact_rates, dwell, &meter).map_err(at)?;
        if !at_boundary
            || reader
                .guard_reading(mode, transition, &state)
                .map_err(read_at)?
                != Tri::True
        {
            return Err(refuse(&pointer));
        }
        let fired = reader
            .fire(mode, transition, &state)
            .map_err(read_at)?
            .ok_or_else(|| refuse(&pointer))?;
        mode = target;
        state = fired.post;
    }
    if mode != goal_mode.get() {
        return Err(refuse("/certificate/final_mode"));
    }
    Ok(())
}

/// One candidate schedule for FSpec FR-819 hybrid plan synthesis.
///
/// Each target is the index of the transition's target mode in the checked
/// model. The dwell at that position is the exact time spent in the current
/// mode before taking that transition.
#[derive(Debug, Eq, PartialEq)]
pub struct HybridPlanSchedule {
    /// One exact dwell per transition.
    pub dwells: Vec<Rational>,
    /// Target mode indices, in transition order.
    pub target_modes: Vec<ModeIndex>,
}

impl HybridPlanSchedule {
    /// Exact elapsed time of this candidate, if the schedule is well formed.
    #[implements("FR-1021-AC-3")]
    ///
    /// # Errors
    /// The kernel stop the sum raised under the fixed wire limits: the
    /// schedule's own sum has no caller route.
    pub fn elapsed(&self) -> Result<Option<Rational>, filament_exact::Stop> {
        if self.dwells.len() != self.target_modes.len() {
            return Ok(None);
        }
        let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
        let mut sum = Rational::from_parts(&Integer::zero(), &Integer::one(), bounds, storage)?;
        for dwell in &self.dwells {
            if dwell.numerator().is_negative() {
                return Ok(None);
            }
            sum = match filament_exact::evaluate_rational_arithmetic(
                filament_exact::RationalArithmetic::Add(&sum, dwell),
                None,
                bounds,
                storage,
            ) {
                filament_exact::Outcome::Completed(value) => value,
                filament_exact::Outcome::Stopped(stop) => return Err(stop),
            };
        }
        Ok(Some(sum))
    }

    /// The exact schedule members on the provider wire (FR-331): dwell and
    /// elapsed values are Rational objects, never JSON numbers or typed
    /// FR-181 request values.
    #[implements("FR-1021-AC-3")]
    ///
    /// # Errors
    /// The kernel stop the sum or a spelling raised under the fixed wire
    /// limits.
    pub fn to_wire(&self) -> Result<Option<Value>, filament_exact::Stop> {
        let Some(elapsed) = self.elapsed()? else {
            return Ok(None);
        };
        let mut steps = Vec::new();
        steps.try_reserve_exact(self.dwells.len()).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: self.dwells.len().saturating_mul(size_of::<Value>()),
            })
        })?;
        for (dwell, target) in self.dwells.iter().zip(&self.target_modes) {
            steps.push(serde_json::json!({
                "delay": rational_wire(dwell)?,
                "operation": target.get(),
            }));
        }
        Ok(Some(serde_json::json!({
            "steps": steps,
            "elapsed": rational_wire(&elapsed)?,
        })))
    }
}

/// The `Rational` object of `value`, spelled under the fixed wire limits.
fn rational_wire(value: &Rational) -> Result<Value, filament_exact::Stop> {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    fsl_replay_base::shared_wire::RationalObject::value(value, bounds, storage)
}

#[cfg(test)]
mod plan_schedule_tests {
    use filament_exact::Rational;
    use fsl_replay_base::test_support::prelude::*;
    use fsl_semantics::check::{CompareOp, HybridTerm, LogicOp, VariableIndex};
    use ix_trace_rs::trace;

    use super::{
        mode_at_boundary, HybridPlanAnswer, HybridPlanSchedule, HybridPlanVerdict, ModeIndex,
        RefusalCode,
    };
    use crate::hybrid_replay::{q, HybridCheck, HybridReplayBounds, Interval};

    #[test]
    #[trace("FR-1021-AC-3")]
    fn a_plan_schedule_spells_exact_dwell_and_elapsed_rationals() {
        let eight = q(8);
        let schedule = HybridPlanSchedule {
            dwells: vec![eight],
            target_modes: vec![ModeIndex::new(1)],
        };

        assert_eq!(
            schedule
                .to_wire()
                .expect("wire spelling completes")
                .expect("the schedule is well formed"),
            serde_json::json!({
                "steps": [{
                    "delay": {"numerator": "8", "denominator": "1"},
                    "operation": 1,
                }],
                "elapsed": {"numerator": "8", "denominator": "1"},
            })
        );
    }

    #[test]
    #[trace("FR-1021-AC-1")]
    fn a_conjunctive_guard_requires_a_supported_boundary_crossing() {
        let zero = q(0);
        let one = q(1);
        let eight = q(8);
        let bounds = HybridReplayBounds::new(u64::MAX, filament_exact::Cancel::new());
        let meter = HybridCheck::replay(&bounds);
        let variable = HybridTerm::Variable(VariableIndex::new(0));
        let crossing = HybridTerm::Compare(
            CompareOp::Ge,
            Box::new(variable),
            Box::new(HybridTerm::Constant(eight.fixture_copy())),
        );
        let before = vec![Interval {
            lower: Some(zero.fixture_copy()),
            upper: Some(zero),
        }];
        let after = vec![Interval {
            lower: Some(eight.fixture_copy()),
            upper: Some(eight.fixture_copy()),
        }];

        let conjunction = HybridTerm::Logic(
            LogicOp::And,
            Box::new(crossing),
            Box::new(HybridTerm::Boolean(true)),
        );
        assert!(mode_at_boundary(
            &conjunction,
            &before,
            &after,
            std::slice::from_ref(&one),
            &eight,
            &meter
        )
        .expect("no stop"));

        let disjunction = HybridTerm::Logic(
            LogicOp::Or,
            Box::new(HybridTerm::Compare(
                CompareOp::Ge,
                Box::new(HybridTerm::Variable(VariableIndex::new(0))),
                Box::new(HybridTerm::Constant(eight.fixture_copy())),
            )),
            Box::new(HybridTerm::Boolean(false)),
        );
        assert!(!mode_at_boundary(
            &disjunction,
            &before,
            &after,
            std::slice::from_ref(&one),
            &eight,
            &meter
        )
        .expect("no stop"));

        let implication = HybridTerm::Logic(
            LogicOp::Implies,
            Box::new(HybridTerm::Boolean(true)),
            Box::new(HybridTerm::Compare(
                CompareOp::Ge,
                Box::new(HybridTerm::Variable(VariableIndex::new(0))),
                Box::new(HybridTerm::Constant(eight.fixture_copy())),
            )),
        );
        assert!(!mode_at_boundary(
            &implication,
            &before,
            &after,
            std::slice::from_ref(&one),
            &eight,
            &meter
        )
        .expect("no stop"));
    }

    #[test]
    #[trace("FR-1021-AC-3")]
    fn a_plan_witness_rejects_a_string_time_bound() {
        let answer = HybridPlanAnswer {
            verdict: HybridPlanVerdict::Inconclusive,
            trace: Some(serde_json::json!({
                "start": {"time": {
                    "lower": "8",
                    "upper": {"numerator": "8", "denominator": "1"}
                }},
                "jumps": []
            })),
            exact_certificate: None,
        };
        let refusal = answer
            .check_trace_bounds()
            .expect("trace bounds read completes")
            .unwrap_err();
        assert_eq!(refusal.pointer, "/trace/start/time/lower");
        assert_eq!(refusal.code, RefusalCode::WrongValueKind);
    }

    fn checked_plan(initial: &str) -> crate::spine::CheckedUnit {
        checked_plan_dynamics(initial, "1", "h >= 8")
    }

    fn checked_plan_dynamics(initial: &str, rate: &str, guard: &str) -> crate::spine::CheckedUnit {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile p = \"filament.temporal.infinite-trace/v1\";\n\
             hybrid Tank using p {{\n\
               initial {{ mode Fill when {{ {initial} }}; }}\n\
               mode Fill invariant {{ h <= 10 }} flow {{ h' = {rate}; }}\n\
                 transition to Drain when {{ {guard} }} reset {{ h = h }};\n\
               mode Drain invariant {{ h >= 0 }} flow {{ h' = -2; }}\n\
             }}\n\
             type Lengths = Int[0, 1];\n\
             synthesis Reach using p grammar Tank domain Lengths\n\
               satisfies {{ Reach.final.mode = Tank::Mode::Drain }};\n"
        );
        checked_plan_source(&source)
    }

    fn checked_plan_source(source: &str) -> crate::spine::CheckedUnit {
        let identity = fsl_foundation::SourceIdentity::new("plan-checker", "tank");
        let cancel = filament_exact::Cancel::new();
        let limits = crate::spine::SpineLimits::default();
        let parsed = crate::spine::parse(
            &crate::spine::ParseRequest {
                source: &identity,
                path: "tank.native",
                bytes: source.as_bytes(),
            },
            limits.source,
            &cancel,
        )
        .expect("the genuine plan source parses")
        .into_value();
        let packages = fsl_semantics::model::intake::ModelPackageInput::new();
        fsl_eval::simulation::test_route::with_ctx(|ctx| {
            let selected = crate::spine::select(
                &parsed,
                &packages,
                limits.model,
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("the plan needs no external model")
            .into_value();
            fsl_replay_spine::spine::source_fixture::fixture_check(
                (&parsed).into(),
                crate::spine::UnitCheckOptions::new(
                    "plan-checker".to_owned(),
                    &selected,
                    &crate::spine::DependencyInput::default(),
                    limits,
                    ctx.bounds(),
                    ctx.builder(),
                ),
            )
            .expect("the actual hybrid and synthesis declarations check")
        })
        .into_value()
    }

    fn check_plan(
        checked: &crate::spine::CheckedUnit,
        schedule: &HybridPlanSchedule,
        certificate: &super::HybridPlanCertificate,
    ) -> Result<(), super::CertificateRefusal> {
        let graph = checked.package().checker_record();
        let synthesis = &graph.hybrid_syntheses()[0];
        let model = &graph.hybrid_models()[synthesis.model().get()];
        let fsl_semantics::check::HybridPlanGoal::FinalMode { mode, equal: true } =
            synthesis.goal()
        else {
            panic!("the genuine authored synthesis requires its declared final mode");
        };
        super::check_exact_hybrid_plan_certificate(graph, model, schedule, *mode, certificate)
            .expect("the bounded plan certificate check completes")
    }

    fn exact(n: i64) -> Rational {
        q(n)
    }

    #[test]
    #[trace("FR-1021-AC-4")]
    fn exact_plan_checker_rejects_each_forged_schedule_member() {
        let checked = checked_plan("h = 0");
        let schedule = HybridPlanSchedule {
            dwells: vec![exact(8)],
            target_modes: vec![ModeIndex::new(1)],
        };
        let certificate = super::HybridPlanCertificate {
            initial_entry: 0,
            transitions: vec![0],
        };
        let check = |schedule: &HybridPlanSchedule, certificate: &super::HybridPlanCertificate| {
            check_plan(&checked, schedule, certificate)
        };
        let copy_schedule = || HybridPlanSchedule {
            dwells: vec![schedule.dwells[0].fixture_copy()],
            target_modes: vec![ModeIndex::new(1)],
        };
        assert_eq!(check(&schedule, &certificate), Ok(()));
        let mut wrong_initial = certificate.clone();
        wrong_initial.initial_entry = 1;
        let mut foreign_transition = certificate.clone();
        foreign_transition.transitions[0] = usize::MAX;
        let mut missing_transition = certificate.clone();
        missing_transition.transitions.clear();
        for (forged, pointer) in [
            (wrong_initial, "/certificate/initial_entry"),
            (foreign_transition, "/certificate/transitions/0"),
            (missing_transition, "/certificate/schedule"),
        ] {
            let refused = check(&schedule, &forged).expect_err("a forged proof is refused");
            assert_eq!(refused.pointer, pointer);
            assert_eq!(refused.code, RefusalCode::InvalidValue);
        }
        for dwell in [-1, 0, 7, 9] {
            let forged = HybridPlanSchedule {
                dwells: vec![exact(dwell)],
                ..copy_schedule()
            };
            let refused = check(&forged, &certificate)
                .expect_err("the original exact crossing and dwell rules are checked");
            assert_eq!(
                refused.pointer,
                if dwell < 0 {
                    "/certificate/schedule"
                } else {
                    "/certificate/transitions/0"
                }
            );
            assert_eq!(refused.code, RefusalCode::InvalidValue);
        }
        let wrong_target = HybridPlanSchedule {
            target_modes: vec![ModeIndex::new(0)],
            ..copy_schedule()
        };
        assert_eq!(
            check(&wrong_target, &certificate).unwrap_err().pointer,
            "/certificate/transitions/0"
        );
        let wrong_length = HybridPlanSchedule {
            target_modes: Vec::new(),
            ..copy_schedule()
        };
        assert_eq!(
            check(&wrong_length, &certificate).unwrap_err().pointer,
            "/certificate/schedule"
        );
        let empty = HybridPlanSchedule {
            dwells: Vec::new(),
            target_modes: Vec::new(),
        };
        let empty_proof = super::HybridPlanCertificate {
            initial_entry: 0,
            transitions: Vec::new(),
        };
        assert_eq!(
            check(&empty, &empty_proof).unwrap_err().pointer,
            "/certificate/final_mode"
        );
    }

    #[test]
    #[trace("FR-1021-AC-4")]
    fn exact_plan_checker_rederives_the_original_initial_point_and_guard() {
        let checked = checked_plan("h = 2");
        let proof = super::HybridPlanCertificate {
            initial_entry: 0,
            transitions: vec![0],
        };
        for (dwell, expected) in [(6, true), (8, false)] {
            let schedule = HybridPlanSchedule {
                dwells: vec![exact(dwell)],
                target_modes: vec![ModeIndex::new(1)],
            };
            let result = check_plan(&checked, &schedule, &proof);
            assert_eq!(result.is_ok(), expected, "{result:?}");
            if !expected {
                assert_eq!(result.unwrap_err().pointer, "/certificate/transitions/0");
            }
        }
    }

    #[test]
    #[trace("FR-1021-AC-5")]
    fn exact_plan_checker_requires_constant_rates_over_the_complete_dwell() {
        let schedule = HybridPlanSchedule {
            dwells: vec![exact(1)],
            target_modes: vec![ModeIndex::new(1)],
        };
        let proof = super::HybridPlanCertificate {
            initial_entry: 0,
            transitions: vec![0],
        };
        let state_dependent = checked_plan_dynamics("h = 1", "2 - h", "h >= 2");
        let refusal = check_plan(&state_dependent, &schedule, &proof)
            .expect_err("a singleton starting derivative does not prove a constant dwell rate");
        assert_eq!(refusal.pointer, "/certificate/transitions/0");
        assert_eq!(refusal.code, RefusalCode::InvalidValue);
        let constant = checked_plan_dynamics("h = 1", "1", "h >= 2");
        assert_eq!(check_plan(&constant, &schedule, &proof), Ok(()));
        let constant_expression = checked_plan_dynamics("h = 1", "1 + 0 * h", "h >= 2");
        assert_eq!(check_plan(&constant_expression, &schedule, &proof), Ok(()));
        let fixed_coordinate = checked_plan_source(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile p = \"filament.temporal.infinite-trace/v1\";\n\
             hybrid Tank using p {\n\
               initial { mode Fill when { h = 1 and a = 1 }; }\n\
               mode Fill invariant { h <= 10 } flow { h' = a; a' = 0; }\n\
                 transition to Drain when { h >= 2 } reset { h = h };\n\
               mode Drain invariant { h >= 0 } flow { h' = 0; a' = 0; }\n\
             }\n\
             type Lengths = Int[0, 1];\n\
             synthesis Reach using p grammar Tank domain Lengths\n\
               satisfies { Reach.final.mode = Tank::Mode::Drain };\n",
        );
        assert_eq!(check_plan(&fixed_coordinate, &schedule, &proof), Ok(()));
    }

    #[test]
    #[trace("FR-1021-AC-6")]
    fn exact_plan_checker_requires_the_whole_initial_hull_to_be_singleton() {
        let schedule = HybridPlanSchedule {
            dwells: vec![exact(8)],
            target_modes: vec![ModeIndex::new(1)],
        };
        let proof = super::HybridPlanCertificate {
            initial_entry: 0,
            transitions: vec![0],
        };
        for initial in ["h >= 0 and h <= 1", "h <= 1", "h >= 2 and h <= 3"] {
            let checked = checked_plan(initial);
            let refusal = check_plan(&checked, &schedule, &proof)
                .expect_err("a chosen representative cannot discharge the initial-set obligation");
            assert_eq!(refusal.pointer, "/certificate/initial_entry", "{initial}");
            assert_eq!(refusal.code, RefusalCode::InvalidValue);
        }
        assert_eq!(
            check_plan(&checked_plan("h = 0"), &schedule, &proof),
            Ok(())
        );
    }
}

/// What a provider returns for one request (FR-750): its verdict and, when
/// the provider returned one, its FSpec FR-652 certificate as the entry wrote
/// it. FR-751's checker is a later slice (QSL-2531), so the certificate is
/// carried on the answer unchecked, `analyze` does not write it to the
/// outcome, and the item settles `uncertified`.
#[derive(Debug, PartialEq)]
pub struct HybridAnswer {
    /// What the provider answered.
    pub verdict: HybridVerdict,
    /// The certificate member of the provider's result entry, unchecked.
    pub certificate: Option<Value>,
}

/// What a hybrid provider can answer, one arm per settlement path, so no arm
/// stands in for another (FR-750).
#[derive(Debug, PartialEq)]
pub enum HybridVerdict {
    /// Proved, inconclusive or incomplete: settled by FR-250's map.
    Solved(SolverResult),
    /// A claimed refutation: settled only by FR-450's exact replay. A
    /// claimed refutation is never folded into [`SolverOutcome::Unknown`],
    /// which FR-250 settles `solver-inconclusive`, because replay parity
    /// needs the claim.
    Refuted(Box<HybridCounterexample>),
    /// A construct outside the provider's class.
    Unsupported(UnsupportedConstruct),
}

/// A provider that decides hybrid items in process (FR-750). It reads the
/// request and the cancellation token and returns an answer; FSL settles the
/// answer by FR-250 and replays its traces by FR-450.
pub trait HybridProvider: fmt::Debug + Send + Sync {
    /// Decide one request.
    fn solve(&self, request: &HybridSolveRequest<'_>, cancel: &Cancel) -> HybridAnswer;

    /// Decide one generated plan request (FSpec FR-819). Providers that have
    /// not implemented the plan monitor remain inconclusive; ordinary claim
    /// dispatch continues through [`Self::solve`].
    #[implements("FR-1021-AC-3")]
    fn solve_plan(
        &self,
        _request: &HybridPlanSolveRequest<'_>,
        _cancel: &Cancel,
    ) -> HybridPlanAnswer {
        HybridPlanAnswer::inconclusive()
    }

    /// Refuse an item's `options` whose value lies outside the domain of an
    /// option the provider publishes (FR-750, FSpec FR-779). `analyze` calls
    /// it after FR-967's `unknown-option` check and before [`Self::solve`],
    /// so a refused item runs no solver step. The default admits every value.
    ///
    /// # Errors
    ///
    /// [`OptionRefusal`] naming the least refused option and its value.
    fn check_options(&self, _options: &BTreeMap<String, String>) -> Result<(), OptionRefusal> {
        Ok(())
    }
}

/// An option value outside its domain, as [`HybridProvider::check_options`]
/// refuses it: the item settles `invalid-request`
/// `invalid_capability`/`invalid-option-value` (FSpec FR-779-AC-2).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("option `{option}` does not admit the value `{value}`")]
pub struct OptionRefusal {
    /// The option's name.
    pub option: String,
    /// The refused value, as the item wrote it.
    pub value: String,
}

/// A certificate read: the certificate when the answer carries one, or the
/// reader's refusal; the outer error is a stop of the wire context, never a
/// refusal.
pub type CertificateRead =
    Result<Result<Option<HybridCertificate>, CertificateRefusal>, filament_exact::Stop>;

/// Why a hybrid result entry was not read into an answer.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum HybridEntryRefusal {
    /// FSpec FR-331 refuses the entry at this pointer.
    #[error("the hybrid result entry was refused: {0:?}")]
    Entry(PluginResultRefusal),
    /// The entry's `result` is not one this reader turns into a
    /// [`SolverResult`].
    #[error("a `{0}` hybrid result entry is not read into a solver result")]
    NotRead(String),
    /// The claim names no model of the graph, so no entry can be read
    /// against it.
    #[error("the claim names no hybrid model of the graph: {0:?}")]
    UnknownModel(fsl_semantics::check::HybridModelIndex),
    /// The wire context stopped while the entry's certificate was read: no
    /// judgement of the entry. The stop is carried as it arose.
    #[error("the hybrid result entry read stopped")]
    Stopped(Box<filament_exact::Stop>),
}

impl HybridAnswer {
    /// The answer's certificate, read against the form the entry takes (FSpec
    /// FR-652 "Checking order"): a proof takes the form of its basis, a refutation
    /// or a `solver-inconclusive` entry carrying a trace takes `validated-witness`,
    /// and no other entry carries one.
    ///
    /// # Errors
    ///
    /// [`CertificateRefusal`] for a certificate the reader cannot read.
    pub fn read_certificate(
        &self,
        graph: &SourceCheckedGraph,
        claim: &CheckedHybridClaim,
    ) -> CertificateRead {
        if self.certificate.is_none() {
            return Ok(Ok(None));
        }
        let Some(model) = graph.hybrid_models().get(claim.model.get()) else {
            return Ok(Err(CertificateRefusal {
                pointer: "/certificate".to_owned(),
                code: RefusalCode::InvalidValue,
            }));
        };
        self.read_certificate_for_model(model)
    }

    /// Read the certificate payload against the originally selected model.
    pub fn read_certificate_for(&self, input: HybridInput<'_>) -> CertificateRead {
        self.read_certificate_for_model(input.model())
    }

    fn read_certificate_for_model(&self, model: &CheckedHybridModel) -> CertificateRead {
        let Some(value) = &self.certificate else {
            return Ok(Ok(None));
        };
        let expect = match &self.verdict {
            HybridVerdict::Refuted(claimed) => Some(Expect::Witness(&claimed.trace)),
            HybridVerdict::Solved(result) => match (&result.outcome, &result.coverage) {
                (
                    SolverOutcome::Unsat | SolverOutcome::EnclosureDisjoint,
                    SolverCoverage::Bounded { .. },
                ) => Some(Expect::Bounded),
                (
                    SolverOutcome::Unsat | SolverOutcome::EnclosureDisjoint,
                    SolverCoverage::Inductive,
                ) => Some(Expect::Inductive),
                (SolverOutcome::Unknown(Some(trace)), _) => Some(Expect::Witness(trace)),
                _ => None,
            },
            HybridVerdict::Unsupported(_) => None,
        };
        let Some(expect) = expect else {
            return Ok(Err(CertificateRefusal {
                pointer: "/certificate".to_owned(),
                code: RefusalCode::UnknownMember,
            }));
        };
        Ok(read_certificate(model, expect, value)?.map(Some))
    }

    /// An answer that carries no certificate.
    pub const fn solved(result: SolverResult) -> Self {
        Self {
            verdict: HybridVerdict::Solved(result),
            certificate: None,
        }
    }

    /// Read one FSpec FR-331 hybrid result entry into an answer, refusing an
    /// entry FSpec FR-331 refuses with that cause and pointer (FR-750):
    ///
    /// - `proved` into [`HybridVerdict::Solved`] by its `basis`;
    /// - `inconclusive` into `Solved` by its `cause` (`no-initial-state`,
    ///   `solver-inconclusive` with its trace read against `model`), and
    ///   `incomplete` by `timed-out` or a `max_solver_steps` `limit-reached`;
    /// - `refuted` into [`HybridVerdict::Refuted`]: its `counterexample` is a
    ///   position in `counterexamples`, the entry it names read against
    ///   `model`, and a position outside the array refuses
    ///   `invalid_result`/`invalid-value` at `/counterexample`.
    ///
    /// Every other admitted entry returns [`HybridEntryRefusal::NotRead`],
    /// and the item takes FR-290's settlement of that entry unchanged: a
    /// `failed` `tool-failure`, an `unsupported` entry, and every
    /// `inconclusive` or `incomplete` cause a [`SolverResult`] cannot hold
    /// (`insufficient-horizon`, `bound-reached`, ...), so no cause is folded
    /// into another. An `unsupported` `expression-form` entry is among them
    /// until the reader holds the checked graph that turns its `locus` back
    /// into an [`ExpressionSite`](crate::hybrid_replay::ExpressionSite) and
    /// [`TermLocus`](crate::hybrid_replay::TermLocus). The member names are the
    /// wire's, so this reader is a string edge.
    ///
    /// # Errors
    ///
    /// [`HybridEntryRefusal::Entry`] for an entry FSpec FR-331 refuses, with
    /// its cause and pointer; [`HybridEntryRefusal::NotRead`] for an entry
    /// that is not a solver answer.
    #[ix_trace_rs::string_edge]
    pub fn read_entry(
        entry: &Value,
        counterexamples: &[Value],
        graph: &SourceCheckedGraph,
        claim: &CheckedHybridClaim,
        wire: &WireGraph,
    ) -> Result<Self, HybridEntryRefusal> {
        let input = HybridInput::source(graph, claim)
            .ok()
            .ok_or(HybridEntryRefusal::UnknownModel(claim.model))?;
        Self::read_entry_for(entry, counterexamples, input, wire)
    }

    /// Read a result entry against the originally selected model and claim.
    /// Submitted expression loci must name an authentic occurrence of that
    /// selection.
    #[ix_trace_rs::string_edge]
    pub fn read_entry_for(
        entry: &Value,
        counterexamples: &[Value],
        input: HybridInput<'_>,
        wire: &WireGraph,
    ) -> Result<Self, HybridEntryRefusal> {
        let model = input.model();
        let missing = |pointer: &str| {
            HybridEntryRefusal::Entry(PluginResultRefusal::MissingMember {
                pointer: pointer.to_owned(),
            })
        };
        let result = entry.get("result").and_then(Value::as_str).unwrap_or("");
        let verdict = match result {
            "proved" => {
                let basis = entry.get("basis").ok_or_else(|| missing("/basis"))?;
                HybridVerdict::Solved(
                    match read_plugin_basis(basis)
                        .map_err(|stop| HybridEntryRefusal::Stopped(Box::new(stop)))?
                        .map_err(HybridEntryRefusal::Entry)?
                    {
                        ProofBasis::BoundedSolver {
                            method,
                            horizon,
                            jumps,
                            exhaustive,
                        } => SolverResult {
                            method,
                            outcome: if method == SolverMethod::DeltaComplete {
                                SolverOutcome::Unsat
                            } else {
                                SolverOutcome::EnclosureDisjoint
                            },
                            coverage: SolverCoverage::Bounded {
                                horizon,
                                jumps,
                                exhaustive,
                            },
                        },
                        ProofBasis::InductiveSolver { method } => SolverResult {
                            method,
                            outcome: SolverOutcome::EnclosureDisjoint,
                            coverage: SolverCoverage::Inductive,
                        },
                        // FSpec FR-193 admits only a `bounded-solver` or an
                        // `inductive-solver` basis on a hybrid claim.
                        _ => {
                            return Err(HybridEntryRefusal::Entry(
                                PluginResultRefusal::Malformed {
                                    pointer: "/basis/type".to_owned(),
                                    cause: ValueFault::InvalidValue,
                                },
                            ));
                        }
                    },
                )
            }
            "inconclusive" => {
                let cause = entry.get("cause").ok_or_else(|| missing("/cause"))?;
                let outcome = match read_plugin_inconclusive_cause_over(cause, Some(model))
                    .map_err(|stop| HybridEntryRefusal::Stopped(Box::new(stop)))?
                    .map_err(HybridEntryRefusal::Entry)?
                {
                    InconclusiveCause::NoInitialState => SolverOutcome::NoInitialState,
                    InconclusiveCause::SolverInconclusive { trace, .. } => {
                        SolverOutcome::Unknown(trace)
                    }
                    _ => {
                        return Err(HybridEntryRefusal::NotRead(spelling_of(
                            "inconclusive",
                            cause,
                        )));
                    }
                };
                // An unclassified method over no coverage: the settlement of
                // these outcomes reads neither (FR-250).
                HybridVerdict::Solved(SolverResult {
                    method: SolverMethod::Unclassified,
                    outcome,
                    coverage: SolverCoverage::Inductive,
                })
            }
            "incomplete" => {
                let cause = entry.get("cause").ok_or_else(|| missing("/cause"))?;
                let stop = match cause.get("type").and_then(Value::as_str) {
                    Some("timed-out") => SolverStop::Time,
                    Some("limit-reached")
                        if cause.get("limit").and_then(Value::as_str)
                            == Some("max_solver_steps") =>
                    {
                        let value =
                            cause.get("value").and_then(Value::as_u64).ok_or_else(|| {
                                HybridEntryRefusal::Entry(PluginResultRefusal::Malformed {
                                    pointer: "/cause/value".to_owned(),
                                    cause: ValueFault::WrongValueKind,
                                })
                            })?;
                        SolverStop::Steps(value)
                    }
                    _ => {
                        return Err(HybridEntryRefusal::NotRead(spelling_of(
                            "incomplete",
                            cause,
                        )));
                    }
                };
                HybridVerdict::Solved(SolverResult {
                    method: SolverMethod::Unclassified,
                    outcome: SolverOutcome::Stopped(stop),
                    coverage: SolverCoverage::Inductive,
                })
            }
            "refuted" => {
                let position = entry
                    .get("counterexample")
                    .ok_or_else(|| missing("/counterexample"))?;
                let malformed = |cause| {
                    HybridEntryRefusal::Entry(PluginResultRefusal::Malformed {
                        pointer: "/counterexample".to_owned(),
                        cause,
                    })
                };
                let index = position
                    .as_u64()
                    .ok_or_else(|| malformed(ValueFault::WrongValueKind))?;
                let found = usize::try_from(index)
                    .ok()
                    .and_then(|index| counterexamples.get(index))
                    .ok_or_else(|| malformed(ValueFault::InvalidValue))?;
                let named = serde_json::json!({ "counterexample": found });
                let found = match (input.source_graph(), input.package_selection()) {
                    (Some(graph), _) => {
                        read_plugin_hybrid_counterexample_over(&named, graph, input.claim(), wire)
                    }
                    (_, Some(selection)) => read_hybrid_counterexample_for(
                        &named,
                        Some(model),
                        Some(crate::hybrid_replay::UndefinedPackage::Selected { selection, wire }),
                    ),
                    _ => unreachable!("hybrid input preserves its checked origin"),
                };
                HybridVerdict::Refuted(Box::new(
                    found
                        .map_err(|stop| HybridEntryRefusal::Stopped(Box::new(stop)))?
                        .map_err(HybridEntryRefusal::Entry)?,
                ))
            }
            "unsupported" => match read_unsupported(entry, input, wire)? {
                Some(construct) => HybridVerdict::Unsupported(construct),
                None => return Err(HybridEntryRefusal::NotRead("unsupported".to_owned())),
            },
            other => return Err(HybridEntryRefusal::NotRead(other.to_owned())),
        };
        let answer = Self {
            verdict,
            certificate: entry.get("certificate").cloned(),
        };
        answer
            .read_certificate_for(input)
            .map_err(|stop| HybridEntryRefusal::Stopped(Box::new(stop)))?
            .map_err(|refusal| HybridEntryRefusal::Entry(refusal.into()))?;
        Ok(answer)
    }
}

/// The entry's `result` and its cause's `type` spelling, for a refusal that
/// names what was not read.
fn spelling_of(result: &str, cause: &Value) -> String {
    match cause.get("type").and_then(Value::as_str) {
        Some(kind) => format!("{result}/{kind}"),
        None => result.to_owned(),
    }
}

/// The `unsupported_construct`/`expression-form` construct of an `unsupported`
/// entry, its `detail` read against `model` and its `locus` resolved through
/// `graph` (FR-750). `None` for an entry with another diagnostic, which is not
/// a solver answer. A `mode`, `variable` or `locus` the model does not have is
/// the provider's malformed result, `invalid_result`/`invalid-value` at that
/// member of `/diagnostic/detail`.
fn read_unsupported(
    entry: &Value,
    input: HybridInput<'_>,
    wire: &WireGraph,
) -> Result<Option<UnsupportedConstruct>, HybridEntryRefusal> {
    let model = input.model();
    let diagnostic = entry.get("diagnostic");
    let spelled = |member: &str| {
        diagnostic
            .and_then(|d| d.get(member))
            .and_then(Value::as_str)
    };
    if spelled("code") != Some("unsupported_construct")
        || spelled("cause") != Some("expression-form")
    {
        return Ok(None);
    }
    let invalid = |member: &str, cause| {
        HybridEntryRefusal::Entry(PluginResultRefusal::Malformed {
            pointer: format!("/diagnostic/detail/{member}"),
            cause,
        })
    };
    let detail = diagnostic.and_then(|d| d.get("detail")).ok_or_else(|| {
        HybridEntryRefusal::Entry(PluginResultRefusal::MissingMember {
            pointer: "/diagnostic/detail".to_owned(),
        })
    })?;
    let text = |member: &str| -> Result<&str, HybridEntryRefusal> {
        match detail.get(member) {
            None => Err(HybridEntryRefusal::Entry(
                PluginResultRefusal::MissingMember {
                    pointer: format!("/diagnostic/detail/{member}"),
                },
            )),
            Some(value) => value
                .as_str()
                .ok_or_else(|| invalid(member, ValueFault::WrongValueKind)),
        }
    };
    let form = text("form")?.to_owned();
    let mode_name = text("mode")?;
    let mode = model
        .modes
        .iter()
        .position(|mode| mode.name.as_str() == mode_name)
        .ok_or_else(|| invalid("mode", ValueFault::InvalidValue))?;
    let variable = match detail.get("variable") {
        None => None,
        Some(_) => {
            let name = text("variable")?;
            Some(
                model
                    .variables
                    .iter()
                    .position(|variable| variable.name.as_str() == name)
                    .ok_or_else(|| invalid("variable", ValueFault::InvalidValue))?,
            )
        }
    };
    let locus = detail.get("locus").ok_or_else(|| {
        HybridEntryRefusal::Entry(PluginResultRefusal::MissingMember {
            pointer: "/diagnostic/detail/locus".to_owned(),
        })
    })?;
    // The entry reader has no route context: the locus's node key is read
    // under the fixed wire limits, and their stop is carried.
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    let w = fsl_foundation::identity_text::WireLimits { bounds, storage };
    let stopped = |stop| HybridEntryRefusal::Stopped(Box::new(stop));
    let found = if let Some(graph) = input.source_graph() {
        let claim = input.claim();
        let position = graph
            .hybrid_claims()
            .iter()
            .position(|candidate| std::ptr::eq(candidate, claim))
            .or_else(|| {
                graph
                    .hybrid_claims()
                    .iter()
                    .position(|candidate| candidate == claim)
            })
            .ok_or(HybridEntryRefusal::UnknownModel(claim.model))?;
        super::locus::hybrid_locus_site(graph, wire, position, mode, variable, locus, &w)
            .map_err(stopped)?
    } else {
        use crate::hybrid_replay::{ExpressionLocus, ExpressionSite, TermLocus};
        use fsl_semantics::check::HybridTermHome as Home;
        let coordinate =
            fsl_replay_base::hybrid_replay::counterexample::expression_locus_coordinate(
                wire, locus, &w,
            )
            .map_err(stopped)?;
        input.package_selection().and_then(|selection| {
            let (node, ordinal) = coordinate?;
            let (home, path) = selection.expression_path(&node, ordinal)?;
            // Match the diagnostic against its declared mode and variable here.
            // The counterexample reader resolves its own (broader) set of sites.
            let site = match (home, variable) {
                (Home::Initial { entry, .. }, None)
                    if model.initial.get(entry)?.mode.get() == mode =>
                {
                    ExpressionSite::Initial { entry }
                }
                (Home::Invariant { mode: at, .. }, None) if at == mode => {
                    ExpressionSite::Invariant { mode }
                }
                (
                    Home::Guard {
                        mode: at,
                        transition,
                        ..
                    },
                    None,
                ) if at == mode => ExpressionSite::Guard { mode, transition },
                (
                    Home::Reset {
                        mode: at,
                        transition,
                        constraint,
                        ..
                    },
                    None,
                ) if at == mode => ExpressionSite::Reset {
                    mode,
                    transition,
                    constraint,
                },
                (
                    Home::Rate {
                        mode: at,
                        variable: rate,
                        ..
                    },
                    Some(index),
                ) if at == mode && rate == index => ExpressionSite::Rate {
                    mode,
                    variable: rate,
                },
                _ => return None,
            };
            Some(ExpressionLocus {
                site,
                term: TermLocus {
                    term: path.to_vec(),
                    body: Vec::new(),
                },
            })
        })
    }
    .ok_or_else(|| invalid("locus", ValueFault::InvalidValue))?;
    Ok(Some(UnsupportedConstruct {
        form,
        site: found.site,
        term: found.term,
        mode: ModeIndex::new(mode),
        variable: variable.map(VariableIndex::new),
    }))
}
