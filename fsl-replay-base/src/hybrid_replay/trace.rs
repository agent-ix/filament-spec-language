// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `HybridTrace` FR-450 replays, in FR-250's shape (FSpec FR-193
//! "Hybrid trace"), and the refusals a reader applies before replaying it.
//!
//! The types carry the model's mode and variable indices rather than the wire
//! form's names: `enclosure[i]` encloses `variables[i]`, and `transition` is
//! the position among the previous state's mode's transitions.

use filament_exact::Rational;
use fsl_foundation::diagnostic::JsonPointer;
use fsl_foundation::identity_text::WireLimits;
use fsl_semantics::check::CheckedHybridModel;
use fsl_semantics::check::ModeIndex;
use ix_trace_rs::implements;

/// Why a reader refuses a trace before replaying it: FSpec FR-193 "Hybrid
/// trace". Each is `invalid_result`/`invalid-value` at the member's pointer.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TraceFault {
    /// `delta` is negative.
    #[error("the tolerance is negative")]
    NegativeDelta,
    /// `loop` names the last state or a state past it.
    #[error("the loop names the last state or one past it")]
    LoopNotBeforeLast,
    /// A finite end cannot coexist with a lasso.
    #[error("a trace cannot carry both `end` and `loop`")]
    EndWithLoop,
    /// `mode` names no mode of the model.
    #[error("the mode names no mode of the model")]
    UnknownMode,
    /// `start` is in no initial mode.
    #[error("the start state is in no initial mode")]
    NotInitialMode,
    /// `transition` names no transition of the previous state's mode.
    #[error("the transition names no transition of the previous state's mode")]
    UnknownTransition,
    /// The jump reaches a mode other than its transition's target.
    #[error("the jump reaches a mode other than its transition's target")]
    WrongTarget,
    /// The enclosure does not hold one interval per continuous variable.
    #[error("the enclosure does not hold one interval per continuous variable")]
    EnclosureArity,
    /// An interval's `lower` exceeds its `upper`.
    #[error("the interval's lower end exceeds its upper end")]
    InvertedInterval,
}

/// A trace the reader refuses: `invalid_result`/`invalid-value` at
/// `pointer`.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("invalid_result/invalid-value at `{pointer}`: {fault}")]
pub struct TraceRefusal {
    /// The RFC 6901 pointer of the member, into the trace.
    pub pointer: JsonPointer,
    /// Why.
    pub fault: TraceFault,
}

impl TraceRefusal {
    /// The FR-272 code: `invalid_result`.
    pub const fn code(&self) -> &'static str {
        "invalid_result"
    }

    /// The FR-272 cause: `invalid-value`.
    pub const fn cause(&self) -> &'static str {
        "invalid-value"
    }
}

/// The pointer of state `k`: `/start` or `/jumps/{k-1}/state`.
#[doc(hidden)]
pub fn state_pointer(k: usize) -> JsonPointer {
    match k.checked_sub(1) {
        None => JsonPointer::root().key("start"),
        Some(jump) => jump_pointer(jump).key("state"),
    }
}

/// The pointer of `jumps[j]`.
#[doc(hidden)]
pub fn jump_pointer(j: usize) -> JsonPointer {
    JsonPointer::root().key("jumps").key(&j.to_string())
}

/// The pointer of `jumps[j].before`.
#[doc(hidden)]
pub fn before_pointer(j: usize) -> JsonPointer {
    jump_pointer(j).key("before")
}

/// `/loop`.
#[doc(hidden)]
pub fn loop_pointer() -> JsonPointer {
    JsonPointer::root().key("loop")
}

#[doc(hidden)]
pub fn zero() -> Rational {
    constant(0)
}

/// The rational `value / 1`, built under no limit: a small constant of the
/// algebra, which holds no storage the caller's bounds could govern.
pub(super) fn constant(value: i64) -> Rational {
    crate::shared_wire::whole_rational(&filament_exact::Integer::from(value))
        .unwrap_or_else(|| unreachable!("an integer over one is a rational"))
}

/// The refusals of FSpec FR-193 "Hybrid trace" a reader applies before
/// replay: `delta`, then `loop`, then each state and jump in trace order.
///
/// # Errors
/// The outer error is the kernel stop ordering an interval's ends raised
/// under the caller's bounds; the inner one is the first refusal.
pub fn admit(
    model: &CheckedHybridModel,
    trace: &HybridTrace,
    w: &WireLimits<'_>,
) -> Result<Result<(), TraceRefusal>, filament_exact::Stop> {
    match admit_under(model, trace, w) {
        Ok(()) => Ok(Ok(())),
        Err(AdmitStop::Refused(refusal)) => Ok(Err(refusal)),
        Err(AdmitStop::Stopped(stop)) => Err(stop),
    }
}

/// Why [`admit`] ended early.
enum AdmitStop {
    Refused(TraceRefusal),
    Stopped(filament_exact::Stop),
}

/// Whether `a > b`, ordered under the caller's bounds.
fn greater(a: &Rational, b: &Rational, w: &WireLimits<'_>) -> Result<bool, filament_exact::Stop> {
    match filament_exact::order_numbers(
        filament_exact::OrderingOperator::Greater,
        filament_exact::OrderedOperands::Rationals(a, b),
        w.bounds,
        w.storage,
    ) {
        filament_exact::Outcome::Completed(greater) => Ok(greater),
        filament_exact::Outcome::Stopped(stop) => Err(stop),
    }
}

fn admit_under(
    model: &CheckedHybridModel,
    trace: &HybridTrace,
    w: &WireLimits<'_>,
) -> Result<(), AdmitStop> {
    let refuse = |pointer: JsonPointer, fault: TraceFault| {
        Err(AdmitStop::Refused(TraceRefusal { pointer, fault }))
    };
    if trace
        .delta
        .as_ref()
        .is_some_and(|delta| delta.numerator().is_negative())
    {
        return refuse(JsonPointer::root().key("delta"), TraceFault::NegativeDelta);
    }
    if let Some(loop_to) = trace.loop_to {
        if trace.end.is_some() {
            return refuse(JsonPointer::root().key("end"), TraceFault::EndWithLoop);
        }
        let last = trace.state_count() - 1;
        if usize::try_from(loop_to).map_or(true, |loop_to| loop_to >= last) {
            return refuse(loop_pointer(), TraceFault::LoopNotBeforeLast);
        }
    }
    let width = model.variables.len();
    let intervals = |pointer: JsonPointer,
                     time: &ExactInterval,
                     enclosure: &[ExactInterval]|
     -> Result<(), AdmitStop> {
        if greater(&time.lower, &time.upper, w).map_err(AdmitStop::Stopped)? {
            return refuse(pointer.key("time"), TraceFault::InvertedInterval);
        }
        if enclosure.len() != width {
            return refuse(pointer.key("enclosure"), TraceFault::EnclosureArity);
        }
        for (variable, interval) in enclosure.iter().enumerate() {
            if greater(&interval.lower, &interval.upper, w).map_err(AdmitStop::Stopped)? {
                return refuse(
                    pointer
                        .key("enclosure")
                        .key(model.variables[variable].name.as_str()),
                    TraceFault::InvertedInterval,
                );
            }
        }
        Ok(())
    };
    if let Some(end) = &trace.end {
        intervals(JsonPointer::root().key("end"), &end.time, &end.enclosure)?;
    }
    let start = state_pointer(0);
    if model.modes.get(trace.start.mode.get()).is_none() {
        return refuse(start.key("mode"), TraceFault::UnknownMode);
    }
    if !model
        .initial
        .iter()
        .any(|entry| entry.mode == trace.start.mode)
    {
        return refuse(start.key("mode"), TraceFault::NotInitialMode);
    }
    intervals(start, &trace.start.time, &trace.start.enclosure)?;
    let mut previous = trace.start.mode;
    for (j, jump) in trace.jumps.iter().enumerate() {
        let transition = usize::try_from(jump.transition)
            .ok()
            .and_then(|t| model.modes[previous.get()].transitions.get(t));
        let Some(transition) = transition else {
            return refuse(
                jump_pointer(j).key("transition"),
                TraceFault::UnknownTransition,
            );
        };
        if let Some(before) = &jump.before {
            intervals(before_pointer(j), &before.time, &before.enclosure)?;
        }
        let state = jump_pointer(j).key("state");
        if model.modes.get(jump.state.mode.get()).is_none() {
            return refuse(state.key("mode"), TraceFault::UnknownMode);
        }
        if jump.state.mode != transition.target {
            return refuse(state.key("mode"), TraceFault::WrongTarget);
        }
        intervals(state, &jump.state.time, &jump.state.enclosure)?;
        previous = jump.state.mode;
    }
    Ok(())
}

pub(super) fn rational_wire(
    value: &Rational,
    w: &WireLimits<'_>,
) -> Result<serde_json::Value, filament_exact::Stop> {
    crate::shared_wire::RationalObject::value(value, w.bounds, w.storage)
}

fn interval_wire(
    value: &ExactInterval,
    w: &WireLimits<'_>,
) -> Result<serde_json::Value, filament_exact::Stop> {
    Ok(serde_json::json!({
        "lower": rational_wire(&value.lower, w)?,
        "upper": rational_wire(&value.upper, w)?,
    }))
}

fn enclosure_wire(
    model: &CheckedHybridModel,
    enclosure: &[ExactInterval],
    w: &WireLimits<'_>,
) -> Result<serde_json::Value, filament_exact::Stop> {
    Ok(serde_json::Value::Object(
        model
            .variables
            .iter()
            .zip(enclosure)
            .map(|(variable, interval)| {
                Ok((
                    variable.name.as_str().to_owned(),
                    interval_wire(interval, w)?,
                ))
            })
            .collect::<Result<_, filament_exact::Stop>>()?,
    ))
}

fn state_wire(
    model: &CheckedHybridModel,
    state: &TraceState,
    w: &WireLimits<'_>,
) -> Result<serde_json::Value, filament_exact::Stop> {
    Ok(serde_json::json!({
        "mode": model.modes.get(state.mode.get()).map(|mode| mode.name.as_str()),
        "time": interval_wire(&state.time, w)?,
        "enclosure": enclosure_wire(model, &state.enclosure, w)?,
    }))
}

impl HybridTrace {
    /// The trace in FSpec FR-193's "Hybrid trace" wire form over `model`,
    /// the form [`admit`]'s reader takes back, its numbers spelled under the
    /// caller's bounds.
    ///
    /// # Errors
    /// The kernel stop spelling a number raised.
    pub fn to_wire(
        &self,
        model: &CheckedHybridModel,
        w: &WireLimits<'_>,
    ) -> Result<serde_json::Value, filament_exact::Stop> {
        let jumps: Vec<serde_json::Value> = self
            .jumps
            .iter()
            .map(|jump| {
                let mut wire = serde_json::json!({
                    "transition": jump.transition,
                    "state": state_wire(model, &jump.state, w)?,
                });
                if let Some(before) = &jump.before {
                    wire["before"] = serde_json::json!({
                        "time": interval_wire(&before.time, w)?,
                        "enclosure": enclosure_wire(model, &before.enclosure, w)?,
                    });
                }
                Ok(wire)
            })
            .collect::<Result<_, filament_exact::Stop>>()?;
        let mut wire = serde_json::json!({
            "start": state_wire(model, &self.start, w)?,
            "jumps": jumps,
        });
        if let Some(delta) = &self.delta {
            wire["delta"] = rational_wire(delta, w)?;
        }
        if let Some(loop_to) = self.loop_to {
            wire["loop"] = loop_to.into();
        }
        if let Some(end) = &self.end {
            wire["end"] = serde_json::json!({
                "time": interval_wire(&end.time, w)?,
                "enclosure": enclosure_wire(model, &end.enclosure, w)?,
            });
        }
        Ok(wire)
    }
}

/// Why a hybrid trace or counterexample wire value is refused by
/// `from_wire` (FR-450-AC-21).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum HybridWireRefusal {
    /// A member is missing, unknown, of another JSON kind or not a canonical
    /// spelling, at `pointer`.
    #[error("{kind} at `{pointer}`")]
    Shape {
        /// The RFC 6901 pointer of the member at fault.
        pointer: JsonPointer,
        /// Why.
        kind: crate::shared_wire::WireDefectKind,
    },
    /// The decoded trace breaks FSpec FR-193 "Hybrid trace" ([`admit`]).
    #[error(transparent)]
    Trace(#[from] TraceRefusal),
    /// The caller's bounds stopped the read before a judgement.
    #[error("the read stopped: {0:?}")]
    Stopped(filament_exact::Stop),
}

pub(super) type Read<T> = Result<T, HybridWireRefusal>;

pub(super) fn shape<T>(pointer: &JsonPointer, kind: crate::shared_wire::WireDefectKind) -> Read<T> {
    Err(HybridWireRefusal::Shape {
        pointer: pointer.clone(),
        kind,
    })
}

pub(super) fn object<'v>(
    value: &'v serde_json::Value,
    at: &JsonPointer,
    required: &[&str],
    optional: &[&str],
) -> Read<&'v serde_json::Map<String, serde_json::Value>> {
    use crate::shared_wire::WireDefectKind as Kind;
    let Some(map) = value.as_object() else {
        return shape(at, Kind::WrongKind);
    };
    if let Some(name) = required.iter().find(|name| !map.contains_key(**name)) {
        return shape(&at.clone().key(name), Kind::Missing);
    }
    if let Some(name) = map
        .keys()
        .find(|name| !required.contains(&name.as_str()) && !optional.contains(&name.as_str()))
    {
        return shape(&at.clone().key(name), Kind::UnknownMember);
    }
    Ok(map)
}

fn read_rational(
    value: &serde_json::Value,
    at: &JsonPointer,
    w: &WireLimits<'_>,
) -> Read<Rational> {
    use crate::shared_wire::WireDefectKind as Kind;
    let map = object(value, at, &["denominator", "numerator"], &[])?;
    let part = |name: &str| -> Read<filament_exact::Integer> {
        let pointer = at.clone().key(name);
        match map[name].as_str() {
            None => shape(&pointer, Kind::WrongKind),
            Some(text) => match w.parse_integer(text) {
                Ok(Some(integer)) => Ok(integer),
                Ok(None) => shape(&pointer, Kind::Invalid),
                Err(stop) => Err(HybridWireRefusal::Stopped(stop)),
            },
        }
    };
    let numerator = part("numerator")?;
    let denominator = part("denominator")?;
    if denominator.is_zero() {
        return shape(at, Kind::Invalid);
    }
    let reduced =
        filament_exact::Rational::from_parts(&numerator, &denominator, w.bounds, w.storage)
            .map_err(HybridWireRefusal::Stopped)?;
    if reduced.numerator() == &numerator && reduced.denominator() == &denominator {
        Ok(reduced)
    } else {
        shape(at, Kind::Invalid)
    }
}

pub(super) fn read_interval(
    value: &serde_json::Value,
    at: &JsonPointer,
    w: &WireLimits<'_>,
) -> Read<ExactInterval> {
    let map = object(value, at, &["lower", "upper"], &[])?;
    Ok(ExactInterval::new(
        read_rational(&map["lower"], &at.clone().key("lower"), w)?,
        read_rational(&map["upper"], &at.clone().key("upper"), w)?,
    ))
}

#[implements("FR-450-AC-21")]
fn read_enclosure(
    value: &serde_json::Value,
    at: &JsonPointer,
    model: &CheckedHybridModel,
    w: &WireLimits<'_>,
) -> Read<Vec<ExactInterval>> {
    use crate::shared_wire::WireDefectKind as Kind;
    let Some(map) = value.as_object() else {
        return shape(at, Kind::WrongKind);
    };
    let known = |name: &str| model.variables.iter().any(|v| v.name.as_str() == name);
    if let Some(name) = map.keys().find(|name| !known(name)) {
        return shape(&at.clone().key(name), Kind::Invalid);
    }
    model
        .variables
        .iter()
        .map(|variable| {
            let name = variable.name.as_str();
            let pointer = at.clone().key(name);
            match map.get(name) {
                None => shape(&pointer, Kind::Missing),
                Some(interval) => read_interval(interval, &pointer, w),
            }
        })
        .collect()
}

fn read_before(
    value: &serde_json::Value,
    at: &JsonPointer,
    model: &CheckedHybridModel,
    w: &WireLimits<'_>,
) -> Read<TraceBefore> {
    let map = object(value, at, &["enclosure", "time"], &[])?;
    Ok(TraceBefore {
        time: read_interval(&map["time"], &at.clone().key("time"), w)?,
        enclosure: read_enclosure(&map["enclosure"], &at.clone().key("enclosure"), model, w)?,
    })
}

fn read_state(
    value: &serde_json::Value,
    at: &JsonPointer,
    model: &CheckedHybridModel,
    w: &WireLimits<'_>,
) -> Read<TraceState> {
    use crate::shared_wire::WireDefectKind as Kind;
    let map = object(value, at, &["enclosure", "mode", "time"], &[])?;
    let mode_at = at.clone().key("mode");
    let Some(name) = map["mode"].as_str() else {
        return shape(&mode_at, Kind::WrongKind);
    };
    let Some(mode) = model
        .modes
        .iter()
        .position(|mode| mode.name.as_str() == name)
    else {
        return Err(TraceRefusal {
            pointer: mode_at,
            fault: TraceFault::UnknownMode,
        }
        .into());
    };
    Ok(TraceState {
        mode: ModeIndex::new(mode),
        time: read_interval(&map["time"], &at.clone().key("time"), w)?,
        enclosure: read_enclosure(&map["enclosure"], &at.clone().key("enclosure"), model, w)?,
    })
}

fn read_count(value: &serde_json::Value, at: &JsonPointer) -> Read<u64> {
    use crate::shared_wire::WireDefectKind as Kind;
    if !value.is_number() {
        return shape(at, Kind::WrongKind);
    }
    value.as_u64().map_or_else(|| shape(at, Kind::Invalid), Ok)
}

/// `pointer` below `base`.
fn below(base: &JsonPointer, pointer: &JsonPointer) -> JsonPointer {
    format!("{}{}", base.as_str(), pointer.as_str())
        .parse()
        .unwrap_or_else(|_| base.clone())
}

impl HybridTrace {
    /// Read FSpec FR-193's "Hybrid trace" wire form over `model`, the
    /// inverse of [`Self::to_wire`]: names resolve to the model's indices,
    /// every `Rational` is a canonical lowest-terms object, and the decoded
    /// trace passes [`admit`]. A refusal names its member's RFC 6901 pointer
    /// into `wire`.
    ///
    /// # Errors
    /// [`HybridWireRefusal`] at the first member in trace order that is not
    /// a trace of `model`.
    #[implements("FR-450-AC-21")]
    pub fn from_wire(
        wire: &serde_json::Value,
        model: &CheckedHybridModel,
        w: &WireLimits<'_>,
    ) -> Result<Self, HybridWireRefusal> {
        Self::from_wire_at(wire, &JsonPointer::root(), model, w)
    }
}

/// Internal operations on [`HybridTrace`] used by higher replay layers.
#[doc(hidden)]
pub trait HybridTraceExt: Sized {
    /// The tolerance, 0 when absent, copied under the caller's bounds.
    ///
    /// # Errors
    /// The kernel stop copying the tolerance raised.
    fn tolerance(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Rational, filament_exact::Stop>;
}

impl HybridTraceExt for HybridTrace {
    fn tolerance(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Rational, filament_exact::Stop> {
        match &self.delta {
            Some(delta) => delta.checked_copy(bounds, storage),
            None => Ok(zero()),
        }
    }
}

impl HybridTrace {
    /// Read a trace held at `base` of a larger document.
    pub(crate) fn from_wire_at(
        wire: &serde_json::Value,
        base: &JsonPointer,
        model: &CheckedHybridModel,
        w: &WireLimits<'_>,
    ) -> Read<Self> {
        let map = object(wire, base, &["jumps", "start"], &["delta", "end", "loop"])?;
        let start = read_state(&map["start"], &base.clone().key("start"), model, w)?;
        let jumps_at = base.clone().key("jumps");
        let Some(jumps) = map["jumps"].as_array() else {
            return shape(&jumps_at, crate::shared_wire::WireDefectKind::WrongKind);
        };
        let jumps = jumps
            .iter()
            .enumerate()
            .map(|(index, jump)| {
                let at = jumps_at.clone().key(&index.to_string());
                let map = object(jump, &at, &["state", "transition"], &["before"])?;
                Ok(TraceJump {
                    transition: read_count(&map["transition"], &at.clone().key("transition"))?,
                    before: map
                        .get("before")
                        .map(|before| read_before(before, &at.clone().key("before"), model, w))
                        .transpose()?,
                    state: read_state(&map["state"], &at.clone().key("state"), model, w)?,
                })
            })
            .collect::<Read<Vec<_>>>()?;
        let trace = Self {
            start,
            jumps,
            delta: map
                .get("delta")
                .map(|delta| read_rational(delta, &base.clone().key("delta"), w))
                .transpose()?,
            loop_to: map
                .get("loop")
                .map(|index| read_count(index, &base.clone().key("loop")))
                .transpose()?,
            end: map
                .get("end")
                .map(|end| read_before(end, &base.clone().key("end"), model, w))
                .transpose()?,
        };
        admit(model, &trace, w)
            .map_err(HybridWireRefusal::Stopped)?
            .map_err(|refusal| {
                HybridWireRefusal::Trace(TraceRefusal {
                    pointer: below(base, &refusal.pointer),
                    fault: refusal.fault,
                })
            })?;
        Ok(trace)
    }
}

/// An FR-331 `Interval` of exact rationals, `lower <= upper` once the trace
/// is admitted.
#[derive(Debug, Eq, PartialEq)]
pub struct ExactInterval {
    /// The lower end, inclusive.
    pub lower: Rational,
    /// The upper end, inclusive.
    pub upper: Rational,
}

impl ExactInterval {
    /// The interval `[lower, upper]`.
    pub fn new(lower: Rational, upper: Rational) -> Self {
        Self { lower, upper }
    }

    /// The one-point interval `[value, value]`, its second end copied under
    /// the caller's bounds.
    ///
    /// # Errors
    /// The kernel stop copying the point raised.
    pub fn point(
        value: Rational,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            lower: value.checked_copy(bounds, storage)?,
            upper: value,
        })
    }

    /// The point, when `lower` equals `upper`.
    pub fn as_point(&self) -> Option<&Rational> {
        (self.lower == self.upper).then_some(&self.lower)
    }
}

/// One state of a trace: its mode, the time at which it is reached and its
/// enclosure.
#[derive(Debug, Eq, PartialEq)]
pub struct TraceState {
    /// The mode.
    pub mode: ModeIndex,
    /// Encloses the time, in seconds, at which the state is reached.
    pub time: ExactInterval,
    /// `enclosure[i]` encloses the model's variable `i`.
    pub enclosure: Vec<ExactInterval>,
}

/// The state just before a jump; its mode is the previous state's.
#[derive(Debug, Eq, PartialEq)]
pub struct TraceBefore {
    /// Encloses the time of the jump.
    pub time: ExactInterval,
    /// `enclosure[i]` encloses the model's variable `i`.
    pub enclosure: Vec<ExactInterval>,
}

/// One jump of a trace.
#[derive(Debug, Eq, PartialEq)]
pub struct TraceJump {
    /// The position of the transition taken among the previous state's
    /// mode's transitions.
    pub transition: u64,
    /// The state just before the jump, when the solver reports it.
    pub before: Option<TraceBefore>,
    /// The state the jump reaches.
    pub state: TraceState,
}

/// A path to a possible violation (FR-250 `HybridTrace`, FSpec FR-193
/// "Hybrid trace").
#[derive(Debug, Eq, PartialEq)]
pub struct HybridTrace {
    /// The first state.
    pub start: TraceState,
    /// The jumps, in order.
    pub jumps: Vec<TraceJump>,
    /// The solver's tolerance; `None` reads 0.
    pub delta: Option<Rational>,
    /// The state the last state returns to: 0 for `start`, `k` for the state
    /// of `jumps[k - 1]`.
    pub loop_to: Option<u64>,
    /// The endpoint of the final dwell for a finite trace prefix.
    pub end: Option<TraceBefore>,
}

impl HybridTrace {
    /// The state at position `k`: `start` for 0, the state of `jumps[k - 1]`
    /// otherwise.
    pub fn state(&self, k: usize) -> Option<&TraceState> {
        match k.checked_sub(1) {
            None => Some(&self.start),
            Some(jump) => self.jumps.get(jump).map(|jump| &jump.state),
        }
    }

    /// The number of states: `start` and one per jump.
    pub fn state_count(&self) -> usize {
        self.jumps.len() + 1
    }
}

impl ExactInterval {
    /// A copy under the caller's bounds and storage.
    ///
    /// # Errors
    /// The kernel stop copying an end raised.
    pub fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            lower: self.lower.checked_copy(bounds, storage)?,
            upper: self.upper.checked_copy(bounds, storage)?,
        })
    }
}

fn copy_enclosure(
    enclosure: &[ExactInterval],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<ExactInterval>, filament_exact::Stop> {
    let mut copied = Vec::new();
    copied.try_reserve_exact(enclosure.len()).map_err(|_| {
        filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: enclosure.len().saturating_mul(size_of::<ExactInterval>()),
        })
    })?;
    for interval in enclosure {
        copied.push(interval.checked_copy(bounds, storage)?);
    }
    Ok(copied)
}

impl TraceBefore {
    /// A copy under the caller's bounds and storage.
    ///
    /// # Errors
    /// The kernel stop copying a bound raised.
    pub fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            time: self.time.checked_copy(bounds, storage)?,
            enclosure: copy_enclosure(&self.enclosure, bounds, storage)?,
        })
    }
}

impl TraceState {
    /// A copy under the caller's bounds and storage.
    ///
    /// # Errors
    /// The kernel stop copying a bound raised.
    pub fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            mode: self.mode,
            time: self.time.checked_copy(bounds, storage)?,
            enclosure: copy_enclosure(&self.enclosure, bounds, storage)?,
        })
    }
}

impl HybridTrace {
    /// A copy under the caller's bounds and storage.
    ///
    /// # Errors
    /// The kernel stop copying a bound raised.
    pub fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let mut jumps = Vec::new();
        jumps.try_reserve_exact(self.jumps.len()).map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: self.jumps.len().saturating_mul(size_of::<TraceJump>()),
            })
        })?;
        for jump in &self.jumps {
            jumps.push(TraceJump {
                transition: jump.transition,
                before: jump
                    .before
                    .as_ref()
                    .map(|before| before.checked_copy(bounds, storage))
                    .transpose()?,
                state: jump.state.checked_copy(bounds, storage)?,
            });
        }
        Ok(Self {
            start: self.start.checked_copy(bounds, storage)?,
            jumps,
            delta: self
                .delta
                .as_ref()
                .map(|delta| delta.checked_copy(bounds, storage))
                .transpose()?,
            loop_to: self.loop_to,
            end: self
                .end
                .as_ref()
                .map(|end| end.checked_copy(bounds, storage))
                .transpose()?,
        })
    }
}
