// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-450 (ADR-026 HY-2): a `HybridTrace` replayed against the claim's
//! checked hybrid model (FR-447), by FSpec FR-193 "Trace replay".
//!
//! [`static_replay`] checks every trace in exact rational interval
//! arithmetic within the trace's tolerance and settles no value.
//! [`exact_replay`] decides a point trace through modes with polynomial
//! flows exactly, with no floating-point step: each dwell's solution is a
//! vector of polynomials in time with exact rational coefficients, every atom
//! along a dwell a rational function of time whose sign FSL decides by exact
//! real root isolation, and the claim is read over the replayed behaviour by
//! FSpec FR-193 "Hybrid claims". A trace it reproduces is the item's one
//! refutation path (ADR-026 HY-2).
//!
//! Both read the checked package only: the claim's `CheckedHybridClaim`, its
//! `CheckedHybridModel` and the checked bodies of the functions its terms
//! call, by the indices the trace carries. Neither reads source.

mod certificate;
mod class;
#[cfg(test)]
pub(crate) mod deep;
mod eval;
mod exact;
mod expand;
mod flow;
mod interval;
mod locus;
mod poly;
mod poly2;
mod real;
mod section;
mod signal;
mod static_replay;
mod trace;

#[cfg(test)]
mod tests;

use filament_exact::LimitKind;
use fsl_semantics::check::{CheckedFunctionRef, CheckedHybridClaim, CheckedHybridModel, HybridModelIndex};
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

pub(crate) use certificate::{box_advance, box_hull, box_tube, box_within, probe_flowpipe_claim};
pub use certificate::{
    check_certificate, read_certificate, Acceptance, CertificateOutcome, CertificateRefusal,
    Decisive, Expect, Fired, HybridBox, HybridCertificate, HybridCertificateBody,
    HybridCertificateBox, HybridCertificateStep, InitialHull, ModelReader, ProbeOutcome,
    ProofCoverage, ReadStop, RefusalCode, Rejection, Rule as HybridCertificateRule,
};
pub use class::polynomial_class_gap;
pub use expand::{ExpansionGap, TermLocus};
pub use fsl_foundation::diagnostic::JsonPointer;
pub use interval::{Interval, Tri};
pub use real::{ExactReal, Root};
pub use trace::{
    admit, ExactInterval, HybridTrace, HybridWireRefusal, TraceBefore, TraceFault, TraceJump,
    TraceRefusal, TraceState,
};

/// The outcome of static replay (FR-450 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StaticReplay {
    /// No check is definitely false.
    Consistent,
    /// The first check, in trace order, that is definitely false.
    Inconsistent {
        /// The RFC 6901 pointer of the member the check reads.
        at: JsonPointer,
        /// Which check.
        check: StaticCheck,
    },
}

/// FSpec FR-193's static checks 1 to 5.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum StaticCheck {
    /// 1: `start` meets an initial entry of its mode.
    Initial,
    /// 2: a state meets its mode's invariant.
    Invariant,
    /// 3: no time runs backwards and a jump takes no time.
    Time,
    /// 4: the source invariant, the guard and the reset across a jump.
    Jump,
    /// 5: a lasso's last state meets the state it returns to.
    Loop,
    /// 6: the finite end of the final dwell.
    End,
}

impl StaticCheck {
    /// The check's number on the stored record's `replay` member.
    pub const fn number(self) -> u8 {
        match self {
            Self::Initial => 1,
            Self::Invariant => 2,
            Self::Time => 3,
            Self::Jump => 4,
            Self::Loop => 5,
            Self::End => 6,
        }
    }
}

/// The replay outcomes kept with a trace on an `inconclusive` record: FSpec
/// FR-193's `replay` member, `static` and, when exact replay ran and did not
/// reproduce, `exact`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReplayRecord {
    /// The static replay outcome.
    pub static_outcome: StaticReplay,
    /// The exact replay outcome, when exact replay ran and did not
    /// reproduce the trace.
    pub exact: Option<ExactRecord>,
}

/// An exact replay outcome that settles no value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExactRecord {
    /// The trace is not eligible for exact replay.
    NotExact,
    /// The first exact check that fails.
    NotReproduced {
        /// The RFC 6901 pointer of the member the check reads.
        at: JsonPointer,
        /// Which check.
        check: ExactCheck,
    },
}

/// The outcome of exact replay (FR-450 "Outputs").
#[derive(Clone, Debug, PartialEq)]
pub enum ExactReplay {
    /// Not a point trace, a mode the trace dwells in without a polynomial
    /// flow, or an expression the replay evaluates that calls a recursive
    /// function.
    NotExact,
    /// The trace reproduces a violation.
    Reproduced(Box<HybridCounterexample>),
    /// The first exact check, in trace order, that fails.
    NotReproduced {
        /// The RFC 6901 pointer of the member the check reads; the empty
        /// pointer, the whole trace, for check 5.
        at: JsonPointer,
        /// Which check.
        check: ExactCheck,
    },
}

/// FSpec FR-193's exact checks 1 to 5.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ExactCheck {
    /// 1: `start` satisfies an initial entry.
    Initial,
    /// 2: a dwell's solution reaches the jump's `before` and keeps the
    /// mode's invariant.
    Dwell,
    /// 3: the guard, the jump's time, the reset and the target invariant.
    Jump,
    /// 4: a lasso returns to the state it names after a positive dwell.
    Loop,
    /// 5: the claim is false on the replayed behaviour.
    Claim,
}

impl ExactCheck {
    /// The check's number on the stored record's `replay` member.
    pub const fn number(self) -> u8 {
        match self {
            Self::Initial => 1,
            Self::Dwell => 2,
            Self::Jump => 3,
            Self::Loop => 4,
            Self::Claim => 5,
        }
    }
}

/// A reproduced hybrid trace (FSpec FR-331 `hybrid-counterexample`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridCounterexample {
    /// What the trace reproduces.
    pub kind: HybridCounterexampleKind,
    /// The trace.
    pub trace: HybridTrace,
}

impl HybridCounterexample {
    /// The counterexample in FSpec FR-331's `hybrid-counterexample` wire form
    /// over `model`, of either kind (FR-750): kind `formula` writes
    /// `"formula"`; kind `undefined-evaluation` writes FSpec FR-364's
    /// envelope `{"type", "where": {"position", "time", "locus"}, "cause"}`.
    /// `time` is a point interval when the instant is rational and otherwise
    /// the isolating interval of the instant's root. `locate` spells the
    /// FSpec FR-331 `Locus` of the term node an [`ExpressionLocus`] names in
    /// the checked package; it is called for an `undefined-evaluation`
    /// counterexample only, and the caller that cannot locate the term does
    /// not write the counterexample.
    pub fn to_wire(
        &self,
        model: &CheckedHybridModel,
        locate: &dyn Fn(&ExpressionLocus) -> serde_json::Value,
    ) -> serde_json::Value {
        let kind = match &self.kind {
            HybridCounterexampleKind::Formula => serde_json::json!("formula"),
            HybridCounterexampleKind::UndefinedEvaluation { at, cause } => {
                let (lower, upper) = if let Some(interval) = &at.time_interval {
                    (&interval.lower, &interval.upper)
                } else {
                    match &at.time {
                        ExactReal::Rational(point) => (point, point),
                        ExactReal::Root(root) => (root.lower(), root.upper()),
                    }
                };
                serde_json::json!({
                    "type": "undefined-evaluation",
                    "where": {
                        "position": at.state,
                        "time": {
                            "lower": trace::rational_wire(lower),
                            "upper": trace::rational_wire(upper),
                        },
                        "locus": locate(&at.locus),
                    },
                    "cause": cause.spelling(),
                })
            }
        };
        serde_json::json!({
            "type": "hybrid-counterexample",
            "kind": kind,
            "trace": self.trace.to_wire(model),
        })
    }

    /// Read FSpec FR-331's `hybrid-counterexample` wire form of kind
    /// `formula` over `model`, the inverse of [`Self::to_wire`]; the trace
    /// reads through [`HybridTrace::from_wire`], with pointers prefixed
    /// `/trace`. An `undefined-evaluation` kind names a term of the checked
    /// package: it is refused at `/kind` here and read by
    /// [`Self::from_wire_with`].
    ///
    /// # Errors
    /// [`HybridWireRefusal`] at the first member that is not a formula
    /// counterexample of `model`.
    #[implements("FR-450-AC-21")]
    pub fn from_wire(
        wire: &serde_json::Value,
        model: &CheckedHybridModel,
    ) -> Result<Self, HybridWireRefusal> {
        Self::from_wire_with(wire, model, None)
    }

    /// [`Self::from_wire`], reading kind `undefined-evaluation` as well when
    /// `package` resolves its `where.locus` and `cause` against the checked
    /// package: the one reader of that kind, which the provider answer
    /// reader of FR-750-AC-9 and AC-14 also calls.
    ///
    /// # Errors
    /// [`HybridWireRefusal`] at the first member that is not a counterexample
    /// of `model`.
    #[implements("FR-450-AC-21")]
    pub fn from_wire_with(
        wire: &serde_json::Value,
        model: &CheckedHybridModel,
        package: Option<&UndefinedPackage<'_>>,
    ) -> Result<Self, HybridWireRefusal> {
        use crate::shared_wire::WireDefectKind as Kind;
        let root = JsonPointer::root();
        let refuse = |at: &str, kind| HybridWireRefusal::Shape {
            pointer: root.clone().key(at),
            kind,
        };
        let Some(map) = wire.as_object() else {
            return Err(HybridWireRefusal::Shape {
                pointer: root,
                kind: Kind::WrongKind,
            });
        };
        if let Some(name) = ["kind", "trace", "type"]
            .into_iter()
            .find(|name| !map.contains_key(*name))
        {
            return Err(refuse(name, Kind::Missing));
        }
        if let Some(name) = map
            .keys()
            .find(|name| !["kind", "trace", "type"].contains(&name.as_str()))
        {
            return Err(refuse(name, Kind::UnknownMember));
        }
        match map["type"].as_str() {
            Some("hybrid-counterexample") => {}
            Some(_) => return Err(refuse("type", Kind::Invalid)),
            None => return Err(refuse("type", Kind::WrongKind)),
        }
        let kind =
            HybridCounterexampleKind::from_wire(&map["kind"], &root.clone().key("kind"), package)?;
        let trace = HybridTrace::from_wire_at(&map["trace"], &root.key("trace"), model)?;
        Ok(Self { kind, trace })
    }

    pub(crate) fn measured_bytes(&self) -> usize {
        fn rational(value: &filament_exact::Rational) -> usize {
            value.numerator().to_string().len() + value.denominator().to_string().len()
        }
        fn interval(value: &ExactInterval) -> usize {
            rational(&value.lower) + rational(&value.upper)
        }
        fn state(value: &TraceState) -> usize {
            interval(&value.time) + value.enclosure.iter().map(interval).sum::<usize>() + 8
        }
        let trace = &self.trace;
        state(&trace.start)
            + trace
                .jumps
                .iter()
                .map(|jump| {
                    8 + jump.before.as_ref().map_or(0, |before| {
                        interval(&before.time)
                            + before.enclosure.iter().map(interval).sum::<usize>()
                    }) + state(&jump.state)
                })
                .sum::<usize>()
            + trace.delta.as_ref().map_or(0, rational)
            + trace.loop_to.map_or(0, |_| 8)
            + trace.end.as_ref().map_or(0, |end| {
                interval(&end.time) + end.enclosure.iter().map(interval).sum::<usize>()
            })
    }
}

/// What a reproduced trace shows.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HybridCounterexampleKind {
    /// The claim is false on the replayed behaviour.
    Formula,
    /// An expression the replay evaluates has no value at the decisive
    /// instant.
    UndefinedEvaluation {
        /// The instant and the expression: FSpec FR-193's `where`.
        at: Box<UndefinedInstant>,
        /// Why it has no value.
        cause: UndefinedCause,
    },
}

/// The instant of a behaviour at which an expression has no value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndefinedInstant {
    /// The trace state whose dwell, or whose own point, holds the instant:
    /// 0 for `start`, `k` for the state of `jumps[k - 1]`.
    pub state: usize,
    /// The instant's time stamp, in seconds. When the expression has no
    /// value on an open stretch of instants only, this is the stretch's
    /// start, the infimum of those instants.
    pub time: ExactReal,
    /// The provider's claimed rational interval for this instant, when read
    /// from the wire. Exact replay retains the claim for parity checks.
    pub time_interval: Option<ExactInterval>,
    /// The expression.
    pub locus: ExpressionLocus,
}

/// An expression of the model or the claim, and a place inside it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpressionLocus {
    /// Which expression.
    pub site: ExpressionSite,
    /// Where in it.
    pub term: TermLocus,
}

/// One expression of a checked hybrid model or claim.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ExpressionSite {
    /// The condition of `initial[entry]`.
    Initial {
        /// The entry's position.
        entry: usize,
    },
    /// A mode's invariant.
    Invariant {
        /// The mode's position.
        mode: usize,
    },
    /// A mode's rate of a variable.
    Rate {
        /// The mode's position.
        mode: usize,
        /// The variable's position.
        variable: usize,
    },
    /// A transition's guard.
    Guard {
        /// The source mode's position.
        mode: usize,
        /// The transition's position in the mode.
        transition: usize,
    },
    /// A transition's reset constraint.
    Reset {
        /// The source mode's position.
        mode: usize,
        /// The transition's position in the mode.
        transition: usize,
        /// The constraint's position in the reset.
        constraint: usize,
    },
    /// The claim's `on each ... when` guard.
    Activation,
    /// A capture's initializer.
    Capture {
        /// The capture's position.
        capture: usize,
    },
    /// A `holds(...)` atom of the claim's formula, by its position in the
    /// formula's pre-order.
    ClaimAtom {
        /// The atom's position.
        atom: usize,
    },
}

/// Why an expression has no value (FSpec FR-193 "Continuous values and
/// expressions").
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum UndefinedCause {
    /// A division whose divisor is 0.
    DivisionByZero,
    /// A call's argument outside its parameter's value range.
    OutsideParameterRange {
        /// The called function.
        function: CheckedFunctionRef,
        /// The parameter's position.
        parameter: usize,
    },
    /// A call's result outside its result type's value range.
    OutsideResultRange {
        /// The called function.
        function: CheckedFunctionRef,
    },
    /// A capture's value outside its type's value range.
    OutsideCaptureRange {
        /// The capture's position.
        capture: usize,
    },
}

impl UndefinedCause {
    /// The FSpec FR-193 catalogued hybrid undefined reason, one-to-one over
    /// the variants: `division-by-zero`, `outside-parameter-range`,
    /// `outside-result-range` and `outside-capture-range`.
    pub const fn spelling(&self) -> &'static str {
        match self {
            Self::DivisionByZero => "division-by-zero",
            Self::OutsideParameterRange { .. } => "outside-parameter-range",
            Self::OutsideResultRange { .. } => "outside-result-range",
            Self::OutsideCaptureRange { .. } => "outside-capture-range",
        }
    }
}

/// A claim form exact replay does not decide.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ExactGap {
    /// A recursive call reached exact evaluation.
    #[error("a recursive call reached exact evaluation")]
    RecursiveCall,
    /// A Boolean where a number is read, or a number where a Boolean is.
    #[error("a term of the wrong kind reached exact evaluation")]
    IllKindedTerm,
}

/// Why a reader cannot replay a trace.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum HybridReplayRefusal {
    /// The real request output owner refused retaining the original certificate rejection.
    #[error("hybrid certificate rejection retention refused: {failure:?}")]
    CertificateRetention {
        /// The original rejected certificate rule and pointer, moved without reconstruction.
        rejection: Rejection,
        /// The original request's work or materialization denial.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// The trace breaks FSpec FR-193 "Hybrid trace":
    /// `invalid_result`/`invalid-value` at its member.
    #[error(transparent)]
    Trace(#[from] TraceRefusal),
    /// The claim names no model of the package.
    #[error("the claim names no hybrid model of the package: {0:?}")]
    UnknownModel(HybridModelIndex),
    /// A called function's checked body cannot be expanded.
    #[error(transparent)]
    Expansion(#[from] ExpansionGap),
    /// Exact replay does not decide this claim form.
    #[error(transparent)]
    Exact(#[from] ExactGap),
    /// The caller's accounting work limit denied the next replay step.
    #[error("hybrid replay exhausted the caller's accounting counter {counter:?}")]
    ResourceExhausted {
        /// The accounting counter whose bound was reached.
        counter: LimitKind,
    },
}

/// Caller-supplied work budget shared by static and exact hybrid replay.
/// One admitted step consumes one `accounting.work_units` unit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridReplayMeter {
    /// The caller's configured accounting bound.
    pub work_units: u64,
    /// Successfully charged work units.
    pub consumed: u64,
}

impl HybridReplayMeter {
    /// Create a replay meter from the caller's `accounting.work_units` bound.
    pub const fn new(work_units: u64) -> Self {
        Self {
            work_units,
            consumed: 0,
        }
    }

    /// The words of operand a step works on that one work unit pays for.
    const WORDS_PER_UNIT: u64 = 200;

    /// The number of admitted work units.
    pub const fn consumed(&self) -> u64 {
        self.consumed
    }

    fn charge(&mut self) -> Result<(), HybridReplayRefusal> {
        self.charge_by(1)
    }

    /// Charge one step that works on `weight` words of operand (the square
    /// of the words of each coefficient, summed), before it is taken: a
    /// unit per [`Self::WORDS_PER_UNIT`] words, at least one.
    fn charge_by(&mut self, weight: u64) -> Result<(), HybridReplayRefusal> {
        let units = weight.div_ceil(Self::WORDS_PER_UNIT).max(1);
        match self.consumed.checked_add(units) {
            Some(next) if next <= self.work_units => {
                self.consumed = next;
                Ok(())
            }
            _ => Err(HybridReplayRefusal::ResourceExhausted {
                counter: LimitKind::WorkUnits,
            }),
        }
    }
}

fn model_of<'g>(
    graph: &'g SourceCheckedGraph,
    claim: &CheckedHybridClaim,
) -> Result<&'g CheckedHybridModel, HybridReplayRefusal> {
    graph
        .hybrid_models()
        .get(claim.model.get())
        .ok_or(HybridReplayRefusal::UnknownModel(claim.model))
}

/// FR-450 "Static replay": `trace` against `claim`'s model in `graph`, after
/// the FSpec FR-193 "Hybrid trace" refusals ([`admit`]).
pub fn static_replay(
    graph: &SourceCheckedGraph,
    claim: &CheckedHybridClaim,
    trace: &HybridTrace,
    meter: &mut HybridReplayMeter,
) -> Result<StaticReplay, HybridReplayRefusal> {
    let model = model_of(graph, claim)?;
    admit(model, trace)?;
    let mut expander = expand::Expander::new(graph);
    static_replay::replay(model, &mut expander, trace, meter)
}

/// FR-450 "Exact replay": `trace` against `claim` and its model in `graph`,
/// after the FSpec FR-193 "Hybrid trace" refusals ([`admit`]).
pub fn exact_replay(
    graph: &SourceCheckedGraph,
    claim: &CheckedHybridClaim,
    trace: &HybridTrace,
    meter: &mut HybridReplayMeter,
) -> Result<ExactReplay, HybridReplayRefusal> {
    let model = model_of(graph, claim)?;
    admit(model, trace)?;
    let mut expander = expand::Expander::new(graph);
    match exact::replay(model, claim, &mut expander, trace, meter) {
        // FR-750 "Replay refusals": a recursive call is not a refusal. Exact
        // replay returns `NotExact` for it, as for a trace that is not a
        // point trace or that dwells in a mode without a polynomial flow.
        Err(HybridReplayRefusal::Exact(ExactGap::RecursiveCall)) => Ok(ExactReplay::NotExact),
        other => other,
    }
}

/// The checked package an `undefined-evaluation` counterexample is read
/// against: its `where.locus` is a node id of `wire`'s emitted package, and
/// `claim` is the hybrid claim's position in `graph`.
#[derive(Clone, Copy)]
pub struct UndefinedPackage<'a> {
    /// The checked graph.
    pub graph: &'a SourceCheckedGraph,
    /// The hybrid claim's position.
    pub claim: usize,
    /// The emitted package's node ids.
    pub wire: &'a fsl_semantics::check::wire_id::WireGraph,
}

/// FSpec FR-193's largest wire count, 2^53 - 1.
const MAX_WIRE_COUNT: u64 = (1 << 53) - 1;

impl HybridCounterexampleKind {
    /// Read a counterexample `kind` held at `at`: `"formula"`, or an
    /// `undefined-evaluation` envelope when `package` is given.
    pub(crate) fn from_wire(
        value: &serde_json::Value,
        at: &JsonPointer,
        package: Option<&UndefinedPackage<'_>>,
    ) -> Result<Self, HybridWireRefusal> {
        use crate::shared_wire::WireDefectKind as Kind;
        match value.as_str() {
            Some("formula") => Ok(Self::Formula),
            Some(_) => trace::shape(at, Kind::Invalid),
            None if value.get("type").and_then(serde_json::Value::as_str)
                == Some("undefined-evaluation") =>
            {
                match package {
                    Some(package) => Self::read_undefined(value, at, package),
                    None => trace::shape(at, Kind::Invalid),
                }
            }
            None if value.is_object() => trace::shape(at, Kind::Invalid),
            None => trace::shape(at, Kind::WrongKind),
        }
    }

    fn read_undefined(
        value: &serde_json::Value,
        at: &JsonPointer,
        package: &UndefinedPackage<'_>,
    ) -> Result<Self, HybridWireRefusal> {
        use crate::hybrid_replay::locus::{counterexample_locus, term_at_locus};
        use crate::shared_wire::WireDefectKind as Kind;
        let fields = trace::object(value, at, &["cause", "type", "where"], &[])?;
        let cause_at = at.clone().key("cause");
        let cause_name = match fields["cause"].as_str() {
            Some(name) if !name.is_empty() => name,
            Some(_) => return trace::shape(&cause_at, Kind::Invalid),
            None => return trace::shape(&cause_at, Kind::WrongKind),
        };
        let where_at = at.clone().key("where");
        let location = trace::object(
            &fields["where"],
            &where_at,
            &["locus", "position", "time"],
            &[],
        )?;
        let position_at = where_at.clone().key("position");
        let position = match location["position"].as_u64() {
            Some(count) if count <= MAX_WIRE_COUNT => count,
            _ if location["position"].is_number() => {
                return trace::shape(&position_at, Kind::Invalid)
            }
            _ => return trace::shape(&position_at, Kind::WrongKind),
        };
        let state =
            usize::try_from(position).or_else(|_| trace::shape(&position_at, Kind::Invalid))?;
        let time_at = where_at.clone().key("time");
        let time = trace::read_interval(&location["time"], &time_at)?;
        if time.lower > time.upper {
            return trace::shape(&time_at, Kind::Invalid);
        }
        let locus_at = where_at.key("locus");
        let invalid_locus = || trace::shape::<ExpressionLocus>(&locus_at, Kind::Invalid);
        let locus = counterexample_locus(
            package.graph,
            package.wire,
            package.claim,
            &location["locus"],
        )
        .map_or_else(invalid_locus, Ok)?;
        let call = || -> Option<(CheckedFunctionRef, Option<usize>)> {
            let path = &locus.term.term;
            let term = term_at_locus(package.graph, package.claim, &locus)?;
            if let fsl_semantics::check::HybridTerm::Call(function, arguments) = term {
                // A call-node locus names the application, not a child
                // position: the argument index is recoverable only for a
                // unary call.
                return Some((*function, (arguments.len() == 1).then_some(0)));
            }
            // A locus inside a call's argument: the path segment just below
            // the nearest call node is the parameter.
            for prefix_len in (0..path.len()).rev() {
                let mut parent = locus.clone();
                parent.term.term.truncate(prefix_len);
                if let Some(fsl_semantics::check::HybridTerm::Call(function, arguments)) =
                    term_at_locus(package.graph, package.claim, &parent)
                {
                    let parameter = *path.get(prefix_len)?;
                    return (parameter < arguments.len()).then_some((*function, Some(parameter)));
                }
            }
            None
        };
        let cause = match cause_name {
            "division-by-zero" => UndefinedCause::DivisionByZero,
            "outside-capture-range" => match locus.site {
                ExpressionSite::Capture { capture } => {
                    UndefinedCause::OutsideCaptureRange { capture }
                }
                _ => return trace::shape(&cause_at, Kind::Invalid),
            },
            "outside-parameter-range" => {
                let Some((function, Some(parameter))) = call() else {
                    return trace::shape(&locus_at, Kind::Invalid);
                };
                UndefinedCause::OutsideParameterRange {
                    function,
                    parameter,
                }
            }
            "outside-result-range" => {
                let Some((function, _)) = call() else {
                    return trace::shape(&locus_at, Kind::Invalid);
                };
                UndefinedCause::OutsideResultRange { function }
            }
            _ => return trace::shape(&cause_at, Kind::Invalid),
        };
        Ok(Self::UndefinedEvaluation {
            at: Box::new(UndefinedInstant {
                state,
                time: ExactReal::Rational(time.lower.clone()),
                time_interval: Some(time),
                locus,
            }),
            cause,
        })
    }
}
