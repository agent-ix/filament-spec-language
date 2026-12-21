// SPDX-License-Identifier: AGPL-3.0-or-later
//! The hybrid counterexample (FSpec FR-331 `hybrid-counterexample`), its
//! parts and its wire codec.

use fsl_foundation::diagnostic::JsonPointer;
use fsl_foundation::identity_text::WireLimits;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{CheckedFunctionRef, CheckedHybridModel};
use ix_trace_rs::implements;

use super::real::ExactReal;
use super::trace::{self, ExactInterval, HybridTrace, HybridWireRefusal, TraceState};

/// A reproduced hybrid trace (FSpec FR-331 `hybrid-counterexample`).
#[derive(Debug, Eq, PartialEq)]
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
    /// not write the counterexample. Its numbers are spelled under `w`.
    ///
    /// # Errors
    /// The kernel stop spelling a number raised.
    pub fn to_wire(
        &self,
        model: &CheckedHybridModel,
        locate: &dyn Fn(&ExpressionLocus) -> serde_json::Value,
        w: &WireLimits<'_>,
    ) -> Result<serde_json::Value, filament_exact::Stop> {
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
                            "lower": trace::rational_wire(lower, w)?,
                            "upper": trace::rational_wire(upper, w)?,
                        },
                        "locus": locate(&at.locus),
                    },
                    "cause": cause.spelling(),
                })
            }
        };
        Ok(serde_json::json!({
            "type": "hybrid-counterexample",
            "kind": kind,
            "trace": self.trace.to_wire(model, w)?,
        }))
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
        w: &WireLimits<'_>,
    ) -> Result<Self, HybridWireRefusal> {
        Self::from_wire_with(wire, model, None, w)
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
        w: &WireLimits<'_>,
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
        let kind = HybridCounterexampleKind::from_wire(
            &map["kind"],
            &root.clone().key("kind"),
            package,
            w,
        )?;
        let trace = HybridTrace::from_wire_at(&map["trace"], &root.key("trace"), model, w)?;
        Ok(Self { kind, trace })
    }

    pub(crate) fn measured_bytes(&self) -> usize {
        // An upper bound on the decimal digits, from the magnitude bits: the
        // measure spells no number.
        fn digits(value: &filament_exact::Integer) -> usize {
            usize::try_from(value.magnitude_bits().saturating_mul(30_103) / 100_000)
                .unwrap_or(usize::MAX)
                .saturating_add(2)
        }
        fn rational(value: &filament_exact::Rational) -> usize {
            digits(value.numerator()).saturating_add(digits(value.denominator()))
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
#[derive(Debug, Eq, PartialEq)]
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
#[derive(Debug, Eq, PartialEq)]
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

/// Where, inside one expression of the model or claim, an evaluation is:
/// the path of child positions from the expression's root `HybridTerm`
/// (`Negate`, `Not`: 0; `Arithmetic`, `Compare`, `Logic`: 0 and 1;
/// `Conditional`: 0 to 2; `Call`: the argument's position), and, inside a
/// called function's checked body, each called function and the node's
/// index in its body, outermost first.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TermLocus {
    /// The path from the expression's root to the outermost `Call`, or to
    /// the node itself when it is outside every call.
    pub term: Vec<usize>,
    /// Each called function entered and the node's index in its checked
    /// body, outermost first.
    pub body: Vec<(CheckedFunctionRef, usize)>,
}

/// The originally selected model and claim an undefined counterexample's
/// expression locus must belong to.
#[derive(Clone, Copy)]
pub enum UndefinedPackage<'a> {
    /// A checked source item retains the graph that owns callable bodies.
    Source {
        /// The checked graph.
        graph: &'a SourceCheckedGraph,
        /// The hybrid claim's position.
        claim: usize,
        /// The emitted package's node ids.
        wire: &'a fsl_package_base::wire_id::WireGraph,
    },
    /// An admitted package item retains the exact call-free selection.
    Selected {
        /// The selected claim and admitted expression locations.
        selection: &'a fsl_package_read::SelectedHybrid,
        /// The original admitted wire identities.
        wire: &'a fsl_package_base::wire_id::WireGraph,
    },
}

/// FSpec FR-193's largest wire count, 2^53 - 1.
const MAX_WIRE_COUNT: u64 = (1 << 53) - 1;

impl HybridCounterexampleKind {
    fn read_undefined(
        value: &serde_json::Value,
        at: &JsonPointer,
        package: &UndefinedPackage<'_>,
        w: &WireLimits<'_>,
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
        let time = trace::read_interval(&location["time"], &time_at, w)?;
        let inverted = filament_exact::order_numbers(
            filament_exact::OrderingOperator::Greater,
            filament_exact::OrderedOperands::Rationals(&time.lower, &time.upper),
            w.bounds,
            w.storage,
        );
        let inverted = match inverted {
            filament_exact::Outcome::Completed(inverted) => inverted,
            filament_exact::Outcome::Stopped(stop) => return Err(HybridWireRefusal::Stopped(stop)),
        };
        if inverted {
            return trace::shape(&time_at, Kind::Invalid);
        }
        let locus_at = where_at.key("locus");
        let invalid_locus = || trace::shape::<ExpressionLocus>(&locus_at, Kind::Invalid);
        let locus = match package {
            UndefinedPackage::Source { graph, wire, claim } => {
                counterexample_locus(graph, wire, *claim, &location["locus"], w)
            }
            UndefinedPackage::Selected { selection, wire } => {
                selected_expression_locus(selection, wire, &location["locus"], w)
            }
        }
        .map_err(HybridWireRefusal::Stopped)?
        .map_or_else(invalid_locus, Ok)?;
        let call = || -> Option<(CheckedFunctionRef, Option<usize>)> {
            let UndefinedPackage::Source { graph, claim, .. } = package else {
                return None;
            };
            let path = &locus.term.term;
            let term = term_at_locus(graph, *claim, &locus)?;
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
                    term_at_locus(graph, *claim, &parent)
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
                time: ExactReal::Rational(
                    time.lower
                        .checked_copy(w.bounds, w.storage)
                        .map_err(HybridWireRefusal::Stopped)?,
                ),
                time_interval: Some(time),
                locus,
            }),
            cause,
        })
    }
}

/// Read the exact expression occurrence in a submitted wire locus: `None`
/// for a locus that names none.
///
/// # Errors
/// The kernel stop resolving the node id under `w` raised.
pub fn expression_locus_coordinate(
    wire: &fsl_package_base::wire_id::WireGraph,
    value: &serde_json::Value,
    w: &WireLimits<'_>,
) -> Result<Option<(filament_exact::NodeKey, u64)>, filament_exact::Stop> {
    let Some(fields) = value.as_object().filter(|fields| fields.len() == 2) else {
        return Ok(None);
    };
    let Some(node) = fields.get("node") else {
        return Ok(None);
    };
    let node = match wire.key_of_value(node, w.bounds, w.storage) {
        Ok(node) => node,
        Err(error) => return wire_graph_stop(error).map(|()| None),
    };
    let coordinate = || {
        let occurrence = fields
            .get("occurrence")?
            .as_object()
            .filter(|fields| fields.len() == 2)?;
        if occurrence.get("role")?.as_str()? != "expression" {
            return None;
        }
        occurrence.get("ordinal")?.as_u64()
    };
    Ok(coordinate().map(|ordinal| (node, ordinal)))
}

/// `Err` with the caller's stop when resolving a node id stopped; `Ok`
/// when the id is simply not one of the graph's, which names no locus.
fn wire_graph_stop(
    error: fsl_package_base::wire_id::WireGraphError,
) -> Result<(), filament_exact::Stop> {
    use fsl_package_base::wire_id::{
        StructuralKeyMaterializationError as Materialization, WireGraphError,
        WireGraphPreparationError as Preparation, WireIdError,
    };
    match error {
        WireGraphError::Cancelled(cause) => Err(filament_exact::Stop::Cancelled { cause }),
        WireGraphError::Materialization(Materialization::Stopped { stop, .. })
        | WireGraphError::Materialization(Materialization::Wire(WireIdError::Stopped(stop)))
        | WireGraphError::Preparation(Preparation::Stopped(stop)) => Err(stop),
        _ => Ok(()),
    }
}

/// Resolve a submitted expression occurrence only within its admitted selection.
///
/// # Errors
/// The kernel stop resolving the node id under `w` raised.
#[implements("FR-447-AC-21", "FSpec-FR-322-AC-679")]
pub fn selected_expression_locus(
    selection: &fsl_package_read::SelectedHybrid,
    wire: &fsl_package_base::wire_id::WireGraph,
    value: &serde_json::Value,
    w: &WireLimits<'_>,
) -> Result<Option<ExpressionLocus>, filament_exact::Stop> {
    use fsl_semantics::check::HybridTermHome as Home;
    let Some((node, ordinal)) = expression_locus_coordinate(wire, value, w)? else {
        return Ok(None);
    };
    let Some((home, path)) = selection.expression_path(&node, ordinal) else {
        return Ok(None);
    };
    let site = match home {
        Home::Initial { entry, .. } => ExpressionSite::Initial { entry },
        Home::Invariant { mode, .. } => ExpressionSite::Invariant { mode },
        Home::Rate { mode, variable, .. } => ExpressionSite::Rate { mode, variable },
        Home::Guard {
            mode, transition, ..
        } => ExpressionSite::Guard { mode, transition },
        Home::Reset {
            mode,
            transition,
            constraint,
            ..
        } => ExpressionSite::Reset {
            mode,
            transition,
            constraint,
        },
        Home::Activation { .. } => ExpressionSite::Activation,
        Home::Capture { capture, .. } => ExpressionSite::Capture { capture },
        Home::ClaimAtom { atom, .. } => ExpressionSite::ClaimAtom { atom },
    };
    Ok(Some(ExpressionLocus {
        site,
        term: TermLocus {
            term: path.to_vec(),
            body: Vec::new(),
        },
    }))
}

impl HybridCounterexampleKind {
    /// Read a counterexample kind at its position in a larger document.
    pub(crate) fn from_wire(
        value: &serde_json::Value,
        at: &JsonPointer,
        package: Option<&UndefinedPackage<'_>>,
        w: &WireLimits<'_>,
    ) -> Result<Self, HybridWireRefusal> {
        use crate::shared_wire::WireDefectKind as Kind;
        match value.as_str() {
            Some("formula") => Ok(Self::Formula),
            Some(_) => trace::shape(at, Kind::Invalid),
            None if value.get("type").and_then(serde_json::Value::as_str)
                == Some("undefined-evaluation") =>
            {
                match package {
                    Some(package) => Self::read_undefined(value, at, package, w),
                    None => trace::shape(at, Kind::Invalid),
                }
            }
            None if value.is_object() => trace::shape(at, Kind::Invalid),
            None => trace::shape(at, Kind::WrongKind),
        }
    }
}
