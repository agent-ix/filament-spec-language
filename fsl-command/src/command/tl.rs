// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-757, FR-931: the `tl_lowering` request member. A native temporal
//! clause is classified under FR-527's table, lowered to a `tl-syntax`
//! formula under the selected versioned correspondence, and, when asked,
//! cross-evaluated by `tl-mltl` against the native evaluator's verdict at
//! every activation position. This module holds ADR-011's only edges to the
//! TL crates.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::temporal::BinaryTemporal;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::TemporalProfile;
use fsl_package::checked_views::{
    DirectionPresence as TlDirectionPresence, IntervalExtent as TlIntervalExtent,
};
use fsl_replay::spine::{TemporalValuation, TlClosure, TlSupport, TlTarget, TlUnmatched};
use fsl_semantics::check::{FormulaNode, UnaryTemporal};
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

use super::wire::tl_lowering_result::{
    Classification, ClassificationFault, ClassificationLossKind, CorrespondenceLossKind,
    CrossEvaluation, CrossEvaluationFault, Dimension, Fragment, NativeVerdict, SupportedLowering,
    TlLoweringDocument, TlLoweringRecord, UnsupportedLowering,
};
use tl_syntax::{
    Formula, InfiniteClock, InfiniteFormulaDocument, InfiniteNode, InfiniteNodeKind, Interval,
    LassoTraceDocument, Node, NodeId, NodeKind, PartialValuation, PartialValue, PropositionId,
    SemanticProfile, TemporalFamily, TemporalInterval, TraceObservation, ValuationEntry,
};

use super::{Result, RunCause};

use fsl_replay::canonical_atom as canonical;
mod package_observed;
pub(super) use package_observed::PackageRun;

/// The four correspondence identities a request may name (FR-931).
const CORRESPONDENCES: [TlTarget; 4] = [
    TlTarget::ClosedTrace,
    TlTarget::OnlinePrefix,
    TlTarget::OriginCompleteHistory,
    TlTarget::InfiniteTrace,
];

/// A decoded `tl_lowering` member.
#[derive(Clone, Debug)]
pub(super) struct TlLowering {
    /// The temporal clause's declared name.
    pub(super) clause: String,
    /// The named correspondence, if any.
    correspondence: Option<TlTarget>,
    /// What to cross-evaluate over, if anything.
    pub(super) cross: Option<CrossEvaluate>,
}

/// The `cross_evaluate` member's form.
#[derive(Clone, Debug)]
pub(super) enum CrossEvaluate {
    /// A closed finite trace or a lasso, read as FR-312 reads a `temporal`
    /// selection's `trace` and `over`.
    Trace {
        /// The `trace` member.
        trace: Value,
        /// The `over` member, if any.
        over: Option<Value>,
        /// Whether the trace is a `lasso` (an infinite trace) rather than a
        /// `finite` one.
        lasso: bool,
    },
    /// Every finite behaviour of the subject's model from the snapshot
    /// `initial`, of 1 to `max_steps` steps.
    Initial {
        /// The snapshot file.
        initial: String,
        /// The longest behaviour, in steps.
        max_steps: u64,
    },
}

fn invalid(member: &str, reason: impl Into<String>) -> RunCause {
    RunCause::ClauseRequest {
        member: format!("tl_lowering.{member}"),
        reason: reason.into(),
    }
}

/// Decode `value`, the request's `tl_lowering` member, under FR-026's
/// closed-envelope rules (FR-931 "The member").
pub(super) fn decode(value: &Value) -> Result<TlLowering> {
    let Value::Object(members) = value else {
        return Err(RunCause::ClauseRequest {
            member: "tl_lowering".to_owned(),
            reason: "expected an object".to_owned(),
        });
    };
    if let Some(unknown) = members
        .keys()
        .find(|key| !matches!(key.as_str(), "clause" | "correspondence" | "cross_evaluate"))
    {
        return Err(invalid(unknown, "unknown member"));
    }
    let clause = match members.get("clause") {
        Some(Value::String(name)) => name.clone(),
        Some(_) => return Err(invalid("clause", "expected a string")),
        None => return Err(invalid("clause", "missing member")),
    };
    let correspondence = match members.get("correspondence") {
        None => None,
        Some(Value::String(identity)) => Some(
            CORRESPONDENCES
                .into_iter()
                .find(|target| target.identity() == identity)
                .ok_or_else(|| RunCause::TlCorrespondence {
                    value: identity.clone(),
                })?,
        ),
        Some(_) => return Err(invalid("correspondence", "expected a string")),
    };
    let cross = match members.get("cross_evaluate") {
        None => None,
        Some(Value::Object(cross)) => Some(decode_cross(cross)?),
        Some(_) => return Err(invalid("cross_evaluate", "expected an object")),
    };
    // FR-931 "Cross-evaluation": the trace form matches the correspondence
    // when one is named; an unnamed one is checked after classification.
    if let (Some(target), Some(cross)) = (correspondence, &cross) {
        if let Some(member) = TraceForm::of_request(cross).mismatch(target) {
            return Err(invalid(member, TraceForm::reason(target)));
        }
    }
    Ok(TlLowering {
        clause,
        correspondence,
        cross,
    })
}

/// The trace form a lowering cross-evaluates over.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TraceForm {
    /// No cross-evaluation.
    Absent,
    /// A closed finite trace.
    Finite,
    /// A lasso.
    Lasso,
    /// Every finite behaviour of a model subject.
    Initial,
}

impl TraceForm {
    fn of_request(cross: &CrossEvaluate) -> Self {
        match cross {
            CrossEvaluate::Trace { lasso: true, .. } => Self::Lasso,
            CrossEvaluate::Trace { lasso: false, .. } => Self::Finite,
            CrossEvaluate::Initial { .. } => Self::Initial,
        }
    }

    fn of_valuation(valuation: &TemporalValuation) -> Self {
        match (&valuation.positions, &valuation.behaviours) {
            (Some(positions), _) => match positions.trace {
                fsl_eval::temporal::TemporalTrace::Lasso { .. } => Self::Lasso,
                fsl_eval::temporal::TemporalTrace::Finite { .. } => Self::Finite,
            },
            (None, Some(_)) => Self::Initial,
            (None, None) => Self::Absent,
        }
    }

    /// The request member this form is refused at beside `target`, when the
    /// correspondence does not read it: `mltl.infinite-trace/v1` reads a
    /// lasso only, the other three a finite trace or the `initial` form.
    fn mismatch(self, target: TlTarget) -> Option<&'static str> {
        match (target, self) {
            (_, Self::Absent) => None,
            (TlTarget::InfiniteTrace, Self::Lasso) => None,
            (TlTarget::InfiniteTrace, Self::Finite) => Some("cross_evaluate.trace"),
            (TlTarget::InfiniteTrace, Self::Initial) => Some("cross_evaluate.initial"),
            (_, Self::Lasso) => Some("cross_evaluate.trace"),
            (_, Self::Finite | Self::Initial) => None,
        }
    }

    fn reason(target: TlTarget) -> &'static str {
        match target {
            TlTarget::InfiniteTrace => "mltl.infinite-trace/v1 reads a lasso trace only",
            TlTarget::ClosedTrace | TlTarget::OnlinePrefix | TlTarget::OriginCompleteHistory => {
                "the correspondence reads a finite trace, not a lasso"
            }
        }
    }
}

fn decode_cross(cross: &Map<String, Value>) -> Result<CrossEvaluate> {
    if let Some(unknown) = cross
        .keys()
        .find(|key| !matches!(key.as_str(), "trace" | "over" | "initial" | "max_steps"))
    {
        return Err(invalid(
            &format!("cross_evaluate.{unknown}"),
            "unknown member",
        ));
    }
    match (cross.get("trace"), cross.get("initial")) {
        (Some(_), Some(_)) => Err(invalid(
            "cross_evaluate",
            "give exactly one of trace and initial, not both",
        )),
        (None, None) => Err(invalid(
            "cross_evaluate",
            "give exactly one of trace and initial",
        )),
        (Some(trace), None) => {
            if cross.contains_key("max_steps") {
                return Err(invalid(
                    "cross_evaluate.max_steps",
                    "max_steps is given with initial only",
                ));
            }
            let lasso = match trace {
                Value::Object(kinds) if kinds.len() == 1 && kinds.contains_key("finite") => false,
                Value::Object(kinds) if kinds.len() == 1 && kinds.contains_key("lasso") => true,
                _ => {
                    return Err(invalid(
                        "cross_evaluate.trace",
                        "only a finite trace or a lasso is cross-evaluated",
                    ));
                }
            };
            Ok(CrossEvaluate::Trace {
                trace: trace.clone(),
                over: cross.get("over").cloned(),
                lasso,
            })
        }
        (None, Some(initial)) => {
            if cross.contains_key("over") {
                return Err(invalid(
                    "cross_evaluate.over",
                    "over is given with trace only",
                ));
            }
            let Value::String(file) = initial.clone() else {
                return Err(invalid(
                    "cross_evaluate.initial",
                    "expected a snapshot file name",
                ));
            };
            if file.is_empty() {
                return Err(invalid(
                    "cross_evaluate.initial",
                    "expected a snapshot file name",
                ));
            }
            match cross.get("max_steps").and_then(Value::as_u64) {
                Some(steps) if steps >= 1 => Ok(CrossEvaluate::Initial {
                    initial: file,
                    max_steps: steps,
                }),
                _ => Err(invalid(
                    "cross_evaluate.max_steps",
                    "expected an integer of at least 1",
                )),
            }
        }
    }
}

/// The observations key the `initial` snapshot is read under.
pub(super) const INITIAL_KEY: &str = "initial";

/// The FR-312 clause selection a lowering reads its clause and valuation
/// through: the trace to cross-evaluate over, or an empty finite trace,
/// which asks for the checked clause alone.
pub(super) fn selection(lowering: &TlLowering) -> Value {
    let mut temporal = json!({"name": lowering.clause, "trace": {"finite": []}});
    if let Some(CrossEvaluate::Trace { trace, over, .. }) = &lowering.cross {
        temporal["trace"] = trace.clone();
        if let Some(over) = over {
            temporal["over"] = over.clone();
        }
    }
    let observations = match &lowering.cross {
        Some(CrossEvaluate::Initial { initial, .. }) => json!({INITIAL_KEY: initial}),
        _ => json!({}),
    };
    json!({"selection": {"temporal": temporal}, "observations": observations})
}

/// How the lowering maps TL atoms to native `holds` leaves. The request path
/// always maps each atom to its own leaf; a library caller may name atoms to
/// map to the negated leaf, which FR-757-AC-2 uses to show that a mis-mapped
/// atom table is reported as a correspondence loss.
#[derive(Clone, Debug, Default)]
pub struct AtomMapping {
    /// The TL atom names (`p0`, ...) read as the negation of their leaf.
    pub negated: BTreeSet<String>,
    /// A correspondence identity to stamp on the lowered formula in place of
    /// the one the lowering chose, so that FR-931-AC-8 can show that a
    /// lowered formula whose classification differs from the clause's is a
    /// classification loss.
    pub lowered_correspondence: Option<String>,
}

/// A lowering record and the exit code FR-285 gives it.
#[derive(Clone, Debug)]
pub struct TlRecord {
    /// The `tl_lowering` record of the run result document.
    pub record: TlLoweringRecord,
    /// 0 for a supported lowering with no fault, 21 for an unsupported one,
    /// 30 for a correspondence loss.
    pub exit_code: u8,
}

/// The FR-931 record of `valuation`, a valuation run's checked clause and
/// native valuation, lowered under `correspondence` (or the classification's
/// default target), its atoms named by the `holds` leaves' text in `source`
/// and mapped by `mapping`. Cross-evaluation runs when the valuation holds
/// one.
pub fn record(
    valuation: &TemporalValuation,
    source: &str,
    correspondence: Option<&str>,
    mapping: &AtomMapping,
) -> std::result::Result<TlRecord, TlLoweringError> {
    let form = TraceForm::of_valuation(valuation);
    let named = match correspondence {
        None => None,
        Some(identity) => Some(
            CORRESPONDENCES
                .into_iter()
                .find(|target| target.identity() == identity)
                .ok_or_else(|| TlLoweringError::UnknownCorrespondence {
                    identity: identity.to_owned(),
                })?,
        ),
    };
    lowering_record(
        &Subject::of_valuation(valuation),
        source,
        named,
        mapping,
        form,
    )
}

/// The four pieces FR-931 "The lowering input" says a lowering reads, and the
/// atom labels it prints: built from a checked clause on the source route and
/// from a selected checked package on the package route.
pub(super) struct Subject<'a> {
    /// The clause's declared name.
    pub(super) name: &'a str,
    /// The clause's temporal profile.
    pub(super) profile: TemporalProfile,
    /// The formula's nodes in arena order.
    pub(super) nodes: &'a [FormulaNode],
    /// The formula's root.
    pub(super) root: FormulaNodeId,
    /// The text of each `holds` leaf; the source route's are derived from
    /// the valuation.
    pub(super) labels: Option<&'a BTreeMap<FormulaNodeId, String>>,
    /// The native valuation a cross-evaluation compares against.
    pub(super) native: Native<'a>,
}

/// The native valuation a cross-evaluation compares against, from the route
/// that holds the clause.
#[derive(Clone, Copy)]
pub(super) enum Native<'a> {
    /// No valuation: the clause alone.
    None,
    /// The source route's valuation run.
    Source(&'a TemporalValuation),
    /// The package route's valuation.
    Package(&'a package_observed::Observed),
}

impl<'a> Native<'a> {
    /// The traces a cross-evaluation reads and whether the enumeration that
    /// produced them ran to its end.
    fn traces(self) -> Option<(Vec<&'a fsl_replay::spine::ObservedValuation>, bool)> {
        let (positions, behaviours) = match self {
            Self::None => return None,
            Self::Source(valuation) => {
                (valuation.positions.as_ref(), valuation.behaviours.as_ref())
            }
            Self::Package(observed) => (observed.positions.as_ref(), observed.behaviours.as_ref()),
        };
        match (positions, behaviours) {
            (Some(positions), _) => Some((vec![positions], true)),
            (None, Some(behaviours)) => Some((
                behaviours.traces.iter().collect(),
                matches!(behaviours.end, fsl_replay::BehaviourValuationEnd::Complete),
            )),
            (None, None) => None,
        }
    }
}

impl<'a> Subject<'a> {
    fn of_valuation(valuation: &'a TemporalValuation) -> Self {
        let clause = &valuation.clause;
        Self {
            name: clause.name(),
            profile: clause.profile(),
            nodes: clause.formula().nodes(),
            root: clause.formula().root(),
            labels: None,
            native: Native::Source(valuation),
        }
    }
}

/// Why a lowering produced no record.
#[derive(Debug, thiserror::Error)]
pub enum TlLoweringError {
    /// The trace form the request cross-evaluates over is not the one the
    /// classified correspondence reads (FR-931), refused at `member`.
    #[error("tl_lowering.{member}: {reason}")]
    Form {
        /// The `tl_lowering` member, below `tl_lowering.`.
        member: &'static str,
        /// Why it is refused.
        reason: &'static str,
    },
    /// The named correspondence is not a lowering target.
    #[error("unknown correspondence {identity}")]
    UnknownCorrespondence {
        /// The identity the request named.
        identity: String,
    },
    /// An atom label could not be printed.
    #[error(transparent)]
    Atom(canonical::CanonicalAtomError),
    /// No atom labels were supplied for the lowering.
    #[error("a lowering has atom labels")]
    NoAtomLabels,
    /// The formula has more nodes than a node id holds.
    #[error("formula too large")]
    FormulaTooLarge,
    /// A lowered operator carries no closed step interval.
    #[error("a lowered operator carries a closed step interval")]
    StepInterval,
    /// An interval bound exceeds `u32`.
    #[error("interval bound too large")]
    IntervalBound,
    /// The interval is inverted.
    #[error("{0}")]
    Interval(tl_syntax::IntervalError),
    /// The bounded formula document is refused.
    #[error("{0}")]
    FormulaDocument(tl_syntax::FormulaError),
    /// The unbounded formula document is refused.
    #[error("{0}")]
    InfiniteDocument(tl_syntax::InfiniteFormulaError),
    /// A formula node or operand is missing.
    #[error("formula node in range")]
    FormulaNodeInRange,
    /// A window aggregate has no TL atom.
    #[error("a window aggregate atom has no TL atom")]
    WindowAggregate,
    /// A `holds` atom has no producer-assigned identity.
    #[error("holds atom has a producer-assigned identity")]
    ProducerIdentity,
    /// A `holds` atom has no checked condition label.
    #[error("holds atom has a checked condition label")]
    ConditionLabel,
    /// More propositions than `u32` holds.
    #[error("too many atoms")]
    TooManyAtoms,
    /// A lowered atom is not a native atom.
    #[error("lowered atom is a native atom")]
    AtomNotNative,
    /// A position exceeds `usize`.
    #[error("{0}")]
    Position(std::num::TryFromIntError),
    /// An unbounded formula over a finite trace.
    #[error("an unbounded formula is evaluated over a lasso")]
    UnboundedNeedsLasso,
    /// A trace has more positions than `u32` or `u64` holds.
    #[error("trace too long")]
    TraceTooLong,
    /// A lasso prefix exceeds `usize`.
    #[error("prefix too long")]
    PrefixTooLong,
    /// A partial valuation is refused.
    #[error("{0:?}")]
    Valuation(tl_syntax::PartialValuationError),
    /// A lasso trace is refused.
    #[error("{0:?}")]
    LassoTrace(tl_syntax::LassoTraceError),
    /// A document's content identity does not encode.
    #[error("{0}")]
    ContentIdentity(serde_json::Error),
    /// The lasso evaluation failed.
    #[error("{0}")]
    Lasso(tl_mltl::infinite::InfiniteError),
    /// A lasso verdict is neither proved nor refuted.
    #[error("an exact lasso settles every verdict, not {0:?}")]
    LassoDisposition(tl_mltl::infinite::Disposition),
    /// A closed trace left a verdict pending.
    #[error("a closed trace settles every verdict")]
    Pending,
    /// The closed or prefix evaluation failed.
    #[error("{0}")]
    Evaluation(tl_mltl::EvaluationError),
    /// The position history is refused.
    #[error("{0}")]
    History(tl_mltl::HistoryError),
    /// The past evaluation failed.
    #[error("{0}")]
    Past(tl_mltl::PastEvaluationError),
    /// An infinite-trace verdict was read off a finite trace.
    #[error("an infinite-trace verdict is read over a lasso")]
    InfiniteNeedsLasso,
}

impl TlLoweringError {
    /// The run cause this failure is: a refused form is an invalid member and
    /// any other failure a lowering fault.
    fn into_cause(self) -> RunCause {
        match self {
            Self::Form { member, reason } => invalid(member, reason),
            other => RunCause::TlFault(other.to_string()),
        }
    }
}

/// The FR-931-AC-8 fragment of a formula by the direction of its operators.
fn fragment_of(past: bool) -> Fragment {
    if past {
        Fragment::BoundedPast
    } else {
        Fragment::BoundedFuture
    }
}

fn classification(correspondence: &str, fragment: Fragment) -> Classification {
    Classification {
        correspondence: correspondence.to_owned(),
        fragment,
    }
}

fn direction(target: TlTarget) -> bool {
    matches!(
        target,
        TlTarget::OriginCompleteHistory | TlTarget::InfiniteTrace
    )
}

fn dimension(unmatched: TlUnmatched) -> Dimension {
    match unmatched {
        TlUnmatched::FiniteWindow | TlUnmatched::TimedProfile => Dimension::Profile,
        TlUnmatched::InfiniteTrace => Dimension::InfiniteTrace,
        TlUnmatched::MixedDirection => Dimension::Direction,
    }
}

/// Whether `interval` is a closed step interval `[a, b]`.
fn is_closed(interval: Option<&CheckedInterval>) -> bool {
    matches!(
        interval,
        Some(CheckedInterval::Steps(steps))
            if matches!(steps.upper(), filament_semantic_value::bound::TemporalUpper::Finite(_))
    )
}

fn lowering_record(
    subject: &Subject<'_>,
    _source: &str,
    named: Option<TlTarget>,
    mapping: &AtomMapping,
    form: TraceForm,
) -> std::result::Result<TlRecord, TlLoweringError> {
    let nodes = subject.nodes;
    let (mut future, mut past) = (TlDirectionPresence::Absent, TlDirectionPresence::Absent);
    let mut extent = TlIntervalExtent::Closed;
    for node in nodes {
        let interval = match node {
            FormulaNode::Unary {
                operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
                interval,
                ..
            }
            | FormulaNode::Binary {
                operator: BinaryTemporal::Until | BinaryTemporal::Release,
                interval,
                ..
            } => {
                future = TlDirectionPresence::Present;
                interval
            }
            FormulaNode::Unary {
                operator: UnaryTemporal::Once | UnaryTemporal::Historically,
                interval,
                ..
            }
            | FormulaNode::Binary {
                operator: BinaryTemporal::Since | BinaryTemporal::Triggered,
                interval,
                ..
            } => {
                past = TlDirectionPresence::Present;
                interval
            }
            FormulaNode::Constant(_)
            | FormulaNode::Holds { .. }
            | FormulaNode::Aggregate { .. }
            | FormulaNode::Not(_)
            | FormulaNode::And(..)
            | FormulaNode::Or(..)
            | FormulaNode::Implies(..) => continue,
        };
        if !is_closed(interval.as_ref()) {
            extent = TlIntervalExtent::Unclosed;
        }
    }
    // FR-931 "The correspondence": the member fixes the closure.
    let surrounding = match named {
        Some(TlTarget::OnlinePrefix) => TlClosure::Open,
        Some(TlTarget::ClosedTrace | TlTarget::OriginCompleteHistory | TlTarget::InfiniteTrace)
        | None => TlClosure::Complete,
    };
    let support =
        fsl_package::checked_views::support_of(subject.profile, future, past, extent, surrounding);
    let clause = subject.name.to_owned();
    let classified = match support {
        TlSupport::Unsupported { dimensions } => {
            return Ok(TlRecord {
                record: TlLoweringRecord::Unsupported(UnsupportedLowering {
                    clause,
                    correspondence: named.map(|target| target.identity().to_owned()),
                    classified: None,
                    dimensions: dimensions.into_iter().map(dimension).collect(),
                }),
                exit_code: 21,
            });
        }
        TlSupport::Supported { target, .. } => target,
    };
    if let Some(target) = named.filter(|target| *target != classified) {
        // A correspondence that reads the other kind of trace differs by
        // the profile; otherwise by the operator direction or the closure.
        let dimension =
            if (target == TlTarget::InfiniteTrace) != (classified == TlTarget::InfiniteTrace) {
                Dimension::Profile
            } else if direction(target) == direction(classified) {
                Dimension::Closure
            } else {
                Dimension::Direction
            };
        return Ok(TlRecord {
            record: TlLoweringRecord::Unsupported(UnsupportedLowering {
                clause,
                correspondence: Some(target.identity().to_owned()),
                classified: Some(classified.identity().to_owned()),
                dimensions: vec![dimension],
            }),
            exit_code: 21,
        });
    }
    // FR-931 "Cross-evaluation": the trace form matches the target the
    // classification names, checked here when the request named none.
    if let Some(member) = form.mismatch(classified) {
        return Err(TlLoweringError::Form {
            member,
            reason: TraceForm::reason(classified),
        });
    }
    let labels = match (subject.labels, subject.native) {
        (Some(labels), _) => labels.clone(),
        (None, Native::Source(valuation)) => {
            canonical::source_labels(valuation).map_err(TlLoweringError::Atom)?
        }
        (None, Native::None | Native::Package(_)) => return Err(TlLoweringError::NoAtomLabels),
    };
    let mut lowered = Lowered::default();
    if let Native::Source(valuation) = subject.native {
        lowered.atom_identities = Some(&valuation.atom_identities);
    }
    let root = lowered.lower(nodes, subject.root, &labels)?;
    let tl = lowered.document(classified, root)?;
    let formula = display(&lowered.nodes, root);
    let atoms = lowered
        .atoms
        .iter()
        .enumerate()
        .map(|(index, (_, text))| (format!("p{index}"), text.clone()))
        .collect();
    let mut exit_code = 0;
    // FR-931-AC-8: the native side is the FR-527 target plus its fragment;
    // the TL side is read from the lowered formula alone, by its profile and
    // the direction of its temporal nodes.
    let native = classification(
        classified.identity(),
        fragment_of(past == TlDirectionPresence::Present),
    );
    let (lowered_profile, lowered_past) = tl.classification();
    let lowered_profile = mapping
        .lowered_correspondence
        .as_deref()
        .unwrap_or(lowered_profile);
    let lowered_class = classification(lowered_profile, fragment_of(lowered_past));
    let (classification, classification_fault) = if lowered_class == native {
        (Some(native), None)
    } else {
        exit_code = 30;
        (
            None,
            Some(ClassificationFault {
                kind: ClassificationLossKind::ClassificationLoss,
                clause: clause.clone(),
                native,
                lowered: lowered_class,
            }),
        )
    };
    let cross_evaluation = match subject.native.traces() {
        Some((traces, complete)) => {
            let cross = cross_evaluate(subject.name, &tl, &lowered, &traces, mapping, classified)?;
            if !cross.agree {
                exit_code = 30;
            } else if !complete && exit_code == 0 {
                // FR-931: a work-budget stop during enumeration reports the
                // counts reached and exits incomplete.
                exit_code = 22;
            }
            Some(cross)
        }
        None => None,
    };
    Ok(TlRecord {
        record: TlLoweringRecord::Supported(Box::new(SupportedLowering {
            clause,
            correspondence: classified.identity().to_owned(),
            formula,
            atoms,
            classification,
            classification_fault,
            cross_evaluation,
        })),
        exit_code,
    })
}

/// The lowered formula in the edition its correspondence names.
enum LoweredFormula<'a> {
    /// A bounded-edition formula over a finite trace.
    Bounded(Formula<'a>),
    /// An unbounded-edition formula over a lasso trace.
    Unbounded(InfiniteFormulaDocument),
}

impl LoweredFormula<'_> {
    /// The profile and past-ness the lowered formula carries, read from the
    /// formula alone: its semantic profile, and whether every temporal node
    /// is a past node (with a closed interval in the unbounded edition).
    fn classification(&self) -> (&str, bool) {
        match self {
            Self::Bounded(formula) => (
                formula.profile().as_str(),
                formula
                    .nodes()
                    .iter()
                    .any(|node| node.kind.temporal_family() == Some(TemporalFamily::Past)),
            ),
            Self::Unbounded(document) => (
                document.semantic_profile().as_str(),
                document.nodes().iter().all(|node| {
                    use InfiniteNodeKind as K;
                    match node.kind {
                        K::Once { interval, .. }
                        | K::Historically { interval, .. }
                        | K::Since { interval, .. }
                        | K::Triggered { interval, .. } => {
                            matches!(interval, TemporalInterval::Closed(_))
                        }
                        K::StrongPrevious { .. }
                        | K::False
                        | K::True
                        | K::Proposition { .. }
                        | K::Not { .. }
                        | K::And { .. }
                        | K::Or { .. }
                        | K::Implies { .. }
                        | K::Equivalent { .. } => true,
                        K::Future { .. }
                        | K::Globally { .. }
                        | K::Until { .. }
                        | K::Release { .. } => false,
                    }
                }),
            ),
        }
    }
}

/// A native formula lowered to a `tl-syntax` arena, operands first.
#[derive(Default)]
struct Lowered<'a> {
    nodes: Vec<Node>,
    /// Each TL proposition's native `holds` node and its source text, in
    /// proposition order.
    atoms: Vec<(FormulaNodeId, String)>,
    /// Source arena uses paired with the keys the producer actually lowered.
    atom_identities: Option<&'a BTreeMap<FormulaNodeId, filament_exact::NodeKey>>,
}

impl Lowered<'_> {
    /// The lowered arena as a `tl-syntax` document of the edition `target`
    /// reads: the bounded edition for the finite-trace targets, the unbounded
    /// edition for the infinite-trace one.
    fn document(
        &self,
        target: TlTarget,
        root: NodeId,
    ) -> std::result::Result<LoweredFormula<'_>, TlLoweringError> {
        let profile = match target {
            TlTarget::ClosedTrace => SemanticProfile::ClosedTraceV1,
            TlTarget::OnlinePrefix => SemanticProfile::OnlinePrefixV1,
            TlTarget::OriginCompleteHistory => SemanticProfile::OriginCompleteHistoryV1,
            TlTarget::InfiniteTrace => {
                return InfiniteFormulaDocument::new(
                    SemanticProfile::InfiniteTraceV1,
                    InfiniteClock::EventPosition,
                    root,
                    self.nodes.iter().map(infinite_node).collect(),
                )
                .map(LoweredFormula::Unbounded)
                .map_err(TlLoweringError::InfiniteDocument);
            }
        };
        Formula::new(profile, root, &self.nodes)
            .map(LoweredFormula::Bounded)
            .map_err(TlLoweringError::FormulaDocument)
    }

    fn push(&mut self, kind: NodeKind) -> std::result::Result<NodeId, TlLoweringError> {
        let id = u32::try_from(self.nodes.len()).map_err(|_| TlLoweringError::FormulaTooLarge)?;
        self.nodes.push(Node::new(kind));
        Ok(NodeId(id))
    }

    fn interval(
        interval: Option<&CheckedInterval>,
    ) -> std::result::Result<Interval, TlLoweringError> {
        let Some(CheckedInterval::Steps(steps)) = interval else {
            return Err(TlLoweringError::StepInterval);
        };
        let filament_semantic_value::bound::TemporalUpper::Finite(upper) = steps.upper() else {
            return Err(TlLoweringError::StepInterval);
        };
        let bound = |value: u64| u32::try_from(value).map_err(|_| TlLoweringError::IntervalBound);
        Interval::new(bound(steps.lower())?, bound(upper)?).map_err(TlLoweringError::Interval)
    }

    /// Lower node `id` of `formula`, each `holds` leaf one proposition
    /// named by its canonical checked-expression label. Nodes are checked
    /// in pre-order and pushed after their operands.
    #[implements("FR-356-AC-10")]
    fn lower(
        &mut self,
        nodes: &[FormulaNode],
        id: FormulaNodeId,
        labels: &std::collections::BTreeMap<FormulaNodeId, String>,
    ) -> std::result::Result<NodeId, TlLoweringError> {
        let mut lower = Lower {
            lowered: self,
            nodes,
            labels,
            lowered_ids: Vec::new(),
        };
        if let std::ops::ControlFlow::Break(error) = filament_walk::walk(&mut lower, id) {
            return Err(error);
        }
        lower
            .lowered_ids
            .pop()
            .ok_or(TlLoweringError::FormulaNodeInRange)
    }

    /// The proposition of the `holds` node `id`, added to the atoms the
    /// first time its identity is seen.
    fn proposition(
        &mut self,
        id: FormulaNodeId,
        labels: &std::collections::BTreeMap<FormulaNodeId, String>,
    ) -> std::result::Result<NodeKind, TlLoweringError> {
        let identity = self
            .atom_identities
            .map(|identities| identities.get(&id).ok_or(TlLoweringError::ProducerIdentity))
            .transpose()?;
        let index =
            match self
                .atoms
                .iter()
                .position(|(atom, _)| match (self.atom_identities, identity) {
                    (Some(identities), Some(identity)) => identities.get(atom) == Some(identity),
                    (None, None) => *atom == id,
                    _ => false,
                }) {
                Some(index) => index,
                None => {
                    let text = labels.get(&id).ok_or(TlLoweringError::ConditionLabel)?;
                    self.atoms.push((id, text.clone()));
                    self.atoms.len() - 1
                }
            };
        Ok(NodeKind::Proposition {
            proposition: PropositionId(
                u32::try_from(index).map_err(|_| TlLoweringError::TooManyAtoms)?,
            ),
        })
    }
}

/// What a formula node lowers to once its operands are lowered.
enum Lowering {
    Leaf(NodeKind),
    Not,
    And,
    Or,
    Implies,
    Unary(UnaryTemporal, Interval),
    Binary(BinaryTemporal, Interval),
}

/// [`Lowered::lower`]'s walk: each exited node's lowered id is pushed on
/// `lowered_ids`, from which its parent takes its operands.
struct Lower<'l, 'a> {
    lowered: &'l mut Lowered<'a>,
    nodes: &'l [FormulaNode],
    labels: &'l std::collections::BTreeMap<FormulaNodeId, String>,
    lowered_ids: Vec<NodeId>,
}

impl Lower<'_, '_> {
    fn operand(&mut self) -> std::result::Result<NodeId, TlLoweringError> {
        self.lowered_ids
            .pop()
            .ok_or(TlLoweringError::FormulaNodeInRange)
    }
}

impl filament_walk::Walk for Lower<'_, '_> {
    type Node = FormulaNodeId;
    type Frame = Lowering;
    type Stop = TlLoweringError;

    fn enter(
        &mut self,
        id: FormulaNodeId,
        children: &mut filament_walk::Children<'_, FormulaNodeId>,
    ) -> std::ops::ControlFlow<TlLoweringError, Lowering> {
        let flow = |result: std::result::Result<Lowering, TlLoweringError>| match result {
            Ok(lowering) => std::ops::ControlFlow::Continue(lowering),
            Err(error) => std::ops::ControlFlow::Break(error),
        };
        let Some(node) = self.nodes.get(id.index()) else {
            return flow(Err(TlLoweringError::FormulaNodeInRange));
        };
        flow(match node {
            FormulaNode::Constant(true) => Ok(Lowering::Leaf(NodeKind::True)),
            FormulaNode::Constant(false) => Ok(Lowering::Leaf(NodeKind::False)),
            FormulaNode::Holds { .. } => self
                .lowered
                .proposition(id, self.labels)
                .map(Lowering::Leaf),
            FormulaNode::Aggregate { .. } => Err(TlLoweringError::WindowAggregate),
            FormulaNode::Not(operand) => {
                children.push(*operand);
                Ok(Lowering::Not)
            }
            FormulaNode::And(left, right) => {
                children.extend([*left, *right]);
                Ok(Lowering::And)
            }
            FormulaNode::Or(left, right) => {
                children.extend([*left, *right]);
                Ok(Lowering::Or)
            }
            FormulaNode::Implies(left, right) => {
                children.extend([*left, *right]);
                Ok(Lowering::Implies)
            }
            FormulaNode::Unary {
                operator,
                interval,
                operand,
            } => Lowered::interval(interval.as_ref()).map(|interval| {
                children.push(*operand);
                Lowering::Unary(*operator, interval)
            }),
            FormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => Lowered::interval(interval.as_ref()).map(|interval| {
                children.extend([*left, *right]);
                Lowering::Binary(*operator, interval)
            }),
        })
    }

    fn exit(&mut self, lowering: Lowering) -> std::ops::ControlFlow<TlLoweringError> {
        match self.kind(lowering).and_then(|kind| self.lowered.push(kind)) {
            Ok(id) => {
                self.lowered_ids.push(id);
                std::ops::ControlFlow::Continue(())
            }
            Err(error) => std::ops::ControlFlow::Break(error),
        }
    }
}

impl Lower<'_, '_> {
    /// The lowered kind of an exited node, its operands taken from
    /// `lowered_ids`.
    fn kind(&mut self, lowering: Lowering) -> std::result::Result<NodeKind, TlLoweringError> {
        Ok(match lowering {
            Lowering::Leaf(kind) => kind,
            Lowering::Not => NodeKind::Not {
                operand: self.operand()?,
            },
            Lowering::And => {
                let right = self.operand()?;
                NodeKind::And {
                    left: self.operand()?,
                    right,
                }
            }
            Lowering::Or => {
                let right = self.operand()?;
                NodeKind::Or {
                    left: self.operand()?,
                    right,
                }
            }
            Lowering::Implies => {
                let right = self.operand()?;
                NodeKind::Implies {
                    left: self.operand()?,
                    right,
                }
            }
            Lowering::Unary(operator, interval) => {
                let operand = self.operand()?;
                match operator {
                    UnaryTemporal::Eventually => NodeKind::Future { interval, operand },
                    UnaryTemporal::Always => NodeKind::Globally { interval, operand },
                    UnaryTemporal::Once => NodeKind::Once { interval, operand },
                    UnaryTemporal::Historically => NodeKind::Historically { interval, operand },
                }
            }
            Lowering::Binary(operator, interval) => {
                let right = self.operand()?;
                let left = self.operand()?;
                match operator {
                    BinaryTemporal::Until => NodeKind::Until {
                        interval,
                        left,
                        right,
                    },
                    BinaryTemporal::Release => NodeKind::Release {
                        interval,
                        left,
                        right,
                    },
                    BinaryTemporal::Since => NodeKind::Since {
                        interval,
                        left,
                        right,
                    },
                    BinaryTemporal::Triggered => NodeKind::Triggered {
                        interval,
                        left,
                        right,
                    },
                }
            }
        })
    }
}

/// The unbounded-edition node of the bounded-edition `node`: each closed
/// interval `[a, b]` lowered to the same closed interval.
fn infinite_node(node: &Node) -> InfiniteNode {
    use InfiniteNodeKind as K;
    let closed = TemporalInterval::Closed;
    InfiniteNode::new(match node.kind {
        NodeKind::False => K::False,
        NodeKind::True => K::True,
        NodeKind::Proposition { proposition } => K::Proposition { proposition },
        NodeKind::Not { operand } => K::Not { operand },
        NodeKind::And { left, right } => K::And { left, right },
        NodeKind::Or { left, right } => K::Or { left, right },
        NodeKind::Implies { left, right } => K::Implies { left, right },
        NodeKind::Equivalent { left, right } => K::Equivalent { left, right },
        NodeKind::Future { interval, operand } => K::Future {
            interval: closed(interval),
            operand,
        },
        NodeKind::Globally { interval, operand } => K::Globally {
            interval: closed(interval),
            operand,
        },
        NodeKind::Once { interval, operand } => K::Once {
            interval: closed(interval),
            operand,
        },
        NodeKind::Historically { interval, operand } => K::Historically {
            interval: closed(interval),
            operand,
        },
        NodeKind::StrongPrevious { operand } => K::StrongPrevious { operand },
        NodeKind::Until {
            interval,
            left,
            right,
        } => K::Until {
            interval: closed(interval),
            left,
            right,
        },
        NodeKind::Release {
            interval,
            left,
            right,
        } => K::Release {
            interval: closed(interval),
            left,
            right,
        },
        NodeKind::Since {
            interval,
            left,
            right,
        } => K::Since {
            interval: closed(interval),
            left,
            right,
        },
        NodeKind::Triggered {
            interval,
            left,
            right,
        } => K::Triggered {
            interval: closed(interval),
            left,
            right,
        },
    })
}

/// The display form of node `id` of `nodes`: `G[0,3] p0`, `(p0 U[0,2] p1)`.
/// A node out of range displays as nothing.
#[implements("FR-356-AC-10")]
fn display(nodes: &[Node], id: NodeId) -> String {
    /// A node still to write, or text between its operands.
    enum Piece {
        Formula(NodeId),
        Text(String),
    }
    struct Display<'n> {
        nodes: &'n [Node],
        text: String,
    }
    impl filament_walk::Walk for Display<'_> {
        type Node = Piece;
        type Frame = ();
        type Stop = std::convert::Infallible;

        fn enter(
            &mut self,
            piece: Piece,
            children: &mut filament_walk::Children<'_, Piece>,
        ) -> std::ops::ControlFlow<Self::Stop> {
            let id = match piece {
                Piece::Formula(id) => id,
                Piece::Text(text) => {
                    self.text.push_str(&text);
                    return std::ops::ControlFlow::Continue(());
                }
            };
            let Some(node) = usize::try_from(id.0)
                .ok()
                .and_then(|index| self.nodes.get(index))
            else {
                return std::ops::ControlFlow::Continue(());
            };
            let mut binary = |symbol: String, left: NodeId, right: NodeId| {
                children.extend([
                    Piece::Text("(".to_owned()),
                    Piece::Formula(left),
                    Piece::Text(format!(" {symbol} ")),
                    Piece::Formula(right),
                    Piece::Text(")".to_owned()),
                ]);
            };
            let (prefix, operand) = match node.kind {
                NodeKind::False => ("false".to_owned(), None),
                NodeKind::True => ("true".to_owned(), None),
                NodeKind::Proposition { proposition } => (format!("p{}", proposition.0), None),
                NodeKind::Not { operand } => ("!".to_owned(), Some(operand)),
                NodeKind::And { left, right } => {
                    binary("&".to_owned(), left, right);
                    return std::ops::ControlFlow::Continue(());
                }
                NodeKind::Or { left, right } => {
                    binary("|".to_owned(), left, right);
                    return std::ops::ControlFlow::Continue(());
                }
                NodeKind::Implies { left, right } => {
                    binary("->".to_owned(), left, right);
                    return std::ops::ControlFlow::Continue(());
                }
                NodeKind::Equivalent { left, right } => {
                    binary("<->".to_owned(), left, right);
                    return std::ops::ControlFlow::Continue(());
                }
                NodeKind::Future {
                    interval: at,
                    operand,
                } => (format!("F{} ", display_interval(at)), Some(operand)),
                NodeKind::Globally {
                    interval: at,
                    operand,
                } => (format!("G{} ", display_interval(at)), Some(operand)),
                NodeKind::Once {
                    interval: at,
                    operand,
                } => (format!("O{} ", display_interval(at)), Some(operand)),
                NodeKind::Historically {
                    interval: at,
                    operand,
                } => (format!("H{} ", display_interval(at)), Some(operand)),
                NodeKind::StrongPrevious { operand } => ("Y ".to_owned(), Some(operand)),
                NodeKind::Until {
                    interval: at,
                    left,
                    right,
                } => {
                    binary(format!("U{}", display_interval(at)), left, right);
                    return std::ops::ControlFlow::Continue(());
                }
                NodeKind::Release {
                    interval: at,
                    left,
                    right,
                } => {
                    binary(format!("R{}", display_interval(at)), left, right);
                    return std::ops::ControlFlow::Continue(());
                }
                NodeKind::Since {
                    interval: at,
                    left,
                    right,
                } => {
                    binary(format!("S{}", display_interval(at)), left, right);
                    return std::ops::ControlFlow::Continue(());
                }
                NodeKind::Triggered {
                    interval: at,
                    left,
                    right,
                } => {
                    binary(format!("T{}", display_interval(at)), left, right);
                    return std::ops::ControlFlow::Continue(());
                }
            };
            self.text.push_str(&prefix);
            children.extend(operand.map(Piece::Formula));
            std::ops::ControlFlow::Continue(())
        }

        fn exit(&mut self, (): ()) -> std::ops::ControlFlow<Self::Stop> {
            std::ops::ControlFlow::Continue(())
        }
    }
    let mut display = Display {
        nodes,
        text: String::new(),
    };
    let std::ops::ControlFlow::Continue(()) = filament_walk::walk(&mut display, Piece::Formula(id));
    display.text
}

fn display_interval(interval: Interval) -> String {
    format!("[{},{}]", interval.start(), interval.end())
}

/// The native verdict a cross-evaluation compares: `true`, `false`, or the
/// outcome's own name when it is neither.
fn native_verdict(outcome: &fsl_replay::spine::TemporalOutcome) -> NativeVerdict {
    match outcome {
        fsl_replay::spine::TemporalOutcome::Holds => NativeVerdict::Holds(true),
        fsl_replay::spine::TemporalOutcome::Violated { .. } => NativeVerdict::Holds(false),
        other => NativeVerdict::Other(format!("{other:?}")),
    }
}

/// FR-757 "Cross-evaluation": `tl-mltl`'s verdict of `formula` at every
/// activation position of the valuation, against the native one.
fn cross_evaluate(
    clause: &str,
    formula: &LoweredFormula<'_>,
    lowered: &Lowered,
    traces: &[&fsl_replay::spine::ObservedValuation],
    mapping: &AtomMapping,
    target: TlTarget,
) -> std::result::Result<CrossEvaluation, TlLoweringError> {
    let mut faults = Vec::new();
    let mut compared = 0_usize;
    for (index, positions) in traces.iter().enumerate() {
        // Each position's true propositions, in increasing order.
        let mut trace: Vec<Vec<PropositionId>> = Vec::new();
        for row in &positions.readings {
            let mut true_at = Vec::new();
            for (proposition, (atom, _)) in lowered.atoms.iter().enumerate() {
                let column = positions
                    .atoms
                    .iter()
                    .position(|native| native == atom)
                    .ok_or(TlLoweringError::AtomNotNative)?;
                let native = matches!(row.get(column), Some(fsl_replay::spine::AtomReading::True));
                let name = format!("p{proposition}");
                if native != mapping.negated.contains(&name) {
                    true_at.push(PropositionId(
                        u32::try_from(proposition).map_err(|_| TlLoweringError::TooManyAtoms)?,
                    ));
                }
            }
            trace.push(true_at);
        }
        let reading = Reading::of(
            formula,
            &trace,
            positions.trace,
            lowered.atoms.len(),
            target,
        )?;
        for (position, outcome) in &positions.activations {
            let at = position.index();
            let tl = reading.verdict(at)?;
            let at = usize::try_from(at).map_err(TlLoweringError::Position)?;
            let native = native_verdict(outcome);
            if native != NativeVerdict::Holds(tl) {
                faults.push(CrossEvaluationFault {
                    kind: CorrespondenceLossKind::CorrespondenceLoss,
                    clause: clause.to_owned(),
                    trace: index,
                    position: at,
                    native,
                    tl,
                });
            }
        }
        compared = compared.saturating_add(positions.activations.len());
    }
    Ok(CrossEvaluation {
        traces: traces.len(),
        positions: compared,
        agree: faults.is_empty(),
        faults,
    })
}

/// The identity of the proposition map a lasso trace document is over.
const PROPOSITION_MAP: &str = "fsl-atoms";

/// How `tl-mltl` reads one trace of a cross-evaluation.
enum Reading<'a> {
    /// A closed finite trace, under a finite-trace correspondence.
    Finite {
        formula: Formula<'a>,
        trace: &'a [Vec<PropositionId>],
        target: TlTarget,
    },
    /// A lasso trace, under `mltl.infinite-trace/v1`.
    Lasso {
        formula: &'a InfiniteFormulaDocument,
        graph: String,
        trace: LassoTraceDocument,
        identity: String,
    },
}

impl<'a> Reading<'a> {
    /// The reading of `trace`, the true propositions at each represented
    /// position, which `shape` splits into a lasso's prefix and loop.
    fn of(
        formula: &'a LoweredFormula<'a>,
        trace: &'a [Vec<PropositionId>],
        shape: fsl_eval::temporal::TemporalTrace,
        atoms: usize,
        target: TlTarget,
    ) -> std::result::Result<Self, TlLoweringError> {
        let (formula, prefix) = match (formula, shape) {
            (LoweredFormula::Bounded(formula), _) => {
                return Ok(Self::Finite {
                    formula: *formula,
                    trace,
                    target,
                });
            }
            (
                LoweredFormula::Unbounded(formula),
                fsl_eval::temporal::TemporalTrace::Lasso { prefix, .. },
            ) => (formula, prefix),
            (LoweredFormula::Unbounded(_), fsl_eval::temporal::TemporalTrace::Finite { .. }) => {
                return Err(TlLoweringError::UnboundedNeedsLasso);
            }
        };
        let propositions = (0..atoms)
            .map(|index| {
                u32::try_from(index)
                    .map(PropositionId)
                    .map_err(|_| TlLoweringError::TooManyAtoms)
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let mut observations = Vec::with_capacity(trace.len());
        for (position, true_at) in trace.iter().enumerate() {
            let entries = propositions
                .iter()
                .map(|proposition| ValuationEntry {
                    proposition: *proposition,
                    value: if true_at.contains(proposition) {
                        PartialValue::True
                    } else {
                        PartialValue::False
                    },
                })
                .collect();
            observations.push(TraceObservation {
                position: u32::try_from(position).map_err(|_| TlLoweringError::TraceTooLong)?,
                valuation: PartialValuation::new(
                    PROPOSITION_MAP.to_owned(),
                    &propositions,
                    entries,
                )
                .map_err(TlLoweringError::Valuation)?,
            });
        }
        let prefix = usize::try_from(prefix).map_err(|_| TlLoweringError::PrefixTooLong)?;
        let loop_observations = observations.split_off(prefix.min(observations.len()));
        let trace = LassoTraceDocument::new(
            SemanticProfile::InfiniteTraceV1,
            InfiniteClock::EventPosition,
            PROPOSITION_MAP.to_owned(),
            propositions,
            observations,
            loop_observations,
        )
        .map_err(TlLoweringError::LassoTrace)?;
        Ok(Self::Lasso {
            graph: formula
                .content_identity()
                .map_err(TlLoweringError::ContentIdentity)?,
            identity: trace
                .content_identity()
                .map_err(TlLoweringError::ContentIdentity)?,
            formula,
            trace,
        })
    }

    /// `tl-mltl`'s verdict of the formula at position `at`.
    fn verdict(&self, at: u64) -> std::result::Result<bool, TlLoweringError> {
        match self {
            Self::Finite {
                formula,
                trace,
                target,
            } => tl_verdict(*formula, trace, at, *target),
            Self::Lasso {
                formula,
                graph,
                trace,
                identity,
            } => {
                let result = tl_mltl::infinite::evaluate_lasso(&tl_mltl::infinite::LassoRequest {
                    formula,
                    trace,
                    fairness: None,
                    evidence_closure: tl_mltl::infinite::EvidenceClosure::Closed,
                    graph_id: graph,
                    trace_id: identity,
                    selected_position: at,
                    limit: tl_mltl::infinite::EvaluationLimit::default(),
                })
                .map_err(TlLoweringError::Lasso)?;
                match result.disposition {
                    tl_mltl::infinite::Disposition::Proved => Ok(true),
                    tl_mltl::infinite::Disposition::Refuted => Ok(false),
                    other => Err(TlLoweringError::LassoDisposition(other)),
                }
            }
        }
    }
}

/// `tl-mltl`'s verdict of `formula` at `at` over the closed finite `trace`.
fn tl_verdict(
    formula: Formula<'_>,
    trace: &[Vec<PropositionId>],
    at: u64,
    target: TlTarget,
) -> std::result::Result<bool, TlLoweringError> {
    let truth = |verdict: tl_mltl::TruthValue| match verdict {
        tl_mltl::TruthValue::True => Ok(true),
        tl_mltl::TruthValue::False => Ok(false),
        tl_mltl::TruthValue::Pending => Err(TlLoweringError::Pending),
    };
    match target {
        TlTarget::ClosedTrace => truth(
            tl_mltl::evaluate_closed_at(
                formula,
                "fsl",
                trace,
                "fsl",
                at,
                tl_mltl::EvaluationLimits::default(),
            )
            .map_err(TlLoweringError::Evaluation)?
            .verdict,
        ),
        TlTarget::OnlinePrefix => truth(
            tl_mltl::evaluate_prefix_at(
                formula,
                "fsl",
                trace,
                "fsl",
                true,
                at,
                tl_mltl::EvaluationLimits::default(),
            )
            .map_err(TlLoweringError::Evaluation)?
            .verdict,
        ),
        TlTarget::OriginCompleteHistory => {
            let through = u64::try_from(trace.len().saturating_sub(1))
                .map_err(|_| TlLoweringError::TraceTooLong)?;
            let observations = trace
                .iter()
                .enumerate()
                .map(|(position, true_at)| {
                    u64::try_from(position)
                        .map(|position| {
                            tl_mltl::PositionObservation::new(position, true_at.clone(), None)
                        })
                        .map_err(|_| TlLoweringError::TraceTooLong)
                })
                .collect::<std::result::Result<Vec<_>, _>>()?;
            let history = tl_mltl::PositionHistoryDocument::new(
                "fsl",
                1,
                0,
                through,
                Some(tl_mltl::ClockBinding::EventPosition),
                observations,
            )
            .map_err(TlLoweringError::History)?;
            Ok(tl_mltl::evaluate_past(
                formula,
                "fsl",
                &history,
                at,
                "fsl",
                1,
                tl_mltl::PastEvaluationRelationInput::Original,
                tl_mltl::PastEvaluationLimits::default(),
            )
            .map_err(TlLoweringError::Past)?
            .verdict)
        }
        TlTarget::InfiniteTrace => Err(TlLoweringError::InfiniteNeedsLasso),
    }
}

/// The run result document of a lowering.
pub(super) fn document(record: TlLoweringRecord) -> TlLoweringDocument {
    TlLoweringDocument {
        format: fsl_replay::spine::Label::new(),
        tl_lowering: record,
    }
}

/// The record of the request path's lowering: each atom mapped to its own
/// leaf.
pub(super) fn lower(
    valuation: &TemporalValuation,
    source: &str,
    lowering: &TlLowering,
) -> Result<TlRecord> {
    let form = lowering
        .cross
        .as_ref()
        .map_or(TraceForm::Absent, TraceForm::of_request);
    lowering_record(
        &Subject::of_valuation(valuation),
        source,
        lowering.correspondence,
        &AtomMapping::default(),
        form,
    )
    .map_err(TlLoweringError::into_cause)
}

/// The record of a lowering input a selected checked package gave (FR-931
/// "The lowering input"): the same lowering the source route runs.
pub(super) fn lower_package(subject: &Subject<'_>, lowering: &TlLowering) -> Result<TlRecord> {
    let form = lowering
        .cross
        .as_ref()
        .map_or(TraceForm::Absent, TraceForm::of_request);
    lowering_record(
        subject,
        "",
        lowering.correspondence,
        &AtomMapping::default(),
        form,
    )
    .map_err(TlLoweringError::into_cause)
}

/// The record of the clause a selected checked package names (FR-931 "The
/// lowering input"): the declared name from the `temporal_clause_names` row,
/// the profile from the clause node's `temporal_profile` law, the formula
/// graph from FR-515's temporal subject view, and each atom text printed by
/// the one canonical printer over the leaf's reader projection.
pub(super) fn lower_over_package(
    bare: &fsl_package::BarePackage<'_>,
    lowering: &TlLowering,
    run: &package_observed::PackageRun<'_>,
) -> Result<PackageLowered> {
    use fsl_package::checked_views::{temporal_subject, FormulaOperation};

    let fault = |message: &str| RunCause::TlFault(message.to_owned());
    // The snapshot is read and its universes checked before the clause is
    // resolved, as the source route's request preparation orders them.
    let initial = package_observed::initial(lowering, run)?;
    let package = bare.package();
    let row = package
        .temporal_clause_names()
        .unwrap_or_default()
        .iter()
        .find(|row| *row.name == *lowering.clause)
        .ok_or_else(|| RunCause::TlClause {
            name: lowering.clause.clone(),
        })?;
    let view = temporal_subject(package, &row.declaration)
        .map_err(|_| fault("a named clause reads as a temporal clause"))?;
    let profile =
        fsl_semantics::check::temporal_profile_from_identity(&view.profile().definition.identity)
            .ok_or_else(|| fault("an admitted clause selects a temporal profile"))?;
    let graph = view.formula_graph();
    // Equal terms share one node (FR-337), so a node is one arena entry at
    // its first use in pre-order, as the source arena numbers them.
    let mut arena_of = Vec::with_capacity(graph.len());
    let mut first_uses = Vec::new();
    let mut seen = BTreeMap::new();
    for (position, entry) in graph.iter().enumerate() {
        let next = first_uses.len();
        let arena = *seen.entry(entry.node).or_insert(next);
        if arena == next {
            first_uses.push(position);
        }
        arena_of.push(arena);
    }
    let mut nodes = Vec::with_capacity(first_uses.len());
    for position in &first_uses {
        let entry = graph
            .get(*position)
            .ok_or_else(|| fault("a formula position is in range"))?;
        let operand = |index: usize| {
            entry
                .operands
                .get(index)
                .and_then(|operand| arena_of.get(*operand))
                .map(|arena| FormulaNodeId::from_arena_index(*arena))
                .ok_or_else(|| fault("a formula operand is in range"))
        };
        let interval = package_interval(entry.interval.as_ref())?;
        let span = fsl_foundation::Span { start: 0, end: 0 };
        let unary = |operator, interval| -> Result<FormulaNode> {
            Ok(FormulaNode::Unary {
                operator,
                interval,
                operand: operand(0)?,
            })
        };
        let binary = |operator, interval| -> Result<FormulaNode> {
            Ok(FormulaNode::Binary {
                operator,
                interval,
                left: operand(0)?,
                right: operand(1)?,
            })
        };
        let kind = entry
            .kind()
            .ok_or_else(|| fault("a formula entry is a temporal operation"))?;
        nodes.push(match kind {
            FormulaOperation::True => FormulaNode::Constant(true),
            FormulaOperation::False => FormulaNode::Constant(false),
            FormulaOperation::Holds => FormulaNode::Holds { span },
            FormulaOperation::Aggregate => FormulaNode::Aggregate { span },
            FormulaOperation::Not => FormulaNode::Not(operand(0)?),
            FormulaOperation::And => FormulaNode::And(operand(0)?, operand(1)?),
            FormulaOperation::Or => FormulaNode::Or(operand(0)?, operand(1)?),
            FormulaOperation::Implies => FormulaNode::Implies(operand(0)?, operand(1)?),
            FormulaOperation::Eventually => unary(UnaryTemporal::Eventually, interval)?,
            FormulaOperation::Always => unary(UnaryTemporal::Always, interval)?,
            FormulaOperation::Once => unary(UnaryTemporal::Once, interval)?,
            FormulaOperation::Historically => unary(UnaryTemporal::Historically, interval)?,
            FormulaOperation::Until => binary(BinaryTemporal::Until, interval)?,
            FormulaOperation::Release => binary(BinaryTemporal::Release, interval)?,
            FormulaOperation::Since => binary(BinaryTemporal::Since, interval)?,
            FormulaOperation::Triggered => binary(BinaryTemporal::Triggered, interval)?,
        });
    }
    let key = view
        .declaration_key()
        .ok_or_else(|| fault("an admitted clause node has a structural key"))?;
    // FR-931 "Cross-evaluation": the native valuation is read before the
    // lowering, as the source route reads it, and only a request that asks
    // for it builds the package's model world.
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        key.clone(),
        filament_exact::Origin::new(filament_exact::Role::new("claim"), row.occurrence),
    );
    let observed =
        match package_observed::observe(bare, &claim, &key, lowering, run, initial.as_ref())? {
            package_observed::Observation::Valued(observed) => observed,
            package_observed::Observation::Reported(reported) => {
                return Ok(PackageLowered::Reported(reported));
            }
        };
    // Printing an atom is not evaluation (FR-931 "The lowering input"): the
    // names and term structure come from the package's own nodes, and no
    // world is built.
    let declared = bare.declared_composites();
    let mut labels = BTreeMap::new();
    for (arena, position) in first_uses.iter().enumerate() {
        if !matches!(nodes.get(arena), Some(FormulaNode::Holds { .. })) {
            continue;
        }
        let term = bare
            .project_holds_for_print(&key, *position)
            .map_err(|failure| {
                RunCause::TlFault(format!("an atom has no reader projection: {failure:?}"))
            })?;
        let rows = canonical::CanonicalRows::from_projection(term.projection(), &declared)
            .map_err(|error| RunCause::TlFault(error.to_string()))?;
        let label = canonical::package_label(&term, &rows)
            .map_err(|error| RunCause::TlFault(error.to_string()))?;
        labels.insert(FormulaNodeId::from_arena_index(arena), label);
    }
    lower_package(
        &Subject {
            name: &lowering.clause,
            profile,
            nodes: &nodes,
            root: FormulaNodeId::from_arena_index(0),
            labels: Some(&labels),
            native: if lowering.cross.is_some() {
                Native::Package(&observed)
            } else {
                Native::None
            },
        },
        lowering,
    )
    .map(PackageLowered::Record)
}

/// What lowering a package's clause came to.
pub(super) enum PackageLowered {
    /// The `tl_lowering` record.
    Record(TlRecord),
    /// A stop the source route reports as a clause report.
    Reported(Box<package_observed::Reported>),
}

/// The checked interval a package operator carries.
fn package_interval(
    interval: Option<&fsl_package::CheckedOperationInterval>,
) -> Result<Option<CheckedInterval>> {
    use filament_semantic_value::bound::{TemporalInterval, TemporalUpper, TimedInterval};
    use fsl_package::{CheckedIntervalEnd, CheckedOperationInterval};

    let fault = |message: &str| RunCause::TlFault(message.to_owned());
    let Some(interval) = interval else {
        return Ok(None);
    };
    Ok(Some(match interval {
        CheckedOperationInterval::Integer { lower, upper } => {
            let lower = lower
                .to_u64()
                .ok_or_else(|| fault("an interval bound fits 64 bits"))?;
            let upper = match upper {
                None => TemporalUpper::Open,
                Some(upper) => TemporalUpper::Finite(
                    upper
                        .to_u64()
                        .ok_or_else(|| fault("an interval bound fits 64 bits"))?,
                ),
            };
            CheckedInterval::Steps(
                TemporalInterval::new(lower, upper)
                    .map_err(|_| fault("an admitted interval is not inverted"))?,
            )
        }
        CheckedOperationInterval::Timed {
            lower,
            upper,
            lower_end,
            upper_end,
        } => {
            let rational = |bound: &fsl_package::CheckedOperationRational| {
                filament_exact::Rational::new(bound.numerator.clone(), bound.denominator.clone())
                    .map_err(|_| fault("an admitted time bound is a rational"))
            };
            let lower_closed = *lower_end == CheckedIntervalEnd::Closed;
            let timed = match upper {
                None => TimedInterval::unbounded(rational(lower)?, lower_closed),
                Some(upper) => TimedInterval::new(
                    rational(lower)?,
                    lower_closed,
                    rational(upper)?,
                    *upper_end == CheckedIntervalEnd::Closed,
                ),
            };
            CheckedInterval::Timed(timed.map_err(|_| fault("an admitted timed interval is valid"))?)
        }
    }))
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    /// FR-267-AC-8, FR-931-AC-20: the lowering document carries its own
    /// label, so the `native-run-result/2` reader refuses it at its format.
    #[trace("FR-267-AC-8")]
    #[test]
    fn the_lowering_document_is_refused_by_the_run_result_reader() {
        let value = serde_json::json!({
            "format": "native-tl-lowering-result/1",
            "tl_lowering": {"disposition": "unsupported", "clause": "Low"}
        });
        let bytes = fsl_foundation::canonical_json::encode(&value).expect("canonical bytes");
        assert!(matches!(
            fsl_replay::spine::read_native_run_result(&bytes),
            Err(fsl_replay::spine::NativeRunReadError::UnsupportedFormat(found))
                if found == "native-tl-lowering-result/1"
        ));
    }

    /// FR-356-AC-10: a 100,000-deep `Not` chain over one `holds` atom is
    /// lowered and displayed, as the TL entry does, on a 512 KiB stack.
    #[trace("TC-3246", "FR-356-AC-10")]
    #[test]
    fn a_100000_deep_not_chain_lowers_and_displays_on_a_small_stack() {
        const DEEP: usize = 100_000;
        let text = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                use filament_checked::model::temporal::FormulaNodeId;
                use fsl_semantics::check::FormulaNode;
                let mut nodes = vec![FormulaNode::Holds {
                    span: fsl_foundation::Span { start: 0, end: 0 },
                }];
                nodes.extend(
                    (0..DEEP).map(|index| FormulaNode::Not(FormulaNodeId::from_arena_index(index))),
                );
                let labels = std::collections::BTreeMap::from([(
                    FormulaNodeId::from_arena_index(0),
                    "x".to_owned(),
                )]);
                let mut lowered = super::Lowered::default();
                let root = lowered
                    .lower(&nodes, FormulaNodeId::from_arena_index(DEEP), &labels)
                    .expect("the chain lowers");
                (
                    super::display(&lowered.nodes, root),
                    lowered.nodes.len(),
                    lowered.atoms.len(),
                )
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        assert_eq!(text, (format!("{}p0", "!".repeat(DEEP)), DEEP + 1, 1));
    }
}
