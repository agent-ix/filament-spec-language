// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-043 temporal-logic lowering adapter: classified formula conversion and
//! cross-evaluation live beside the analysis engines, while request decoding
//! and result envelope composition remain at the command edge.

mod row_adapter;
pub use row_adapter::{
    TemporalLoopAuthority, TemporalPositionAtoms, TemporalPositionProgress, TemporalPositionRead,
    TemporalPositionReading, TemporalRowAdapter, TemporalRowError,
};

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};

use crate::tl_lowering_result::{
    Classification, ClassificationFault, ClassificationLossKind, CorrespondenceLossKind,
    CrossEvaluation, CrossEvaluationFault, Dimension, Fragment, NativeVerdict, SupportedLowering,
    TlLoweringRecord, UnsupportedLowering,
};
use filament_checked::model::temporal::{
    BinaryTemporal, CheckedInterval, FormulaNode, FormulaNodeId, TemporalProfile, UnaryTemporal,
};
use filament_exact::{Bounds, StorageBudget, StorageLease};
use fsl_eval::temporal::discrete_interval;
use fsl_package::checked_views::{
    DirectionPresence as TlDirectionPresence, IntervalExtent as TlIntervalExtent,
};
use fsl_replay::canonical_atom as canonical;
use fsl_replay::spine::{
    ObservedValuation, TemporalValuation, TlClosure, TlSupport, TlTarget, TlUnmatched,
};
use ix_trace_rs::implements;
use tl_mltl::discrete::{ExecutionRegistryIdentity, PreparationLimits, PreparedPlan};
use tl_syntax::formula::discrete::{
    AtomSlotIdentity, DiscreteAtomSlot, DiscreteExtent, DiscreteGraphInput, DiscreteGraphLimits,
    DiscreteInterval, DiscreteNode, DiscreteNodeKind, PreparedFormulaIdentity,
    PreparedSubformulaIdentity,
};
use tl_syntax::{
    Formula, InfiniteClock, InfiniteFormulaDocument, InfiniteNode, InfiniteNodeKind, Interval,
    Node, NodeId, NodeKind, PropositionId, SemanticProfile, TemporalFamily, TemporalInterval,
};

/// The trace form a lowering cross-evaluates over.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TraceForm {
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

impl AtomMapping {
    /// Read the named atom as the negation of its `holds` leaf.
    #[implements("FR-757-AC-2")]
    pub fn with_negated_atom(mut self, atom: impl Into<String>) -> Self {
        self.negated.insert(atom.into());
        self
    }

    /// Stamp `identity` on the lowered formula as its correspondence.
    #[implements("FR-931-AC-8")]
    pub fn with_lowered_correspondence(mut self, identity: impl Into<String>) -> Self {
        self.lowered_correspondence = Some(identity.into());
        self
    }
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

/// The four pieces FR-931 "The lowering input" says a lowering reads, and the
/// atom labels it prints: built from a checked clause on the source route and
/// from a selected checked package on the package route.
pub(crate) struct TlSubject<'a> {
    /// The clause's declared name.
    pub name: &'a str,
    /// The clause's temporal profile.
    pub profile: TemporalProfile,
    /// The formula's nodes in arena order.
    pub nodes: &'a [FormulaNode],
    /// The formula's root.
    pub root: FormulaNodeId,
    /// The text of each `holds` leaf; the source route's are derived from
    /// the valuation.
    pub labels: Option<&'a BTreeMap<FormulaNodeId, String>>,
    /// The native valuation a cross-evaluation compares against.
    pub native: NativeValuation<'a>,
}

/// The native valuation a cross-evaluation compares against, from the route
/// that holds the clause.
#[derive(Clone, Copy)]
pub(crate) enum NativeValuation<'a> {
    /// The source route's valuation run.
    Source(&'a TemporalValuation),
    /// The package route's sampled positions and behaviours.
    Package {
        /// The package's sampled valuation positions, if present.
        positions: Option<&'a ObservedValuation>,
        /// The package's enumerated behaviours, if present.
        behaviours: Option<&'a fsl_replay::BehaviourValuations>,
    },
}

impl<'a> NativeValuation<'a> {
    /// The traces a cross-evaluation reads and whether the enumeration that
    /// produced them ran to its end.
    fn traces(self) -> Option<(Vec<&'a fsl_replay::spine::ObservedValuation>, bool)> {
        let (positions, behaviours) = match self {
            Self::Source(valuation) => {
                (valuation.positions.as_ref(), valuation.behaviours.as_ref())
            }
            Self::Package {
                positions,
                behaviours,
            } => (positions, behaviours),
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

impl<'a> TlSubject<'a> {
    /// Build a package-route subject from its checked clause and native traces.
    pub(crate) fn package(
        name: &'a str,
        profile: TemporalProfile,
        nodes: &'a [FormulaNode],
        root: FormulaNodeId,
        labels: Option<&'a BTreeMap<FormulaNodeId, String>>,
        positions: Option<&'a ObservedValuation>,
        behaviours: Option<&'a fsl_replay::BehaviourValuations>,
    ) -> Self {
        Self {
            name,
            profile,
            nodes,
            root,
            labels,
            native: NativeValuation::Package {
                positions,
                behaviours,
            },
        }
    }

    fn of_valuation(valuation: &'a TemporalValuation) -> Self {
        let clause = &valuation.clause;
        Self {
            name: clause.name(),
            profile: clause.profile(),
            nodes: clause.formula().nodes(),
            root: clause.formula().root(),
            labels: None,
            native: NativeValuation::Source(valuation),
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
    /// A checked package failed a reader-side temporal conversion invariant.
    #[error("{0}")]
    PackageInvariant(String),
    /// An atom label could not be printed.
    #[error(transparent)]
    Atom(canonical::CanonicalAtomError),
    /// No atom labels were supplied for the lowering.
    #[error("a lowering has atom labels")]
    NoAtomLabels,
    /// The formula has more nodes than a node id holds.
    #[error("formula too large")]
    FormulaTooLarge,
    /// A prepared temporal evaluation reached a caller-owned stage limit.
    #[error("{0}")]
    StageLimit(fsl_foundation::diagnostic::LimitExceeded),
    /// The route's storage owner or cancellation handle stopped evaluation.
    #[error("temporal cross-evaluation stopped: {0:?}")]
    Stopped(filament_exact::Stop),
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

/// Lower a native clause valuation with the selected correspondence and atom mapping.
pub fn lower_valuation(
    valuation: &TemporalValuation,
    correspondence: Option<TlTarget>,
    mapping: &AtomMapping,
    form: TraceForm,
    context: &mut fsl_eval::context::EvalContext<'_>,
) -> std::result::Result<TlRecord, TlLoweringError> {
    lowering_record(
        &TlSubject::of_valuation(valuation),
        correspondence,
        mapping,
        form,
        context,
    )
}

/// Lower a route-neutral temporal subject into its typed wire record.
pub(crate) fn lowering_record(
    subject: &TlSubject<'_>,
    named: Option<TlTarget>,
    mapping: &AtomMapping,
    form: TraceForm,
    context: &mut fsl_eval::context::EvalContext<'_>,
) -> std::result::Result<TlRecord, TlLoweringError> {
    let bounds = context.bounds();
    let storage = context.builder();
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
            | FormulaNode::Holds
            | FormulaNode::Aggregate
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
        (None, NativeValuation::Source(valuation)) => {
            canonical::source_labels(valuation, bounds, storage).map_err(TlLoweringError::Atom)?
        }
        (None, NativeValuation::Package { .. }) => return Err(TlLoweringError::NoAtomLabels),
    };
    let mut lowered = Lowered::default();
    if let NativeValuation::Source(valuation) = subject.native {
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
            let cross = cross_evaluate(
                subject.name,
                &tl,
                &lowered,
                &traces,
                mapping,
                classified,
                context,
            )?;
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

/// Package clause inputs and valuation choices for [`lower_package_clause`].
pub struct LowerPackageClauseRequest<'a, 'package, 'bounds> {
    /// The package view containing the selected temporal clause.
    pub bare: &'a fsl_package::BarePackage<'package>,
    /// Name of the selected temporal clause.
    pub name: &'a str,
    /// Temporal profile used for lowering.
    pub profile: TemporalProfile,
    /// Optional position valuations for cross-evaluation.
    pub positions: Option<&'a ObservedValuation>,
    /// Optional behaviour valuations for cross-evaluation.
    pub behaviours: Option<&'a fsl_replay::BehaviourValuations>,
    /// Optional correspondence target.
    pub named: Option<TlTarget>,
    /// Atom mapping supplied for lowering.
    pub mapping: &'a AtomMapping,
    /// Trace form used for cross-evaluation.
    pub form: TraceForm,
    /// The caller's bounds, storage owner, cancellation and work context.
    pub context: &'a mut fsl_eval::context::EvalContext<'bounds>,
}

/// Convert a checked package's selected temporal clause and lower it using
/// the same evaluator as a source-route valuation.
#[implements("FR-1039-AC-12")]
pub fn lower_package_clause(
    request: LowerPackageClauseRequest<'_, '_, '_>,
) -> std::result::Result<TlRecord, TlLoweringError> {
    let LowerPackageClauseRequest {
        bare,
        name,
        profile,
        positions,
        behaviours,
        named,
        mapping,
        form,
        context,
    } = request;
    let bounds = context.bounds();
    let storage = context.builder();
    use fsl_package::checked_views::{temporal_subject, FormulaOperation};

    let fault = |message: &str| TlLoweringError::PackageInvariant(message.to_owned());
    let package = bare.package();
    let row = package
        .temporal_clause_names()
        .unwrap_or_default()
        .iter()
        .find(|row| row.name.as_ref() == name)
        .ok_or_else(|| fault("a selected temporal clause name exists"))?;
    let view = temporal_subject(package, &row.declaration, bounds, storage)
        .map_err(|stop| TlLoweringError::Atom(stop.into()))?
        .map_err(|_| fault("a named clause reads as a temporal clause"))?;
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
        let interval = package_interval(entry.interval.as_ref(), bounds, storage)?;
        let unary = |operator, interval| -> Result<FormulaNode, TlLoweringError> {
            Ok(FormulaNode::Unary {
                operator,
                interval,
                operand: operand(0)?,
            })
        };
        let binary = |operator, interval| -> Result<FormulaNode, TlLoweringError> {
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
            FormulaOperation::Holds => FormulaNode::Holds,
            FormulaOperation::Aggregate => FormulaNode::Aggregate,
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
        .declaration_key(bounds, storage)
        .map_err(|stop| TlLoweringError::Atom(stop.into()))?
        .ok_or_else(|| fault("an admitted clause node has a structural key"))?;
    let declared = bare
        .declared_composites(bounds, storage)
        .map_err(|stop| TlLoweringError::Atom(stop.into()))?;
    let mut labels = BTreeMap::new();
    for (arena, position) in first_uses.iter().enumerate() {
        if !matches!(nodes.get(arena), Some(FormulaNode::Holds)) {
            continue;
        }
        let term = bare
            .project_holds_for_print(&key, *position, bounds, storage)
            .map_err(|failure| fault(&format!("an atom has a reader projection: {failure:?}")))?;
        let rows = canonical::CanonicalRows::from_projection(
            term.projection(),
            &declared,
            bounds,
            storage,
        )
        .map_err(TlLoweringError::Atom)?;
        let label = canonical::package_label(&term, &rows, bounds, storage)
            .map_err(TlLoweringError::Atom)?;
        labels.insert(FormulaNodeId::from_arena_index(arena), label);
    }
    let subject = TlSubject::package(
        name,
        profile,
        &nodes,
        FormulaNodeId::from_arena_index(0),
        Some(&labels),
        positions,
        behaviours,
    );
    lowering_record(&subject, named, mapping, form, context)
}

fn package_interval(
    interval: Option<&fsl_package::CheckedOperationInterval>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> std::result::Result<Option<CheckedInterval>, TlLoweringError> {
    use filament_semantic_value::bound::{TemporalInterval, TemporalUpper, TimedInterval};
    use fsl_package::{CheckedIntervalEnd, CheckedOperationInterval};

    let fault = |message: &str| TlLoweringError::PackageInvariant(message.to_owned());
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
                filament_exact::Rational::from_parts(
                    &bound.numerator,
                    &bound.denominator,
                    bounds,
                )
                .map_err(|stop| TlLoweringError::Atom(stop.into()))
            };
            let lower_closed = *lower_end == CheckedIntervalEnd::Closed;
            let timed = match upper {
                None => TimedInterval::unbounded(rational(lower)?, lower_closed, bounds),
                Some(upper) => TimedInterval::new(
                    rational(lower)?,
                    lower_closed,
                    rational(upper)?,
                    *upper_end == CheckedIntervalEnd::Closed,
                    bounds,
                    storage,
                ),
            };
            CheckedInterval::Timed(timed.map_err(|error| match error {
                filament_semantic_value::bound::TimedIntervalError::Stopped(stop) => {
                    TlLoweringError::Atom(stop.into())
                }
                filament_semantic_value::bound::TimedIntervalError::Invalid(_) => {
                    fault("an admitted timed interval is valid")
                }
            })?)
        }
    }))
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
            FormulaNode::Holds => self
                .lowered
                .proposition(id, self.labels)
                .map(Lowering::Leaf),
            FormulaNode::Aggregate => Err(TlLoweringError::WindowAggregate),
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
                fsl_eval::temporal::lower_bounded_unary(operator, interval, self.operand()?)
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

fn reserve_adapter_vec<T>(
    values: &mut Vec<T>,
    additional: usize,
) -> std::result::Result<(), TlLoweringError> {
    let requested_bytes = additional
        .checked_mul(std::mem::size_of::<T>())
        .ok_or(TlLoweringError::TraceTooLong)?;
    values.try_reserve_exact(additional).map_err(|_| {
        TlLoweringError::Stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Allocation { requested_bytes },
        ))
    })
}

struct ComparisonAtomColumns<'atoms> {
    atoms: &'atoms [FormulaNodeId],
    columns: Vec<(usize, bool)>,
    _storage: StorageLease,
}

fn comparison_columns<'cache, 'atoms>(
    cached: &'cache mut Vec<ComparisonAtomColumns<'atoms>>,
    atoms: &'atoms [FormulaNodeId],
    lowered: &Lowered<'_>,
    mapping: &AtomMapping,
    builder: &StorageBudget,
) -> Result<(&'cache [(usize, bool)], bool), TlLoweringError> {
    if let Some(index) = cached.iter().position(|entry| entry.atoms == atoms) {
        return Ok((&cached[index].columns, true));
    }
    let bytes = lowered
        .atoms
        .len()
        .checked_mul(std::mem::size_of::<(usize, bool)>())
        .and_then(|bytes| bytes.checked_add(std::mem::size_of::<ComparisonAtomColumns<'_>>()))
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or(TlLoweringError::TraceTooLong)?;
    let storage = builder.reserve(bytes).map_err(TlLoweringError::Stopped)?;
    let mut columns = Vec::new();
    reserve_adapter_vec(&mut columns, lowered.atoms.len())?;
    for (proposition, (atom, _)) in lowered.atoms.iter().enumerate() {
        let column = atoms
            .binary_search(atom)
            .map_err(|_| TlLoweringError::AtomNotNative)?;
        columns.push((column, mapping.negated.contains(&format!("p{proposition}"))));
    }
    reserve_adapter_vec(cached, 1)?;
    let index = cached.len();
    cached.push(ComparisonAtomColumns {
        atoms,
        columns,
        _storage: storage,
    });
    Ok((&cached[index].columns, false))
}

/// FR-757 "Cross-evaluation": `tl-mltl`'s verdict of `formula` at every
/// activation position of the valuation, against the native one.
#[implements("FR-757-AC-2")]
fn cross_evaluate(
    clause: &str,
    formula: &LoweredFormula<'_>,
    lowered: &Lowered,
    traces: &[&fsl_replay::spine::ObservedValuation],
    mapping: &AtomMapping,
    target: TlTarget,
    context: &mut fsl_eval::context::EvalContext<'_>,
) -> std::result::Result<CrossEvaluation, TlLoweringError> {
    let mut faults = Vec::new();
    let mut compared = 0_usize;
    let graph = OnceCell::new();
    let mut prepared = None;
    let mut column_maps = Vec::new();
    for (index, positions) in traces.iter().enumerate() {
        #[cfg(feature = "test-support")]
        let staging_started = std::time::Instant::now();
        context.begin_dispatch().expect("diagnostic dispatch count");
        context
            .bounds()
            .poll()
            .map_err(TlLoweringError::Stopped)?;
        let staged_rows = positions
            .activations
            .iter()
            .map(|(position, _)| usize::try_from(position.index()).unwrap_or(usize::MAX))
            .max()
            .and_then(|last| last.checked_add(1))
            .unwrap_or(positions.readings.len())
            .max(positions.readings.len());
        let atom_count = lowered.atoms.len();
        context
            .bounds()
            .poll()
            .map_err(TlLoweringError::Stopped)?;
        let staged_bytes = staged_rows
            .checked_mul(atom_count)
            .and_then(|cells| {
                let row_headers = staged_rows.checked_mul(std::mem::size_of::<Vec<bool>>())?;
                let anchor_storage = positions
                    .activations
                    .len()
                    .checked_mul(std::mem::size_of::<u64>())?;
                cells.checked_add(row_headers)?.checked_add(anchor_storage)
            })
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or(TlLoweringError::TraceTooLong)?;
        let staging_lease = context
            .builder()
            .reserve(staged_bytes)
            .map_err(TlLoweringError::Stopped)?;
        let (columns, _reused_columns) = comparison_columns(
            &mut column_maps,
            &positions.atoms,
            lowered,
            mapping,
            context.builder(),
        )?;
        let mut trace: Vec<Vec<bool>> = Vec::new();
        reserve_adapter_vec(&mut trace, positions.readings.len())?;
        context
            .bounds()
            .poll()
            .map_err(TlLoweringError::Stopped)?;
        for row in &positions.readings {
            let mut values = Vec::new();
            reserve_adapter_vec(&mut values, columns.len())?;
            for &(column, negated) in columns {
                let native = matches!(row.get(column), Some(fsl_replay::spine::AtomReading::True));
                values.push(native != negated);
            }
            trace.push(values);
        }
        let mut anchors = Vec::new();
        reserve_adapter_vec(&mut anchors, positions.activations.len())?;
        anchors.extend(
            positions
                .activations
                .iter()
                .map(|(position, _)| position.index()),
        );
        #[cfg(feature = "test-support")]
        if std::env::var_os("FSL_TL_PROFILE").is_some() {
            eprintln!(
                "tl-profile staging_us={} rows={} atoms={} anchors={} reused_atom_columns={} staging_cancel_polls={}",
                staging_started.elapsed().as_micros(),
                positions.readings.len(),
                columns.len(),
                anchors.len(),
                _reused_columns,
                positions
                    .readings
                    .len()
                    .saturating_add(columns.len())
                    .saturating_add(1),
            );
        }
        let verdicts = shared_verdicts(
            || match graph.get() {
                Some(graph) => Ok(graph),
                None => {
                    let staged = ComparisonGraph::new(formula, atom_count)?;
                    Ok(graph.get_or_init(|| staged))
                }
            },
            &mut prepared,
            trace,
            positions.trace,
            target,
            &anchors,
            context,
        )?;
        drop(staging_lease);
        for ((position, outcome), tl) in positions.activations.iter().zip(verdicts) {
            let at = position.index();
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

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use ix_trace_rs::trace;

    use super::{display, CrossEvaluationHost, Lowered, TlLoweringError};

    #[trace("FR-757-AC-2")]
    #[test]
    fn comparison_reads_each_word_from_its_own_atom_columns() {
        use super::{
            comparison_columns, cross_evaluate, AtomMapping, FormulaNodeId, NodeKind,
            PropositionId, TlTarget,
        };
        use crate::test_context::TestRoot;
        use fsl_eval::temporal::{TemporalPosition, TemporalTrace};
        use fsl_replay::spine::{AtomReading, ObservedValuation, TemporalOutcome};

        let atom = FormulaNodeId::from_arena_index(1);
        let spare = FormulaNodeId::from_arena_index(0);
        let mut lowered = Lowered {
            atoms: vec![(atom, "observed".to_owned())],
            ..Lowered::default()
        };
        let node = lowered
            .push(NodeKind::Proposition {
                proposition: PropositionId(0),
            })
            .unwrap();
        let target = TlTarget::ClosedTrace;
        let formula = lowered.document(target, node).unwrap();
        let word = |atoms, row| ObservedValuation {
            atoms,
            readings: vec![row],
            activations: vec![(TemporalPosition::new(0), TemporalOutcome::Holds)],
            trace: TemporalTrace::Finite { len: 1 },
        };
        let first = word(vec![atom], vec![AtomReading::True]);
        let misread = word(vec![atom], vec![AtomReading::False]);
        let rearranged = word(vec![spare, atom], vec![AtomReading::False, AtomReading::True]);
        let root = TestRoot::new();
        let mut context = root.exec();
        let mapping = AtomMapping::default();
        let initial_bytes = context.builder().live();
        {
            let mut maps = Vec::new();
            for (atoms, expected_column, expected_reuse) in [
                (&first.atoms, 0, false),
                (&rearranged.atoms, 1, false),
                (&misread.atoms, 0, true),
            ] {
                let before = context.builder().live();
                let (columns, reused) =
                    comparison_columns(&mut maps, atoms, &lowered, &mapping, context.builder())
                        .unwrap();
                assert_eq!(columns, &[(expected_column, false)]);
                assert_eq!(reused, expected_reuse);
                assert_eq!(context.builder().live() == before, expected_reuse);
            }
        }
        assert_eq!(context.builder().live(), initial_bytes);
        let result = cross_evaluate(
            "Observed",
            &formula,
            &lowered,
            &[&first, &rearranged, &misread],
            &mapping,
            target,
            &mut context,
        )
        .unwrap();
        assert_eq!(result.positions, 3);
        assert_eq!(result.faults.len(), 1);
        assert_eq!(result.faults[0].trace, 2);
    }

    #[cfg(feature = "test-support")]
    #[trace("FR-757-AC-2")]
    #[test]
    fn comparison_preparation_respects_extent_profile_and_registry() {
        use super::{
            comparison_node, comparison_plan, AtomSlotIdentity, ComparisonGraph, ComparisonPlanKey,
            DiscreteAtomSlot, DiscreteExtent, DiscreteNodeKind, ExecutionRegistryIdentity,
            PropositionId, SemanticProfile,
        };
        use crate::test_context::TestRoot;

        let graph = ComparisonGraph {
            nodes: vec![comparison_node(0, DiscreteNodeKind::Atom { slot: 0 }).unwrap()],
            slots: vec![DiscreteAtomSlot::from_proposition(
                AtomSlotIdentity::new(0),
                PropositionId(0),
            )],
            root: 0,
        };
        let root = TestRoot::new();
        let mut context = root.exec();
        let mut host = CrossEvaluationHost::new(&[], &mut context);
        let mut cache = None;
        let key = ComparisonPlanKey {
            profile: SemanticProfile::ClosedTraceV1,
            extent: DiscreteExtent::Closed { last: 1 },
            registry: ExecutionRegistryIdentity::new(1),
        };
        comparison_plan(&mut cache, &graph, key, u64::MAX, &mut host).unwrap();
        let polls = host.polls_by_phase[0];
        assert!(polls > 0);
        comparison_plan(&mut cache, &graph, key, u64::MAX, &mut host).unwrap();
        assert_eq!(host.polls_by_phase[0], polls);

        let longer = ComparisonPlanKey {
            extent: DiscreteExtent::Closed { last: 2 },
            ..key
        };
        let plan = comparison_plan(&mut cache, &graph, longer, u64::MAX, &mut host).unwrap();
        assert_eq!(plan.graph().extent(), longer.extent);

        let different_registry = ComparisonPlanKey {
            registry: ExecutionRegistryIdentity::new(2),
            ..longer
        };
        let plan =
            comparison_plan(&mut cache, &graph, different_registry, u64::MAX, &mut host).unwrap();
        assert_eq!(plan.property().key().registry, different_registry.registry);

        let different_profile = ComparisonPlanKey {
            profile: SemanticProfile::OriginCompleteHistoryV1,
            ..different_registry
        };
        let plan =
            comparison_plan(&mut cache, &graph, different_profile, u64::MAX, &mut host).unwrap();
        assert_eq!(
            plan.graph().profile().as_str(),
            different_profile.profile.as_str()
        );
    }

    #[trace("FR-757-AC-4")]
    #[test]
    fn tl_retained_carry_observes_the_request_capacity() {
        use filament_exact::Cancel;
        use tl_mltl::discrete::{
            ExecutionRegistryIdentity, ExecutionStream, PreparationLimits, PreparedPlan,
        };
        use tl_syntax::formula::discrete::{
            AtomSlotIdentity, DiscreteAtomSlot, DiscreteExtent, DiscreteGraphInput,
            DiscreteGraphLimits, DiscreteNode, DiscreteNodeKind, PreparedFormulaIdentity,
            PreparedSubformulaIdentity, DISCRETE_GRAPH_V1,
        };
        use tl_syntax::PropositionId;

        let cancel = Cancel::new();
        let bounds =
            fsl_replay_spine::route::route_bounds(crate::test_context::value_limits(), &cancel);
        let extent = DiscreteExtent::Closed { last: 0 };
        let nodes = [DiscreteNode {
            occurrence_index: 0,
            subformula: PreparedSubformulaIdentity::new(0),
            kind: DiscreteNodeKind::Atom { slot: 0 },
        }];
        let slots = [DiscreteAtomSlot::from_proposition(
            AtomSlotIdentity::new(0),
            PropositionId(0),
        )];
        let graph = DiscreteGraphInput {
            edition: DISCRETE_GRAPH_V1,
            profile: "mltl.closed-trace/v1",
            extent,
            root: 0,
            prepared_formula: PreparedFormulaIdentity::new(0),
            nodes: &nodes,
            atom_slots: &slots,
        };
        let values = [vec![true]];
        let context = |builder_bytes| {
            fsl_replay_spine::route::route_ctx(
                &bounds,
                filament_eval::StorageLimits {
                    builder_bytes,
                    ..filament_eval::StorageLimits::default()
                },
            )
        };
        let mut prepare_context = context(4096);
        let plan = PreparedPlan::prepare(
            graph,
            ExecutionRegistryIdentity::new(1),
            PreparationLimits {
                graph: DiscreteGraphLimits {
                    max_nodes: 1,
                    max_atom_slots: 1,
                    max_work: 32,
                },
                max_work: 32,
                max_plan_bytes: 4096,
            },
            &mut CrossEvaluationHost::new(&values, &mut prepare_context),
        )
        .expect("one atom prepares");
        let stream = ExecutionStream {
            extent,
            origin: 0,
            cutoff: None,
            active: true,
        };

        let mut sufficient = context(4096);
        let _state = CrossEvaluationHost::new(&values, &mut sufficient)
            .start_state(plan.property(), stream, 2)
            .expect("a two-position carry fits");

        let mut insufficient = context(8);
        assert!(matches!(
            CrossEvaluationHost::new(&values, &mut insufficient)
                .start_state(plan.property(), stream, 2),
            Err(TlLoweringError::StageLimit(limit))
                if limit.setting() == fsl_foundation::Setting::StorageBuilderBytes
        ));
    }

    /// FR-356-AC-10: a deep temporal formula lowers and displays on a small stack.
    #[trace("TC-3246", "FR-356-AC-10")]
    #[test]
    fn a_100000_deep_not_chain_lowers_and_displays_on_a_small_stack() {
        const DEEP: usize = 100_000;
        let text = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                use filament_checked::model::temporal::{FormulaNode, FormulaNodeId};
                let mut nodes = vec![FormulaNode::Holds];
                nodes.extend(
                    (0..DEEP).map(|index| FormulaNode::Not(FormulaNodeId::from_arena_index(index))),
                );
                let labels = BTreeMap::from([(FormulaNodeId::from_arena_index(0), "x".to_owned())]);
                let mut lowered = Lowered::default();
                let root = lowered
                    .lower(&nodes, FormulaNodeId::from_arena_index(DEEP), &labels)
                    .expect("the chain lowers");
                (
                    display(&lowered.nodes, root),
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

/// Owner for complete valuations passed from FSL's checked reader into the
/// prepared discrete execution API.
struct CrossEvaluationHost<'values, 'context, 'bounds> {
    values: &'values [Vec<bool>],
    context: &'context mut fsl_eval::context::EvalContext<'bounds>,
    stop: Option<filament_exact::Stop>,
    #[cfg(feature = "test-support")]
    phase: usize,
    #[cfg(feature = "test-support")]
    work_by_phase: [u64; 3],
    #[cfg(feature = "test-support")]
    polls_by_phase: [u64; 3],
}

impl tl_mltl::discrete::ExecutionHost for CrossEvaluationHost<'_, '_, '_> {
    type Payload = ();

    fn poll_cancel(&mut self) -> Result<(), tl_mltl::discrete::HostStop<Self::Payload>> {
        #[cfg(feature = "test-support")]
        {
            self.polls_by_phase[self.phase] = self.polls_by_phase[self.phase].saturating_add(1);
        }
        self.context.bounds().poll().map_err(|stop| {
            self.stop = Some(stop);
            tl_mltl::discrete::HostStop::Storage(())
        })
    }

    fn charge_work(
        &mut self,
        _units: u64,
    ) -> Result<(), tl_mltl::discrete::HostStop<Self::Payload>> {
        #[cfg(feature = "test-support")]
        {
            self.work_by_phase[self.phase] = self.work_by_phase[self.phase].saturating_add(_units);
        }
        Ok(())
    }

    fn reserve_storage(
        &mut self,
        bytes: u64,
    ) -> Result<tl_mltl::discrete::StorageReservation, tl_mltl::discrete::HostStop<Self::Payload>>
    {
        let mut lease = self.context.builder().reserve(bytes).map_err(|stop| {
            self.stop = Some(stop);
            tl_mltl::discrete::HostStop::Storage(())
        })?;
        let mut held = bytes;
        Ok(tl_mltl::discrete::StorageReservation::new(
            bytes,
            move |released| {
                held = held.saturating_sub(released);
                let _ = lease.resize(held);
            },
        ))
    }

    fn position_available(
        &mut self,
        position: u64,
    ) -> Result<bool, tl_mltl::discrete::HostStop<Self::Payload>> {
        Ok(usize::try_from(position)
            .ok()
            .is_some_and(|position| position < self.values.len()))
    }

    fn read_atom(
        &mut self,
        position: u64,
        slot: AtomSlotIdentity,
    ) -> Result<tl_mltl::discrete::AtomCell, tl_mltl::discrete::HostStop<Self::Payload>> {
        let value = usize::try_from(position)
            .ok()
            .and_then(|position| self.values.get(position))
            .and_then(|row| {
                usize::try_from(slot.value())
                    .ok()
                    .and_then(|slot| row.get(slot))
            })
            .copied()
            .ok_or(tl_mltl::discrete::HostStop::ReadFailure(()))?;
        Ok(tl_mltl::discrete::AtomCell::Known(value))
    }
}

impl<'values, 'context, 'bounds> CrossEvaluationHost<'values, 'context, 'bounds> {
    fn new(
        values: &'values [Vec<bool>],
        context: &'context mut fsl_eval::context::EvalContext<'bounds>,
    ) -> Self {
        Self {
            values,
            context,
            stop: None,
            #[cfg(feature = "test-support")]
            phase: 0,
            #[cfg(feature = "test-support")]
            work_by_phase: [0; 3],
            #[cfg(feature = "test-support")]
            polls_by_phase: [0; 3],
        }
    }

    fn failure(&mut self, operation: &str, error: impl std::fmt::Debug) -> TlLoweringError {
        match self.stop.take() {
            Some(stop) => TlLoweringError::Stopped(stop),
            None => TlLoweringError::PackageInvariant(format!("{operation}: {error:?}")),
        }
    }

    #[implements("FR-757-AC-4")]
    fn start_state<'plan, 'graph>(
        &mut self,
        property: tl_mltl::discrete::PreparedProperty<'plan, 'graph>,
        stream: tl_mltl::discrete::ExecutionStream,
        max_carried_positions: u64,
    ) -> Result<tl_mltl::discrete::ExecutionState<'plan, 'graph>, TlLoweringError> {
        use tl_mltl::discrete::{
            ExecutionBindingIdentity, ExecutionError, ExecutionLimits, ExecutionState,
        };

        let max_storage_bytes = self.context.builder().bound();
        ExecutionState::new(
            property,
            ExecutionBindingIdentity::new(1),
            stream,
            ExecutionLimits {
                max_carried_positions,
                max_storage_bytes,
            },
            self,
        )
        .map_err(|error| match error {
            ExecutionError::StorageLimitTooSmall { bytes, limit } => {
                TlLoweringError::StageLimit(fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::StorageBuilderBytes,
                    limit,
                    u128::from(bytes),
                ))
            }
            error => self.failure("discrete state", error),
        })
    }
}

// The formula arena and atom slots are common to every valuation in a request.
struct ComparisonGraph {
    nodes: Vec<DiscreteNode>,
    slots: Vec<DiscreteAtomSlot>,
    root: u64,
}

impl ComparisonGraph {
    fn new(formula: &LoweredFormula<'_>, atoms: usize) -> Result<Self, TlLoweringError> {
        let nodes = match formula {
            LoweredFormula::Bounded(formula) => formula
                .nodes()
                .iter()
                .enumerate()
                .map(|(index, node)| {
                    comparison_node(index, fsl_eval::temporal::discrete_kind(node.kind))
                })
                .collect::<std::result::Result<Vec<_>, _>>()?,
            LoweredFormula::Unbounded(formula) => formula
                .nodes()
                .iter()
                .enumerate()
                .map(|(index, node)| {
                    use InfiniteNodeKind as I;
                    let kind = match node.kind {
                        I::False => DiscreteNodeKind::False,
                        I::True => DiscreteNodeKind::True,
                        I::Proposition { proposition } => DiscreteNodeKind::Atom {
                            slot: u64::from(proposition.0),
                        },
                        I::Not { operand } => DiscreteNodeKind::Not {
                            operand: u64::from(operand.0),
                        },
                        I::And { left, right } => DiscreteNodeKind::And {
                            left: u64::from(left.0),
                            right: u64::from(right.0),
                        },
                        I::Or { left, right } => DiscreteNodeKind::Or {
                            left: u64::from(left.0),
                            right: u64::from(right.0),
                        },
                        I::Implies { left, right } => DiscreteNodeKind::Implies {
                            left: u64::from(left.0),
                            right: u64::from(right.0),
                        },
                        I::Equivalent { left, right } => DiscreteNodeKind::Equivalent {
                            left: u64::from(left.0),
                            right: u64::from(right.0),
                        },
                        I::Future { interval, operand } => DiscreteNodeKind::Future {
                            interval: infinite_interval(interval)?,
                            operand: u64::from(operand.0),
                        },
                        I::Globally { interval, operand } => DiscreteNodeKind::Globally {
                            interval: infinite_interval(interval)?,
                            operand: u64::from(operand.0),
                        },
                        I::Until {
                            interval,
                            left,
                            right,
                        } => DiscreteNodeKind::Until {
                            interval: infinite_interval(interval)?,
                            left: u64::from(left.0),
                            right: u64::from(right.0),
                        },
                        I::Release {
                            interval,
                            left,
                            right,
                        } => DiscreteNodeKind::Release {
                            interval: infinite_interval(interval)?,
                            left: u64::from(left.0),
                            right: u64::from(right.0),
                        },
                        I::Once { interval, operand } => DiscreteNodeKind::Once {
                            interval: infinite_interval(interval)?,
                            operand: u64::from(operand.0),
                        },
                        I::Historically { interval, operand } => DiscreteNodeKind::Historically {
                            interval: infinite_interval(interval)?,
                            operand: u64::from(operand.0),
                        },
                        I::StrongPrevious { operand } => DiscreteNodeKind::StrongPrevious {
                            operand: u64::from(operand.0),
                        },
                        I::Since {
                            interval,
                            left,
                            right,
                        } => DiscreteNodeKind::Since {
                            interval: infinite_interval(interval)?,
                            left: u64::from(left.0),
                            right: u64::from(right.0),
                        },
                        I::Triggered {
                            interval,
                            left,
                            right,
                        } => DiscreteNodeKind::Triggered {
                            interval: infinite_interval(interval)?,
                            left: u64::from(left.0),
                            right: u64::from(right.0),
                        },
                    };
                    comparison_node(index, kind)
                })
                .collect::<std::result::Result<Vec<_>, TlLoweringError>>()?,
        };
        let slots = (0..atoms)
            .map(|index| {
                u32::try_from(index)
                    .map(|index| {
                        DiscreteAtomSlot::from_proposition(
                            AtomSlotIdentity::new(index.into()),
                            PropositionId(index),
                        )
                    })
                    .map_err(|_| TlLoweringError::TooManyAtoms)
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let root = match formula {
            LoweredFormula::Bounded(formula) => u64::from(formula.root().0),
            LoweredFormula::Unbounded(formula) => u64::from(formula.root().0),
        };
        Ok(Self { nodes, slots, root })
    }
}

fn comparison_node(index: usize, kind: DiscreteNodeKind) -> Result<DiscreteNode, TlLoweringError> {
    let occurrence = u64::try_from(index).map_err(|_| TlLoweringError::FormulaTooLarge)?;
    Ok(DiscreteNode {
        occurrence_index: occurrence,
        subformula: PreparedSubformulaIdentity::new(occurrence),
        kind,
    })
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct ComparisonPlanKey {
    profile: SemanticProfile,
    registry: ExecutionRegistryIdentity,
    extent: DiscreteExtent,
}

struct CachedComparisonPlan<'graph> {
    key: ComparisonPlanKey,
    plan: PreparedPlan<'graph>,
}

fn comparison_plan<'cache, 'graph>(
    cached: &'cache mut Option<CachedComparisonPlan<'graph>>,
    graph: &'graph ComparisonGraph,
    key: ComparisonPlanKey,
    max_work: u64,
    host: &mut CrossEvaluationHost<'_, '_, '_>,
) -> Result<&'cache PreparedPlan<'graph>, TlLoweringError> {
    if cached.as_ref().is_some_and(|entry| entry.key != key) {
        *cached = None;
    }
    let slot = match cached {
        Some(entry) => return Ok(&entry.plan),
        slot @ None => slot,
    };
    let plan = PreparedPlan::prepare(
        DiscreteGraphInput {
            edition: tl_syntax::formula::discrete::DISCRETE_GRAPH_V1,
            profile: key.profile.as_str(),
            extent: key.extent,
            root: graph.root,
            prepared_formula: PreparedFormulaIdentity::new(1),
            nodes: &graph.nodes,
            atom_slots: &graph.slots,
        },
        key.registry,
        PreparationLimits {
            graph: DiscreteGraphLimits {
                max_nodes: u64::try_from(graph.nodes.len()).unwrap_or(u64::MAX),
                max_atom_slots: u64::try_from(graph.slots.len()).unwrap_or(u64::MAX),
                max_work,
            },
            max_work,
            max_plan_bytes: u64::MAX,
        },
        host,
    )
    .map_err(|error| host.failure("discrete plan", error))?;
    Ok(&slot.insert(CachedComparisonPlan { key, plan }).plan)
}

/// Evaluates all activated positions through one prepared plan and binding.
#[implements("FR-757-AC-2")]
fn shared_verdicts<'graph>(
    stage_graph: impl FnOnce() -> Result<&'graph ComparisonGraph, TlLoweringError>,
    prepared: &mut Option<CachedComparisonPlan<'graph>>,
    values: Vec<Vec<bool>>,
    shape: fsl_eval::temporal::TemporalTrace,
    target: TlTarget,
    anchors: &[u64],
    context: &mut fsl_eval::context::EvalContext<'_>,
) -> std::result::Result<Vec<bool>, TlLoweringError> {
    use tl_mltl::discrete::{
        AdvanceInput, DiscreteEvaluationLimits, DiscreteEvaluationPossibilities as P,
        ExecutionStream,
    };

    let max_work = u64::MAX;
    #[cfg(feature = "test-support")]
    let lasso_copy_started = std::time::Instant::now();
    #[cfg(feature = "test-support")]
    let mut lasso_copies = 0_usize;
    let mut owned_values = values;
    if let fsl_eval::temporal::TemporalTrace::Lasso { prefix, .. } = shape {
        let prefix = usize::try_from(prefix).map_err(|_| TlLoweringError::PrefixTooLong)?;
        let loop_len = owned_values
            .len()
            .checked_sub(prefix)
            .filter(|length| *length > 0)
            .ok_or(TlLoweringError::TraceTooLong)?;
        let required = match anchors.iter().copied().max() {
            Some(position) => usize::try_from(position)
                .map_err(|_| TlLoweringError::TraceTooLong)?
                .checked_add(1)
                .ok_or(TlLoweringError::TraceTooLong)?,
            None => owned_values.len(),
        };
        if required > owned_values.len() {
            let additional = required - owned_values.len();
            reserve_adapter_vec(&mut owned_values, additional)?;
            context
                .bounds()
                .poll()
                .map_err(TlLoweringError::Stopped)?;
            for cursor in owned_values.len()..required {
                let source = prefix
                    .checked_add((cursor - prefix) % loop_len)
                    .ok_or(TlLoweringError::TraceTooLong)?;
                let source_values = owned_values
                    .get(source)
                    .ok_or(TlLoweringError::TraceTooLong)?;
                let mut extended = Vec::new();
                reserve_adapter_vec(&mut extended, source_values.len())?;
                extended.extend_from_slice(source_values);
                owned_values.push(extended);
                #[cfg(feature = "test-support")]
                {
                    lasso_copies = lasso_copies.saturating_add(1);
                }
            }
        }
    }
    #[cfg(feature = "test-support")]
    if std::env::var_os("FSL_TL_PROFILE").is_some() {
        eprintln!(
            "tl-profile lasso_copy_us={} repeated_rows={}",
            lasso_copy_started.elapsed().as_micros(),
            lasso_copies,
        );
    }
    let mut host = CrossEvaluationHost::new(&owned_values, context);
    #[cfg(feature = "test-support")]
    let mut phase_started = std::time::Instant::now();
    // Validate the word before staging the common graph on its first use.
    let graph = stage_graph()?;
    let max_nodes = u64::try_from(graph.nodes.len()).unwrap_or(u64::MAX);
    let profile = match target {
        TlTarget::ClosedTrace => SemanticProfile::ClosedTraceV1,
        TlTarget::OnlinePrefix => SemanticProfile::OnlinePrefixV1,
        TlTarget::OriginCompleteHistory => SemanticProfile::OriginCompleteHistoryV1,
        TlTarget::InfiniteTrace => SemanticProfile::InfiniteTraceV1,
    };

    let last = u64::try_from(owned_values.len().saturating_sub(1))
        .map_err(|_| TlLoweringError::TraceTooLong)?;
    let extent = match target {
        TlTarget::OnlinePrefix | TlTarget::InfiniteTrace => DiscreteExtent::Open { origin: 0 },
        TlTarget::ClosedTrace | TlTarget::OriginCompleteHistory => DiscreteExtent::Closed { last },
    };
    let key = ComparisonPlanKey {
        profile,
        extent,
        registry: ExecutionRegistryIdentity::new(1),
    };
    #[cfg(feature = "test-support")]
    let reused_plan = prepared.as_ref().is_some_and(|entry| entry.key == key);
    let plan = comparison_plan(prepared, graph, key, max_work, &mut host)?;
    #[cfg(feature = "test-support")]
    let prepare_elapsed_us = phase_started.elapsed().as_micros();
    #[cfg(feature = "test-support")]
    {
        host.phase = 1;
        phase_started = std::time::Instant::now();
    }
    let minimum_past_carry = match plan.summary().past_reach {
        tl_mltl::discrete::TemporalReach::Finite(reach) => {
            reach.checked_add(1).ok_or(TlLoweringError::TraceTooLong)?
        }
        tl_mltl::discrete::TemporalReach::Unbounded => u64::try_from(graph.nodes.len())
            .map_err(|_| TlLoweringError::FormulaTooLarge)?
            .checked_add(1)
            .ok_or(TlLoweringError::FormulaTooLarge)?,
    };
    let required_carry = last.checked_add(2).ok_or(TlLoweringError::TraceTooLong)?;
    let property = plan.property();
    let stream = ExecutionStream {
        extent,
        origin: 0,
        cutoff: (target == TlTarget::OnlinePrefix).then_some(last),
        active: true,
    };
    #[cfg(test)]
    if let Some(control) = temporal_program_parity::CONTROL.take() {
        return Ok(temporal_program_parity::evaluate(property, stream, anchors, control, &mut host));
    }
    let mut state = host.start_state(property, stream, required_carry.max(minimum_past_carry))?;
    for (cursor, _) in owned_values.iter().enumerate() {
        let position = u64::try_from(cursor).map_err(|_| TlLoweringError::TraceTooLong)?;
        state
            .advance(
                property,
                AdvanceInput {
                    cursor: position,
                    position,
                    progressed: true,
                    counted_edge: true,
                    active: true,
                    closes_loop: false,
                    loop_start: None,
                },
                &mut host,
            )
            .map_err(|error| host.failure("discrete advance", error))?;
    }
    if let fsl_eval::temporal::TemporalTrace::Lasso { prefix, .. } = shape {
        let loop_start = u64::try_from(prefix).map_err(|_| TlLoweringError::PrefixTooLong)?;
        let cursor = last.checked_add(1).ok_or(TlLoweringError::TraceTooLong)?;
        state
            .advance(
                property,
                AdvanceInput {
                    cursor,
                    position: loop_start,
                    progressed: true,
                    counted_edge: false,
                    active: true,
                    closes_loop: true,
                    loop_start: Some(loop_start),
                },
                &mut host,
            )
            .map_err(|error| host.failure("discrete loop close", error))?;
    }
    #[cfg(feature = "test-support")]
    let state_elapsed_us = phase_started.elapsed().as_micros();
    #[cfg(feature = "test-support")]
    {
        host.phase = 2;
        phase_started = std::time::Instant::now();
    }
    let batch = tl_mltl::discrete::evaluate_all(
        property,
        &state,
        anchors,
        tl_mltl::discrete::DistanceMode::Position,
        DiscreteEvaluationLimits {
            max_diagnostic_polls: max_work,
            max_work,
            max_completions: u64::try_from(anchors.len()).unwrap_or(u64::MAX),
            max_scratch_bytes: u64::MAX,
        },
        &mut host,
    )
    .map_err(|error| host.failure("discrete evaluation", error))?;
    #[cfg(feature = "test-support")]
    let evaluation_elapsed_us = phase_started.elapsed().as_micros();
    #[cfg(feature = "test-support")]
    if std::env::var_os("FSL_TL_PROFILE").is_some() {
        eprintln!(
            "tl-profile prepare_us={} state_us={} evaluation_us={} reused_plan={} bindings_constructed=1 prepare_work_units={} state_work_units={} evaluation_work_units={} prepare_cancel_polls={} state_cancel_polls={} evaluation_cancel_polls={} completed_anchors={} completion_scope=one_per_anchor_on_success tl_fr523_usage=0",
            prepare_elapsed_us,
            state_elapsed_us,
            evaluation_elapsed_us,
            reused_plan,
            host.work_by_phase[0],
            host.work_by_phase[1],
            host.work_by_phase[2],
            host.polls_by_phase[0],
            host.polls_by_phase[1],
            host.polls_by_phase[2],
            batch.completed.len(),
        );
        let mut reused_evaluation_us = Vec::new();
        reused_evaluation_us
            .try_reserve_exact(5)
            .map_err(|_| TlLoweringError::TraceTooLong)?;
        let mut reused_work_units = 0_u64;
        let mut reused_cancel_polls = 0_u64;
        for _ in 0..5 {
            host.work_by_phase[2] = 0;
            host.polls_by_phase[2] = 0;
            let started = std::time::Instant::now();
            let reused = tl_mltl::discrete::evaluate_all(
                property,
                &state,
                anchors,
                tl_mltl::discrete::DistanceMode::Position,
                DiscreteEvaluationLimits {
                    max_diagnostic_polls: max_work,
                    max_work,
                    max_completions: u64::try_from(anchors.len()).unwrap_or(u64::MAX),
                    max_scratch_bytes: u64::MAX,
                },
                &mut host,
            )
            .map_err(|error| host.failure("reused discrete evaluation", error))?;
            let reused_elapsed_us = started.elapsed().as_micros();
            if reused.stopped_at.is_some()
                || reused.completed.len() != batch.completed.len()
                || reused
                    .completed
                    .iter()
                    .zip(&batch.completed)
                    .any(|(warm, cold)| warm.possibilities != cold.possibilities)
            {
                return Err(TlLoweringError::PackageInvariant(
                    "a reused discrete evaluation matches the cold batch".to_owned(),
                ));
            }
            reused_evaluation_us.push(reused_elapsed_us);
            reused_work_units = host.work_by_phase[2];
            reused_cancel_polls = host.polls_by_phase[2];
        }
        reused_evaluation_us.sort_unstable();
        eprintln!(
            "tl-profile reused_evaluation_median_us={} reused_work_units={} reused_cancel_polls={} repeats=5",
            reused_evaluation_us[reused_evaluation_us.len() / 2],
            reused_work_units,
            reused_cancel_polls,
        );
    }
    if let Some((_, _, stop)) = batch.stopped_at {
        use tl_mltl::discrete::{DiscreteEvaluationStop, DiscreteEvaluationStopLimit};
        let (setting, bound) = match stop {
            DiscreteEvaluationStop::Limit(DiscreteEvaluationStopLimit::Work) => {
                (fsl_foundation::Setting::S1WorkUnits, max_work)
            }
            DiscreteEvaluationStop::Limit(DiscreteEvaluationStopLimit::ScratchBytes) => {
                return Err(TlLoweringError::TraceTooLong);
            }
            DiscreteEvaluationStop::Limit(DiscreteEvaluationStopLimit::DiagnosticPolls) => {
                (fsl_foundation::Setting::S1WorkUnits, max_work)
            }
            DiscreteEvaluationStop::Limit(DiscreteEvaluationStopLimit::Completions) => {
                (fsl_foundation::Setting::S1Nodes, max_nodes)
            }
            DiscreteEvaluationStop::Limit(
                DiscreteEvaluationStopLimit::Allocation | DiscreteEvaluationStopLimit::Reach,
            ) => return Err(TlLoweringError::TraceTooLong),
            DiscreteEvaluationStop::Host(_) => {
                return Err(host.failure("discrete evaluation", "host stopped"));
            }
        };
        return Err(TlLoweringError::StageLimit(
            fsl_foundation::diagnostic::LimitExceeded::new(
                setting,
                bound,
                u128::from(bound).saturating_add(1),
            ),
        ));
    }
    if batch.completed.len() != anchors.len() {
        return Err(TlLoweringError::PackageInvariant(
            "discrete batch did not complete all anchors".to_owned(),
        ));
    }
    batch
        .completed
        .into_iter()
        .map(|result| match result.possibilities {
            P::True => Ok(true),
            P::False => Ok(false),
            _ => Err(TlLoweringError::Pending),
        })
        .collect()
}

#[cfg(test)]
mod temporal_program_parity;

fn infinite_interval(
    interval: TemporalInterval,
) -> std::result::Result<DiscreteInterval, TlLoweringError> {
    match interval {
        TemporalInterval::Closed(interval) => Ok(discrete_interval(interval)),
        TemporalInterval::Unbounded(_) => Err(TlLoweringError::StepInterval),
    }
}
