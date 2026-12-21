// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-265: shared derivation of state-clause separating witnesses.

use filament_checked::model::state_clause::CheckedStateClause;
use filament_checked::node::{Connective, ConnectiveOrigin, NodeKind, Visit};
use filament_checked::CheckedNode;
use filament_exact::{Bounds, StorageBudget};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::value::{ClauseEvaluation, StopReport};
use fsl_replay_base::result::SeparatingWitnessRecordExt as _;
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

use fsl_replay_base::proof_result::SettlementBasis;
use fsl_replay_base::result::SeparatingWitnessRecord;

/// FR-265's output for a clause that completed a Boolean: the basis, and
/// the record exactly when the basis is decisive.
#[derive(Debug)]
#[doc(hidden)]
pub struct Derived {
    /// `decisive-counterexample`, `decisive-witness` or `closed-scope`.
    pub(crate) basis: SettlementBasis,
    /// The separating witness record, present exactly when `basis` is
    /// decisive.
    pub(crate) record: Option<SeparatingWitnessRecord>,
}

impl Derived {
    /// Consume the derived basis and its record without exposing construction.
    #[doc(hidden)]
    pub fn into_parts(self) -> (SettlementBasis, Option<SeparatingWitnessRecord>) {
        (self.basis, self.record)
    }
}

/// Why FR-265 derived no witness: an evaluation that broke an invariant
/// of S6a's record, or a route stop met while reading the clause's
/// occurrences. A stop is the route's, carried to the caller unchanged.
#[derive(Debug)]
#[doc(hidden)]
pub enum DerivationError {
    /// A node the walk reaches has no recorded decision or no occurrence.
    Fault(InternalFault),
    /// The route's bounds or cancellation stopped the occurrence read.
    Stopped(filament_exact::Stop),
}

impl From<InternalFault> for DerivationError {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

/// FR-265: walk `clause`'s decision path from its claim root over
/// `evaluation`'s recorded decisions (ADR-031 SW-2): into the body of a
/// `let`, the selected branch of an `if`, the operand of `not`, the operand
/// of `and` or `or` on which evaluation stopped (the first `false` operand
/// of a `false` `and`, the first `true` operand of a `true` `or`, otherwise
/// the right operand), and for `implies` the antecedent when it is `false`,
/// otherwise the consequent. The walk ends at the first node of any other
/// kind, which includes a connective the checker synthesized for a float
/// ordering (it records no decision), and descends the claim's tree, so it
/// visits each node at most once.
/// A walk that ends at a `forall` or `exists` with a stop report settles
/// the decisive basis for the clause's truth and builds the record from
/// that report; any other end settles `closed-scope` with no record. The
/// basis follows the clause's truth, not the polarity at the end of the
/// path (ADR-031 SW-3).
///
/// `Ok(None)` when the evaluation completed no Boolean (FR-266 gives that
/// result basis `unavailable`). It evaluates nothing: the record takes the
/// deciding stop or comparison report, and the receiver path, out of
/// `evaluation`, which keeps its outcome and every other report.
///
/// # Errors
///
/// [`DerivationError::Fault`] when a node the walk reaches has no recorded
/// decision: every such node is on the claim's own level and was evaluated,
/// so S6a recorded it. [`DerivationError::Stopped`] when the route's bounds
/// or cancellation stop the read of the graph's occurrences.
#[doc(hidden)]
#[implements("FR-265-AC-3")]
pub fn derive_separating_witness(
    graph: &SourceCheckedGraph,
    clause: &CheckedStateClause,
    evaluation: &mut ClauseEvaluation,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Derived>, DerivationError> {
    let Some(truth) = evaluation.completed_boolean() else {
        return Ok(None);
    };
    let (end, node) = walk_decision_path(&SourceNodes {
        graph,
        root: clause.body().root(),
        evaluation,
        bounds,
        storage,
    })?;
    Ok(Some(settle(truth, evaluation, end, Some(node.location()))))
}

/// Where the decision path ended: at a stopped quantifier, at an authored
/// comparison with the occurrence keys on the path to it, or anywhere else.
enum PathEnd {
    Stop,
    Comparison(Vec<OccurrenceKey>),
    Closed,
}

/// Settle the basis for `truth` from where the path ended (`at`, the end
/// node's location), moving the deciding report and the receiver path out
/// of `evaluation` into the record.
fn settle(
    truth: bool,
    evaluation: &mut ClauseEvaluation,
    end: PathEnd,
    at: Option<&ExpressionLocation>,
) -> Derived {
    let record = match (end, at) {
        (PathEnd::Stop, Some(at)) => evaluation
            .take_stop(at)
            .map(SeparatingWitnessRecord::from_stop),
        (PathEnd::Comparison(path), Some(at)) if evaluation.receiver_path().is_some() => {
            match (
                evaluation.take_comparison(at),
                evaluation.take_receiver_path(),
            ) {
                (Some(report), Some(root)) => {
                    Some(SeparatingWitnessRecord::from_comparison(report, path, root))
                }
                _ => None,
            }
        }
        _ => None,
    };
    match record {
        Some(record) => Derived {
            basis: SettlementBasis::decisive(truth),
            record: Some(record),
        },
        None => closed_scope(),
    }
}

/// What the decision path does at one node, the same for a node of a checked
/// source graph and of an admitted package projection.
enum PathStep<N> {
    /// The path continues into `N` without a recorded decision: a `let`'s
    /// body or the operand of `not`.
    Next(N),
    /// The path continues into one of two nodes the node's recorded decision
    /// picks: `if_true` when it is `true`.
    Choose { if_true: N, if_false: N },
    /// A connective the checker synthesized: it records no decision.
    Synthesized,
    /// A `forall` or `exists`, where a stop report settles the witness.
    Quantifier,
    /// Any other node: an authored comparison ends the path here.
    Other,
}

/// The reads the decision-path walk makes of a clause's nodes. A checked
/// source graph and an admitted package projection each give them, and
/// [`walk_decision_path`] is the one walk over either.
trait DecisionNodes {
    /// A handle on one node.
    type Node: Copy;

    /// The clause body's root.
    fn root(&self) -> Self::Node;

    /// The path step at `node`; `None` when the node does not read.
    fn step(&self, node: Self::Node) -> Option<PathStep<Self::Node>>;

    /// The decision S6a recorded at `node`.
    fn decision(&self, node: Self::Node) -> Result<bool, InternalFault>;

    /// Whether the quantifier at `node` has a stop report.
    fn stopped(&self, node: Self::Node) -> bool;

    /// Whether S6a retained a comparison at `node`.
    fn compared(&self, node: Self::Node) -> bool;

    /// The occurrence `node` was admitted under.
    fn occurrence(&self, node: Self::Node) -> Result<OccurrenceKey, DerivationError>;
}

/// The step an authored connective takes: the operand evaluation stopped on
/// when its left operand decided `true` (`if_true`) or `false`.
fn connective_step<N>(connective: Connective, left: N, right: N) -> PathStep<N> {
    match connective {
        Connective::And | Connective::Implies => PathStep::Choose {
            if_true: right,
            if_false: left,
        },
        Connective::Or => PathStep::Choose {
            if_true: left,
            if_false: right,
        },
    }
}

/// Walk the decision path; the end and the node it ended at.
fn walk_decision_path<W: DecisionNodes>(nodes: &W) -> Result<(PathEnd, W::Node), DerivationError> {
    let mut node = nodes.root();
    let mut path = Vec::new();
    loop {
        let step = nodes
            .step(node)
            .ok_or_else(|| InternalFault::new("witness", "decision-path-node-has-child"))?;
        let next = match step {
            PathStep::Next(next) => next,
            PathStep::Choose { if_true, if_false } => {
                if nodes.decision(node)? {
                    if_true
                } else {
                    if_false
                }
            }
            PathStep::Synthesized => return Ok((PathEnd::Closed, node)),
            PathStep::Quantifier if nodes.stopped(node) => return Ok((PathEnd::Stop, node)),
            PathStep::Quantifier => return Ok((PathEnd::Closed, node)),
            PathStep::Other => {
                if !nodes.compared(node) {
                    return Ok((PathEnd::Closed, node));
                }
                path.push(nodes.occurrence(node)?);
                return Ok((PathEnd::Comparison(path), node));
            }
        };
        path.push(nodes.occurrence(node)?);
        node = next;
    }
}

/// A checked source graph's clause body.
struct SourceNodes<'g, 'e> {
    graph: &'g SourceCheckedGraph,
    root: CheckedNode<'g>,
    evaluation: &'e ClauseEvaluation,
    bounds: &'e Bounds,
    storage: &'e StorageBudget,
}

impl<'g> DecisionNodes for SourceNodes<'g, '_> {
    type Node = CheckedNode<'g>;

    fn root(&self) -> Self::Node {
        self.root
    }

    fn step(&self, node: Self::Node) -> Option<PathStep<Self::Node>> {
        Some(match node.kind() {
            NodeKind::Let { body, .. } => PathStep::Next(node.at(*body)),
            NodeKind::If {
                then, otherwise, ..
            } => PathStep::Choose {
                if_true: node.at(*then),
                if_false: node.at(*otherwise),
            },
            NodeKind::Not(operand) => PathStep::Next(node.at(*operand)),
            NodeKind::Connective(_, ConnectiveOrigin::Synthesized, _, _) => PathStep::Synthesized,
            NodeKind::Connective(connective, ConnectiveOrigin::Authored, left, right) => {
                connective_step(*connective, node.at(*left), node.at(*right))
            }
            NodeKind::Query {
                visit: Visit::Forall | Visit::Exists,
                ..
            } => PathStep::Quantifier,
            _ => PathStep::Other,
        })
    }

    fn decision(&self, node: Self::Node) -> Result<bool, InternalFault> {
        recorded_decision(self.evaluation, node)
    }

    fn stopped(&self, node: Self::Node) -> bool {
        self.evaluation.stop(node.location()).is_some()
    }

    fn compared(&self, node: Self::Node) -> bool {
        self.evaluation.comparison(node.location()).is_some()
    }

    fn occurrence(&self, node: Self::Node) -> Result<OccurrenceKey, DerivationError> {
        occurrence_at(self.graph, node.location(), self.bounds, self.storage)
            .map_err(DerivationError::Stopped)?
            .ok_or_else(|| {
                DerivationError::Fault(InternalFault::new(
                    "witness",
                    "decision-path-node-has-occurrence",
                ))
            })
    }
}

/// An admitted package projection's clause body.
struct ProjectionNodes<'p, 'e> {
    projection: &'p fsl_package::ReaderProtocolProjection,
    evaluation: &'e ClauseEvaluation,
}

impl DecisionNodes for ProjectionNodes<'_, '_> {
    type Node = usize;

    fn root(&self) -> Self::Node {
        self.projection.root()
    }

    fn step(&self, node: Self::Node) -> Option<PathStep<Self::Node>> {
        Some(match self.projection.kind(node)? {
            NodeKind::Let { body, .. } => PathStep::Next(*body),
            NodeKind::If {
                then, otherwise, ..
            } => PathStep::Choose {
                if_true: *then,
                if_false: *otherwise,
            },
            NodeKind::Not(operand) => PathStep::Next(*operand),
            NodeKind::Connective(_, ConnectiveOrigin::Synthesized, _, _) => PathStep::Synthesized,
            NodeKind::Connective(connective, ConnectiveOrigin::Authored, left, right) => {
                connective_step(*connective, *left, *right)
            }
            NodeKind::Query {
                visit: Visit::Forall | Visit::Exists,
                ..
            } => PathStep::Quantifier,
            _ => PathStep::Other,
        })
    }

    fn decision(&self, node: Self::Node) -> Result<bool, InternalFault> {
        if let Some(location) = self.projection.location(node) {
            self.evaluation.decision(location)
        } else {
            self.projection
                .runtime_position(node)
                .and_then(|position| self.evaluation.runtime_decision(position))
        }
        .ok_or_else(|| InternalFault::new("witness", "decision-path-node-recorded"))
    }

    fn stopped(&self, node: Self::Node) -> bool {
        self.projection
            .location(node)
            .and_then(|location| self.evaluation.stop(location))
            .is_some()
    }

    fn compared(&self, node: Self::Node) -> bool {
        self.projection
            .location(node)
            .and_then(|location| self.evaluation.comparison(location))
            .is_some()
    }

    fn occurrence(&self, node: Self::Node) -> Result<OccurrenceKey, DerivationError> {
        self.projection.occurrence(node).cloned().ok_or_else(|| {
            DerivationError::Fault(InternalFault::new(
                "witness",
                "decision-path-node-has-occurrence",
            ))
        })
    }
}

/// FR-1039, FR-265: [`derive_separating_witness`] over a state clause the
/// package carries, walked through the clause's admitted projection with the
/// same decision rules (ADR-031 SW-2) and the occurrence each walked node was
/// admitted under.
///
/// # Errors
///
/// [`DerivationError::Fault`] when a node the walk reaches has no recorded
/// decision or no admitted occurrence.
#[implements("FR-265-AC-3", "FR-1039-AC-14")]
#[doc(hidden)]
pub fn derive_package_separating_witness(
    projection: &fsl_package::ReaderProtocolProjection,
    evaluation: &mut ClauseEvaluation,
) -> Result<Option<Derived>, DerivationError> {
    let Some(truth) = evaluation.completed_boolean() else {
        return Ok(None);
    };
    let (end, node) = walk_decision_path(&ProjectionNodes {
        projection,
        evaluation,
    })?;
    Ok(Some(settle(
        truth,
        evaluation,
        end,
        projection.location(node),
    )))
}

fn recorded_decision(
    evaluation: &ClauseEvaluation,
    node: CheckedNode<'_>,
) -> Result<bool, InternalFault> {
    evaluation
        .decision(node.location())
        .ok_or_else(|| InternalFault::new("witness", "decision-path-node-recorded"))
}

#[ix_trace_rs::string_edge]
fn occurrence_at(
    graph: &SourceCheckedGraph,
    location: &ExpressionLocation,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<OccurrenceKey>, filament_exact::Stop> {
    Ok(graph
        .occurrences(bounds, storage)?
        .find(|(_, origin, at)| *at == location && origin.role().as_str() == "expression")
        .map(|(key, origin, _)| OccurrenceKey::new(key, origin)))
}

/// FR-265's decision-path walk from `root` over `evaluation`'s recorded
/// decisions (ADR-031 SW-2), shared by a state clause's claim and a temporal
/// `holds` atom's condition (FR-283 `decisive`): the stop report of the
/// `forall` or `exists` the walk ends at, or `None` when it ends at any
/// other node or at a quantifier that did not stop.
///
/// # Errors
///
/// An `InternalFault` when a node the walk reaches has no recorded decision.
#[doc(hidden)]
#[implements("FR-265-AC-3")]
pub fn decisive_stop<'e>(
    root: CheckedNode<'_>,
    evaluation: &'e ClauseEvaluation,
) -> Result<Option<&'e StopReport>, InternalFault> {
    Ok(decisive_stop_at(root, evaluation)?.and_then(|at| evaluation.stop(at)))
}

/// The location of the quantifier [`decisive_stop`]'s walk ends at, or `None`
/// when it ends at any other node: a caller that owns the evaluation moves
/// the report out with [`ClauseEvaluation::take_stop`] instead of copying it.
///
/// # Errors
///
/// An `InternalFault` when a node the walk reaches has no recorded decision.
#[doc(hidden)]
#[implements("FR-265-AC-3")]
pub fn decisive_stop_at<'r>(
    root: CheckedNode<'r>,
    evaluation: &ClauseEvaluation,
) -> Result<Option<&'r ExpressionLocation>, InternalFault> {
    let decision = |node: CheckedNode<'_>| {
        evaluation
            .decision(node.location())
            .ok_or_else(|| InternalFault::new("witness", "decision-path-node-recorded"))
    };
    let mut node = root;
    loop {
        match decisive_step(node.kind(), || decision(node))? {
            DecisiveStep::Child(next) => node = node.at(*next),
            DecisiveStep::Quantifier => return Ok(Some(node.location())),
            DecisiveStep::End => return Ok(None),
        }
    }
}

/// The same decision walk over the admitted evaluator projection. Runtime
/// decisions use actual operand positions; quantifier stops retain their
/// admitted source locations.
#[implements("FR-531-AC-71", "FR-265-AC-3")]
#[doc(hidden)]
pub fn decisive_package_stop<'e>(
    projection: &fsl_package::ReaderProtocolProjection,
    evaluation: &'e ClauseEvaluation,
) -> Result<Option<&'e StopReport>, InternalFault> {
    Ok(decisive_package_stop_at(projection, evaluation)?.and_then(|at| evaluation.stop(at)))
}

/// The admitted location of the quantifier [`decisive_package_stop`]'s walk
/// ends at, or `None` when it ends at any other node: a caller that owns the
/// evaluation moves the report out with [`ClauseEvaluation::take_stop`].
///
/// # Errors
///
/// An `InternalFault` when a node the walk reaches has no recorded decision
/// or the quantifier has no admitted location.
#[implements("FR-531-AC-71", "FR-265-AC-3")]
#[doc(hidden)]
pub fn decisive_package_stop_at<'p>(
    projection: &'p fsl_package::ReaderProtocolProjection,
    evaluation: &ClauseEvaluation,
) -> Result<Option<&'p ExpressionLocation>, InternalFault> {
    let fault = || InternalFault::new("witness", "decision-path-node-recorded");
    let mut node = projection.root();
    loop {
        let kind = projection.kind(node).ok_or_else(fault)?;
        match decisive_step(kind, || {
            if let Some(location) = projection.location(node) {
                evaluation.decision(location).ok_or_else(fault)
            } else {
                let position = projection.runtime_position(node).ok_or_else(fault)?;
                evaluation.runtime_decision(position).ok_or_else(fault)
            }
        })? {
            DecisiveStep::Child(next) => node = *next,
            DecisiveStep::Quantifier => {
                return projection.location(node).ok_or_else(fault).map(Some);
            }
            DecisiveStep::End => return Ok(None),
        }
    }
}

enum DecisiveStep<'a, N> {
    Child(&'a N),
    Quantifier,
    End,
}

fn decisive_step<N, L>(
    kind: &NodeKind<N, L>,
    decision: impl FnOnce() -> Result<bool, InternalFault>,
) -> Result<DecisiveStep<'_, N>, InternalFault> {
    let next = match kind {
        NodeKind::Let { body, .. } => body,
        NodeKind::If {
            then, otherwise, ..
        } => {
            if decision()? {
                then
            } else {
                otherwise
            }
        }
        NodeKind::Not(operand) => operand,
        // A connective the checker synthesized (a float ordering's
        // composition) records no decision: the path ends there.
        NodeKind::Connective(_, ConnectiveOrigin::Synthesized, _, _) => {
            return Ok(DecisiveStep::End)
        }
        NodeKind::Connective(connective, ConnectiveOrigin::Authored, left, right) => {
            let left_value = decision()?;
            let stopped_on_left = match connective {
                Connective::And | Connective::Implies => !left_value,
                Connective::Or => left_value,
            };
            if stopped_on_left {
                left
            } else {
                right
            }
        }
        NodeKind::Query {
            visit: Visit::Forall | Visit::Exists,
            ..
        } => return Ok(DecisiveStep::Quantifier),
        // ADR-031 SW-2: "The path ends at the first node of any other
        // kind" -- the rule itself is the catch-all, so a node kind
        // added later ends the walk too.
        _ => return Ok(DecisiveStep::End),
    };
    Ok(DecisiveStep::Child(next))
}

fn closed_scope() -> Derived {
    Derived {
        basis: SettlementBasis::ClosedScope,
        record: None,
    }
}
