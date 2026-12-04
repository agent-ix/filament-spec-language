// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-020 RC-1 and FSpec FR-379: the failure a refinement counterexample
//! names, and the verdict of one step check (FR-141).

use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::protocol::{ProtocolFairness, ProtocolTransition};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::Value as JsonValue;

use crate::model_check::counterexample::UndefinedEvaluation;
use crate::model_check::limits::ReachedLimit;
use crate::proof_result::InconclusiveCause;
use crate::refinement::map::{MappingRowRef, MappingUndetermined};
use crate::refinement::protocol_system::ProtocolCandidate;

/// The first check that rejected an abstract transition identity (RS-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StepRejection {
    /// The named effective precondition is false at the pre-state.
    Precondition {
        /// The first false clause, by ascending name.
        clause: String,
    },
    /// The frame decision refuses the pair of states.
    Frame {
        /// The refusal's catalog code.
        code: CatalogCode,
    },
    /// No result makes the effective postcondition true.
    Postcondition,
}

/// A refinement counterexample's failure (ADR-020 RC-1).
///
/// The first five are safety failures, a finite prefix ending at the failing
/// step; `Divergence` and `AbstractUnfair` are liveness failures, a lasso
/// that is fair under `F_C` (FR-143).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RefinementFailure {
    /// RS-2: the concrete initial state maps to no abstract initial state.
    InitialNotAbstract {
        /// The index of the initial state in the concrete subject's list.
        initial: usize,
    },
    /// RS-3: a `stutter` step changed the mapped state.
    StutterChanged {
        /// The position of the step's post-state.
        position: u64,
    },
    /// RS-4: the abstract transition identity the step row names was
    /// rejected.
    AbstractStepRejected {
        /// The position of the step's post-state.
        position: u64,
        /// The first rejected identity in canonical order.
        transition: ModelTransition,
        /// The first check that rejected it.
        cause: StepRejection,
    },
    /// RS-5: no stutter and no abstract transition matches the step, or the
    /// candidate set after it is empty.
    NoAbstractMatch {
        /// The position of the step's post-state.
        position: u64,
    },
    /// FR-900: no auxiliary-clock valuation satisfies the mapped
    /// abstract operation's guard.
    AbstractClockGuard {
        /// The position of the concrete step's post-state.
        position: u64,
        /// The abstract operation whose clock guard is false.
        operation: String,
    },
    /// FR-900: the mapped abstract state leaves a time invariant during a
    /// concrete delay.
    AbstractTimeInvariant {
        /// The concrete step whose delay crosses the invariant boundary.
        position: u64,
        /// The abstract model whose mapped state violates the invariant.
        model: String,
    },
    /// A mapping row or step-row argument evaluated undefined (RE-5;
    /// FSpec FR-379's seventh kind).
    Undefined {
        /// The position of the step's post-state; 0 for an initial state.
        position: u64,
        /// The row.
        row: MappingRowRef,
    },
    /// A contract conjunction of the concrete or the abstract model has no
    /// value at a reachable state (ADR-018 UE-6, ADR-020 RE-5): the
    /// refinement is refuted, not undecided.
    UndefinedContract {
        /// The position of the state whose conjunction has no value, or of
        /// the step's post-state when the abstract guard is the one.
        position: u64,
        /// The `pre` or `post` clause's name.
        clause: String,
    },
    /// RS-7: an `F_A` constraint is enabled at every mapped state of a lasso
    /// whose loop has only `stutter` steps, the concrete terminal stutter
    /// included, and no step of it takes the constraint.
    Divergence {
        /// The violated constraint of `F_A`, absent for protocol
        /// observable-divergence checks that are independent of fairness.
        constraint: Option<FairnessConstraint>,
        /// The visible abstract protocol step class enabled throughout an
        /// observable-divergence loop, when this is a protocol failure.
        protocol_class: Option<String>,
    },
    /// An `F_A` constraint is enabled at every mapped state of a lasso whose
    /// loop takes abstract steps, and no step of it takes the constraint.
    AbstractUnfair {
        /// The violated constraint of `F_A`.
        constraint: FairnessConstraint,
    },
    /// The hidden candidate graph has no run satisfying this abstract
    /// fairness constraint along the concrete lasso (FR-899).
    HiddenUnfair {
        /// The first violated constraint of `F_A` in source order.
        constraint: FairnessConstraint,
    },
    /// FR-379: a concrete protocol refinement refuses a label that every
    /// stable abstract candidate enables.
    RefusalNotPermitted {
        /// The position of the state, equal to the concrete prefix length.
        position: u64,
        /// The canonical visible label refused by the concrete state.
        label: ObservationLabel,
    },
    /// FR-379: concrete and abstract terminal success disagree.
    TerminalSuccessMismatch {
        /// The position of the state, equal to the concrete prefix length.
        position: u64,
        /// Which side alone marks terminal success.
        direction: TerminalSuccessDirection,
    },
}

/// FR-379's full observation label for protocol refinement refusal checks.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ObservationLabel {
    /// The alias-free FR-432 spelling of the protocol step class.
    pub step: String,
    /// The complete binder record in effective field order.
    pub binder: Vec<ObservationField>,
}

/// One field/value entry in an [`ObservationLabel`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ObservationField {
    /// The checked field name.
    pub field: String,
    /// The full typed value in FR-181's canonical representation.
    pub value: JsonValue,
}

/// Which side alone has terminal success at a product state.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TerminalSuccessDirection {
    /// The concrete model is terminal success; no abstract candidate is.
    ConcreteOnly,
    /// Every abstract candidate is terminal success; concrete is not.
    AbstractOnly,
}

impl RefinementFailure {
    /// The position the failure is at: 0 for a failed initial state, and
    /// `None` for a liveness failure, which is a lasso and no one position.
    pub fn position(&self) -> Option<u64> {
        match self {
            Self::InitialNotAbstract { .. } => Some(0),
            Self::StutterChanged { position }
            | Self::AbstractStepRejected { position, .. }
            | Self::NoAbstractMatch { position }
            | Self::AbstractClockGuard { position, .. }
            | Self::AbstractTimeInvariant { position, .. }
            | Self::Undefined { position, .. }
            | Self::UndefinedContract { position, .. }
            | Self::RefusalNotPermitted { position, .. }
            | Self::TerminalSuccessMismatch { position, .. } => Some(*position),
            Self::Divergence { .. } | Self::AbstractUnfair { .. } | Self::HiddenUnfair { .. } => {
                None
            }
        }
    }
}

/// Which abstract steps a passing concrete step took (FR-141 `Taken`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Taken {
    /// The `stutter` rule admitted it (an initial state takes no step and
    /// reads the same).
    Stutter,
    /// Every accepted abstract transition identity, in canonical order.
    Abstract(Vec<ModelTransition>),
    /// Accepted abstract steps paired with their source and target candidate
    /// states. `transition: None` is a candidate-local stutter.
    CandidateSteps(Vec<CandidateStep>),
    /// Abstract protocol transitions accepted by FR-148.
    Protocol(Vec<ProtocolTransition>),
    /// Candidate-specific protocol paths, including internal closure steps.
    /// `candidates[n]` is the state reached by `transitions[n]`.
    ProtocolTraces(Vec<ProtocolTrace>),
    /// Candidate-specific protocol paths stored as shared predecessor chains.
    /// This keeps closure storage proportional to reached states and edges,
    /// rather than the sum of all path lengths.
    ProtocolPathRefs(Vec<ProtocolPathRef>),
    /// A zone certificate edge on which `check_step` fails at every point of
    /// the source zone and whose post-state is a time-locked entry node
    /// (FR-244-AC-8); `check_step` itself never returns it.
    Failing,
}

/// One abstract transition (or stutter) between hidden-field candidates.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CandidateStep {
    /// Index of this candidate in the source position's canonical order.
    /// This distinguishes two clock blocks with the same discrete state key.
    pub pre_candidate: usize,
    /// Canonical state-key bytes of the candidate before the concrete step.
    pub pre_state: Vec<u8>,
    /// The abstract transition taken, or `None` for stutter.
    pub transition: Option<ModelTransition>,
    /// Canonical state-key bytes of the candidate after the concrete step.
    pub post_state: Vec<u8>,
    /// Candidate ordinal in the canonical post-state set before timed block
    /// expansion. The timed checker may remap this after proving clock blocks
    /// exactly equivalent.
    pub post_candidate: usize,
}

/// One admitted path through an abstract protocol candidate graph.
#[derive(Clone, Debug)]
pub struct ProtocolTrace {
    /// The candidate before the first transition.
    pub start: ProtocolCandidate,
    /// Canonical identity of the starting candidate.
    pub start_key: Vec<u8>,
    /// The transitions taken from `start`.
    pub transitions: Vec<ProtocolTransition>,
    /// The candidate after each matching transition.
    pub candidates: Vec<ProtocolCandidate>,
    /// Canonical identity of each reached candidate.
    pub candidate_keys: Vec<Vec<u8>>,
}

/// A protocol path represented by a shared predecessor chain.
#[derive(Clone, Debug)]
pub struct ProtocolPathRef {
    /// The visible prefix before the internal closure begins.
    pub seed: std::sync::Arc<ProtocolTrace>,
    /// The final shared closure node, absent when the seed itself is the path.
    pub tail: Option<std::sync::Arc<ProtocolPathNode>>,
}

/// One transition and destination in a shared protocol path chain.
#[derive(Clone)]
pub struct ProtocolPathNode {
    /// The preceding path node.
    pub previous: Option<std::sync::Arc<ProtocolPathNode>>,
    /// The transition taken to reach `candidate`.
    pub transition: std::sync::Arc<ProtocolTransition>,
    /// The destination candidate.
    pub candidate: std::sync::Arc<ProtocolCandidate>,
    /// Canonical identity of the destination candidate.
    pub candidate_key: Vec<u8>,
}

impl std::fmt::Debug for ProtocolPathNode {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
        enum Node<'a> {
            Path(&'a ProtocolPathNode),
            Previous(Option<&'a ProtocolPathNode>),
        }
        debug_tree(f, Node::Path(self), |node| match node {
            Node::Path(path) => DebugNode::record(
                "ProtocolPathNode",
                [
                    (
                        "previous",
                        DebugField::Node(Node::Previous(path.previous.as_deref())),
                    ),
                    ("transition", DebugField::Value(path.transition.as_ref())),
                    ("candidate", DebugField::Value(path.candidate.as_ref())),
                    ("candidate_key", DebugField::Value(&path.candidate_key)),
                ],
            ),
            Node::Previous(Some(path)) => {
                DebugNode::tuple("Some", [DebugField::Node(Node::Path(path))])
            }
            Node::Previous(None) => DebugNode::unit("None"),
        })
    }
}

#[cfg(test)]
mod owned_operation_tests;

impl Drop for ProtocolPathNode {
    /// A closure path is a chain of `previous` links, as long as the path.
    /// Each link this node solely owns is unwrapped and emptied of its own
    /// `previous` from a loop; a link another path still shares stops the
    /// walk, since its other owner drops it later.
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_previous_chain(self.previous.take(), |node| node.previous.take());
    }
}

/// Drop the chain starting at `first` without recursion: `previous_of` takes
/// the next link out of a node the walk uniquely owns.
fn drop_previous_chain<N>(
    first: Option<std::sync::Arc<N>>,
    previous_of: impl Fn(&mut N) -> Option<std::sync::Arc<N>>,
) {
    let mut next = first;
    while let Some(link) = next {
        match std::sync::Arc::try_unwrap(link) {
            Ok(mut node) => next = previous_of(&mut node),
            Err(_shared) => break,
        }
    }
}

#[cfg(test)]
mod deep_chain_tests {
    use super::drop_previous_chain;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    /// The shape of a path node, without its protocol payload.
    struct Link {
        previous: Option<Arc<Link>>,
    }

    impl Drop for Link {
        fn drop(&mut self) {
            drop_previous_chain(self.previous.take(), |link| link.previous.take());
        }
    }

    /// FR-356-AC-8: a 100,000-link chain drops on a 512 KiB stack, and a
    /// link a second owner shares survives with its own chain.
    #[trace("FR-356-AC-8")]
    #[test]
    fn a_deep_shared_predecessor_chain_drops_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut tail = None;
                for _ in 0..100_000 {
                    tail = Some(Arc::new(Link { previous: tail }));
                }
                let kept = tail
                    .as_ref()
                    .and_then(|link| link.previous.clone())
                    .expect("two links");
                drop(tail);
                assert_eq!(Arc::strong_count(&kept), 1);
                let mut depth = 0_u32;
                let mut at = kept.previous.as_ref();
                while let Some(link) = at {
                    depth += 1;
                    at = link.previous.as_ref();
                }
                assert_eq!(depth, 99_998);
                drop(kept);
            })
            .expect("the thread starts")
            .join()
            .expect("the drop does not overflow the stack");
    }
}

impl ProtocolPathRef {
    /// The first transition in this path, whether it is in the visible seed
    /// or the shared internal closure.
    pub fn first_transition(&self) -> Option<&ProtocolTransition> {
        self.seed.transitions.first().or_else(|| {
            let mut first = self.tail.as_deref()?;
            while let Some(previous) = first.previous.as_deref() {
                first = previous;
            }
            Some(first.transition.as_ref())
        })
    }

    /// Materialize this path for a consumer that needs a single full witness.
    pub fn to_trace(&self) -> ProtocolTrace {
        let mut chain = Vec::new();
        let mut current = self.tail.as_deref();
        while let Some(node) = current {
            chain.push(node);
            current = node.previous.as_deref();
        }
        let mut trace = self.seed.as_ref().clone();
        for node in chain.into_iter().rev() {
            trace.transitions.push(node.transition.as_ref().clone());
            trace.candidates.push(node.candidate.as_ref().clone());
            trace.candidate_keys.push(node.candidate_key.clone());
        }
        trace
    }

    /// The endpoint candidate for this path.
    pub fn endpoint(&self) -> &ProtocolCandidate {
        self.tail.as_deref().map_or_else(
            || self.seed.candidates.last().unwrap_or(&self.seed.start),
            |node| node.candidate.as_ref(),
        )
    }

    /// The canonical identity of the endpoint candidate.
    pub fn endpoint_key(&self) -> &[u8] {
        self.tail.as_deref().map_or_else(
            || {
                self.seed
                    .candidate_keys
                    .last()
                    .map_or(self.seed.start_key.as_slice(), Vec::as_slice)
            },
            |node| node.candidate_key.as_slice(),
        )
    }
}

impl PartialEq for ProtocolPathRef {
    fn eq(&self, other: &Self) -> bool {
        self.to_trace() == other.to_trace()
    }
}

impl Eq for ProtocolPathRef {}

impl PartialEq for ProtocolTrace {
    fn eq(&self, other: &Self) -> bool {
        self.start_key == other.start_key
            && self.transitions == other.transitions
            && self.candidate_keys == other.candidate_keys
    }
}

impl Eq for ProtocolTrace {}

/// Why a step check is undetermined (ADR-020 RE-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Undetermined {
    /// A mapping row or step-row argument was refused or incomplete.
    Mapping(Box<MappingUndetermined>),
    /// A contract conjunction of the abstract model could not be decided.
    UndecidedSuccessor,
    /// FR-148 could not establish its environment-assumption relation.
    ProtocolAssumptionNotEstablished(Box<ProtocolAssumptionWitness>),
}

impl Undetermined {
    /// The cause the item settles `inconclusive` with.
    pub fn cause(&self) -> InconclusiveCause {
        match self {
            Self::Mapping(_) => InconclusiveCause::MappingUndetermined,
            Self::UndecidedSuccessor => InconclusiveCause::UndecidedSuccessor,
            Self::ProtocolAssumptionNotEstablished(witness) => {
                InconclusiveCause::ProtocolAssumptionNotEstablished((**witness).clone())
            }
        }
    }
}

/// FR-148's typed reason for an assumption relation that cannot be established.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProtocolAssumptionReason {
    /// A paired lasso satisfies the specification assumptions and violates
    /// an implementation assumption.
    Strengthened,
    /// An identified source fairness predicate is undetermined at a reachable
    /// paired state, and no violating lasso is available.
    RelationUndetermined,
}

/// Which admitted system owns one environment assumption.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AssumptionSide {
    /// Concrete implementation assumptions (`assume`).
    Implementation,
    /// Abstract protocol assumptions.
    Specification,
}

/// The source of one typed environment assumption.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AssumptionOrigin {
    /// An authored checked fairness constraint.
    Authored,
    /// Derived protocol scheduler fairness.
    Scheduler,
    /// Derived protocol memory fairness.
    Memory,
}

/// One assumption's checked target and optional selected member identity.
/// The canonical bytes preserve the source identity without replacing it with
/// a display name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AssumptionIdentity {
    /// Which side owns the assumption.
    pub side: AssumptionSide,
    /// How the source supplied it.
    pub origin: AssumptionOrigin,
    /// Weak or strong fairness.
    pub kind: FairnessKind,
    /// Whole-class or each-member fairness.
    pub granularity: FairnessGranularity,
    /// The exact source-checked target and fairness identity.
    pub target: AssumptionTarget,
    /// The selected application or thread identity for an `each` member.
    pub selected: Option<AssumptionSelectedMember>,
}

/// The typed checked declaration that owns an assumption.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AssumptionTarget {
    /// An authored concrete `assume` row.
    Model(FairnessConstraint),
    /// An authored or derived protocol fairness member.
    Protocol(ProtocolFairness),
    /// An authored operation-fairness row on a directly required temporal
    /// clause. The key and checked row retain the clause and operation
    /// identity that supplied the protocol-side assumption.
    RequiredTemporal {
        /// The required temporal clause's emitted node identity.
        clause: filament_exact::NodeKey,
        /// The clause's checked operation fairness row.
        constraint: FairnessConstraint,
        /// The corresponding operation class over protocol transitions.
        fairness: ProtocolFairness,
    },
}

/// The class of a protocol transition under one fairness member: the member's
/// one `whole` class, or the `each` class of one application or one thread
/// (ADR-027 PA-1). The checker derives it itself.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ProtocolClassKey {
    /// The member's `whole` class.
    Whole,
    /// The `each` class of one FR-120 application.
    Application(ModelTransition),
    /// The `each` class of one thread.
    Thread(fsl_eval::simulation::protocol::ThreadPath),
}

/// A selected class identity for an `each` fairness member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AssumptionSelectedMember {
    /// A concrete operation application identity.
    Model(ModelTransition),
    /// A protocol application or thread identity.
    Protocol(ProtocolClassKey),
}

/// One edge of a paired implementation/protocol path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PairedAssumptionStep {
    /// The concrete model transition, or `None` for its terminal stutter.
    pub concrete: Option<ModelTransition>,
    /// The concrete post-state's canonical key.
    pub concrete_post: fsl_eval::simulation::StateKey,
    /// The protocol transition's canonical identity, or `None` for an
    /// internal concrete step.
    pub protocol: Option<Vec<u8>>,
    /// The protocol post-state's canonical state key.
    pub protocol_post: Vec<u8>,
}

/// Paired path evidence for FR-148's assumption relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PairedAssumptionPath {
    /// The concrete initial-state key.
    pub concrete_initial: fsl_eval::simulation::StateKey,
    /// The protocol initial-state key.
    pub protocol_initial: Vec<u8>,
    /// Steps after the initial states.
    pub steps: Vec<PairedAssumptionStep>,
    /// The loop entry for a strengthened-assumption lasso, absent for finite
    /// relation-undetermined prefixes.
    pub loop_entry: Option<usize>,
}

/// The typed product outcome when assumption weakening is not established.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolAssumptionWitness {
    /// Why the relation was not established.
    pub reason: ProtocolAssumptionReason,
    /// Exact source assumptions involved in the decision.
    pub identities: Vec<AssumptionIdentity>,
    /// The paired path or lasso that establishes the outcome.
    pub path: PairedAssumptionPath,
    /// Canonical checked predicate locus for relation-undetermined, if any.
    pub undecided_locus: Option<String>,
}

/// What `check_step` returns: the verdict and the number of abstract
/// transition identities it judged or expanded, which FR-142 adds to the
/// run's `max_transitions`.
#[derive(Clone, Debug)]
pub struct StepResult {
    /// The verdict.
    pub verdict: StepVerdict,
    /// The abstract transitions judged or expanded.
    pub abstract_successors: u64,
}

/// What deciding one concrete initial state or step gave (FR-141).
#[derive(Clone, Debug)]
pub enum StepVerdict {
    /// Original physical native construction failure, with its requested
    /// bytes and no configured limit or refinement verdict.
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// The initial state or step is an abstract one.
    Passes {
        /// The position after it.
        post: Box<crate::refinement::RefinementPosition>,
        /// Which abstract steps it took.
        taken: Box<Taken>,
    },
    /// The refinement does not hold at it.
    Fails(Box<RefinementFailure>),
    /// A mapping row or step-row argument evaluated undefined: the
    /// refinement is refuted here (ADR-020 RE-5).
    Undefined(Box<UndefinedEvaluation>),
    /// The check could not decide.
    Undetermined(Undetermined),
    /// A protocol transition's checked contract was undetermined while
    /// closing an admitted protocol step; retain the candidate-specific
    /// trace so the product can build a paired relation witness.
    ProtocolContractUndetermined {
        /// The candidate whose successor contract could not be evaluated.
        candidate: Box<ProtocolCandidate>,
        /// The operation transition whose checked contract was undetermined.
        transition: ModelTransition,
        /// The exact checked contract clause that was undefined.
        clause: String,
        /// The candidate-specific path from the product's protocol candidate.
        trace: Box<ProtocolTrace>,
    },
    /// A run budget stopped the check: the evaluation meter, the candidate
    /// bound, or a result domain too large to order. It is no fault of FSL
    /// and no verdict; the run stops (FR-142).
    Stopped(ReachedLimit),
    /// An internal fault of the evaluator, or of the calling engine code
    /// that passed a system that is not the refinement's own. It is not a
    /// verdict: the item settles `failed` (FSpec FR-383).
    Fault(InternalFault),
}
