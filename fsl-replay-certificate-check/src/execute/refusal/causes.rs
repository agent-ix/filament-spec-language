// SPDX-License-Identifier: AGPL-3.0-or-later
//! The typed causes that [`ReplayRefusal`](super::ReplayRefusal) carries.

use filament_exact::{NodeKey, ObjectReference, Origin};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::declaration::EqualityOperator;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::bound::FiniteBoundKind;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::QualifiedName;
use fsl_package_base::ObligationIdentity;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::observation::AdmissionFailure;

use crate::scalar::operator::ScalarOperator;
use crate::spine::call_site::value_identity::IdentityEncodeError;

use fsl_replay_base::execute::refusal::causes::vocabulary;

pub use vocabulary::{MalformedOperationReason, PackageReadRefusal};

/// Why the package reference's `dependencies` refused (ADR-015 D-4 rules 1
/// and 6).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DependencySelectionsCause {
    /// Rule 1: the entry at `index` does not follow the one before it in
    /// strictly ascending UTF-8 byte order of identity; a repeated identity
    /// included.
    #[error("entry {index} ({identity}) is not after the entry before it")]
    Unordered {
        /// The entry's position.
        index: usize,
        /// The entry's identity.
        identity: LibraryName,
    },
    /// Rule 6: the recompiled package selects no library of this identity.
    #[error("the recompiled package selects no {identity}")]
    Unselected {
        /// The entry's identity.
        identity: LibraryName,
    },
}

/// FR-122's `stale_dependency`/`content-mismatch`: an envelope clause
/// identity that is not the recompiled clause's, naming both.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ClauseIdentityMismatch {
    /// The clause's `state`/`state_clause` node.
    #[error(
        "the envelope names clause node {envelope} but the package recompiles it as {recompiled}", envelope = fsl_foundation::identity_text::node_for_message(&.envelope), recompiled = fsl_foundation::identity_text::node_for_message(&.recompiled))]
    Node {
        /// The envelope's clause node.
        envelope: NodeKey,
        /// The recompiled clause node.
        recompiled: NodeKey,
    },
    /// The clause declaration's `claim` occurrence.
    #[error(
        "the envelope names occurrence {envelope_text} but the package recompiles it as {recompiled_text}", envelope_text = fsl_foundation::identity_text::occurrence_for_message(.envelope), recompiled_text = fsl_foundation::identity_text::occurrence_for_message(.recompiled))]
    Occurrence {
        /// The envelope's occurrence key.
        envelope: OccurrenceKey,
        /// The recompiled `claim` occurrence key.
        recompiled: OccurrenceKey,
    },
}

/// FR-116's `stale_dependency`/`content-mismatch`: one payload identity
/// that is not the recompiled package's, or one envelope identity that is
/// not the payload's, naming both.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum FrameIdentityMismatch {
    /// The envelope's `clause_node`, which for a frame packet is the
    /// payload's frame node.
    #[error(
        "the envelope names clause node {envelope} but its payload names frame node {payload}", envelope = fsl_foundation::identity_text::node_for_message(&.envelope), payload = fsl_foundation::identity_text::node_for_message(&.payload))]
    EnvelopeFrame {
        /// The envelope's clause node.
        envelope: NodeKey,
        /// The payload's frame node.
        payload: NodeKey,
    },
    /// The envelope's `occurrence_key`, which for a frame packet is the
    /// payload's frame occurrence.
    #[error("the envelope names occurrence {envelope_text} but its payload names frame occurrence {payload_text}", envelope_text = fsl_foundation::identity_text::occurrence_for_message(.envelope), payload_text = fsl_foundation::identity_text::occurrence_for_message(.payload))]
    EnvelopeOccurrence {
        /// The envelope's occurrence key.
        envelope: OccurrenceKey,
        /// The payload's frame occurrence key.
        payload: OccurrenceKey,
    },
    /// The operation's `state`/`operation_anchor` node.
    #[error(
        "the payload names anchor node {payload} but the package recompiles it as {recompiled}", payload = fsl_foundation::identity_text::node_for_message(&.payload), recompiled = fsl_foundation::identity_text::node_for_message(&.recompiled))]
    Anchor {
        /// The payload's anchor node.
        payload: NodeKey,
        /// The recompiled anchor node.
        recompiled: NodeKey,
    },
    /// The operation's `state`/`frame` node.
    #[error(
        "the payload names frame node {payload} but the package recompiles it as {recompiled}", payload = fsl_foundation::identity_text::node_for_message(&.payload), recompiled = fsl_foundation::identity_text::node_for_message(&.recompiled))]
    Frame {
        /// The payload's frame node.
        payload: NodeKey,
        /// The recompiled frame node.
        recompiled: NodeKey,
    },
    /// The frame node's `generated` occurrence.
    #[error("the payload names frame occurrence {payload_text} but the package recompiles it as {recompiled_text}", payload_text = fsl_foundation::identity_text::occurrence_for_message(.payload), recompiled_text = fsl_foundation::identity_text::occurrence_for_message(.recompiled))]
    Occurrence {
        /// The payload's occurrence key.
        payload: OccurrenceKey,
        /// The recompiled occurrence key.
        recompiled: OccurrenceKey,
    },
}

/// FR-357's `stale_dependency`/`content-mismatch`: a claim identity that is
/// not the recompiled package's.
#[derive(Clone, Debug, thiserror::Error)]
pub enum ScalarIdentityMismatch {
    /// The claim's scalar node is no node of the recompiled package.
    #[error("the claim names scalar node {node} but package {package} holds no such node", node = fsl_foundation::identity_text::node_for_message(&.node))]
    Node {
        /// The claim's scalar node.
        node: NodeKey,
        /// The recompiled package.
        package: LibraryName,
    },
    /// The claim's scalar node is no node of the body of the function the
    /// request selects as the enclosing function.
    #[error(
        "scalar node {node} is not in the body of function {function} of package {package}",
        function = .function.render_dotted(), node = fsl_foundation::identity_text::node_for_message(&.node))]
    Function {
        /// The claim's scalar node.
        node: NodeKey,
        /// The request's enclosing function.
        function: QualifiedName,
        /// The recompiled package.
        package: LibraryName,
    },
    /// The request's obligation identity is not the one ADR-013 O-09's
    /// operator-parity preimage gives for the claim.
    #[error("the request's obligation identity {claimed} is not the {recomputed} the claim's preimage gives")]
    Obligation {
        /// The request's obligation identity.
        claimed: ObligationIdentity,
        /// The identity recomputed from the claim.
        recomputed: ObligationIdentity,
    },
    /// The request's obligation identity cannot be recomputed: the claim's
    /// preimage is beyond the encoder, so no identity exists to compare.
    #[error("the claim's obligation preimage cannot be encoded: {0}")]
    Encoding(IdentityEncodeError),
    /// The claim's occurrence key is no occurrence of the scalar node.
    #[error("scalar node {node} has no occurrence {occurrence:?}", node = fsl_foundation::identity_text::node_for_message(&.node))]
    Occurrence {
        /// The claim's scalar node.
        node: NodeKey,
        /// The claimed occurrence key.
        occurrence: Origin,
    },
    /// The claim names a different number of operands than the node applies
    /// its operator to.
    #[error("the claim names {claimed} operands but scalar node {node} has {found} arguments", node = fsl_foundation::identity_text::node_for_message(&.node))]
    OperandCount {
        /// The claim's scalar node.
        node: NodeKey,
        /// The operands the claim names.
        claimed: usize,
        /// The arguments the node has.
        found: usize,
    },
    /// A `GraphChild` operand is not the node's child at its position.
    #[error("operand {position} of scalar node {node} is claimed to be {claimed} but is {}", found.as_ref().map_or_else(|| "no node reference".to_owned(), |found| fsl_foundation::identity_text::node_for_message(found)), node = fsl_foundation::identity_text::node_for_message(&.node), claimed = fsl_foundation::identity_text::node_for_message(&.claimed))]
    OperandChild {
        /// The claim's scalar node.
        node: NodeKey,
        /// The operand's position.
        position: usize,
        /// The node the claim names.
        claimed: Box<NodeKey>,
        /// The node the argument references, or `None` for an inline term.
        found: Option<Box<NodeKey>>,
    },
    /// An `InlineLiteral` operand is not an inline integer literal of the
    /// node at its position.
    #[error(
        "operand {position} of scalar node {node} is claimed to be an inline literal but is not", node = fsl_foundation::identity_text::node_for_message(&.node))]
    NotInlineLiteral {
        /// The claim's scalar node.
        node: NodeKey,
        /// The operand's position.
        position: usize,
    },
    /// An `InlineLiteral` operand's value or singleton range is not the
    /// literal's.
    #[error("operand {position} of scalar node {node} is the inline literal {found}, not the claimed value and singleton range", node = fsl_foundation::identity_text::node_for_message(&.node))]
    LiteralValue {
        /// The claim's scalar node.
        node: NodeKey,
        /// The operand's position.
        position: usize,
        /// The literal's value in the package.
        found: String,
    },
    /// The claim's scalar node is not an application of the claim's
    /// operator.
    #[error("scalar node {node} of package {package} is no {operator:?} application", node = fsl_foundation::identity_text::node_for_message(&.node))]
    Operator {
        /// The claim's scalar node.
        node: NodeKey,
        /// The claim's operator.
        operator: ScalarOperator,
        /// The recompiled package.
        package: LibraryName,
    },
    /// FR-358: the claimed node is not an application of the claimed
    /// equality operator.
    #[error("scalar node {node} of package {package} is no {operator:?} equality application", node = fsl_foundation::identity_text::node_for_message(&.node))]
    Equality {
        /// The claim's node.
        node: NodeKey,
        /// The claim's operator.
        operator: EqualityOperator,
        /// The recompiled package.
        package: LibraryName,
    },
    /// FR-358: an operand of the claimed equality is neither a parameter
    /// reference nor a literal.
    #[error("operand {position} of scalar node {node} of package {package} is neither a parameter nor a literal", node = fsl_foundation::identity_text::node_for_message(&.node))]
    Operand {
        /// The claim's node.
        node: NodeKey,
        /// The operand's position: 0 for the left, 1 for the right.
        position: usize,
        /// The recompiled package.
        package: LibraryName,
    },
}

/// What a request, a claim or a derivation got wrong about a claim's
/// bounds, naming the domain key where there is one.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ParityBoundRefusal {
    /// A request `DeclaredDomain` is keyed at no derived position.
    #[error("the declared domain at {key:?} is no position of the claim's operands")]
    DeclaredUnknownKey {
        /// The declared domain's key.
        key: DomainKey,
    },
    /// A request `DeclaredDomain` is over a position with an authored bound:
    /// ADR-014 B-4 replaces only an unbounded domain.
    #[error("the declared domain at {key:?} is over a position with an authored bound")]
    DeclaredOverAuthored {
        /// The declared domain's key.
        key: DomainKey,
    },
    /// Two request `DeclaredDomain`s share a key.
    #[error("two declared domains share the key {key:?}")]
    DeclaredDuplicate {
        /// The shared key.
        key: DomainKey,
    },
    /// A request `DeclaredDomain`'s kind differs from its position's.
    #[error(
        "the declared domain at {key:?} is a {supplied:?} bound, and the position takes {expected:?}"
    )]
    DeclaredKind {
        /// The declared domain's key.
        key: DomainKey,
        /// The kind the position takes.
        expected: FiniteBoundKind,
        /// The kind the declared domain has.
        supplied: FiniteBoundKind,
    },
    /// A harness bound is keyed at no derived position.
    #[error("the harness bound at {key:?} is no position of the claim's operands")]
    HarnessUnknownKey {
        /// The harness bound's key.
        key: DomainKey,
    },
    /// Two harness bounds share a key.
    #[error("two harness bounds share the key {key:?}")]
    HarnessDuplicate {
        /// The shared key.
        key: DomainKey,
    },
    /// A harness bound's kind differs from its position's, or the position
    /// takes no bound kind at all.
    #[error(
        "the harness bound at {key:?} is a {supplied:?} bound, and the position takes {expected:?}"
    )]
    HarnessKind {
        /// The harness bound's key.
        key: DomainKey,
        /// The kind the position takes, or `None` for a position no bound
        /// kind describes.
        expected: Option<FiniteBoundKind>,
        /// The kind the harness bound has.
        supplied: FiniteBoundKind,
    },
    /// A `Variants` harness bound names a variant the declared enum does not
    /// admit.
    #[error(
        "the harness bound at {key:?} names variant {variant:?}, which the declared enum does not admit"
    )]
    HarnessUnknownVariant {
        /// The harness bound's key.
        key: DomainKey,
        /// The variant it names.
        variant: String,
    },
    /// The operands' types hold more positions than the check stage's node
    /// limit allows.
    #[error("the claim's operand types hold more than {limit} positions")]
    PositionLimit {
        /// The limit.
        limit: u64,
    },
}

impl ParityBoundRefusal {
    /// The catalog code of this refusal: a position ceiling is a stage
    /// limit, and every other refusal is invalid input to the claim.
    pub fn code(&self) -> Code {
        match self {
            Self::PositionLimit { .. } => Code::StageLimitExceeded,
            Self::DeclaredUnknownKey { .. }
            | Self::DeclaredOverAuthored { .. }
            | Self::DeclaredDuplicate { .. }
            | Self::DeclaredKind { .. }
            | Self::HarnessUnknownKey { .. }
            | Self::HarnessDuplicate { .. }
            | Self::HarnessKind { .. }
            | Self::HarnessUnknownVariant { .. } => Code::InvalidRuntimeInput,
        }
    }
}

/// Why a reference argument is not held by the environment (FR-364 `resolve`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unresolved {
    /// A complete population covering the object's type lacks it:
    /// `dangling_reference`/`absent-target-in-complete-population`.
    Dangling,
    /// No complete evidence decides it: `incomplete_population`/
    /// `incomplete-scope`.
    Undecidable,
}

/// Why the object environment of a replay was refused (FR-098 steps 3 and 4).
#[derive(Debug)]
pub enum ObjectEnvironmentFailure {
    /// FR-106 refused the environment document, with its own record.
    Admission(AdmissionFailure),
    /// A reference argument the admitted environment does not hold.
    Reference {
        /// The parameter's zero-based declared position.
        position: usize,
        /// The reference as converted.
        reference: Box<ObjectReference>,
        /// FR-364's verdict.
        resolution: Unresolved,
    },
}

impl ObjectEnvironmentFailure {
    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::Admission(
                AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
            ) => Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
            Self::Admission(AdmissionFailure::Fault(_)) => Code::RuntimeInvariant,
            Self::Admission(AdmissionFailure::Stopped(stop)) => {
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0
            }
            Self::Admission(AdmissionFailure::Recorded(record)) => {
                fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record).0
            }
            Self::Reference {
                resolution: Unresolved::Dangling,
                ..
            } => Code::DanglingReference,
            Self::Reference {
                resolution: Unresolved::Undecidable,
                ..
            } => Code::IncompletePopulation,
        }
    }

    /// The catalog cause, where the failure names one.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::Admission(
                AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
            ) => Some(record.catalog.cause()),
            Self::Admission(AdmissionFailure::Fault(_)) => None,
            Self::Admission(AdmissionFailure::Stopped(stop)) => {
                Some(fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).1)
            }
            Self::Admission(AdmissionFailure::Recorded(record)) => {
                Some(fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record).1)
            }
            Self::Reference {
                resolution: Unresolved::Dangling,
                ..
            } => Some("absent-target-in-complete-population"),
            Self::Reference {
                resolution: Unresolved::Undecidable,
                ..
            } => Some("incomplete-scope"),
        }
    }

    /// Whether the evidence was incomplete rather than the input refused.
    pub fn is_incomplete(&self) -> bool {
        matches!(
            self,
            Self::Admission(AdmissionFailure::Incomplete(_))
                | Self::Reference {
                    resolution: Unresolved::Undecidable,
                    ..
                }
        )
    }
}

impl std::fmt::Display for ObjectEnvironmentFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Admission(failure) => write!(f, "{failure:?}"),
            Self::Reference {
                position,
                resolution,
                ..
            } => write!(
                f,
                "the reference argument at position {position} is not held: {resolution:?}"
            ),
        }
    }
}
