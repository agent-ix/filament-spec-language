// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-092's protocol nodes: the `protocol`/`protocol_clause` node each
//! checked protocol declaration emits, and the `protocol`/`protocol_reference`
//! carrier a protocol reference expression emits (FR-308, FR-218, FSpec
//! FR-322-AC-66).
//!
//! A protocol's node is a `filament.op.protocol.control` application of the
//! operator `protocol` with the thirteen arguments of FSpec FR-464 "Clause
//! body", carrying the package's selected `protocol_profile` law. It is keyed
//! by `filament.application-node/v1` with the declaration's qualified name `P`
//! and the unit's source owner. Every composite subterm of that body is its
//! own node, reached by reference (FR-464): the `over` and activation binders
//! (`value`/`parameter`), the `run` tree's controls (declared at `P`, `run`
//! and the control names from the root down, FR-466; see `controls`) and the
//! `finish` obligation (declared at `P`, `finish` and its name, FR-465).
//!
//! What this writes is the whole graph of a checked protocol (FR-383): a
//! protocol is never written without a part of the graph its `package_id`
//! stands for, and a construct with no node to write is refused by name
//! ([`ProtocolConstruct`]). A reference binds the clause node's key and is
//! itself a `{term: "reference", target}` leaf keyed by
//! `filament.structural-node/v1`.

use crate::check::node_walk::NodeWalk;
use ix_trace_rs::implements;

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{EffectiveId, Identifier, Integer, NodeKey, ValueType};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::protocol::{
    ChannelCapacity, ChannelDelivery, ChannelOverflow, LossSelector, ProtocolNodeKind,
};
use fsl_forms::{ActivationForm, ProtocolDeclarationForm};

mod controls;

use controls::RunInputs;
pub(crate) use controls::{AttemptNodes, CompensationNodes};

use super::{fault, refuse, require_admitted, Binder, Binders, Lowering, NodeContent, NodeRef};
use crate::check::family::OccurrenceRole;
use crate::check::node_key::{
    Binding, BindingValue, BodyTerm, GroupMember, GroupTerm, LawRole, LeafTerm, MemberTerm,
    NodeTag, Operation, OperationLaw, StepReadTerm, TupleMember, TupleTerm,
};
use crate::check::protocol_clause::ProtocolDraft;
use crate::check::refinement::{
    KeyedCatalogClass, KeyedClassCatalog, KeyedMemoryClass, RefinementCatalogClass,
    RefinementCatalogNode, RefinementClassCatalog,
};
use crate::check::refusal::{
    CheckCause, KeyFault, ProtocolConstruct, ProtocolReferenceCause, SemanticCheckRefusal,
};
use crate::value::member::Member;
use filament_checked::model::protocol::CaptureOwner;
use filament_checked::model::protocol::CaptureStage;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::protocol::{
    CheckedActivation, CheckedCapture, CheckedChannel, CheckedCommit, CheckedCompensation,
    CheckedLifetime, CheckedNodeBody, CheckedOrdering, CheckedProtocolBinderKey,
    CheckedProtocolExpressionBindings, CheckedScheduling, CheckedSlotBinder, CheckedTerminalMember,
};
use filament_checked::model::refinement::CheckedMemoryStepKind;
use filament_checked::model::semantic_graph::Operator;
use filament_checked::CheckedBody;
use filament_checked::CheckedNode;

/// The `Origin::TypeDeclaration` name a protocol's declaration is located
/// under. Spaced, so it names no declared type.
pub(crate) fn declaration_origin(protocol: &str) -> String {
    format!("protocol {protocol}")
}

/// The `Origin::TypeDeclaration` name a protocol's `compensate` template is
/// located under, where its operation's `anchor` occurrence is recorded
/// (FR-381). Spaced, so it names no declared type.
pub(crate) fn compensation_origin(protocol: &str, template: &str) -> String {
    format!("protocol {protocol} compensate {template}")
}

/// One place of a protocol that has a location of its own (FR-096): the
/// occurrence of the node it declares is recorded there, and a location that
/// roots an expression tree resolves its paths against that tree's spans.
#[derive(Clone, Copy, Debug)]
pub enum ProtocolSite<'a> {
    /// The protocol's declaration: its `protocol_clause` node's `declaration`
    /// occurrence and the `over` and activation binders' `expression`
    /// occurrences.
    Declaration,
    /// The `finish` node of this name: its `declaration` occurrence and its
    /// closing record binder's `expression` occurrence.
    Finish(&'a str),
    /// A compensation template's `declaration` occurrence.
    Compensation(&'a str),
    /// One expression body owned by a compensation template.
    CompensationBody(&'a str, &'static str, usize),
    /// The `finish` constraint's expression tree.
    FinishBody(&'a str),
    /// The `terminal` node: its `declaration` occurrence and its condition.
    Terminal,
    /// The `terminal when` condition's expression tree.
    TerminalBody,
    /// The `activation on each` guard's expression tree.
    ActivationGuard,
    /// The capture of this name: its binder's `expression` occurrence.
    Capture(&'a str),
    /// The initializer of the capture of this name: its expression tree.
    CaptureInitializer(&'a str),
    /// The role of this name: its `declaration` occurrence.
    Role(&'a str),
    /// The `until` term of the replicated role of this name.
    RoleUntil(&'a str),
    /// The channel of this name: its `declaration` occurrence and its
    /// queue's `generated` occurrence.
    Channel(&'a str),
    /// The FIFO key of the channel of this name.
    ChannelKey(&'a str),
    /// The control at this path from the `run` root, the root's name first:
    /// its `declaration` occurrence.
    Control(&'a [String]),
    /// The constraint or condition tree of the control at this path.
    ControlBody(&'a [String]),
    /// One end of a control's `related` record, distinguished by its span.
    Related(&'a [String], fsl_foundation::Span),
    /// A `visible` entry, guard, invariant or variant of the `choice` or
    /// `repeat` at this path, told apart by its source span.
    Decision(&'a [String], fsl_foundation::Span),
    /// The guard of the case of this label of the `choice` at this path
    /// (FSpec FR-322-AC-388).
    CaseGuard(&'a [String], &'a str),
    /// The `from` or `to` end of the record at this position of the emitted
    /// `related` array of the control at this path (FSpec FR-322-AC-388).
    RelatedEnd(&'a [String], usize, RelatedSide),
}

/// Which end of a `related` record a site names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RelatedSide {
    /// The `from` end.
    From,
    /// The `to` end.
    To,
}

impl RelatedSide {
    fn word(self) -> &'static str {
        match self {
            Self::From => "from",
            Self::To => "to",
        }
    }
}

/// The `Origin::TypeDeclaration` name of `site` of protocol `protocol`.
/// Spaced, so it names no declared type.
#[implements("FR-226-AC-13")]
pub fn protocol_site(protocol: &str, site: ProtocolSite<'_>) -> String {
    let mut output = String::new();
    write_protocol_site(&mut output, protocol, site)
        .expect("String's writer does not refuse formatting");
    output
}

/// Write the original protocol-site vocabulary to a caller's writer. A paid
/// preparation supplies an admitted fallible String writer; ordinary lowering
/// uses the same registry through its existing String-returning entry.
///
/// # Errors
/// The unchanged writer error. A caller with a typed cause retains that cause
/// before returning this standard formatting unwind marker.
#[implements("FR-226-AC-13")]
pub fn write_protocol_site(
    output: &mut impl core::fmt::Write,
    protocol: &str,
    site: ProtocolSite<'_>,
) -> core::fmt::Result {
    match site {
        ProtocolSite::Declaration => write!(output, "protocol {protocol}"),
        ProtocolSite::Finish(name) => write!(output, "protocol {protocol} finish {name}"),
        ProtocolSite::Compensation(name) => write!(output, "protocol {protocol} compensate {name}"),
        ProtocolSite::CompensationBody(name, stage, index) => {
            write!(
                output,
                "protocol {protocol} compensate {name} {stage} {index}"
            )
        }
        ProtocolSite::Role(role) => write!(output, "protocol {protocol} role {role}"),
        ProtocolSite::RoleUntil(role) => write!(output, "protocol {protocol} role {role} until"),
        ProtocolSite::Channel(channel) => write!(output, "protocol {protocol} channel {channel}"),
        ProtocolSite::ChannelKey(channel) => {
            write!(output, "protocol {protocol} channel {channel} key")
        }
        ProtocolSite::Terminal => write!(output, "protocol {protocol} terminal"),
        ProtocolSite::TerminalBody => write!(output, "protocol {protocol} terminal body"),
        ProtocolSite::FinishBody(name) => write!(output, "protocol {protocol} finish {name} body"),
        ProtocolSite::ActivationGuard => write!(output, "protocol {protocol} activation guard"),
        ProtocolSite::Capture(name) => write!(output, "protocol {protocol} capture {name}"),
        ProtocolSite::CaptureInitializer(name) => {
            write!(output, "protocol {protocol} capture {name} initializer")
        }
        ProtocolSite::Control(path) => write!(output, "protocol {protocol} run {}", SitePath(path)),
        ProtocolSite::ControlBody(path) => {
            write!(output, "protocol {protocol} run {} body", SitePath(path))
        }
        ProtocolSite::Related(path, span) => write!(
            output,
            "protocol {protocol} run {} related {} {}",
            SitePath(path),
            span.start,
            span.end
        ),
        ProtocolSite::Decision(path, span) => write!(
            output,
            "protocol {protocol} run {} decision {}..{}",
            SitePath(path),
            span.start,
            span.end
        ),
        ProtocolSite::CaseGuard(path, label) => {
            write!(
                output,
                "protocol {protocol} run {} case {label} guard",
                SitePath(path)
            )
        }
        ProtocolSite::RelatedEnd(path, position, side) => write!(
            output,
            "protocol {protocol} run {} related {position} {}",
            SitePath(path),
            side.word()
        ),
    }
}

struct SitePath<'a>(&'a [String]);
impl core::fmt::Display for SitePath<'_> {
    #[implements("FR-226-AC-13")]
    fn fmt(&self, output: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        for (index, part) in self.0.iter().enumerate() {
            if index != 0 {
                output.write_str(" ")?;
            }
            output.write_str(part)?;
        }
        Ok(())
    }
}

/// The root location of [`protocol_site`].
pub(crate) fn protocol_location(protocol: &str, site: ProtocolSite<'_>) -> Location {
    Location::root(Origin::TypeDeclaration {
        name: protocol_site(protocol, site),
    })
}

/// One checked protocol declaration, as lowering reads it: its form and
/// every fact S3 checked of it.
pub(crate) struct ProtocolInput<'a> {
    /// The declaration's index in the original unit, used by authored
    /// protocol references.
    pub(crate) source_index: usize,
    /// The declaration as S2 built it.
    pub(crate) form: &'a ProtocolDeclarationForm,
    /// What S3 checked of it.
    pub(crate) checked: &'a ProtocolDraft,
}

impl ProtocolInput<'_> {
    /// Where the declaration's `declaration` occurrence is recorded.
    fn location(&self) -> Location {
        protocol_location(&self.form.name.name, ProtocolSite::Declaration)
    }

    /// The constructs of this protocol whose node is not written yet, each
    /// once, in a fixed order. Empty when the whole graph is written.
    fn unemitted(&self) -> Vec<ProtocolConstruct> {
        let form = self.form;
        let mut unemitted = Vec::new();
        let mut kinds: Vec<ProtocolNodeKind> = Vec::new();
        for control in self.checked.controls.controls() {
            // A `branch` and a `case` are held by the `parallel` and the
            // `choice` that hold them. A `parallel` is written whatever its
            // join: a predicate join's function is keyed before the
            // protocol (`dependencies`).
            let refused = match control.kind() {
                ProtocolNodeKind::Parallel => !form
                    .parallels
                    .iter()
                    .any(|parallel| parallel.declaration == control.node().index()),
                _ => false,
            };
            if refused && !kinds.contains(&control.kind()) {
                kinds.push(control.kind());
                unemitted.push(ProtocolConstruct::Control(control.kind().label()));
            }
        }
        unemitted
    }

    /// Whether the `run` tree holds an `attempt` or `recommend`, whose node
    /// names state clauses and operation anchors written after functions.
    fn has_attempt(&self) -> bool {
        self.checked.controls.controls().iter().any(|control| {
            control.kind() == ProtocolNodeKind::Attempt
                || (control.kind() == ProtocolNodeKind::Event
                    && self.form.attempts.iter().any(|attempt| {
                        attempt.declaration == control.node().index() && attempt.recommendation
                    }))
        })
    }

    /// The checked `finish` constraint and its slot names.
    fn finish_body(&self) -> Option<&CheckedNodeBody> {
        let (finish, _) = self.checked.finish.as_ref()?;
        self.checked
            .slots
            .bodies
            .iter()
            .find(|body| body.node() == *finish)
    }

    /// The root of every expression tree the protocol's slots hold: its
    /// capture initializers (the protocol's and each compensation template's),
    /// each template's trigger guard, retry relation and recovery predicate,
    /// its `each` guard, its `terminal when`
    /// condition, and each control and `finish` body.
    fn body_roots(&self) -> Vec<CheckedNode<'_>> {
        let obligations = &self.checked.obligations;
        let mut roots: Vec<CheckedNode<'_>> = obligations
            .captures()
            .iter()
            .map(|capture| capture.initializer().root())
            .collect();
        for template in obligations.compensations() {
            roots.push(template.guard().root());
            roots.push(template.retry().relation().root());
            roots.push(template.recover().predicate().root());
        }
        if let CheckedActivation::OnEach {
            guard: Some(guard), ..
        } = &obligations.activation()
        {
            roots.push(guard.root());
        }
        if let CheckedTerminalMember::When { predicate, .. } = &self.checked.slots.terminal {
            roots.push(predicate.root());
        }
        let slots = &self.checked.slots;
        roots.extend(slots.bodies.iter().map(|body| body.body().root()));
        roots.extend(
            slots
                .related
                .iter()
                .flat_map(|related| related.ends.iter().map(CheckedBody::root)),
        );
        // The `choice` and `repeat` decision slots (FR-466 "Decision facts").
        for choice in &slots.choices {
            roots.extend(choice.visible().iter().map(CheckedBody::root));
            roots.extend(choice.cases().iter().map(|case| case.guard().root()));
        }
        for repeat in &slots.repeats {
            roots.extend(repeat.visible().iter().map(CheckedBody::root));
            roots.push(repeat.guard().root());
            if let Some(proof) = &repeat.loop_proof() {
                roots.push(proof.invariant().root());
                roots.push(proof.variant().root());
            }
        }
        roots
    }

    /// The functions this protocol's bodies call and the protocols they
    /// refer to, each by declaration index, ascending and once. Each is a
    /// node the protocol's own key hashes, so it is keyed before this
    /// protocol is (FR-093 `Call` row, FR-464 `protocol_reference`).
    pub(crate) fn dependencies(&self) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
        let roots = self.body_roots();
        let mut functions = Vec::new();
        let mut protocols = Vec::new();
        for root in roots {
            functions.extend(root.callees());
            protocols.extend(root.protocol_references());
        }
        // A predicate join's function is referenced by the `parallel`'s
        // `join` (FR-466 "Control layouts").
        functions.extend(
            self.checked
                .pending_predicate_joins
                .iter()
                .map(|join| join.function),
        );
        for list in [&mut functions, &mut protocols] {
            list.sort_unstable();
            list.dedup();
        }
        let mut requirements: Vec<usize> = self
            .checked
            .requirements
            .iter()
            .map(|requirement| requirement.temporal())
            .collect();
        requirements.sort_unstable();
        requirements.dedup();
        (functions, protocols, requirements)
    }
}

/// A protocol's channel nodes and queue nodes, each set ascending by digest,
/// and each channel's node by its name.
type ChannelNodes = (Vec<NodeKey>, Vec<NodeKey>, Vec<(String, NodeKey)>);

/// The already-keyed nodes a protocol clause includes as set members.
struct ProtocolClauseMembers<'a> {
    attempts: &'a [AttemptNodes],
    compensations: &'a [CompensationNodes],
    /// Lowers a deferred temporal clause, by its source index, once this
    /// protocol's own nodes are keyed (QSL-4214); `None` when no temporal
    /// clause waits on them.
    lower_required: Option<LowerRequired<'a>>,
}

/// Lowers the deferred temporal clause with this source index, if it is one.
pub(crate) type LowerRequired<'a> = &'a mut dyn for<'l> FnMut(&mut Lowering<'l>, usize);

/// The operations of a protocol's `channel` and `queue` nodes.
struct ChannelOperations {
    channel: Operation,
    queue: Operation,
}

/// `keys` in ascending node-id digest order, each once (FR-464 "Sets").
fn sorted(keys: impl IntoIterator<Item = NodeKey>) -> Vec<NodeKey> {
    let mut keys: Vec<NodeKey> = keys.into_iter().collect();
    keys.sort();
    keys.dedup();
    keys
}

fn sorted_nodes(nodes: impl IntoIterator<Item = NodeRef>) -> Vec<NodeRef> {
    let mut nodes: Vec<_> = nodes.into_iter().collect();
    nodes.sort();
    nodes.dedup();
    nodes
}

/// A channel's `delivery` text (FR-465 "Channel").
fn delivery_text(delivery: ChannelDelivery) -> String {
    match delivery {
        ChannelDelivery::Unknown => "unknown".to_owned(),
        ChannelDelivery::AtMostOnce => "at-most-once".to_owned(),
        ChannelDelivery::AtLeastOnce => "at-least-once".to_owned(),
        ChannelDelivery::ExactlyOncePremise => "exactly-once-premise".to_owned(),
        ChannelDelivery::Between { lower, upper } => format!("[{lower},{upper}]"),
    }
}

/// A queue's `loss` text (FR-465 "Queue").
const fn loss_text(selector: LossSelector) -> &'static str {
    match selector {
        LossSelector::Head => "head",
        LossSelector::Tail => "tail",
        LossSelector::New => "new",
    }
}

/// `text` as an identifier, or the refusal that it is empty.
fn identifier(
    text: &str,
    location: &Location,
    exact: super::super::exact_ops::Exact<'_>,
) -> Result<Identifier, SemanticCheckRefusal> {
    if !filament_exact::is_identifier(text, exact.bounds(), exact.storage())
        .map_err(super::stopped(location))?
    {
        return Err(refuse(
            location,
            CheckCause::NodePreimage(crate::check::node_key::NodeKeyRefusal::EmptyQualifiedName),
        ));
    }
    Identifier::construct(text.to_owned(), exact.bounds(), exact.storage())
        .map_err(super::stopped(location))
}

/// A Group member `name` bound to `leaf`.
fn member(name: &str, leaf: LeafTerm) -> GroupMember {
    GroupMember::Binding(Binding::new(name, leaf))
}

/// An `aggregate` of no member, the encoding of an absent optional and of an
/// empty set (FR-464 "Term shapes").
fn empty_group() -> BindingValue {
    BindingValue::Group(GroupTerm::new(Vec::new()))
}

/// The refusal that `construct` of the protocol at `location` has no node
/// written yet.
pub(crate) fn not_emitted(
    construct: ProtocolConstruct,
    location: &Location,
) -> SemanticCheckRefusal {
    refuse(
        location,
        CheckCause::ProtocolReference(Box::new(ProtocolReferenceCause::NotEmitted { construct })),
    )
}

impl Lowering<'_> {
    /// Start the protocols' keys: none of the `count` declarations has a
    /// node yet, so a reference to one that is not keyed refuses.
    pub(crate) fn begin_protocols(&mut self, names: Vec<String>) {
        let count = names.len();
        self.protocol_names = names;
        self.protocol_keys = vec![ProtocolKey::Unkeyed; count];
        self.protocol_attempts = vec![Vec::new(); count];
        self.protocol_compensations = vec![Vec::new(); count];
    }

    /// Record a temporal clause key for the protocols that require it.
    pub(crate) fn record_temporal_key(&mut self, index: usize, key: NodeRef) {
        self.temporal_keys.insert(index, key);
    }

    /// Protocols (by source index) whose clause waits for a temporal clause
    /// with a protocol-node fairness target, so it is keyed after that
    /// clause's nodes (QSL-4214).
    pub(crate) fn defer_protocols_for_fairness(&mut self, protocols: BTreeSet<usize>) {
        self.fairness_deferred_protocols = protocols;
    }

    /// Whether protocol `name` has recorded its nodes, as a partial entry or
    /// complete.
    pub(crate) fn has_protocol_members(&self, name: &str) -> bool {
        self.protocol_members.contains_key(name)
    }

    /// Record that the `index`-th temporal clause's lowering refused.
    pub(crate) fn record_temporal_refused(&mut self, index: usize) {
        self.refused_temporals.insert(index);
    }

    /// The keys of the temporal clauses `protocol` requires, in requirement
    /// order, or `None` when one of them was refused: that refusal is
    /// already reported at the clause, so the protocol is left unkeyed and
    /// adds none of its own. A required clause that is neither keyed nor
    /// refused is bound to a key no emitted node carries and refuses
    /// `missing_declaration`/`missing-name` at the protocol that requires it
    /// (FR-383-AC-17).
    fn required_temporal_keys(
        &self,
        protocol: &ProtocolInput<'_>,
        location: &Location,
    ) -> Result<Option<Vec<NodeRef>>, SemanticCheckRefusal> {
        let requirements = protocol
            .checked
            .requirements
            .iter()
            .zip(&protocol.checked.requirement_sites);
        resolve_temporal_requirement_keys(
            requirements.map(|(requirement, site)| {
                (
                    requirement.temporal(),
                    protocol
                        .form
                        .requirements
                        .get(site.position)
                        .map_or("", |written| written.temporal.name.as_str()),
                )
            }),
            &self.temporal_keys,
            &self.refused_temporals,
            location,
        )
    }

    /// Lower and key the `index`-th protocol, recording its one
    /// `declaration` occurrence. A package that selects no protocol profile
    /// has no `protocol_profile` law to carry (ADR-011 §2.4): no node is
    /// built and nothing is refused, so the unit is as it was before
    /// protocol nodes; a reference to a protocol refuses `missing-selection`.
    /// With a profile selected, a protocol that names a construct whose node
    /// is not written yet refuses at its declaration, once for each such
    /// construct (`unsupported_construct`/`not-yet-implemented`), and so
    /// does a reference to it. `cyclic` is true when this protocol has a
    /// placeholder in a mixed function/protocol recursion component; its
    /// final key is resolved when every member of that component has been
    /// lowered. Dependencies outside the component are keyed first (FR-093).
    #[implements("FR-212-AC-3")]
    pub(crate) fn protocol_node_step(
        &mut self,
        index: usize,
        protocol: &ProtocolInput<'_>,
        cyclic: bool,
    ) -> Result<Vec<SemanticCheckRefusal>, SemanticCheckRefusal> {
        let location = protocol.location();
        let law = match self.law(LawRole::ProtocolProfile, &location) {
            Ok(law) => law,
            Err(SemanticCheckRefusal { cause, .. })
                if matches!(cause.as_ref(), CheckCause::MissingSelection { .. }) =>
            {
                self.set_protocol_key(index, ProtocolKey::Unselected);
                return Ok(Vec::new());
            }
            Err(other) => return Err(other),
        };
        let unemitted = protocol.unemitted();
        if let Some(first) = unemitted.first() {
            self.set_protocol_key(index, ProtocolKey::NotEmitted(*first));
            return Ok(unemitted
                .iter()
                .map(|construct| not_emitted(*construct, &location))
                .collect());
        }
        let placeholder = match self.protocol_keys.get(index) {
            Some(ProtocolKey::Keyed(NodeRef::Pending(handle))) if cyclic => Some(*handle),
            _ => None,
        };
        if protocol.has_attempt() || self.fairness_deferred_protocols.contains(&index) {
            if placeholder.is_none() {
                let placeholder = self.placeholder();
                self.set_protocol_key(index, ProtocolKey::Keyed(placeholder));
                if !self.unsettled_protocols.contains(&index) {
                    self.unsettled_protocols.push(index);
                }
            }
            self.deferred_mixed_settlement = true;
            return Ok(Vec::new());
        }
        match self.protocol_node_for(
            protocol,
            &law,
            self.owner_model_object(protocol),
            ProtocolClauseMembers {
                attempts: &[],
                compensations: &[],
                lower_required: None,
            },
            &location,
        ) {
            Ok(None) => {
                self.set_protocol_key(index, ProtocolKey::Unkeyed);
                Ok(Vec::new())
            }
            Ok(Some(key)) => {
                if let Some(placeholder) = placeholder {
                    self.placeholders.insert(placeholder, Some(key));
                } else {
                    if matches!(key, NodeRef::Pending(_))
                        && !self.unsettled_protocols.contains(&index)
                    {
                        self.unsettled_protocols.push(index);
                    }
                    self.set_protocol_key(index, ProtocolKey::Keyed(key));
                }
                Ok(Vec::new())
            }
            // A protocol this one refers to has no node (its refusal is
            // reported at its own declaration): this one has none either,
            // and the reference is refused where it stands.
            Err(refusal) => match refusal.cause.as_ref() {
                CheckCause::ProtocolReference(cause) if cause.construct().is_some() => {
                    if let Some(construct) = cause.construct() {
                        self.set_protocol_key(index, ProtocolKey::NotEmitted(construct));
                    }
                    Ok(vec![refusal])
                }
                _ => Err(refusal),
            },
        }
    }

    /// Record the `index`-th protocol's key.
    fn set_protocol_key(&mut self, index: usize, key: ProtocolKey) {
        if let Some(slot) = self.protocol_keys.get_mut(index) {
            *slot = key;
        }
    }

    /// Retain attempt and compensation nodes and write clauses that hold an
    /// `attempt` once their state clauses and operation anchors are keyed.
    /// The mixed dependency order has already keyed temporal requirements.
    #[implements("FR-212-AC-3")]
    pub(crate) fn protocol_nodes_with_attempts(
        &mut self,
        protocols: &[ProtocolInput<'_>],
        attempts: &[Vec<AttemptNodes>],
        compensations: &[Vec<CompensationNodes>],
        lower_required: LowerRequired<'_>,
    ) -> Result<(), SemanticCheckRefusal> {
        for (compact_index, protocol) in protocols.iter().enumerate() {
            let source_index = protocol.source_index;
            if let Some(slot) = self.protocol_attempts.get_mut(source_index) {
                *slot = attempts.get(compact_index).cloned().unwrap_or_default();
            }
            if let Some(slot) = self.protocol_compensations.get_mut(source_index) {
                *slot = compensations
                    .get(compact_index)
                    .cloned()
                    .unwrap_or_default();
            }
        }
        for (compact_index, protocol) in protocols.iter().enumerate() {
            let source_index = protocol.source_index;
            if !protocol.has_attempt() && !self.fairness_deferred_protocols.contains(&source_index)
            {
                continue;
            }
            let placeholder = match self.protocol_keys.get(source_index) {
                Some(ProtocolKey::Keyed(NodeRef::Pending(handle))) => Some(*handle),
                _ => None,
            };
            if placeholder.is_none() {
                continue;
            }
            let location = protocol.location();
            let law = self.law(LawRole::ProtocolProfile, &location)?;
            let nodes = attempts.get(compact_index).map_or(&[][..], Vec::as_slice);
            let compensation_nodes = compensations
                .get(compact_index)
                .map_or(&[][..], Vec::as_slice);
            let Some(key) = self.protocol_node_for(
                protocol,
                &law,
                self.owner_model_object(protocol),
                ProtocolClauseMembers {
                    attempts: nodes,
                    compensations: compensation_nodes,
                    lower_required: Some(&mut *lower_required),
                },
                &location,
            )?
            else {
                self.set_protocol_key(source_index, ProtocolKey::Unkeyed);
                continue;
            };
            if let Some(placeholder) = placeholder {
                self.placeholders.insert(placeholder, Some(key));
            } else {
                if matches!(key, NodeRef::Pending(_))
                    && !self.unsettled_protocols.contains(&source_index)
                {
                    self.unsettled_protocols.push(source_index);
                }
                self.set_protocol_key(source_index, ProtocolKey::Keyed(key));
            }
        }
        if self.deferred_mixed_settlement {
            self.deferred_mixed_settlement = false;
            self.settle()?;
        }
        Ok(())
    }

    /// The object type reached by the protocol's `over` input, whose model
    /// declaration node becomes the clause's `owner_model` (FSpec FR-464 and
    /// FR-727). A non-object `over` type reaches no object and has no edge.
    fn owner_model_object(&self, protocol: &ProtocolInput<'_>) -> Option<EffectiveId> {
        let context = object_type(protocol.checked.slots.binders.first()?.value_type())?;
        self.models
            .iter()
            .any(|model| model.object_types().any(|(_, object)| object == *context))
            .then_some(context.clone())
    }

    /// The `value`/`parameter` node of `binder`, at `level`, and the scope
    /// entry that binds its slot `slot`.
    fn protocol_binder(
        &mut self,
        binder: &CheckedSlotBinder,
        slot: usize,
        level: usize,
        location: &Location,
    ) -> Result<Binder, SemanticCheckRefusal> {
        let semantic_type = self.binder_type(binder.value_type(), None, location)?;
        let parameter = self.parameter(binder.name(), level, semantic_type.clone(), location)?;
        if self.scope.authoring.is_some() {
            if let Some(protocol) = &self.active_protocol {
                let declaration = protocol_location(protocol, ProtocolSite::Declaration);
                self.authoring_bound_parameter(
                    crate::check::authoring::binding_site(&declaration, slot),
                    location,
                    &parameter,
                );
            }
        }
        // The checked key `parameter` just appended names the protocol node
        // that introduced this binder.
        if let Some(keys) = self
            .active_protocol
            .as_ref()
            .and_then(|protocol| self.protocol_binder_keys.get_mut(protocol))
        {
            if let Some(last) = keys.last_mut() {
                *last = filament_checked::construct::checked_protocol_binder_key(
                    last.name().to_owned(),
                    last.level(),
                    binder.node(),
                    last.node().clone(),
                    last.semantic_type().clone(),
                );
            }
        }
        Ok(Binder {
            slot,
            parameter: parameter.into(),
            semantic_type: semantic_type.into(),
        })
    }

    /// A protocol member node: tagged `protocol`, of the form
    /// `semantic_form`, Boolean, declared at `declaration` and keyed with no
    /// owner (FR-464 "Operator catalog"), with its one `declaration`
    /// occurrence at `location`.
    fn protocol_member(
        &mut self,
        location: &Location,
        semantic_form: &'static str,
        boolean: NodeKey,
        declaration: Vec<Identifier>,
        owner_model: Option<NodeKey>,
        body: BodyTerm,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        require_admitted(
            self.protocol_member_ref(
                location,
                semantic_form,
                boolean,
                declaration,
                owner_model,
                body,
            )?,
            location,
        )
    }

    fn protocol_member_ref(
        &mut self,
        location: &Location,
        semantic_form: &'static str,
        boolean: NodeKey,
        declaration: Vec<Identifier>,
        owner_model: Option<NodeKey>,
        body: BodyTerm,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        let key = self.insert_node(
            location,
            NodeContent {
                owner_model,
                node_tag: NodeTag::Protocol,
                semantic_form,
                semantic_type: Some(boolean.into()),
                declaration: Some(declaration),
                owner: None,
                body,
            },
        )?;
        self.record(key.clone(), OccurrenceRole::Declaration, location.clone())?;
        Ok(key)
    }

    fn protocol_node_for(
        &mut self,
        protocol: &ProtocolInput<'_>,
        law: &OperationLaw,
        owner: Option<EffectiveId>,
        members: ProtocolClauseMembers<'_>,
        location: &Location,
    ) -> Result<Option<NodeRef>, SemanticCheckRefusal> {
        let previous = self
            .active_protocol
            .replace(protocol.form.name.name.clone());
        let deferring = members.lower_required.is_some();
        let result = self.protocol_node(protocol, law, owner, members, location);
        // A deferring protocol records a partial entry while it waits for its
        // temporal clauses; any exit but the keyed clause drops it.
        if deferring && !matches!(result, Ok(Some(_))) {
            self.protocol_members
                .remove(protocol.form.name.name.as_str());
        }
        self.active_protocol = previous;
        result
    }

    /// The nodes of one protocol whose every part is written, and its
    /// `protocol_clause` node's key.
    #[implements("FR-212-AC-3")]
    fn protocol_node(
        &mut self,
        protocol: &ProtocolInput<'_>,
        law: &OperationLaw,
        owner: Option<EffectiveId>,
        mut members: ProtocolClauseMembers<'_>,
        location: &Location,
    ) -> Result<Option<NodeRef>, SemanticCheckRefusal> {
        // A protocol that does not defer resolves its requirements first.
        let mut requirements = if members.lower_required.is_none() {
            match self.required_temporal_keys(protocol, location)? {
                Some(keys) => Some(keys),
                None => return Ok(None),
            }
        } else {
            None
        };
        let name = protocol.form.name.name.as_str();
        let slots = &protocol.checked.slots;
        let owner_model = owner
            .map(|owner| self.object_node(owner, location))
            .transpose()?;
        let boolean = self.type_node(&ValueType::Boolean, location)?;
        let operation = |operator: &'static str,
                         exact: crate::check::exact_ops::Exact<'_>|
         -> Result<Operation, SemanticCheckRefusal> {
            Ok(Operation {
                laws: vec![law.clone()],
                member: Some(Member::ProfileOperator {
                    operator: identifier(operator, location, exact)?,
                }),
                ..Operation::plain("filament.op.protocol.control")
            })
        };
        let unchecked = || fault(location, KeyFault::UncheckedProtocolFact);

        // The binders readable at the clause: `over` at level 0 and the
        // `each` trigger at level 1 (FR-464 "Binders", "Level"). The `run`
        // tree binds none yet, so `finish`'s closing record follows them.
        let over =
            self.protocol_binder(slots.binders.first().ok_or_else(unchecked)?, 0, 0, location)?;
        let trigger = match protocol.form.activation {
            ActivationForm::Origin => None,
            ActivationForm::Each { .. } => Some(self.protocol_binder(
                slots.binders.get(1).ok_or_else(unchecked)?,
                1,
                1,
                location,
            )?),
        };
        let mut readable: Vec<Binder> = [Some(over.clone()), trigger.clone()]
            .into_iter()
            .flatten()
            .collect();
        let guard = self.activation_guard(protocol, over.clone(), trigger.clone())?;
        let captures = self.capture_records(protocol, &mut readable)?;

        let roles_by_name = self.role_nodes(
            protocol,
            &operation("role", self.exact())?,
            &readable,
            boolean.clone(),
        )?;
        let relationships = protocol
            .checked
            .relationships
            .iter()
            .map(|relationship| self.model_node(relationship.key(), location))
            .collect::<Result<Vec<_>, _>>()?;
        let (channels, queues, named_channels) = self.channel_nodes(
            protocol,
            &ChannelOperations {
                channel: operation("channel", self.exact())?,
                queue: operation("queue", self.exact())?,
            },
            &roles_by_name,
            &readable,
            boolean.clone(),
        )?;
        let compensate = operation("compensate", self.exact())?;
        let run = self.run_nodes(
            protocol,
            &RunInputs {
                law,
                roles: &roles_by_name,
                channels: &named_channels,
                attempts: members.attempts,
                compensate: &compensate,
                compensation_anchors: members.compensations,
                clause_binders: &readable,
                boolean: boolean.clone(),
            },
        )?;
        let roles: Vec<NodeKey> = sorted(roles_by_name.iter().map(|(_, key)| key.clone()));
        let compensation_keys = self.compensation_nodes(
            protocol,
            &compensate,
            &roles_by_name,
            &run.nodes,
            &readable,
            boolean.clone(),
            members.compensations,
            &run.compensations,
        )?;
        let named_roles: BTreeMap<String, NodeKey> = roles_by_name.iter().cloned().collect();
        let finish = self.finish_node(
            protocol,
            &operation("finish", self.exact())?,
            &run.readable,
            boolean.clone(),
        )?;
        let terminal = self.terminal_node(
            protocol,
            &operation("terminal", self.exact())?,
            &readable,
            trigger.clone(),
            boolean.clone(),
        )?;
        let compensations = sorted(compensation_keys.values().cloned());
        let terminal_key = terminal.clone();
        let finish_node = protocol.checked.finish.as_ref().ok_or_else(unchecked)?.0;
        let mut nodes = run.nodes;
        nodes.insert(finish_node, finish.clone());
        // FR-375: a refinement's classes of a compensation template name the
        // template's node by its declaration.
        for (index, key) in &compensation_keys {
            let declaration = protocol
                .checked
                .obligations
                .compensations()
                .get(*index)
                .and_then(|template| {
                    protocol.form.declarations.iter().position(|declaration| {
                        declaration.kind == ProtocolNodeKind::CompensateTemplate
                            && declaration.name.name == template.name()
                    })
                })
                .ok_or_else(unchecked)?;
            nodes.insert(
                ProtocolNodeId::new(declaration),
                NodeRef::Admitted(key.clone()),
            );
        }
        let run = run.root;

        let activation = match &trigger {
            None => GroupTerm::new(vec![member("kind", self.text_literal("origin", location)?)]),
            Some(trigger) => {
                let mut members = vec![
                    member("kind", self.text_literal("each", location)?),
                    member(
                        "trigger",
                        LeafTerm::reference_node(trigger.parameter.clone()),
                    ),
                ];
                members.extend(guard.map(|guard| member("guard", guard)));
                GroupTerm::new(members)
            }
        };
        let scheduling = match slots.scheduling {
            CheckedScheduling::Fair => empty_group(),
            CheckedScheduling::Adversarial => {
                BindingValue::Group(GroupTerm::new(vec![GroupMember::Leaf(
                    self.text_literal("adversarial", location)?,
                )]))
            }
        };
        // Record the nodes a deferred temporal clause's protocol targets
        // name, lower the clauses this protocol requires, then key them. The
        // final insert below replaces this partial entry. Root targets retain
        // this pending clause reference for graph settlement.
        if let Some(lower_required) = members.lower_required.take() {
            let pending_clause = match self.protocol_keys.get(protocol.source_index) {
                Some(ProtocolKey::Keyed(pending @ NodeRef::Pending(_))) => pending.clone(),
                _ => return Err(fault(location, super::KeyFault::UnresolvedDraft)),
            };
            self.protocol_members.insert(
                name.to_owned(),
                ProtocolMembers {
                    clause: pending_clause,
                    nodes: nodes.clone(),
                    channels: named_channels.iter().cloned().collect(),
                    roles: named_roles.clone(),
                    compensations: compensation_keys.clone(),
                    terminal: terminal_key.clone(),
                    binders: Vec::new(),
                    expressions: Vec::new(),
                },
            );
            let active = self.active_protocol.take();
            let mut required: Vec<usize> = protocol
                .checked
                .requirements
                .iter()
                .map(|requirement| requirement.temporal())
                .collect();
            required.sort_unstable();
            required.dedup();
            for temporal in required {
                lower_required(self, temporal);
            }
            self.active_protocol = active;
        }
        let requirements = match requirements.take() {
            Some(keys) => keys,
            None => match self.required_temporal_keys(protocol, location)? {
                Some(keys) => keys,
                None => return Ok(None),
            },
        };
        let clause = self.protocol_member_ref(
            location,
            "protocol_clause",
            boolean.clone(),
            vec![identifier(name, location, self.exact())?],
            owner_model,
            BodyTerm::application(
                Operator::ProtocolControl,
                operation("protocol", self.exact())?,
                boolean,
                vec![
                    MemberTerm::bound("over", LeafTerm::reference_node(over.parameter)),
                    MemberTerm::binding("activation", BindingValue::Group(activation)),
                    MemberTerm::binding("captures", BindingValue::Tuple(captures)),
                    MemberTerm::binding("roles", BindingValue::Group(GroupTerm::references(roles))),
                    MemberTerm::binding(
                        "relationships",
                        BindingValue::Group(GroupTerm::references(sorted(relationships))),
                    ),
                    MemberTerm::binding(
                        "channels",
                        BindingValue::Group(GroupTerm::references(channels)),
                    ),
                    MemberTerm::binding(
                        "queues",
                        BindingValue::Group(GroupTerm::references(queues)),
                    ),
                    MemberTerm::binding(
                        "requirements",
                        BindingValue::Group(GroupTerm::references_nodes(sorted_nodes(
                            requirements.iter().cloned(),
                        ))),
                    ),
                    MemberTerm::binding(
                        "compensations",
                        BindingValue::Group(GroupTerm::references(compensations)),
                    ),
                    MemberTerm::binding(
                        "terminal",
                        terminal.map_or_else(empty_group, |terminal| {
                            BindingValue::Group(GroupTerm::references_nodes([terminal]))
                        }),
                    ),
                    MemberTerm::binding("scheduling", scheduling),
                    MemberTerm::bound("run", LeafTerm::reference_node(run)),
                    MemberTerm::bound("finish", LeafTerm::reference_node(finish)),
                ],
            ),
        )?;
        if self.scope.authoring.is_some() {
            self.authoring_owner_site(location, location, &clause, OccurrenceRole::Declaration);
            if let Some(expressions) = self.protocol_expression_binders.get(name) {
                for expression in expressions {
                    self.authoring_owner_site(
                        expression.location(),
                        location,
                        &clause,
                        OccurrenceRole::Declaration,
                    );
                }
            }
        }
        self.protocol_members.insert(
            name.to_owned(),
            ProtocolMembers {
                clause: clause.clone(),
                nodes,
                channels: named_channels.into_iter().collect(),
                roles: named_roles,
                compensations: compensation_keys,
                terminal: terminal_key,
                binders: self.protocol_binder_keys.remove(name).unwrap_or_default(),
                expressions: self
                    .protocol_expression_binders
                    .remove(name)
                    .unwrap_or_default(),
            },
        );
        Ok(Some(clause))
    }

    /// The `guard` term of the `activation on each` guard of `protocol`
    /// (FR-464 "Clause body"), or `None` for an `origin` activation and an
    /// `each` without a guard. The guard is checked over the activation
    /// binder and `over`, in that order (FSpec FR-464 stage
    /// `protocol-activation`), so its local slot 0 is the trigger and slot 1
    /// is `over`; the checker bars a read of `over`.
    fn activation_guard(
        &mut self,
        protocol: &ProtocolInput<'_>,
        over: Binder,
        trigger: Option<Binder>,
    ) -> Result<Option<LeafTerm>, SemanticCheckRefusal> {
        let CheckedActivation::OnEach {
            guard: Some(guard),
            guard_slot_names,
            ..
        } = &protocol.checked.obligations.activation()
        else {
            return Ok(None);
        };
        let unchecked = || fault(&protocol.location(), KeyFault::UncheckedProtocolFact);
        let trigger = trigger.ok_or_else(unchecked)?;
        let slots = &protocol.checked.slots;
        let stage: Vec<String> = [slots.binders.get(1), slots.binders.first()]
            .into_iter()
            .map(|binder| binder.map(|binder| binder.name().to_owned()))
            .collect::<Option<_>>()
            .ok_or_else(unchecked)?;
        let slot_names = checked_slot_names(guard_slot_names, &stage, &protocol.location())?;
        let scope = [Binder { slot: 0, ..trigger }, Binder { slot: 1, ..over }];
        let mut binders = Binders::new(slot_names, &scope);
        self.expression(guard.root(), &mut binders).map(Some)
    }

    /// The `captures` Tuple of `protocol` (FR-464 "Clause body"): one Group
    /// of `binder` and `initializer` per capture, in evaluation order. Each
    /// capture binder is a `parameter` at the level of the binders readable
    /// before it, `over` and the trigger first, and joins `readable`; its
    /// initializer is read over those binders alone (stage
    /// `protocol-capture`).
    fn capture_records(
        &mut self,
        protocol: &ProtocolInput<'_>,
        readable: &mut Vec<Binder>,
    ) -> Result<TupleTerm, SemanticCheckRefusal> {
        let name = protocol.form.name.name.as_str();
        let slots = &protocol.checked.slots;
        let declared_names: Vec<String> = slots
            .binders
            .iter()
            .map(|binder| binder.name().to_owned())
            .collect();
        let checked: Vec<_> = protocol
            .checked
            .obligations
            .captures()
            .iter()
            .filter(|capture| capture.owner() == CaptureOwner::Protocol)
            .collect();
        if checked.len() != protocol.form.captures.len() {
            return Err(fault(&protocol.location(), KeyFault::UncheckedProtocolFact));
        }
        let mut records = Vec::with_capacity(checked.len());
        for capture in checked {
            let location = protocol_location(name, ProtocolSite::Capture(capture.name()));
            let slot = readable.len();
            let declared = slots
                .binders
                .get(slot)
                .ok_or_else(|| fault(&location, KeyFault::UncheckedProtocolFact))?;
            let binder = self.protocol_binder(declared, slot, slot, &location)?;
            let stage = declared_names
                .get(..slot)
                .ok_or_else(|| fault(&location, KeyFault::UncheckedProtocolFact))?;
            let slot_names = checked_slot_names(capture.slot_names(), stage, &location)?;
            let mut binders = Binders::new(slot_names, readable);
            let initializer = self.expression(capture.initializer().root(), &mut binders)?;
            readable.push(binder.clone());
            records.push(TupleMember::Group(GroupTerm::new(vec![
                member("binder", LeafTerm::reference_node(binder.parameter)),
                member("initializer", initializer),
            ])));
        }
        Ok(TupleTerm::new(records))
    }

    /// The `role` nodes of `protocol` (FR-465 "Role") with each role's name,
    /// in source order. A role on a model type refers to that type's model
    /// node. A static role's `replication` Group is empty; a replicated role's
    /// holds its population, `max`, binder, lifetime and, for `until`, the
    /// term. A whole-model role uses its selected package identity as text. A
    /// role on a Port adds the `model_member` Group of the Port's `package`
    /// and `node` texts.
    fn role_nodes(
        &mut self,
        protocol: &ProtocolInput<'_>,
        operation: &Operation,
        readable: &[Binder],
        boolean: NodeKey,
    ) -> Result<Vec<(String, NodeKey)>, SemanticCheckRefusal> {
        let name = protocol.form.name.name.as_str();
        let mut roles = Vec::with_capacity(protocol.checked.roles.len());
        for (index, role) in protocol.checked.roles.iter().enumerate() {
            let location = protocol_location(name, ProtocolSite::Role(role.name()));
            let unchecked = || fault(&location, KeyFault::UncheckedProtocolFact);
            let model = match role.context() {
                Some(context) => LeafTerm::reference(self.object_node(context.clone(), &location)?),
                None if !role.replicated() => {
                    self.text_literal(role.model_selection().ok_or_else(unchecked)?, &location)?
                }
                None => return Err(unchecked()),
            };
            let replication = if role.replicated() {
                self.replication(
                    protocol,
                    index,
                    role.context().cloned().ok_or_else(unchecked)?,
                    readable,
                    &location,
                )?
            } else {
                empty_group()
            };
            let selected_port = match &role.model_member() {
                Some(port) => Some(BindingValue::Group(GroupTerm::new(vec![
                    member("package", self.text_literal(&port.package, &location)?),
                    member("node", self.text_literal(&port.node, &location)?),
                ]))),
                None => None,
            };
            let declaration = vec![
                identifier(name, &location, self.exact())?,
                identifier("role", &location, self.exact())?,
                identifier(role.name(), &location, self.exact())?,
            ];
            let mut bindings = vec![
                MemberTerm::bound("model", model),
                MemberTerm::binding("replication", replication),
            ];
            if let Some(port) = selected_port {
                bindings.push(MemberTerm::binding("model_member", port));
            }
            if role.observe_only() {
                bindings.push(MemberTerm::bound(
                    "boundary",
                    self.text_literal("observe-only", &location)?,
                ));
            }
            let key = self.protocol_member(
                &location,
                "role",
                boolean.clone(),
                declaration,
                None,
                BodyTerm::application(
                    Operator::ProtocolControl,
                    operation.clone(),
                    boolean.clone(),
                    bindings,
                ),
            )?;
            if self.scope.authoring.is_some() {
                self.authoring_owner_site(
                    &location,
                    &location,
                    &key.clone().into(),
                    OccurrenceRole::Declaration,
                );
            }
            roles.push((role.name().to_owned(), key));
        }
        Ok(roles)
    }

    /// The `replication` Group of the replicated role at `index` of
    /// `protocol`, over the object type `context` (FR-465 "Role"): its
    /// binder, named by the role, is at the level the `readable` binders'
    /// count fixes, and an `until` term is read over them and that binder.
    fn replication(
        &mut self,
        protocol: &ProtocolInput<'_>,
        index: usize,
        context: EffectiveId,
        readable: &[Binder],
        location: &Location,
    ) -> Result<BindingValue, SemanticCheckRefusal> {
        let unchecked = || fault(location, KeyFault::UncheckedProtocolFact);
        let role = protocol.checked.roles.get(index).ok_or_else(unchecked)?;
        let replicated = protocol
            .form
            .roles
            .get(index)
            .and_then(|role| role.replicated.as_ref())
            .ok_or_else(unchecked)?;
        let checked = protocol
            .checked
            .slots
            .roles
            .iter()
            .find(|checked| checked.role() == index)
            .ok_or_else(unchecked)?;
        let semantic_type = self.binder_type(&ValueType::Reference(context), None, location)?;
        let parameter =
            self.parameter(role.name(), readable.len(), semantic_type.clone(), location)?;
        if self.scope.authoring.is_some() {
            self.authoring_bound_parameter(
                crate::check::authoring::binding_site(location, readable.len()),
                location,
                &parameter,
            );
        }
        let mut members = vec![
            member(
                "population",
                self.text_literal(&replicated.population.name, location)?,
            ),
            member(
                "max",
                self.integer_literal(Integer::from(checked.max()), location)?,
            ),
            member("binder", LeafTerm::reference(parameter.clone())),
        ];
        match &checked.lifetime() {
            CheckedLifetime::Workflow => {
                members.push(member("lifetime", self.text_literal("workflow", location)?));
            }
            CheckedLifetime::Scope(_) => {
                members.push(member("lifetime", self.text_literal("scope", location)?));
            }
            CheckedLifetime::Until {
                predicate,
                slot_names: checked_names,
            } => {
                members.push(member("lifetime", self.text_literal("until", location)?));
                let mut stage: Vec<String> = protocol
                    .checked
                    .slots
                    .binders
                    .iter()
                    .take(readable.len())
                    .map(|binder| binder.name().to_owned())
                    .collect();
                stage.push(role.name().to_owned());
                let slot_names = checked_slot_names(checked_names, &stage, location)?;
                let mut scope = readable.to_vec();
                scope.push(Binder {
                    slot: readable.len(),
                    parameter: parameter.into(),
                    semantic_type: semantic_type.into(),
                });
                let mut binders = Binders::new(slot_names, &scope);
                members.push(member(
                    "until",
                    self.expression(predicate.root(), &mut binders)?,
                ));
            }
        }
        Ok(BindingValue::Group(GroupTerm::new(members)))
    }

    /// The compensation template nodes of `protocol` (FR-383-AC-8 and
    /// FSpec FR-466). Every checked stage is emitted from its checked body;
    /// each introduced binder is a parameter at its stage-local level. A
    /// template an `await` already read (`built`) is not written again.
    #[allow(clippy::too_many_arguments)]
    fn compensation_nodes(
        &mut self,
        protocol: &ProtocolInput<'_>,
        operation: &Operation,
        roles: &[(String, NodeKey)],
        controls: &BTreeMap<ProtocolNodeId, NodeRef>,
        readable: &[Binder],
        boolean: NodeKey,
        anchors: &[CompensationNodes],
        built: &BTreeMap<usize, NodeKey>,
    ) -> Result<BTreeMap<usize, NodeKey>, SemanticCheckRefusal> {
        let count = protocol.checked.obligations.compensations().len();
        let mut keys = BTreeMap::new();
        for index in 0..count {
            let key = match built.get(&index) {
                Some(key) => key.clone(),
                None => self.compensation_node(
                    protocol,
                    operation,
                    roles,
                    controls,
                    readable,
                    boolean.clone(),
                    anchors,
                    index,
                )?,
            };
            keys.insert(index, key);
        }
        Ok(keys)
    }

    /// The node of the compensation template at `index`.
    #[implements("FR-383-AC-70")]
    #[allow(clippy::too_many_arguments)]
    fn compensation_node(
        &mut self,
        protocol: &ProtocolInput<'_>,
        operation: &Operation,
        roles: &[(String, NodeKey)],
        controls: &BTreeMap<ProtocolNodeId, NodeRef>,
        readable: &[Binder],
        boolean: NodeKey,
        anchors: &[CompensationNodes],
        index: usize,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let name = protocol.form.name.name.as_str();
        let checked = protocol
            .checked
            .obligations
            .compensations()
            .get(index)
            .ok_or_else(|| fault(&protocol.location(), KeyFault::UncheckedProtocolFact))?;
        let location = protocol_location(name, ProtocolSite::Compensation(checked.name()));
        let unchecked = || fault(&location, KeyFault::UncheckedProtocolFact);
        let source = protocol
            .form
            .compensations
            .get(index)
            .ok_or_else(unchecked)?;
        let anchor = anchors
            .iter()
            .find(|anchor| anchor.declaration == index)
            .ok_or_else(unchecked)?
            .anchor
            .clone();
        let effect = controls
            .get(&checked.effect())
            .cloned()
            .ok_or_else(unchecked)?;
        let role = roles
            .get(checked.role())
            .map(|(_, key)| key.clone())
            .ok_or_else(unchecked)?;

        let trigger = checked.trigger();
        let mut binder_levels = BTreeMap::new();
        if let Some(input) = protocol.checked.slots.binders.first() {
            binder_levels.insert(input.name().to_owned(), 0);
        }
        let mut next_level = 1;
        if let CheckedActivation::OnEach { binder, .. } = &protocol.checked.obligations.activation()
        {
            binder_levels.insert(binder.clone(), next_level);
            next_level += 1;
        }
        for (capture, _) in self.protocol_capture_entries(protocol) {
            binder_levels.insert(capture, next_level);
            next_level += 1;
        }
        binder_levels.insert(checked.forward().name().to_owned(), next_level);
        next_level += 1;
        for (capture, _) in self.capture_entries(protocol, checked.registration_captures())? {
            binder_levels.insert(capture, next_level);
            next_level += 1;
        }
        binder_levels.insert(trigger.name().to_owned(), next_level);
        next_level += 1;
        for (capture, _) in self.capture_entries(protocol, checked.activation_captures())? {
            binder_levels.insert(capture, next_level);
            next_level += 1;
        }
        binder_levels.insert(checked.retry().earlier().name().to_owned(), next_level);
        next_level += 1;
        binder_levels.insert(checked.retry().later().name().to_owned(), next_level);
        next_level += 1;
        binder_levels.insert(checked.recover().binder().name().to_owned(), next_level);
        let mut binder_parameters = BTreeMap::new();
        for binder in readable {
            let declared = protocol
                .checked
                .slots
                .binders
                .get(binder.slot)
                .ok_or_else(unchecked)?;
            binder_parameters.insert(
                declared.name().to_owned(),
                (binder.parameter.clone(), binder.semantic_type.clone()),
            );
        }

        let mut args = Vec::with_capacity(13);
        args.push(MemberTerm::bound(
            "forward",
            LeafTerm::reference_node(effect),
        ));
        let forward = self.compensation_scope(
            &[(
                checked.forward().name().to_owned(),
                checked.forward().value_type(),
            )],
            &binder_levels,
            &mut binder_parameters,
            &location,
        )?;
        args.push(MemberTerm::bound(
            "forward_binder",
            LeafTerm::reference_node(forward.1[0].parameter.clone()),
        ));
        args.push(MemberTerm::bound("role", LeafTerm::reference(role)));
        args.push(MemberTerm::bound("operation", LeafTerm::reference(anchor)));
        args.push(MemberTerm::bound(
            "clock",
            self.text_literal(&source.clock.text, &location)?,
        ));

        let mut registration = Vec::with_capacity(checked.registration_captures().len());
        for (position, &capture_index) in checked.registration_captures().iter().enumerate() {
            let capture = protocol
                .checked
                .obligations
                .captures()
                .get(capture_index)
                .ok_or_else(unchecked)?;
            let mut entries =
                self.compensation_entries(protocol, checked, CaptureStage::Registration, position)?;
            entries.push((capture.name().to_owned(), capture.declared_type()));
            let (initializer, binder) = self.capture_initializer(
                capture,
                &entries,
                &binder_levels,
                &mut binder_parameters,
                &location,
                (name, readable),
            )?;
            registration.push(TupleMember::Group(GroupTerm::new(vec![
                member("binder", LeafTerm::reference_node(binder)),
                member("initializer", initializer),
            ])));
        }
        args.push(MemberTerm::binding(
            "registration_captures",
            BindingValue::Tuple(TupleTerm::new(registration)),
        ));

        let mut trigger_entries = vec![(trigger.name().to_owned(), trigger.value_type())];
        trigger_entries.extend(self.protocol_capture_entries(protocol));
        trigger_entries.extend(self.capture_entries(protocol, checked.registration_captures())?);
        let trigger_scope = self.compensation_scope(
            &trigger_entries,
            &binder_levels,
            &mut binder_parameters,
            &location,
        )?;
        self.authoring_compensation_body(
            checked.guard().root().location(),
            &location,
            name,
            readable,
            (&trigger_scope.0, &trigger_scope.1),
            &binder_levels,
        );
        let guard = self.expression(
            checked.guard().root(),
            &mut Binders::new(
                checked_slot_names(checked.guard_slot_names(), &trigger_scope.0, &location)?,
                &trigger_scope.1,
            ),
        )?;
        args.push(MemberTerm::binding(
            "trigger",
            BindingValue::Group(GroupTerm::new(vec![
                member(
                    "binder",
                    LeafTerm::reference_node(trigger_scope.1[0].parameter.clone()),
                ),
                member("guard", guard),
            ])),
        ));

        let mut activation = Vec::with_capacity(checked.activation_captures().len());
        for (position, &capture_index) in checked.activation_captures().iter().enumerate() {
            let capture = protocol
                .checked
                .obligations
                .captures()
                .get(capture_index)
                .ok_or_else(unchecked)?;
            let mut entries = vec![(trigger.name().to_owned(), trigger.value_type())];
            entries.extend(self.protocol_input_entries(protocol));
            entries.extend(self.protocol_capture_entries(protocol));
            entries.extend(self.capture_entries(protocol, checked.registration_captures())?);
            entries.extend(
                self.capture_entries(protocol, &checked.activation_captures()[..position])?,
            );
            entries.push((capture.name().to_owned(), capture.declared_type()));
            let (initializer, binder) = self.capture_initializer(
                capture,
                &entries,
                &binder_levels,
                &mut binder_parameters,
                &location,
                (name, readable),
            )?;
            activation.push(TupleMember::Group(GroupTerm::new(vec![
                member("binder", LeafTerm::reference_node(binder)),
                member("initializer", initializer),
            ])));
        }
        args.push(MemberTerm::binding(
            "activation_captures",
            BindingValue::Tuple(TupleTerm::new(activation)),
        ));
        args.push(MemberTerm::binding(
            "within",
            BindingValue::Group(GroupTerm::new(vec![
                member(
                    "lower",
                    self.integer_literal(Integer::from(checked.within().lower()), &location)?,
                ),
                member(
                    "upper",
                    self.integer_literal(Integer::from(checked.within().upper()), &location)?,
                ),
            ])),
        ));
        let attempt_type = self.type_node(checked.attempt_type(), &location)?;
        args.push(MemberTerm::binding(
            "attempts",
            BindingValue::Group(GroupTerm::new(vec![
                member(
                    "maximum",
                    self.integer_literal(Integer::from(checked.maximum_attempts()), &location)?,
                ),
                member("record_type", LeafTerm::reference(attempt_type)),
            ])),
        ));

        let mut retry_entries = vec![
            (
                checked.retry().earlier().name().to_owned(),
                checked.retry().earlier().value_type(),
            ),
            (
                checked.retry().later().name().to_owned(),
                checked.retry().later().value_type(),
            ),
        ];
        retry_entries.extend(self.protocol_capture_entries(protocol));
        retry_entries.extend(self.capture_entries(protocol, checked.registration_captures())?);
        retry_entries.extend(self.capture_entries(protocol, checked.activation_captures())?);
        let retry_scope = self.compensation_scope(
            &retry_entries,
            &binder_levels,
            &mut binder_parameters,
            &location,
        )?;
        self.authoring_compensation_body(
            checked.retry().relation().root().location(),
            &location,
            name,
            readable,
            (&retry_scope.0, &retry_scope.1),
            &binder_levels,
        );
        let relation = self.expression(
            checked.retry().relation().root(),
            &mut Binders::new(
                checked_slot_names(checked.retry().slot_names(), &retry_scope.0, &location)?,
                &retry_scope.1,
            ),
        )?;
        args.push(MemberTerm::binding(
            "retry",
            BindingValue::Group(GroupTerm::new(vec![
                member(
                    "earlier",
                    LeafTerm::reference_node(retry_scope.1[0].parameter.clone()),
                ),
                member(
                    "later",
                    LeafTerm::reference_node(retry_scope.1[1].parameter.clone()),
                ),
                member("relation", relation),
            ])),
        ));
        let commit = match checked.commit() {
            CheckedCommit::Never => empty_group(),
            CheckedCommit::Node(node) => {
                BindingValue::Group(GroupTerm::references_nodes([controls
                    .get(&node)
                    .cloned()
                    .ok_or_else(unchecked)?]))
            }
        };
        args.push(MemberTerm::binding("commit", commit));
        let recover = checked.recover();
        let mut recovery_entries = vec![(
            recover.binder().name().to_owned(),
            recover.binder().value_type(),
        )];
        recovery_entries.extend(self.protocol_capture_entries(protocol));
        recovery_entries.extend(self.capture_entries(protocol, checked.registration_captures())?);
        recovery_entries.extend(self.capture_entries(protocol, checked.activation_captures())?);
        let recovery_scope = self.compensation_scope(
            &recovery_entries,
            &binder_levels,
            &mut binder_parameters,
            &location,
        )?;
        self.authoring_compensation_body(
            recover.predicate().root().location(),
            &location,
            name,
            readable,
            (&recovery_scope.0, &recovery_scope.1),
            &binder_levels,
        );
        let predicate = self.expression(
            recover.predicate().root(),
            &mut Binders::new(
                checked_slot_names(recover.slot_names(), &recovery_scope.0, &location)?,
                &recovery_scope.1,
            ),
        )?;
        args.push(MemberTerm::binding(
            "recovery",
            BindingValue::Group(GroupTerm::new(vec![
                member(
                    "binder",
                    LeafTerm::reference_node(recovery_scope.1[0].parameter.clone()),
                ),
                member("predicate", predicate),
            ])),
        ));
        let key = self.protocol_member(
            &location,
            "compensation",
            boolean.clone(),
            vec![
                identifier(name, &location, self.exact())?,
                identifier("compensate", &location, self.exact())?,
                identifier(checked.name(), &location, self.exact())?,
            ],
            None,
            BodyTerm::temporal_application(
                operation.clone(),
                boolean.clone(),
                args,
                checked.temporal_profile().ok_or_else(unchecked)?,
            ),
        )?;
        if let Some(query) = &self.scope.authoring {
            let owner = NodeRef::from(key.clone());
            self.authoring_owner_site(&location, &location, &owner, OccurrenceRole::Declaration);
            let roots = [
                checked.guard().root(),
                checked.retry().relation().root(),
                recover.predicate().root(),
            ];
            let captures = checked
                .registration_captures()
                .iter()
                .chain(checked.activation_captures().iter())
                .filter_map(|index| protocol.checked.obligations.captures().get(*index))
                .map(|capture| capture.initializer().root());
            for root in roots.into_iter().chain(captures) {
                if !query.admit_source_work() {
                    break;
                }
                self.authoring_owner_site(
                    root.location(),
                    &location,
                    &owner,
                    OccurrenceRole::Declaration,
                );
            }
            for token in [
                &source.forward.name,
                &source.trigger.name,
                &source.retry.earlier.name,
                &source.retry.later.name,
                &source.recover.binder.name,
            ]
            .into_iter()
            .chain(
                source
                    .registration_captures
                    .iter()
                    .chain(&source.activation_captures)
                    .map(|capture| &capture.parameter.name),
            ) {
                if !query.admit_source_work() {
                    break;
                }
                let Some(level) = binder_levels.get(&token.name) else {
                    continue;
                };
                let Some((parameter, _)) = binder_parameters.get(&token.name) else {
                    continue;
                };
                let Some(parameter) = parameter.admitted() else {
                    continue;
                };
                let site = crate::check::authoring::binding_site(&location, *level);
                self.authoring_bound_parameter(site.clone(), &location, parameter);
                query.definition_with(token.span, || crate::check::authoring::Target::Binder(site));
            }
        }
        Ok(key)
    }

    /// The initializer of the compensation capture `capture` and the
    /// parameter node of its binder, the last of `entries`. The initializer
    /// reads every binder of `entries` before the capture's own.
    fn capture_initializer(
        &mut self,
        capture: &CheckedCapture,
        entries: &[(String, &ValueType)],
        levels: &BTreeMap<String, usize>,
        parameters: &mut BTreeMap<String, (NodeRef, NodeRef)>,
        location: &Location,
        (protocol, roots): (&str, &[Binder]),
    ) -> Result<(LeafTerm, NodeRef), SemanticCheckRefusal> {
        let unchecked = || fault(location, KeyFault::UncheckedProtocolFact);
        let (names, mut scope) = self.compensation_scope(entries, levels, parameters, location)?;
        let binder = scope.pop().ok_or_else(unchecked)?;
        let (_, readable) = names.split_last().ok_or_else(unchecked)?;
        let slot_names = checked_slot_names(capture.slot_names(), readable, location)?;
        self.authoring_compensation_body(
            capture.initializer().root().location(),
            location,
            protocol,
            roots,
            (readable, &scope),
            levels,
        );
        let initializer = self.expression(
            capture.initializer().root(),
            &mut Binders::new(slot_names, &scope),
        )?;
        Ok((initializer, binder.parameter))
    }

    fn authoring_compensation_body(
        &self,
        body: &Location,
        owner: &Location,
        protocol: &str,
        roots: &[Binder],
        (names, scope): (&[String], &[Binder]),
        levels: &BTreeMap<String, usize>,
    ) {
        use crate::check::authoring::binding_site;
        let Some(query) = &self.scope.authoring else {
            return;
        };
        let declaration = protocol_location(protocol, ProtocolSite::Declaration);
        query.with_state(|state| {
            for (name, binder) in names.iter().zip(scope) {
                if !state.charge(
                    1,
                    core::mem::size_of::<(super::BinderSite, super::BinderSite)>(),
                ) {
                    return;
                }
                let mut outer = None;
                for root in roots {
                    if !state.charge(1, 0) {
                        return;
                    }
                    if root.parameter == binder.parameter {
                        outer = Some(binding_site(&declaration, root.slot));
                        break;
                    }
                }
                let canonical =
                    outer.or_else(|| levels.get(name).map(|level| binding_site(owner, *level)));
                if let Some(canonical) = canonical {
                    state
                        .binder_aliases
                        .insert(binding_site(body, binder.slot), canonical);
                }
            }
        });
    }

    fn compensation_scope(
        &mut self,
        entries: &[(String, &ValueType)],
        levels: &BTreeMap<String, usize>,
        parameters: &mut BTreeMap<String, (NodeRef, NodeRef)>,
        location: &Location,
    ) -> Result<(Vec<String>, Vec<Binder>), SemanticCheckRefusal> {
        let names = entries
            .iter()
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>();
        let mut binders = Vec::with_capacity(entries.len());
        for (slot, (name, value_type)) in entries.iter().enumerate() {
            let semantic_type = self.binder_type(value_type, None, location)?;
            let level = *levels
                .get(name)
                .ok_or_else(|| fault(location, KeyFault::UncheckedProtocolFact))?;
            let parameter = if let Some((parameter, existing_type)) = parameters.get(name) {
                if *existing_type != NodeRef::from(semantic_type.clone()) {
                    return Err(fault(location, KeyFault::UncheckedProtocolFact));
                }
                parameter.clone()
            } else {
                let parameter: NodeRef = self
                    .parameter(name, level, semantic_type.clone(), location)?
                    .into();
                parameters.insert(
                    name.clone(),
                    (parameter.clone(), semantic_type.clone().into()),
                );
                parameter
            };
            binders.push(Binder {
                slot,
                parameter,
                semantic_type: semantic_type.into(),
            });
        }
        Ok((names, binders))
    }

    fn protocol_capture_entries<'p>(
        &self,
        protocol: &ProtocolInput<'p>,
    ) -> Vec<(String, &'p ValueType)> {
        protocol
            .checked
            .obligations
            .captures()
            .iter()
            .filter(|capture| capture.owner() == CaptureOwner::Protocol)
            .map(|capture| (capture.name().to_owned(), capture.declared_type()))
            .collect()
    }

    fn protocol_input_entries<'p>(
        &self,
        protocol: &ProtocolInput<'p>,
    ) -> Vec<(String, &'p ValueType)> {
        protocol
            .checked
            .slots
            .binders
            .first()
            .map(|input| vec![(input.name().to_owned(), input.value_type())])
            .unwrap_or_default()
    }

    fn capture_entries<'p>(
        &self,
        protocol: &ProtocolInput<'p>,
        indices: &[usize],
    ) -> Result<Vec<(String, &'p ValueType)>, SemanticCheckRefusal> {
        indices
            .iter()
            .map(|&index| {
                let capture = protocol
                    .checked
                    .obligations
                    .captures()
                    .get(index)
                    .ok_or_else(|| fault(&protocol.location(), KeyFault::UncheckedProtocolFact))?;
                Ok((capture.name().to_owned(), capture.declared_type()))
            })
            .collect()
    }

    fn compensation_entries<'p>(
        &self,
        protocol: &ProtocolInput<'p>,
        checked: &'p CheckedCompensation,
        stage: CaptureStage,
        position: usize,
    ) -> Result<Vec<(String, &'p ValueType)>, SemanticCheckRefusal> {
        let mut entries = Vec::new();
        match stage {
            CaptureStage::Registration => {
                entries.push((
                    checked.forward().name().to_owned(),
                    checked.forward().value_type(),
                ));
                if let Some(input) = protocol.checked.slots.binders.first() {
                    entries.push((input.name().to_owned(), input.value_type()));
                }
                if let CheckedActivation::OnEach {
                    binder,
                    record_type,
                    ..
                } = &protocol.checked.obligations.activation()
                {
                    entries.push((binder.clone(), &**record_type));
                }
                entries.extend(self.protocol_capture_entries(protocol));
                entries.extend(
                    self.capture_entries(protocol, &checked.registration_captures()[..position])?,
                );
            }
            CaptureStage::Activation => {
                entries.push((
                    checked.trigger().name().to_owned(),
                    checked.trigger().value_type(),
                ));
                entries.extend(self.protocol_capture_entries(protocol));
                entries.extend(self.capture_entries(protocol, checked.registration_captures())?);
                entries.extend(
                    self.capture_entries(protocol, &checked.activation_captures()[..position])?,
                );
            }
            CaptureStage::Protocol => {}
        }
        Ok(entries)
    }

    /// The `channel` nodes of `protocol` (FR-465 "Channel") by channel
    /// name, and the one `queue` node of each
    /// (FR-465 "Queue"), ascending by digest.
    /// A queue is declared by its channel's `capacity` and `overflow`, so it
    /// has no declaration and one `generated` occurrence at the channel's
    /// region.
    fn channel_nodes(
        &mut self,
        protocol: &ProtocolInput<'_>,
        operations: &ChannelOperations,
        roles: &[(String, NodeKey)],
        readable: &[Binder],
        boolean: NodeKey,
    ) -> Result<ChannelNodes, SemanticCheckRefusal> {
        let name = protocol.form.name.name.as_str();
        let mut named = Vec::with_capacity(protocol.checked.channels.len());
        let mut channels = Vec::with_capacity(protocol.checked.channels.len());
        let mut queues = Vec::with_capacity(protocol.checked.channels.len());
        for channel in &protocol.checked.channels {
            let location = protocol_location(name, ProtocolSite::Channel(channel.name()));
            let end = |role: &str| {
                roles
                    .iter()
                    .find(|(declared, _)| declared == role)
                    .map(|(_, key)| LeafTerm::reference(key.clone()))
                    .ok_or_else(|| fault(&location, KeyFault::UncheckedProtocolFact))
            };
            let from = end(channel.from())?;
            let to = end(channel.to())?;
            let carries = self.type_node(channel.carries(), &location)?;
            let ordering = self.ordering(channel, carries.clone(), readable, &location)?;
            let delivery = self.text_literal(&delivery_text(channel.delivery()), &location)?;
            let declaration = vec![
                identifier(name, &location, self.exact())?,
                identifier("channel", &location, self.exact())?,
                identifier(channel.name(), &location, self.exact())?,
            ];
            let mut channel_members = vec![
                MemberTerm::bound("from", from),
                MemberTerm::bound("to", to),
                MemberTerm::bound("carries", LeafTerm::reference(carries)),
                MemberTerm::binding("ordering", ordering),
                MemberTerm::bound("delivery", delivery),
            ];
            if let Some(connection) = &channel.connection() {
                let connection = self.model_node(connection, &location)?;
                channel_members.push(MemberTerm::bound(
                    "connection",
                    LeafTerm::reference(connection),
                ));
            }
            let key = self.protocol_member(
                &location,
                "channel",
                boolean.clone(),
                declaration,
                None,
                BodyTerm::application(
                    Operator::ProtocolControl,
                    operations.channel.clone(),
                    boolean.clone(),
                    channel_members,
                ),
            )?;
            if let CheckedOrdering::Fifo(fifo) = channel.ordering() {
                if self.scope.authoring.is_some() {
                    self.authoring_owner_site(
                        fifo.key().root().location(),
                        &location,
                        &key.clone().into(),
                        OccurrenceRole::Declaration,
                    );
                }
            }
            channels.push(key.clone());
            named.push((channel.name().to_owned(), key.clone()));
            queues.push(self.queue_node(operations, channel, key, boolean.clone(), &location)?);
        }
        Ok((sorted(channels), sorted(queues), named))
    }

    /// The `ordering` Group of `channel`: `unordered`, or `fifo` with the
    /// message binder, at the level the `readable` binders' count fixes, and
    /// the key read over that binder alone.
    fn ordering(
        &mut self,
        channel: &CheckedChannel,
        carries: NodeKey,
        readable: &[Binder],
        location: &Location,
    ) -> Result<BindingValue, SemanticCheckRefusal> {
        let kind = |this: &mut Self, text: &str| -> Result<GroupMember, SemanticCheckRefusal> {
            Ok(member("kind", this.text_literal(text, location)?))
        };
        match &channel.ordering() {
            CheckedOrdering::Unordered => Ok(BindingValue::Group(GroupTerm::new(vec![kind(
                self,
                "unordered",
            )?]))),
            CheckedOrdering::Fifo(fifo) => {
                let binder = fifo.binder();
                let key = fifo.key();
                let parameter =
                    self.parameter(binder, readable.len(), carries.clone(), location)?;
                if self.scope.authoring.is_some() {
                    let site = super::super::authoring::binding_site(key.root().location(), 0);
                    self.authoring_bound_parameter(site, location, &parameter);
                }
                let slot_names = [binder.to_owned()];
                let mut binders = Binders::new(
                    &slot_names,
                    &[Binder {
                        slot: 0,
                        parameter: parameter.clone().into(),
                        semantic_type: carries.into(),
                    }],
                );
                let key = self.expression(key.root(), &mut binders)?;
                Ok(BindingValue::Group(GroupTerm::new(vec![
                    kind(self, "fifo")?,
                    member("binder", LeafTerm::reference(parameter)),
                    member("key", key),
                ])))
            }
        }
    }

    /// The `queue` node of `channel`, whose node is `key`.
    fn queue_node(
        &mut self,
        operations: &ChannelOperations,
        channel: &CheckedChannel,
        key: NodeKey,
        boolean: NodeKey,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let capacity = match channel.capacity() {
            ChannelCapacity::Literal(value) => GroupTerm::new(vec![
                member("kind", self.text_literal("literal", location)?),
                member(
                    "value",
                    self.integer_literal(Integer::from(*value), location)?,
                ),
            ]),
            ChannelCapacity::Symbolic(name) => GroupTerm::new(vec![
                member("kind", self.text_literal("symbolic", location)?),
                member("name", self.text_literal(name, location)?),
            ]),
        };
        let (overflow, loss) = match channel.overflow() {
            ChannelOverflow::Reject => ("reject", None),
            ChannelOverflow::Block => ("block", None),
            ChannelOverflow::Loss(selector) => ("loss", Some(loss_text(selector))),
        };
        let loss = match loss {
            None => empty_group(),
            Some(selector) => BindingValue::Group(GroupTerm::new(vec![GroupMember::Leaf(
                self.text_literal(selector, location)?,
            )])),
        };
        let overflow = self.text_literal(overflow, location)?;
        let queue = self.insert_content_key(
            location,
            NodeContent {
                owner_model: None,
                node_tag: NodeTag::Protocol,
                semantic_form: "queue",
                semantic_type: Some(boolean.clone().into()),
                declaration: None,
                owner: None,
                body: BodyTerm::application(
                    Operator::ProtocolControl,
                    operations.queue.clone(),
                    boolean,
                    vec![
                        MemberTerm::bound("channel", LeafTerm::reference(key)),
                        MemberTerm::binding("capacity", BindingValue::Group(capacity)),
                        MemberTerm::bound("overflow", overflow),
                        MemberTerm::binding("loss", loss),
                    ],
                ),
            },
        )?;
        self.record(queue.clone(), OccurrenceRole::Generated, location.clone())?;
        Ok(queue)
    }

    /// The `finish` obligation node of `protocol` (FR-465 "Finish"): its
    /// closing record binder, at the level `readable`'s length fixes, and its
    /// constraint, read over `readable` and that binder.
    fn finish_node(
        &mut self,
        protocol: &ProtocolInput<'_>,
        operation: &Operation,
        readable: &[Binder],
        boolean: NodeKey,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        let name = protocol.form.name.name.as_str();
        let checked = protocol.checked;
        let (finish, finish_name) = checked
            .finish
            .as_ref()
            .ok_or_else(|| fault(&protocol.location(), KeyFault::UncheckedProtocolFact))?;
        let location = protocol_location(name, ProtocolSite::Finish(finish_name));
        let unchecked = || fault(&location, KeyFault::UncheckedProtocolFact);
        let (slot, closing) = checked
            .slots
            .binders
            .iter()
            .enumerate()
            .find(|(_, binder)| binder.node() == Some(*finish))
            .ok_or_else(unchecked)?;
        let binder = self.protocol_binder(closing, slot, readable.len(), &location)?;
        let mut scope = readable.to_vec();
        scope.push(binder.clone());
        let stage: Vec<String> = checked
            .slots
            .binders
            .iter()
            .map(|binder| binder.name().to_owned())
            .collect();
        let body = protocol.finish_body().ok_or_else(unchecked)?;
        let slot_names = checked_slot_names(body.slot_names(), &stage, &location)?;
        let mut binders = Binders::new(slot_names, &scope);
        let constraint = self.expression(body.body().root(), &mut binders)?;
        let declaration = vec![
            identifier(name, &location, self.exact())?,
            identifier("finish", &location, self.exact())?,
            identifier(finish_name, &location, self.exact())?,
        ];
        self.protocol_member_ref(
            &location,
            "obligation",
            boolean.clone(),
            declaration,
            None,
            BodyTerm::application(
                Operator::ProtocolControl,
                operation.clone(),
                boolean,
                vec![
                    MemberTerm::bound("binder", LeafTerm::reference_node(binder.parameter)),
                    MemberTerm::bound("constraint", constraint),
                ],
            ),
        )
    }

    /// The `terminal` obligation node of `protocol` (FR-465 "Terminal"), or
    /// `None` when it writes no `terminal` member: `mode` is `any` or
    /// `when`, and `condition` the checked predicate for `when` and an empty
    /// optional for `any`. The condition reads `over` and, under an `origin`
    /// activation, the protocol captures, and no other binder (FSpec FR-464
    /// stage `terminal`), so under `each` its scope is `over` alone.
    fn terminal_node(
        &mut self,
        protocol: &ProtocolInput<'_>,
        operation: &Operation,
        readable: &[Binder],
        trigger: Option<Binder>,
        boolean: NodeKey,
    ) -> Result<Option<NodeRef>, SemanticCheckRefusal> {
        let name = protocol.form.name.name.as_str();
        let location = protocol_location(name, ProtocolSite::Terminal);
        let (mode, condition) = match &protocol.checked.slots.terminal {
            CheckedTerminalMember::None => return Ok(None),
            CheckedTerminalMember::Any => ("any", None),
            CheckedTerminalMember::When {
                predicate,
                slot_names,
            } => ("when", Some((predicate, slot_names))),
        };
        let condition = match condition {
            None => MemberTerm::binding("condition", empty_group()),
            Some((body, checked_names)) => {
                let scope: Vec<Binder> = match trigger {
                    None => readable.to_vec(),
                    Some(_) => readable.iter().take(1).cloned().collect(),
                };
                let stage: Vec<String> = protocol
                    .checked
                    .slots
                    .binders
                    .iter()
                    .map(|binder| binder.name().to_owned())
                    .collect();
                let slot_names = checked_slot_names(checked_names, &stage, &location)?;
                let mut binders = Binders::new(slot_names, &scope);
                let term = self.expression(body.root(), &mut binders)?;
                MemberTerm::binding(
                    "condition",
                    BindingValue::Group(GroupTerm::new(vec![GroupMember::Leaf(term)])),
                )
            }
        };
        let declaration = vec![
            identifier(name, &location, self.exact())?,
            identifier("terminal", &location, self.exact())?,
        ];
        let mode = MemberTerm::bound("mode", self.text_literal(mode, &location)?);
        self.protocol_member_ref(
            &location,
            "obligation",
            boolean.clone(),
            declaration,
            None,
            BodyTerm::application(
                Operator::ProtocolControl,
                operation.clone(),
                boolean,
                vec![mode, condition],
            ),
        )
        .map(Some)
    }

    /// The carrier of a reference to the `protocol`-th declaration: a
    /// `reference` leaf to its node, typed as that node is, with one
    /// `expression` occurrence at the reference.
    pub(super) fn protocol_reference(
        &mut self,
        node: CheckedNode<'_>,
        protocol: usize,
    ) -> Result<super::CapturedLeaf, SemanticCheckRefusal> {
        let target = self.protocol_target(protocol, node.location())?;
        let semantic_type = self.type_node(&ValueType::Boolean, node.location())?;
        let key = self.insert_node(
            node.location(),
            NodeContent {
                owner_model: None,
                node_tag: NodeTag::Protocol,
                semantic_form: "protocol_reference",
                semantic_type: Some(semantic_type.into()),
                declaration: None,
                owner: None,
                body: BodyTerm::Leaf(LeafTerm::reference_node(target)),
            },
        )?;
        let record =
            self.selected_record(key.clone(), OccurrenceRole::Expression, node.location())?;
        let edge = self.captured_edge(Some(record), Vec::new(), Vec::new(), node.location())?;
        Ok(super::CapturedLeaf {
            term: LeafTerm::reference_node(key),
            edge: Some(edge),
        })
    }

    /// The carrier of a read of `field` at the `step`-th control node of the
    /// `protocol`-th declaration (FSpec FR-322 "Protocol step identity
    /// reads"): a `protocol`/`step_read` node keyed by the field and the
    /// control node it reads, typed as the option over the field's identity
    /// type node, with one `expression` occurrence at the read.
    #[implements("FSpec-FR-322-AC-480")]
    pub(super) fn step_read(
        &mut self,
        node: CheckedNode<'_>,
        field: filament_checked::node::StepIdentityField,
        protocol: usize,
        step: usize,
    ) -> Result<LeafTerm, SemanticCheckRefusal> {
        let location = node.location();
        let target = self
            .protocol_names
            .get(protocol)
            .and_then(|name| self.protocol_members.get(name))
            .and_then(|members| members.nodes.get(&ProtocolNodeId::new(step)))
            .cloned()
            .ok_or_else(|| {
                fault(
                    location,
                    KeyFault::StageFault(filament_semantic_value::catalog::InternalFault::new(
                        "check.step-read",
                        "read-protocol-lowered-before-reader",
                    )),
                )
            })?;
        let target = NodeRef::Admitted(require_admitted(target, location)?);
        let semantic_type = self.type_node(node.value_type(), location)?;
        let key = self.insert_node(
            location,
            NodeContent {
                owner_model: None,
                node_tag: NodeTag::Protocol,
                semantic_form: "step_read",
                semantic_type: Some(semantic_type.into()),
                declaration: None,
                owner: None,
                body: BodyTerm::StepRead(StepReadTerm::read(field, target)),
            },
        )?;
        self.record(key.clone(), OccurrenceRole::Expression, location.clone())?;
        Ok(LeafTerm::reference_node(key))
    }

    /// The identity type node of `field`'s kind: a `protocol`/
    /// `step_identity_type` node, one per kind.
    #[implements("FSpec-FR-322-AC-480")]
    pub(super) fn step_identity_type(
        &mut self,
        field: filament_checked::node::StepIdentityField,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        self.insert_node(
            location,
            NodeContent {
                owner_model: None,
                node_tag: NodeTag::Protocol,
                semantic_form: "step_identity_type",
                semantic_type: None,
                declaration: None,
                owner: None,
                body: BodyTerm::StepRead(StepReadTerm::identity_type(field)),
            },
        )
    }

    /// The node reference of the `protocol`-th declaration, which may be a
    /// lowering-local placeholder while a mixed recursion component is open.
    fn protocol_target(
        &self,
        protocol: usize,
        location: &Location,
    ) -> Result<NodeRef, SemanticCheckRefusal> {
        match self.protocol_keys.get(protocol) {
            Some(ProtocolKey::Keyed(target)) => Ok(target.clone()),
            Some(ProtocolKey::NotEmitted(construct)) => Err(not_emitted(*construct, location)),
            Some(ProtocolKey::Unkeyed) => Err(refuse(
                location,
                CheckCause::UnsupportedFeature {
                    loci: vec![location.clone()],
                },
            )),
            Some(ProtocolKey::Unselected) | None => Err(refuse(
                location,
                CheckCause::MissingSelection {
                    role: LawRole::ProtocolProfile,
                },
            )),
        }
    }

    /// The node key of the `protocol`-th declaration, or the refusal that
    /// the package selected no protocol profile for it to carry, or that it
    /// names a construct whose node is not written yet.
    pub(crate) fn protocol_key(
        &self,
        protocol: usize,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        require_admitted(self.protocol_target(protocol, location)?, location)
    }
}

#[implements("FR-212-AC-3")]
fn resolve_temporal_requirement_keys<'n>(
    requirements: impl IntoIterator<Item = (usize, &'n str)>,
    temporal_keys: &BTreeMap<usize, NodeRef>,
    refused: &BTreeSet<usize>,
    location: &Location,
) -> Result<Option<Vec<NodeRef>>, SemanticCheckRefusal> {
    let mut keys = Vec::new();
    let mut any_refused = false;
    for (requirement, name) in requirements {
        match temporal_keys.get(&requirement) {
            Some(key) => keys.push(key.clone()),
            None if refused.contains(&requirement) => any_refused = true,
            None => return Err(refuse(location, CheckCause::MissingName(name.to_owned()))),
        }
    }
    Ok((!any_refused).then_some(keys))
}

/// The object type a protocol's `over` input reaches, through `Option` and
/// collection element types. Followed down the chain in a loop, so the native
/// stack does not grow with the nesting (FR-356 Behavior 5).
fn object_type(value_type: &ValueType) -> Option<&EffectiveId> {
    let mut current = value_type;
    loop {
        match current {
            ValueType::Reference(context) => return Some(context),
            ValueType::Option(payload) => current = payload,
            ValueType::Collection(collection) => current = collection.element(),
            _ => return None,
        }
    }
}

impl Lowering<'_> {
    /// FSpec FR-375's class catalog of a refinement, lowered to node keys:
    /// an operation class names its owner's model node, a protocol class
    /// the node of its clause member (the clause for `activate`), and each
    /// binder type its type node. `None` when a class belongs to a protocol
    /// clause that has no node (its profile is unselected or it names a
    /// construct whose node is not written yet), so the refinement is not
    /// emitted.
    pub(crate) fn class_catalog_keys(
        &mut self,
        catalog: &RefinementClassCatalog,
        location: &Location,
    ) -> Result<Option<KeyedClassCatalog>, SemanticCheckRefusal> {
        let mut sides = [Vec::new(), Vec::new()];
        for (side, classes) in sides
            .iter_mut()
            .zip([catalog.concrete(), catalog.abstract_side()])
        {
            for class in classes {
                let Some(keyed) = self.catalog_class_keys(class, location)? else {
                    return Ok(None);
                };
                side.push(keyed);
            }
        }
        let [concrete, abstract_side] = sides;
        Ok(Some(KeyedClassCatalog {
            concrete,
            abstract_side,
        }))
    }

    /// Record `key`'s one `generated` occurrence at `location` when no
    /// declaration has located it: a catalog's class node or binder type
    /// that nothing else names.
    fn generated_at(
        &mut self,
        key: NodeKey,
        location: &Location,
    ) -> Result<(), SemanticCheckRefusal> {
        if !self.occurrences.has(key.clone()) {
            self.record(key, OccurrenceRole::Generated, location.clone())?;
        }
        Ok(())
    }

    fn catalog_class_keys(
        &mut self,
        class: &RefinementCatalogClass,
        location: &Location,
    ) -> Result<Option<KeyedCatalogClass>, SemanticCheckRefusal> {
        let dependency = match class.node() {
            Some(RefinementCatalogNode::Imported { package, .. }) => Some(package.clone()),
            _ => None,
        };
        if let Some(model) = class.memory_model() {
            // A memory class keys on its typed step kind (FR-375-AC-23,
            // #1718), matched exhaustively: `flush` is a `tso` class only.
            let memory = match (class.memory_step(), model) {
                (Some(CheckedMemoryStepKind::Drain), model) => KeyedMemoryClass::Drain(model),
                (Some(CheckedMemoryStepKind::Flush), MemoryModelName::Tso) => {
                    KeyedMemoryClass::Flush
                }
                (Some(CheckedMemoryStepKind::Flush), MemoryModelName::Sc | MemoryModelName::Ra)
                | (None, _) => {
                    return Err(catalog_fault(
                        location,
                        "catalog-memory-class-has-its-step-kind",
                    ));
                }
            };
            return Ok(Some(KeyedCatalogClass::Memory(memory)));
        }
        let node = match class.node() {
            Some(RefinementCatalogNode::Operation(owner)) => {
                let key = self.model_node(owner, location)?;
                self.generated_at(key.clone(), location)?;
                key
            }
            Some(RefinementCatalogNode::ProtocolNode { protocol, node }) => {
                match self
                    .protocol_members
                    .get(protocol)
                    .and_then(|members| members.nodes.get(node))
                {
                    Some(key) => require_admitted(key.clone(), location)?,
                    None => return Ok(None),
                }
            }
            Some(RefinementCatalogNode::Imported { node, .. }) => node.clone(),
            Some(RefinementCatalogNode::Channel { protocol, channel }) => {
                match self
                    .protocol_members
                    .get(protocol)
                    .and_then(|members| members.channels.get(channel))
                {
                    Some(key) => key.clone(),
                    None => return Ok(None),
                }
            }
            Some(RefinementCatalogNode::Role { protocol, role }) => {
                match self
                    .protocol_members
                    .get(protocol)
                    .and_then(|members| members.roles.get(role))
                {
                    Some(key) => key.clone(),
                    None => return Ok(None),
                }
            }
            Some(RefinementCatalogNode::Trigger(protocol)) => {
                match self.protocol_members.get(protocol) {
                    Some(members) => require_admitted(members.clause.clone(), location)?,
                    None => return Ok(None),
                }
            }
            None => return Err(catalog_fault(location, "declared-catalog-class-has-node")),
        };
        let binder_types = if let Some(exact) = class.binder_type_nodes() {
            exact.to_vec()
        } else {
            class
                .binder_types()
                .iter()
                .map(|value_type| {
                    let key = self.type_node(value_type, location)?;
                    self.generated_at(key.clone(), location)?;
                    Ok(key)
                })
                .collect::<Result<_, SemanticCheckRefusal>>()?
        };
        Ok(Some(KeyedCatalogClass::Declared {
            class: class.class().to_owned(),
            node,
            binder_types,
            dependency,
        }))
    }
}

/// A broken invariant of the checked class catalog.
fn catalog_fault(location: &Location, invariant: &'static str) -> SemanticCheckRefusal {
    fault(
        location,
        KeyFault::StageFault(filament_semantic_value::catalog::InternalFault::new(
            "check.refinement-class-catalog",
            invariant,
        )),
    )
}

/// The keys of one keyed protocol clause's members that own a step class
/// (FR-432): the clause itself (`activate`), its channels and roles by name,
/// and its step nodes by declaration index: every control the `run` tree
/// writes and the `finish` node. A refinement over a clause that has no node
/// stays not emitted.
#[derive(Clone, Debug)]
pub(crate) struct ProtocolMembers {
    pub(crate) clause: NodeRef,
    pub(crate) nodes: BTreeMap<ProtocolNodeId, NodeRef>,
    pub(crate) channels: BTreeMap<String, NodeKey>,
    pub(crate) roles: BTreeMap<String, NodeKey>,
    pub(crate) compensations: BTreeMap<usize, NodeKey>,
    pub(crate) terminal: Option<NodeRef>,
    pub(crate) binders: Vec<CheckedProtocolBinderKey>,
    pub(crate) expressions: Vec<CheckedProtocolExpressionBindings>,
}

impl ProtocolMembers {
    pub(crate) fn into_admitted(
        self,
        location: &Location,
    ) -> Result<AdmittedProtocolMembers, SemanticCheckRefusal> {
        let nodes = self
            .nodes
            .into_iter()
            .map(|(node, reference)| require_admitted(reference, location).map(|key| (node, key)))
            .collect::<Result<_, _>>()?;
        Ok(AdmittedProtocolMembers {
            clause: require_admitted(self.clause, location)?,
            nodes,
            channels: self.channels,
            roles: self.roles,
            compensations: self.compensations,
            terminal: self
                .terminal
                .map(|reference| require_admitted(reference, location))
                .transpose()?,
            binders: self.binders,
            expressions: self.expressions,
        })
    }
}

#[derive(Clone, Debug)]
pub(crate) struct AdmittedProtocolMembers {
    pub(crate) clause: NodeKey,
    pub(crate) nodes: BTreeMap<ProtocolNodeId, NodeKey>,
    pub(crate) channels: BTreeMap<String, NodeKey>,
    pub(crate) roles: BTreeMap<String, NodeKey>,
    pub(crate) compensations: BTreeMap<usize, NodeKey>,
    pub(crate) terminal: Option<NodeKey>,
    pub(crate) binders: Vec<CheckedProtocolBinderKey>,
    pub(crate) expressions: Vec<CheckedProtocolExpressionBindings>,
}

/// What lowering holds for one protocol declaration.
#[derive(Clone, Debug)]
pub(super) enum ProtocolKey {
    /// The key of its `protocol_clause` node.
    Keyed(NodeRef),
    /// The package selects no protocol profile.
    Unselected,
    /// Its node is not keyed yet, or its lowering was refused and the
    /// refusal is reported.
    Unkeyed,
    /// The protocol holds an `attempt`: its node is written once the state
    /// clauses it lists are ([`Lowering::protocol_nodes_with_attempts`]).
    /// The profile is selected and the protocol names this construct, the
    /// first of those whose node is not written yet.
    NotEmitted(ProtocolConstruct),
}

/// The name each slot of a checked obligation body is bound under:
/// `checked`, the names its checker bound, once `stage`, the names the
/// lowering binds in slot order, is found to be its prefix. The body's own
/// binders (a query, `let` or aggregate binder) follow them, so lowering keys
/// each binder's parameter node by its source name (FR-093).
fn checked_slot_names<'n>(
    checked: &'n [String],
    stage: &[String],
    location: &Location,
) -> Result<&'n [String], SemanticCheckRefusal> {
    if checked.starts_with(stage) {
        Ok(checked)
    } else {
        Err(fault(location, KeyFault::UncheckedProtocolFact))
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod requirement_key_tests {
    use super::*;

    fn location() -> Location {
        Location::root(Origin::Expression)
    }

    /// FR-383-AC-17 / FR-148-AC-13: the S3-bound requirement index has no
    /// emitted temporal node at S4, so compilation refuses before a product
    /// can be constructed.
    #[ix_trace_rs::trace("FR-383-AC-17", "FR-148-AC-13", "TC-1063")]
    #[test]
    fn a_required_temporal_without_a_key_is_missing_name() {
        let Err(refusal) = resolve_temporal_requirement_keys(
            [(7, "Due")],
            &BTreeMap::new(),
            &BTreeSet::new(),
            &location(),
        ) else {
            panic!("an unkeyed, unrefused required clause refuses");
        };
        assert_eq!(
            refusal.cause.code(),
            fsl_foundation::Code::MissingDeclaration
        );
        assert!(matches!(
            refusal.cause.as_ref(),
            CheckCause::MissingName(name) if name == "Due"
        ));
    }

    /// A required clause whose own lowering refused leaves the protocol
    /// unkeyed without a second refusal.
    #[ix_trace_rs::trace("FR-383-AC-17", "TC-1063")]
    #[test]
    fn a_refused_required_temporal_adds_no_refusal() {
        let one = crate::check::test_exact::node_key_of(
            "fixture",
            vec![filament_exact::PathSegment::Text("one".to_owned())],
            0,
        )
        .expect("a fixture key");
        let keys = BTreeMap::from([(1, NodeRef::Admitted(one.clone()))]);
        let refused = BTreeSet::from([7]);
        let resolved =
            resolve_temporal_requirement_keys([(1, "A"), (7, "Due")], &keys, &refused, &location());
        assert!(matches!(resolved, Ok(None)), "{resolved:?}");
        let resolved = resolve_temporal_requirement_keys([(1, "A")], &keys, &refused, &location());
        assert!(matches!(resolved, Ok(Some(found)) if found == [NodeRef::Admitted(one.clone())]));
    }
}

#[cfg(test)]
mod stack_safe_protocol_object_type_tests {
    use super::object_type;
    use crate::small_stack::on_small_stack;
    use filament_exact::{CollectionKind, CollectionType, EffectiveId, ValueType};
    use ix_trace_rs::trace;

    /// The old recursive `object_type`.
    fn object_type_recursive(value_type: &ValueType) -> Option<&EffectiveId> {
        match value_type {
            ValueType::Reference(context) => Some(context),
            ValueType::Option(payload) => object_type_recursive(payload),
            ValueType::Collection(collection) => object_type_recursive(collection.element()),
            _ => None,
        }
    }

    fn object() -> EffectiveId {
        crate::check::test_exact::effective_id(None, "p", "ix://p/Object")
    }

    fn wrap(value_type: ValueType, collection: bool) -> ValueType {
        if collection {
            crate::check::test_exact::collection_of(CollectionType::new(
                CollectionKind::Sequence,
                value_type,
                None,
            ))
        } else {
            crate::check::test_exact::option_of(value_type)
        }
    }

    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_protocol_object_type_matches_recursive() {
        let mut found = 0;
        for shape in 0..(1_u32 << 6) {
            for leaf in [ValueType::Reference(object()), ValueType::Integer] {
                let value_type =
                    (0..6).fold(leaf, |inner, level| wrap(inner, shape >> level & 1 == 1));
                let new = object_type(&value_type);
                assert_eq!(new, object_type_recursive(&value_type), "{value_type:?}");
                found += usize::from(new.is_some());
            }
        }
        assert_eq!(found, 64);
    }

    #[trace("TC-902", "FR-356-AC-11")]
    #[test]
    fn stack_safe_protocol_object_type_deep() {
        on_small_stack(|| {
            let value_type = (0..100_000).fold(ValueType::Reference(object()), |inner, level| {
                wrap(inner, level % 2 == 0)
            });
            assert_eq!(object_type(&value_type), Some(&object()));
        });
    }
}
