// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-533 "What the bare view reads from the package": the slot selection and
//! the binder frame of a protocol slot, read from the package's own nodes
//! and rows alone.
//!
//! The source selector (`protocol_selection::select`) reads the checked
//! protocol of a `CheckedPackage`; this reads the `protocol` node bodies
//! (FR-383's layout), the `protocol_locations` rows and the binder nodes of
//! the root's dependency closure (FR-390 "Selection and supply admission",
//! rule 3). Nothing here names a `CheckedPackage`, a `CheckedBody` or a
//! source graph, and nothing takes a `Meter`.

use std::collections::{BTreeMap, BTreeSet};

use filament_contract_model::{
    CheckedCallableIdentity, CheckedNodeId, CheckedNodeKind, CheckedNodeOwner, CheckedPackageV2,
    CheckedSemanticNodeV2, CheckedTerm,
};
use filament_exact::{NodeKey, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use fsl_semantics::check::{protocol_site, ProtocolSite, RelatedSide};
use ix_trace_rs::implements;

use crate::bare::{BarePackage, IdentityWitnessRefusal};
use crate::checked_v2::wire_graph;
use crate::equality_file::EqualityWitnessRefusal;
use crate::protocol_selection::{ProtocolSlotDescriptor, SlotSelectionFailure};
use crate::protocol_view::{
    argument, control_operation, control_site_path, group_member, integer, reference, text,
    ControlOperation, ViewRefusal,
};
use crate::reader_protocol_projection::{
    declared_value_type, node_value_type, BareWalker, FunctionSelector, ReaderProtocolProjection,
    TypeError, TypeReader, UnsupportedView, WalkFailure,
};
use crate::source_operation::SourceOperationClause;
use crate::wire_form::{has_tag, WireTag};

type Node = CheckedSemanticNodeV2;

/// Whether a type contains a population under a value wrapper. FR-650 gives
/// the top-level population form a native value, but no form to a population
/// nested in an option, collection, record, tuple, or union payload.
fn contains_nested_population(value_type: &ValueType, types: &TypeEnvironment) -> bool {
    let mut pending = vec![(value_type, false)];
    let mut visited = BTreeSet::new();
    while let Some((value_type, nested)) = pending.pop() {
        match value_type {
            ValueType::Population(_) if nested => return true,
            ValueType::Population(_) => {}
            ValueType::Option(inner) => pending.push((inner, true)),
            ValueType::Collection(collection) => pending.push((collection.element(), true)),
            ValueType::Composite(key) if visited.insert(key.clone()) => {
                let Some(declaration) = types.composite(key.clone()) else {
                    continue;
                };
                match declaration.shape() {
                    CompositeShape::Record(fields) => {
                        pending.extend(fields.iter().map(|field| (field.value_type(), true)))
                    }
                    CompositeShape::Tuple(slots) => {
                        pending.extend(slots.iter().map(|slot| (slot, true)));
                    }
                    CompositeShape::Union(members) => pending.extend(
                        members
                            .iter()
                            .flat_map(|member| member.positions())
                            .map(|slot| (slot, true)),
                    ),
                }
            }
            _ => {}
        }
    }
    false
}

/// Why a bare selection produced no slot.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BareSelectionFailure {
    /// The identity rows of the supply are absent, foreign or name nothing
    /// the package admits (FR-531-AC-5); decided before any node is read.
    Identity(IdentityWitnessRefusal),
    /// The equality rows of the supply are absent, foreign or join no
    /// equality application of the slot's walk (FR-531 "Refusals").
    Equality(EqualityWitnessRefusal),
    /// A caller-owned native work charge was denied while constructing the
    /// package's owning type environment.
    NativeJoin(crate::NativeJoinFailure),
    /// The descriptor names no slot (FR-390 "Selection and supply admission",
    /// rules 1 and 2).
    Slot(SlotSelectionFailure),
    /// A binder type has no kernel representation in the admitted closure.
    Unsupported(Box<UnsupportedView>),
    /// A function parameter has no native run value form.
    FunctionParameterType {
        /// The parameter's zero-based position in declaration order.
        position: usize,
        /// The typed projection refusal at the function's type node.
        view: Box<UnsupportedView>,
    },
    /// A function result has no native run value form.
    FunctionResultType {
        /// The selected function's unqualified declaration name.
        function: String,
        /// The typed projection refusal at the function's type node.
        view: Box<UnsupportedView>,
    },
}

/// Why a bytes-only source-operation clause projection refused.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BareSourceOperationFailure {
    /// Identity, anchor, or clause projection refusal.
    Selection(BareSelectionFailure),
    /// Caller-owned native work budget exhaustion.
    NativeJoin(crate::NativeJoinFailure),
}

impl From<BareSelectionFailure> for BareSourceOperationFailure {
    fn from(failure: BareSelectionFailure) -> Self {
        Self::Selection(failure)
    }
}

impl From<SlotSelectionFailure> for BareSourceOperationFailure {
    fn from(failure: SlotSelectionFailure) -> Self {
        Self::Selection(failure.into())
    }
}

impl From<crate::native_row::NativeRowError> for BareSourceOperationFailure {
    fn from(failure: crate::native_row::NativeRowError) -> Self {
        Self::NativeJoin(crate::NativeJoinFailure::Rows(failure))
    }
}

impl BareSelectionFailure {
    /// The typed unsupported view of a refusal that is one (FR-390 "Typed
    /// projection admission"): a witness refusal at the `Package` locus, an
    /// unsupported projection at its `Node` locus. A selection failure is
    /// returned unchanged.
    ///
    /// # Errors
    ///
    /// The [`SlotSelectionFailure`] of a descriptor that names no slot.
    pub fn into_view(self, package: &str) -> Result<UnsupportedView, SlotSelectionFailure> {
        match self {
            Self::Identity(refusal) => Ok(UnsupportedView::witness(package, refusal.into())),
            Self::Equality(refusal) => Ok(UnsupportedView::witness(package, refusal.into())),
            Self::NativeJoin(_) => Err(fault("native-world-work-denial-is-not-a-slot-selection")),
            Self::Slot(failure) => Err(failure),
            Self::Unsupported(view) => Ok(*view),
            Self::FunctionParameterType { view, .. } | Self::FunctionResultType { view, .. } => {
                Ok(*view)
            }
        }
    }
}

impl From<SlotSelectionFailure> for BareSelectionFailure {
    fn from(failure: SlotSelectionFailure) -> Self {
        Self::Slot(failure)
    }
}

/// One binder a slot reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BareSource {
    index: usize,
    name: String,
    level: usize,
    value_type: ValueType,
    binder: NodeKey,
}

impl BareSource {
    /// The source's position in the slot's frame.
    pub fn index(&self) -> usize {
        self.index
    }
    /// The declared name the binder node carries.
    pub fn name(&self) -> &str {
        &self.name
    }
    /// The binder's level.
    pub fn level(&self) -> usize {
        self.level
    }
    /// The binder's kernel value type.
    pub fn value_type(&self) -> &ValueType {
        &self.value_type
    }
    /// The binder's structural key.
    pub fn binder(&self) -> &NodeKey {
        &self.binder
    }
}

/// A protocol slot selected from the package's nodes.
#[derive(Clone, Debug)]
pub struct BareSlot {
    root: NodeKey,
    origin: Option<String>,
    sources: Vec<BareSource>,
}

/// The checker premise selected at a repeat decision, outside the FR-390 slot API.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProtocolProofKind {
    /// The Boolean invariant premise.
    Invariant,
    /// The typed decreasing variant premise.
    Variant,
}

impl ProtocolProofKind {
    #[implements("FR-1048-AC-4")]
    fn member(self) -> &'static str {
        match self {
            Self::Invariant => "proof.invariant",
            Self::Variant => "proof.variant",
        }
    }
}

/// A checker-owned proof expression selected from an admitted repeat.
#[derive(Clone, Debug)]
pub struct BareProtocolProof {
    expression: BareSlot,
    value_type: ValueType,
}

impl BareProtocolProof {
    /// The exact admitted binder inventory of this premise.
    #[implements("FR-1048-AC-4")]
    pub fn sources(&self) -> &[BareSource] {
        self.expression.sources()
    }

    /// The checker-admitted value type, including the variant's ordering type.
    #[implements("FR-1048-AC-4")]
    pub fn value_type(&self) -> &ValueType {
        &self.value_type
    }
}

impl BareSlot {
    /// The structural key of the slot expression's root node.
    pub fn root(&self) -> &NodeKey {
        &self.root
    }
    /// The site name the slot's `protocol_locations` rows are keyed under:
    /// the name the node determines, the one origin FR-533 "Slot naming on
    /// the bytes route" resolves for a span-named slot, or `None` for a slot
    /// with no application to locate.
    pub fn origin(&self) -> Option<&str> {
        self.origin.as_deref()
    }
    /// The binders the expression reads, ascending by (level, key); each
    /// source's `index` is its position in that order.
    pub fn sources(&self) -> &[BareSource] {
        &self.sources
    }
    /// The frame length: the binders read.
    pub fn frame_len(&self) -> usize {
        self.sources.len()
    }
}

fn absent(descriptor: &ProtocolSlotDescriptor) -> SlotSelectionFailure {
    SlotSelectionFailure::MissingMember {
        name: descriptor.member().to_owned(),
        index: descriptor.index(),
    }
}

fn fault(invariant: &'static str) -> SlotSelectionFailure {
    SlotSelectionFailure::Fault(InternalFault::new("FR-390", invariant))
}

/// How the slot is named in the site-name registry (FR-383).
enum Site {
    /// The whole name is known from the node.
    Exact(String),
    /// The whole name is built from the node, and the slot has it only where
    /// its root holds an application to locate: a case guard or a `related`
    /// end (FSpec FR-322-AC-388).
    Structural(String),
    /// The name ends in a source span the bytes do not carry: the control's
    /// site (`protocol P run path`) followed by `decision <start>..<end>`,
    /// the name of a `visible` entry or a `repeat` guard.
    Spanned(String),
}

/// The numeric `(start, end)` of the span after `decision `.
fn decision_span(rest: &str) -> Option<(u64, u64)> {
    let (start, end) = rest.split_once("..")?;
    let number = |text: &str| {
        (!text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()))
            .then(|| text.parse().ok())
            .flatten()
    };
    Some((number(start)?, number(end)?))
}

fn names(node: &Node) -> Vec<&str> {
    node.declaration
        .as_ref()
        .map(|declaration| declaration.qualified_name.iter().map(|s| &**s).collect())
        .unwrap_or_default()
}

/// The term a slot's member names and the site it is located under. The
/// site names come from `fsl_semantics::check::protocol_site`, the one
/// registry the emitter writes them with.
#[ix_trace_rs::string_edge]
#[implements("FR-1048-AC-1")]
fn slot_term<'n>(
    node: &'n Node,
    op: ControlOperation,
    descriptor: &ProtocolSlotDescriptor,
    package: &'n CheckedPackageV2,
) -> Result<(&'n CheckedTerm, Site), SlotSelectionFailure> {
    use ControlOperation as Op;
    let (member, index) = (descriptor.member(), descriptor.index());
    let no = || absent(descriptor);
    let indexed = matches!(
        (op, member),
        (Op::Protocol, "captures")
            | (
                Op::Compensate,
                "registration_captures" | "activation_captures"
            )
            | (Op::Choice, "cases.guard" | "visible")
            | (Op::Repeat, "visible")
            | (
                Op::Send | Op::Receive | Op::Attempt | Op::Recommend | Op::Effect | Op::Event,
                "related.from" | "related.to",
            )
    );
    if indexed != index.is_some() {
        return Err(no());
    }
    let at = |term: &'n CheckedTerm| -> Result<&'n [CheckedTerm], SlotSelectionFailure> {
        match term {
            CheckedTerm::Aggregate { members, .. } => Ok(members),
            _ => Err(fault("selected-protocol-member-is-a-list")),
        }
    };
    let declared = names(node);
    let p = declared
        .first()
        .copied()
        .ok_or_else(|| fault("selected-protocol-node-is-declared"))?;
    // `[P, "role" | "channel" | "compensate" | "finish" | "run", name...]`.
    let own = || {
        declared
            .get(2)
            .copied()
            .ok_or_else(|| fault("selected-protocol-node-is-named"))
    };
    let path: Vec<String> = if declared.get(1) == Some(&"run") {
        control_site_path(package, p, &node.node_id).map_err(|refusal| match refusal {
            ViewRefusal::MissingMember { member, .. } => SlotSelectionFailure::MissingMember {
                name: member.to_owned(),
                index: None,
            },
            ViewRefusal::UnknownProtocol { .. }
            | ViewRefusal::NotAProtocolClause { .. }
            | ViewRefusal::NotACompensation { .. }
            | ViewRefusal::MalformedMember { .. }
            | ViewRefusal::MissingSelection { .. } => {
                SlotSelectionFailure::MalformedNode(descriptor.node().clone())
            }
        })?
    } else {
        declared.iter().skip(2).map(|s| (*s).to_owned()).collect()
    };
    let control = || protocol_site(p, ProtocolSite::Control(&path));
    let arg = |name: &str| argument(node, name).ok_or_else(no);
    let member_of = |term: &'n CheckedTerm, name: &str| group_member(term, name).ok_or_else(no);
    // The Nth record of a tuple argument, as its Group.
    let record = |name: &str| -> Result<&'n CheckedTerm, SlotSelectionFailure> {
        at(arg(name)?)?.get(index.ok_or_else(no)?).ok_or_else(no)
    };
    let capture_name = |record: &'n CheckedTerm| -> Result<String, SlotSelectionFailure> {
        let binder = reference(member_of(record, "binder")?).ok_or_else(no)?;
        let node = package
            .resolved_graph()
            .nodes
            .iter()
            .find(|candidate| &candidate.node_id == binder)
            .ok_or_else(no)?;
        group_member(&node.body, "name")
            .and_then(text)
            .map(str::to_owned)
            .ok_or_else(no)
    };
    let exact = |site: ProtocolSite<'_>| Site::Exact(protocol_site(p, site));
    Ok(match (op, member) {
        (Op::Protocol, "activation.guard") => (
            member_of(arg("activation")?, "guard")?,
            exact(ProtocolSite::ActivationGuard),
        ),
        (Op::Protocol, "captures") => {
            let record = record("captures")?;
            let name = capture_name(record)?;
            (
                member_of(record, "initializer")?,
                exact(ProtocolSite::CaptureInitializer(&name)),
            )
        }
        (Op::Role, "replication.until") => (
            member_of(arg("replication")?, "until")?,
            exact(ProtocolSite::RoleUntil(own()?)),
        ),
        (Op::Channel, "ordering.key") => (
            member_of(arg("ordering")?, "key")?,
            exact(ProtocolSite::ChannelKey(own()?)),
        ),
        (Op::Compensate, member) => {
            let name = own()?;
            let stage = |stage: &'static str, position: usize| {
                exact(ProtocolSite::CompensationBody(name, stage, position))
            };
            match member {
                "registration_captures" => (
                    member_of(record("registration_captures")?, "initializer")?,
                    stage("registration-capture", index.ok_or_else(no)?),
                ),
                "activation_captures" => (
                    member_of(record("activation_captures")?, "initializer")?,
                    stage("activation-capture", index.ok_or_else(no)?),
                ),
                "trigger.guard" => (
                    member_of(arg("trigger")?, "guard")?,
                    stage("trigger-guard", 0),
                ),
                "retry.relation" => (member_of(arg("retry")?, "relation")?, stage("retry", 0)),
                "recovery.predicate" => (
                    member_of(arg("recovery")?, "predicate")?,
                    stage("recovery", 0),
                ),
                _ => return Err(no()),
            }
        }
        (Op::Choice, "cases.guard") => {
            let case = record("cases")?;
            let label = member_of(case, "label").and_then(|label| text(label).ok_or_else(no))?;
            (
                member_of(case, "guard")?,
                Site::Structural(protocol_site(p, ProtocolSite::CaseGuard(&path, label))),
            )
        }
        (Op::Choice | Op::Repeat, "visible") => (
            at(arg("visible")?)?
                .get(index.ok_or_else(no)?)
                .ok_or_else(no)?,
            Site::Spanned(control()),
        ),
        (Op::Repeat, "guard") => (arg("guard")?, Site::Spanned(control())),
        (Op::Check, "condition") => (arg("condition")?, exact(ProtocolSite::ControlBody(&path))),
        (
            Op::Send
            | Op::Receive
            | Op::Attempt
            | Op::Recommend
            | Op::Effect
            | Op::Event
            | Op::Commit,
            "constraint",
        ) => (arg("constraint")?, exact(ProtocolSite::ControlBody(&path))),
        (
            Op::Send | Op::Receive | Op::Attempt | Op::Recommend | Op::Effect | Op::Event,
            "related.from" | "related.to",
        ) => {
            let (end, side) = if member == "related.from" {
                ("from", RelatedSide::From)
            } else {
                ("to", RelatedSide::To)
            };
            (
                member_of(record("related")?, end)?,
                Site::Structural(protocol_site(
                    p,
                    ProtocolSite::RelatedEnd(&path, index.ok_or_else(no)?, side),
                )),
            )
        }
        (Op::Finish, "constraint") => (arg("constraint")?, exact(ProtocolSite::FinishBody(own()?))),
        (Op::Terminal, "condition") => {
            let [condition] = at(arg("condition")?)? else {
                return Err(no());
            };
            (condition, exact(ProtocolSite::TerminalBody))
        }
        _ => return Err(no()),
    })
}

/// A slot read from the package, before its origin is resolved.
struct Resolved<'p> {
    root: &'p CheckedNodeId,
    site: Site,
    sources: Vec<BareSource>,
}

/// The slots of one control that a span-named origin may be shared by, in the
/// rank order of FR-533 rule 4: the `visible` entries, then a `repeat`'s
/// guard.
#[ix_trace_rs::string_edge]
#[implements("FR-1048-AC-4")]
fn tied_order<'n>(
    node: &'n Node,
    op: ControlOperation,
    key: &NodeKey,
    package: &'n CheckedPackageV2,
) -> Vec<ProtocolSlotDescriptor> {
    let mut slots = Vec::new();
    for index in 0.. {
        let descriptor = ProtocolSlotDescriptor::new(key.clone(), "visible", Some(index));
        if slot_term(node, op, &descriptor, package).is_err() {
            break;
        }
        slots.push(descriptor);
    }
    let guard = ProtocolSlotDescriptor::new(key.clone(), "guard", None);
    if slot_term(node, op, &guard, package).is_ok() {
        slots.push(guard);
    }
    if op == ControlOperation::Repeat {
        slots.extend(
            [ProtocolProofKind::Invariant, ProtocolProofKind::Variant]
                .map(|kind| ProtocolSlotDescriptor::new(key.clone(), kind.member(), None)),
        );
    }
    slots
}

#[implements("FR-1048-AC-4")]
fn expression_term<'n>(
    node: &'n Node,
    op: ControlOperation,
    descriptor: &ProtocolSlotDescriptor,
    package: &'n CheckedPackageV2,
    checker: bool,
) -> Result<(&'n CheckedTerm, Site), SlotSelectionFailure> {
    if checker && op == ControlOperation::Repeat && descriptor.index().is_none() {
        let name = match descriptor.member() {
            "proof.invariant" => Some("invariant"),
            "proof.variant" => Some("variant"),
            _ => None,
        };
        if let Some(name) = name {
            let term = argument(node, "proof")
                .and_then(|proof| group_member(proof, name))
                .ok_or_else(|| absent(descriptor))?;
            let names = names(node);
            let protocol = names.first().ok_or_else(|| absent(descriptor))?;
            let path = control_site_path(package, protocol, &node.node_id)
                .map_err(|_| SlotSelectionFailure::MalformedNode(descriptor.node().clone()))?;
            return Ok((
                term,
                Site::Spanned(protocol_site(protocol, ProtocolSite::Control(&path))),
            ));
        }
    }
    slot_term(node, op, descriptor, package)
}

impl<'p> BarePackage<'p> {
    /// Project one source operation contract clause from the operation anchor
    /// admitted in this package and joined to its producer identity row.
    /// This resolves the clause by the validated anchor's source owner and
    /// operation identity, not by calling a synthesized dispatch function by
    /// name.
    ///
    /// # Errors
    ///
    /// Returns a typed selection failure when the identity witness is absent,
    /// the anchor is not an admitted source operation, or its clause function
    /// cannot be selected and projected.
    #[implements("FR-531-AC-40")]
    pub fn project_source_operation_clause(
        &self,
        anchor: &CheckedNodeId,
        clause: SourceOperationClause,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<ReaderProtocolProjection, BareSourceOperationFailure> {
        let package = self.package();
        let (supply, _) = self.witness()?;
        let graph = wire_graph(package).map_err(|_| {
            SlotSelectionFailure::Fault(InternalFault::new(
                "FR-531",
                "source-operation-clause-has-structural-keys",
            ))
        })?;
        let anchor_key = graph.key(anchor).map_err(|_| {
            SlotSelectionFailure::Fault(InternalFault::new(
                "FR-531",
                "source-operation-anchor-has-structural-key",
            ))
        })?;
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "source-operation-clause",
        };
        // IR exposes failed selected-row work but not the successful count.
        // Charge the finite worst-case number of row/effect comparisons before
        // giving it the same cap. This can refuse earlier than exact counting,
        // but cannot bypass the caller's native work budget.
        let selected_work_bound = supply
            .identities
            .source_operation_validation_work_bound(package);
        crate::native_row::work(budget, locus, selected_work_bound).map_err(|failure| {
            BareSourceOperationFailure::NativeJoin(
                crate::NativeJoinFailure::Rows(failure).with_budget(budget),
            )
        })?;
        let selected_work_limit = u64::try_from(selected_work_bound)
            .expect("a budget-admitted source-operation bound fits u64");
        let selected = supply
            .identities
            .selected_source_operations(package, selected_work_limit)
            .map_err(|_| {
                BareSourceOperationFailure::Selection(
                    SlotSelectionFailure::MalformedNode(anchor_key.clone()).into(),
                )
            })?;
        let remaining = budget.work_limit().saturating_sub(budget.consumed().work);
        let read = package
            .source_operation_callable(&selected, anchor, remaining)
            .map_err(|error| {
                if error.code == filament_contract_model::CheckedCallableReadErrorCode::WorkLimit {
                    crate::native_row::work(budget, locus, u128::from(error.work))
                        .expect_err("IR's work-limit refusal exceeds the shared remaining budget")
                        .into()
                } else {
                    BareSourceOperationFailure::Selection(
                        SlotSelectionFailure::MalformedNode(anchor_key.clone()).into(),
                    )
                }
            })?;
        crate::native_row::work(budget, locus, u128::from(read.work())).map_err(|failure| {
            BareSourceOperationFailure::NativeJoin(
                crate::NativeJoinFailure::Rows(failure).with_budget(budget),
            )
        })?;
        let Some(callable) = read.callable() else {
            return Err(SlotSelectionFailure::MalformedNode(anchor_key.clone()).into());
        };
        let CheckedCallableIdentity::SourceOperation {
            source_authority,
            source_identity,
            ..
        } = &callable.identity
        else {
            return Err(SlotSelectionFailure::MalformedNode(anchor_key.clone()).into());
        };
        let Some((type_name, operation_name)) = source_identity.split_once("::") else {
            return Err(SlotSelectionFailure::MalformedNode(anchor_key.clone()).into());
        };
        let context = callable
            .context
            .as_ref()
            .ok_or_else(|| SlotSelectionFailure::MalformedNode(anchor_key.clone()))?;
        let context_node = package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.node_id == *context)
            .ok_or_else(|| SlotSelectionFailure::MalformedNode(anchor_key.clone()))?;
        let Some(CheckedNodeOwner::Source {
            authority,
            identity,
        }) = context_node.owner.as_ref()
        else {
            return Err(SlotSelectionFailure::MalformedNode(anchor_key.clone()).into());
        };
        let Some(context_name) = context_node
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.qualified_name.last())
        else {
            return Err(SlotSelectionFailure::MalformedNode(anchor_key.clone()).into());
        };
        if authority != source_authority || context_name.as_ref() != type_name {
            return Err(SlotSelectionFailure::MalformedNode(anchor_key.clone()).into());
        }
        let owner = CheckedNodeOwner::Source {
            authority: authority.clone(),
            identity: identity.clone(),
        };
        let mut matches = package.resolved_graph().nodes.iter().filter(|node| {
            node.owner.as_ref() == Some(&owner)
                && matches!(
                    package.node_kind(&node.node_id),
                    Some(CheckedNodeKind::Function(_))
                )
                && node.declaration.as_ref().is_some_and(|declaration| {
                    clause.is_declared_by(
                        type_name,
                        operation_name,
                        declaration.qualified_name.iter().map(AsRef::as_ref),
                    )
                })
        });
        let Some(function) = matches.next() else {
            return Err(SlotSelectionFailure::MissingNode(anchor_key).into());
        };
        if matches.next().is_some() {
            return Err(SlotSelectionFailure::MalformedNode(anchor_key).into());
        }
        let function_key = graph.key(&function.node_id).map_err(|_| {
            SlotSelectionFailure::Fault(InternalFault::new(
                "FR-531",
                "source-operation-clause-has-structural-key",
            ))
        })?;
        Ok(self.project_source_clause_function(&function_key)?)
    }

    fn project_source_clause_function(
        &self,
        node: &NodeKey,
    ) -> Result<ReaderProtocolProjection, BareSelectionFailure> {
        let identities = self
            .source_object_effective_ids()
            .map_err(|_| fault("source-object-rows-have-declaring-unit-identities"))?;
        let declarations = self
            .source_object_declarations()
            .map_err(|_| fault("source-object-rows-have-direct-field-declarations"))?;
        self.project_selected_function_with_source_objects(
            FunctionSelector::Node(node),
            Some(&identities),
            Some(&declarations),
            true,
        )?
        .ok_or_else(|| SlotSelectionFailure::MissingNode(node.clone()).into())
    }

    /// The value type of one admitted protocol binder node (FR-531).
    #[implements("FR-940-AC-6")]
    pub fn protocol_parameter_type(
        &self,
        binder: &CheckedNodeId,
    ) -> Result<ValueType, BareSelectionFailure> {
        self.read_protocol_parameter_type(binder, false)
    }

    /// The admitted activation record type, including declared bounds and
    /// wrappers whose enumerability the protocol constructor checks.
    ///
    /// # Errors
    /// Retains the original selection or declaration-type reader refusal.
    #[implements("FR-1048-AC-5")]
    pub fn protocol_activation_record_type(
        &self,
        binder: &CheckedNodeId,
    ) -> Result<ValueType, BareSelectionFailure> {
        self.read_protocol_parameter_type(binder, true)
    }

    #[implements("FR-1048-AC-5")]
    fn read_protocol_parameter_type(
        &self,
        binder: &CheckedNodeId,
        read_declaration: bool,
    ) -> Result<ValueType, BareSelectionFailure> {
        let package = self.package();
        let (_supply, identities) = self.witness()?;
        let graph = wire_graph(package).map_err(|_| fault("bare-package-has-structural-keys"))?;
        let nodes: BTreeMap<&CheckedNodeId, &Node> = package
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let reader = TypeReader {
            admitted: package,
            identities,
            nodes: &nodes,
            graph: &graph,
            projections: self.exact_type_projections(),
            source_object_ids: None,
        };
        // A carrier's exact projection can be unavailable while its admitted
        // type declaration has a native reader (for example Text bounds or
        // Option<Integer>). Reuse that reader without widening its refusals.
        let value_type = match node_value_type(&reader, binder) {
            Err(TypeError::Unsupported) if read_declaration => match nodes.get(binder) {
                Some(parameter) => declared_value_type(&reader, &parameter.semantic_type),
                None => Err(TypeError::Unsupported),
            },
            result => result,
        };
        match value_type {
            Ok(value_type) => Ok(value_type),
            Err(TypeError::Unsupported) => {
                let key = graph
                    .key(binder)
                    .map_err(|_| fault("bare-package-has-structural-keys"))?;
                Err(BareSelectionFailure::Unsupported(Box::new(
                    UnsupportedView::missing_type(package.name(), key),
                )))
            }
            Err(TypeError::Fault(failure)) => Err(SlotSelectionFailure::Fault(failure).into()),
        }
    }

    /// Select the slot `descriptor` names from the package's nodes, with the
    /// binders its expression reads and the origin FR-533 "Slot naming on
    /// the bytes route" resolves (FR-533). Charges nothing and takes no
    /// meter.
    ///
    /// # Errors
    ///
    /// [`BareSelectionFailure`].
    #[ix_trace_rs::string_edge]
    pub fn select_protocol_slot(
        &self,
        descriptor: &ProtocolSlotDescriptor,
    ) -> Result<BareSlot, BareSelectionFailure> {
        self.select_protocol_expression(descriptor, false)
    }

    /// Select a checker premise from its admitted repeat without admitting a
    /// `proof.*` member through the ordinary protocol-slot interface.
    ///
    /// # Errors
    /// Returns the original identity, typed projection or expression-origin refusal.
    #[implements("FR-1048-AC-4")]
    pub fn select_protocol_proof(
        &self,
        repeat: &NodeKey,
        kind: ProtocolProofKind,
    ) -> Result<BareProtocolProof, BareSelectionFailure> {
        let expression = self.select_protocol_expression(
            &ProtocolSlotDescriptor::new(repeat.clone(), kind.member(), None),
            true,
        )?;
        let projection = self.project_protocol_slot(&expression)?;
        let value_type = projection
            .value_type(projection.root())
            .cloned()
            .ok_or_else(|| fault("checker-proof-has-its-admitted-value-type"))?;
        Ok(BareProtocolProof {
            expression,
            value_type,
        })
    }

    /// Project a checker-owned admitted premise with its original application locations.
    ///
    /// # Errors
    /// Returns the original package projection refusal.
    #[implements("FR-1048-AC-4")]
    pub fn project_protocol_proof(
        &self,
        proof: &BareProtocolProof,
    ) -> Result<ReaderProtocolProjection, BareSelectionFailure> {
        self.project_protocol_slot(&proof.expression)
    }

    #[implements("FR-1048-AC-1", "FR-1048-AC-4")]
    fn select_protocol_expression(
        &self,
        descriptor: &ProtocolSlotDescriptor,
        checker: bool,
    ) -> Result<BareSlot, BareSelectionFailure> {
        let package = self.package();
        let (_supply, identities) = self.witness()?;
        let graph = wire_graph(package).map_err(|_| fault("bare-package-has-structural-keys"))?;
        let nodes: BTreeMap<&CheckedNodeId, &Node> = package
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let mut by_key: BTreeMap<NodeKey, &CheckedNodeId> = BTreeMap::new();
        for id in nodes.keys() {
            by_key.insert(
                graph
                    .key(id)
                    .map_err(|_| fault("bare-package-has-structural-keys"))?,
                id,
            );
        }
        let node = by_key
            .get(descriptor.node())
            .and_then(|id| nodes.get(id))
            .copied()
            .ok_or_else(|| SlotSelectionFailure::MissingNode(descriptor.node().clone()))?;
        if !has_tag(node, WireTag::Protocol) {
            return Err(SlotSelectionFailure::MalformedNode(descriptor.node().clone()).into());
        }
        // A protocol node outside the member table (a queue, a reference
        // carrier, a sequence, a role without `until`) has no expression.
        let op = control_operation(node).map_err(|_| absent(descriptor))?;
        let walker = BareWalker::new(
            package,
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
        )
        .map_err(SlotSelectionFailure::Fault)?;
        let reader = TypeReader {
            admitted: package,
            identities,
            nodes: &nodes,
            graph: &graph,
            projections: self.exact_type_projections(),
            source_object_ids: None,
        };
        let resolve =
            |descriptor: &ProtocolSlotDescriptor| -> Result<Resolved<'_>, BareSelectionFailure> {
                let (term, site) = expression_term(node, op, descriptor, package, checker)?;
                let root = reference(term)
                    .ok_or_else(|| fault("selected-protocol-expression-has-a-keyed-root"))?;
                // The binders: `value`/`parameter` nodes of the root's
                // dependency closure, stopping at a binder and at a function,
                // less the binders the expression introduces itself
                // (FR-390 rule 3).
                let mut found: BTreeSet<&CheckedNodeId> = BTreeSet::new();
                let lookup = |id: &CheckedNodeId| nodes.get(id).copied();
                crate::introduced_binders::reach_term(
                    &lookup,
                    &CheckedTerm::Reference {
                        target: root.clone(),
                    },
                    None,
                    &mut |parameter| {
                        found.insert(&parameter.node_id);
                    },
                );
                check_equality(self.equality_decisions(), &reached(&nodes, root))?;
                let mut sources = Vec::with_capacity(found.len());
                for id in found {
                    let binder = nodes
                        .get(id)
                        .copied()
                        .ok_or_else(|| fault("bare-binder-is-held"))?;
                    let key = graph
                        .key(id)
                        .map_err(|_| fault("bare-package-has-structural-keys"))?;
                    let name = group_member(&binder.body, "name").and_then(text);
                    let level = group_member(&binder.body, "level").and_then(integer);
                    let (Some(name), Some(level)) = (name, level) else {
                        return Err(fault("bare-binder-has-a-name-and-a-level").into());
                    };
                    let value_type = match node_value_type(&reader, id) {
                        Ok(value_type) => value_type,
                        Err(TypeError::Unsupported) => {
                            return Err(BareSelectionFailure::Unsupported(Box::new(
                                UnsupportedView::missing_type(package.name(), key),
                            )));
                        }
                        Err(TypeError::Fault(failure)) => {
                            return Err(SlotSelectionFailure::Fault(failure).into());
                        }
                    };
                    sources.push(BareSource {
                        index: 0,
                        name: name.to_owned(),
                        level: usize::try_from(level)
                            .map_err(|_| fault("bare-binder-level-fits"))?,
                        value_type,
                        binder: key,
                    });
                }
                sources.sort_by(|left, right| {
                    (left.level, &left.binder).cmp(&(right.level, &right.binder))
                });
                for (index, source) in sources.iter_mut().enumerate() {
                    source.index = index;
                }
                Ok(Resolved {
                    root,
                    site,
                    sources,
                })
            };
        let slot = resolve(descriptor)?;
        let root = graph
            .key(slot.root)
            .map_err(|_| fault("bare-package-has-structural-keys"))?;
        let binders = |sources: &[BareSource]| -> Vec<NodeKey> {
            sources.iter().map(|source| source.binder.clone()).collect()
        };
        let visits = |root: &NodeKey, sources: &[BareSource]| {
            walker
                .visits(root, &binders(sources))
                .map_err(|failure| match failure {
                    WalkFailure::Unsupported(view) => {
                        BareSelectionFailure::Unsupported(Box::new(view))
                    }
                    WalkFailure::FunctionParameterType { view, .. }
                    | WalkFailure::FunctionResultType { view, .. } => {
                        BareSelectionFailure::Unsupported(view)
                    }
                    WalkFailure::Equality(refusal) => BareSelectionFailure::Equality(refusal),
                    WalkFailure::Fault(failure) => SlotSelectionFailure::Fault(failure).into(),
                })
        };
        let origin = match &slot.site {
            Site::Exact(name) => Some(name.clone()),
            Site::Structural(name) => {
                (!visits(&root, &slot.sources)?.is_empty()).then(|| name.clone())
            }
            Site::Spanned(control) => {
                let prefix = format!("{control} decision ");
                let own = visits(&root, &slot.sources)?;
                if own.is_empty() {
                    // A leaf root: no application, no row, no origin.
                    None
                } else {
                    // Rule 2: the origins of the span family whose rows
                    // name exactly the applications of this walk.
                    let rows = walker.origin_rows();
                    let candidates = ordered_candidates(
                        rows.iter()
                            .filter(|(_, held)| **held == own)
                            .map(|(name, _)| *name),
                        &prefix,
                    );
                    // Rule 4: this slot's rank among the control's slots
                    // that share its walk.
                    let mut rank = 0;
                    for other in tied_order(node, op, descriptor.node(), package) {
                        if other.member() == descriptor.member()
                            && other.index() == descriptor.index()
                        {
                            break;
                        }
                        let Ok(sibling) = resolve(&other) else {
                            continue;
                        };
                        let Ok(key) = graph.key(sibling.root) else {
                            continue;
                        };
                        if matches!(&sibling.site, Site::Spanned(held) if held == control)
                            && visits(&key, &sibling.sources)? == own
                        {
                            rank += 1;
                        }
                    }
                    match candidates.get(rank) {
                        Some(name) => Some((*name).to_owned()),
                        None => {
                            // Rule 5.
                            let first = own
                                .iter()
                                .next()
                                .map(|(application, count)| (application, *count));
                            let (application, count) =
                                first.ok_or_else(|| fault("bare-walk-holds-an-application"))?;
                            let key = walker
                                .key(application)
                                .map_err(SlotSelectionFailure::Fault)?;
                            return Err(BareSelectionFailure::Unsupported(Box::new(
                                UnsupportedView::missing_origin(
                                    package.name(),
                                    &prefix,
                                    key,
                                    count,
                                ),
                            )));
                        }
                    }
                }
            }
        };
        Ok(BareSlot {
            root,
            origin,
            sources: slot.sources,
        })
    }
}

impl<'p> BarePackage<'p> {
    /// The projection of `slot`: its admitted expression as evaluator nodes
    /// over the slot's frame, each application paired with its
    /// `protocol_locations` row (FR-533 "The call"). Charges nothing.
    ///
    /// # Errors
    ///
    /// [`BareSelectionFailure`], the first unsupported projection.
    #[implements("FR-940-AC-6")]
    pub fn project_protocol_slot(
        &self,
        slot: &BareSlot,
    ) -> Result<ReaderProtocolProjection, BareSelectionFailure> {
        let (_supply, identities) = self.witness()?;
        let walker = BareWalker::new(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
        )
        .map_err(SlotSelectionFailure::Fault)?
        .with_populations(self);
        let binders: Vec<NodeKey> = slot
            .sources()
            .iter()
            .map(|source| source.binder().clone())
            .collect();
        let projection = walker
            .project(slot.root(), slot.origin(), &binders)
            .map_err(|failure| match failure {
                WalkFailure::Unsupported(view) => BareSelectionFailure::Unsupported(Box::new(view)),
                WalkFailure::FunctionParameterType { view, .. }
                | WalkFailure::FunctionResultType { view, .. } => {
                    BareSelectionFailure::Unsupported(view)
                }
                WalkFailure::Equality(refusal) => BareSelectionFailure::Equality(refusal),
                WalkFailure::Fault(failure) => SlotSelectionFailure::Fault(failure).into(),
            })?;
        let world = self.world()?;
        if projection.has_unrepresented_types(world.types()) {
            return Err(BareSelectionFailure::Unsupported(Box::new(
                UnsupportedView::missing_type(self.package().name(), slot.root().clone()),
            )));
        }
        Ok(projection)
    }

    /// The projection of a named pure function, its checked parameter and
    /// result types, and the pure functions its body calls. Charges nothing.
    ///
    /// # Errors
    ///
    /// [`BareSelectionFailure`] when the identity/equality supply or a type,
    /// equality decision, or checked body cannot be projected.
    pub fn project_function(
        &self,
        name: &str,
    ) -> Result<Option<ReaderProtocolProjection>, BareSelectionFailure> {
        self.project_selected_function(FunctionSelector::Name(name))
    }

    /// [`Self::project_function`] for the function `AnalysisView::value_function`
    /// resolved: selected by its node, never by a name.
    ///
    /// # Errors
    ///
    /// As [`Self::project_function`].
    #[implements("FR-940-AC-71")]
    pub fn project_value_function(
        &self,
        function: &crate::ValueFunction,
    ) -> Result<Option<ReaderProtocolProjection>, BareSelectionFailure> {
        let Some(key) = self.node_key(&function.node) else {
            return Ok(None);
        };
        self.project_selected_function(FunctionSelector::Node(&key))
    }

    /// The body expression node of the named pure function and the
    /// occurrences the package records at it (FR-940 "Package forms of the
    /// source-checked evaluators"): what the source route reads as the
    /// function body's checked node. `None` when the package holds no such
    /// function.
    ///
    /// # Errors
    ///
    /// [`BareSelectionFailure`] when the identity/equality supply is
    /// missing or the function's checked body is malformed.
    pub fn function_body(
        &self,
        name: &str,
    ) -> Result<Option<crate::ReaderFunctionBody>, BareSelectionFailure> {
        self.selected_function_body(FunctionSelector::Name(name))
    }

    /// [`Self::function_body`] for the function `AnalysisView::value_function`
    /// resolved: selected by its node, never by a name.
    ///
    /// # Errors
    ///
    /// As [`Self::function_body`].
    #[implements("FR-940-AC-71")]
    pub fn value_function_body(
        &self,
        function: &crate::ValueFunction,
    ) -> Result<Option<crate::ReaderFunctionBody>, BareSelectionFailure> {
        let Some(key) = self.node_key(&function.node) else {
            return Ok(None);
        };
        self.selected_function_body(FunctionSelector::Node(&key))
    }

    fn selected_function_body(
        &self,
        function: FunctionSelector<'_>,
    ) -> Result<Option<crate::ReaderFunctionBody>, BareSelectionFailure> {
        let (_, identities) = self.witness()?;
        let walker = BareWalker::new(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
        )
        .map_err(SlotSelectionFailure::Fault)?;
        walker
            .function_body(function)
            .map_err(|failure| SlotSelectionFailure::Fault(failure).into())
    }

    /// The projection of the clause function at `node`, such as the function a
    /// `reward` node's expression names, as [`Self::project_function`]
    /// projects a named one.
    ///
    /// # Errors
    ///
    /// As [`Self::project_function`]; [`SlotSelectionFailure::MissingNode`]
    /// when the package holds no function at `node`.
    pub fn project_clause_function(
        &self,
        node: &NodeKey,
    ) -> Result<ReaderProtocolProjection, BareSelectionFailure> {
        self.project_selected_function(FunctionSelector::Node(node))?
            .ok_or_else(|| SlotSelectionFailure::MissingNode(node.clone()).into())
    }

    fn project_selected_function(
        &self,
        function: FunctionSelector<'_>,
    ) -> Result<Option<ReaderProtocolProjection>, BareSelectionFailure> {
        self.project_selected_function_with_source_objects(function, None, None, false)
    }

    fn project_selected_function_with_source_objects(
        &self,
        function: FunctionSelector<'_>,
        source_object_ids: Option<
            &std::collections::BTreeMap<CheckedNodeId, filament_exact::EffectiveId>,
        >,
        source_object_declarations: Option<
            &[filament_semantic_value::declaration::ObjectTypeDeclaration],
        >,
        include_source_objects_in_world: bool,
    ) -> Result<Option<ReaderProtocolProjection>, BareSelectionFailure> {
        let (_, identities) = self.witness()?;
        let walker = BareWalker::new(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
        )
        .map_err(SlotSelectionFailure::Fault)?
        .with_source_objects(source_object_ids, source_object_declarations);
        let world = || {
            if include_source_objects_in_world {
                self.world_with_source_objects()
            } else {
                self.world()
            }
        };
        if let Some(result) =
            walker
                .function_result_type(function)
                .map_err(|failure| match failure {
                    WalkFailure::Unsupported(view) => {
                        BareSelectionFailure::Unsupported(Box::new(view))
                    }
                    WalkFailure::FunctionParameterType { position, view } => {
                        BareSelectionFailure::FunctionParameterType { position, view }
                    }
                    WalkFailure::FunctionResultType { function, view } => {
                        BareSelectionFailure::FunctionResultType { function, view }
                    }
                    WalkFailure::Equality(refusal) => BareSelectionFailure::Equality(refusal),
                    WalkFailure::Fault(failure) => SlotSelectionFailure::Fault(failure).into(),
                })?
        {
            let world = world()?;
            if contains_nested_population(&result.value_type, world.types())
                || world.types().runtime_type(&result.value_type).is_none()
            {
                return Err(BareSelectionFailure::FunctionResultType {
                    function: walker.selected_function_name(function),
                    view: Box::new(UnsupportedView::missing_type(
                        self.package().name(),
                        result.function_node,
                    )),
                });
            }
        }
        let projection = walker
            .project_function(function)
            .map_err(|failure| match failure {
                WalkFailure::Unsupported(view) => BareSelectionFailure::Unsupported(Box::new(view)),
                WalkFailure::FunctionParameterType { position, view } => {
                    BareSelectionFailure::FunctionParameterType { position, view }
                }
                WalkFailure::FunctionResultType { function, view } => {
                    BareSelectionFailure::FunctionResultType { function, view }
                }
                WalkFailure::Equality(refusal) => BareSelectionFailure::Equality(refusal),
                WalkFailure::Fault(failure) => SlotSelectionFailure::Fault(failure).into(),
            })?;
        let Some(projection) = projection else {
            return Ok(None);
        };
        let world = world()?;
        let selected = projection
            .selected_function_node()
            .ok_or_else(|| fault("bare-function-projection-has-entry"))?;
        if let Some(function) = projection.selected_function() {
            if let Some((position, _)) =
                function
                    .parameters
                    .iter()
                    .enumerate()
                    .find(|(_, parameter)| {
                        contains_nested_population(&parameter.value_type, world.types())
                            || world.types().runtime_type(&parameter.value_type).is_none()
                    })
            {
                return Err(BareSelectionFailure::FunctionParameterType {
                    position,
                    view: Box::new(UnsupportedView::missing_type(
                        self.package().name(),
                        selected.clone(),
                    )),
                });
            }
        }
        if projection.has_unrepresented_types(world.types()) {
            return Err(BareSelectionFailure::Unsupported(Box::new(
                UnsupportedView::missing_type(self.package().name(), selected.clone()),
            )));
        }
        Ok(Some(projection))
    }
}

/// The origins among `names` that the control's `decision` family spells with
/// `prefix` and a span, in ascending numeric `(start, end)` order, parsing
/// both as decimal integers and not comparing the names' bytes (FR-533
/// rule 4).
fn ordered_candidates<'a>(names: impl Iterator<Item = &'a str>, prefix: &str) -> Vec<&'a str> {
    let mut spanned: Vec<((u64, u64), &str)> = names
        .filter_map(|name| Some((decision_span(name.strip_prefix(prefix)?)?, name)))
        .collect();
    spanned.sort();
    spanned.into_iter().map(|(_, name)| name).collect()
}

/// The nodes the slot's walk can visit from `root`: every node reachable by
/// reference from the root's term, through called functions as well (the span
/// walk enters them; the binder search of FR-390 rule 3 stops there). A node
/// reachable only from another slot is not in the set.
fn reached<'n>(
    nodes: &BTreeMap<&'n CheckedNodeId, &'n Node>,
    root: &'n CheckedNodeId,
) -> BTreeSet<&'n CheckedNodeId> {
    let mut seen = BTreeSet::new();
    let mut pending = vec![root];
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        if let Some(node) = nodes.get(id) {
            pending.extend(node.body.reference_targets());
        }
    }
    seen
}

/// The equality witness of a slot whose walk holds an `==` or `!=`
/// application (FR-531 "Refusals"): decided over the nodes the walk reaches before any node
/// is projected, so a `Package` refusal precedes a `Node` one (FR-390-AC-67).
fn check_equality(
    decisions: &crate::reader_protocol_projection::EqualityDecisions,
    closure: &BTreeSet<&CheckedNodeId>,
) -> Result<(), BareSelectionFailure> {
    for application in closure {
        if let Some(Err(refusal)) = decisions.get(*application) {
            return Err(BareSelectionFailure::Equality(*refusal));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// FR-533-AC-12: candidates are ordered by numeric `(start, end)`, not by
    /// the bytes of their names, and a name outside the `decision` family is
    /// no candidate.
    #[trace("FR-533-AC-12", "TC-1333")]
    #[test]
    fn candidates_are_ordered_numerically_by_start_then_end() {
        let decision = [
            "protocol P run M C decision 1000..1004",
            "protocol P run M C decision 999..1005",
            "protocol P run M C decision 1001..1002",
            "protocol P run M C case yes guard",
            "protocol P run M D decision 1..2",
            "protocol P run M C decision x..9",
        ];
        let got = ordered_candidates(decision.iter().copied(), "protocol P run M C decision ");
        assert_eq!(
            got,
            [
                "protocol P run M C decision 999..1005",
                "protocol P run M C decision 1000..1004",
                "protocol P run M C decision 1001..1002",
            ]
        );
        assert_eq!(decision_span("1..2..3"), None);
    }
}
