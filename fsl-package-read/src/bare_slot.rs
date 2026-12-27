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
//! source graph.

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
use crate::equality_file::EqualityWitnessRefusal;
use crate::protocol_selection::{ProtocolSlotDescriptor, SlotSelectionFailure};
use crate::protocol_view::{
    argument, control_operation, control_site_path, group_member, reference, text, ControlOperation,
};
use crate::read::wire_graph;
use crate::reader_protocol_projection::{
    declared_value_type, node_value_type, BareWalker, FunctionSelector, PreparationCaller,
    ReaderProtocolProjection, ReaderProvision, ReaderVisitCounts, TypeError, TypeReader,
    UnsupportedView, WalkFailure,
};
use crate::source_operation::SourceOperationClause;

type Node = CheckedSemanticNodeV2;

mod preparation;
pub use preparation::BareProtocolPreparationError;
pub(crate) use preparation::{SlotAdmission, SlotFailure};

/// Whether a type contains a population under a value wrapper. FR-650 gives
/// the top-level population form a native value, but no form to a population
/// nested in an option, collection, record, tuple, or union payload.
fn contains_nested_population(
    value_type: &ValueType,
    types: &TypeEnvironment,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<bool, filament_exact::Stop> {
    match contains_nested_population_using(value_type, types, None, bounds, storage) {
        Ok(nested) => Ok(nested),
        Err(TypeError::Stopped(stop)) => Err(stop),
        Err(_) => unreachable!("ordinary type inspection refuses only by a stop"),
    }
}

pub(crate) fn contains_nested_population_using<'a>(
    value_type: &'a ValueType,
    types: &'a TypeEnvironment,
    native: Option<&dyn crate::reader_protocol_projection::native_index::NativeLookup>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<bool, TypeError> {
    fn push<'a>(
        pending: &mut Vec<(&'a ValueType, bool)>,
        value: (&'a ValueType, bool),
        native: Option<&dyn crate::reader_protocol_projection::native_index::NativeLookup>,
        bounds: &filament_exact::Bounds,
    ) -> Result<(), TypeError> {
        bounds.poll()?;
        if let Some(native) = native {
            let extra = native.growth(
                pending.len(),
                pending.capacity(),
                std::mem::size_of::<(&ValueType, bool)>(),
            )?;
            if extra != 0 {
                native.allocation(pending.try_reserve_exact(extra))?;
            }
        }
        pending.push(value);
        Ok(())
    }
    let mut pending = Vec::new();
    push(&mut pending, (value_type, false), native, bounds)?;
    let mut visited: Vec<&NodeKey> = Vec::new();
    while let Some((value_type, nested)) = pending.pop() {
        bounds.poll()?;
        if let Some(native) = native {
            native.work(1)?;
        }
        match value_type {
            ValueType::Population(_) if nested => return Ok(true),
            ValueType::Population(_) => {}
            ValueType::Option(inner) => push(&mut pending, (inner, true), native, bounds)?,
            ValueType::Collection(collection) => {
                push(&mut pending, (collection.element(), true), native, bounds)?
            }
            ValueType::Composite(key) => {
                let mut seen = false;
                for previous in &visited {
                    bounds.poll()?;
                    let same = match native {
                        Some(native) => native.compare_keys(previous, key)?.is_eq(),
                        None => *previous == key,
                    };
                    if same {
                        seen = true;
                        break;
                    }
                }
                if seen {
                    continue;
                }
                if let Some(native) = native {
                    let extra = native.growth(
                        visited.len(),
                        visited.capacity(),
                        std::mem::size_of::<&NodeKey>(),
                    )?;
                    if extra != 0 {
                        native.allocation(visited.try_reserve_exact(extra))?;
                    }
                }
                visited.push(key);
                let Some(declaration) = types.composite(key, bounds, storage)? else {
                    continue;
                };
                match declaration.shape() {
                    CompositeShape::Record(fields) => {
                        for field in fields {
                            push(&mut pending, (field.value_type(), true), native, bounds)?;
                        }
                    }
                    CompositeShape::Tuple(slots) => {
                        for slot in slots.iter() {
                            push(&mut pending, (slot, true), native, bounds)?;
                        }
                    }
                    CompositeShape::Union(members) => {
                        for member in members {
                            bounds.poll()?;
                            for slot in member.positions() {
                                push(&mut pending, (slot, true), native, bounds)?;
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Ok(false)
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
    NativeJoin(Box<fsl_package_base::NativeJoinFailure>),
    /// The descriptor names no slot (FR-390 "Selection and supply admission",
    /// rules 1 and 2).
    Slot(SlotSelectionFailure),
    /// A bare claim name matches state-clause declarations from multiple
    /// qualified paths, so the reader cannot select one declaration.
    AmbiguousClaimName {
        /// The bare claim suffix whose declarations collide.
        name: String,
    },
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
    NativeJoin(Box<fsl_package_base::NativeJoinFailure>),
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
        Self::NativeJoin(Box::new(fsl_package_base::NativeJoinFailure::Rows(failure)))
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
            Self::AmbiguousClaimName { .. } => {
                Err(fault("ambiguous-claim-name-is-not-a-slot"))
            }
            Self::FunctionParameterType { view, .. } | Self::FunctionResultType { view, .. } => {
                Ok(*view)
            }
        }
    }

    /// The caller's bounds, cancellation or storage stopped the read of the
    /// package-level phase `form`; the stop is carried, never a finding.
    pub(crate) fn stopped(form: &'static str) -> impl Fn(filament_exact::Stop) -> Self {
        move |stop| {
            Self::NativeJoin(Box::new(fsl_package_base::NativeJoinFailure::Rows(
                crate::row_ledger::stopped(form)(stop),
            )))
        }
    }

    /// The caller's stop this failure carries, if the read stopped.
    pub fn stop(&self) -> Option<&filament_exact::Stop> {
        match self {
            Self::NativeJoin(failure) => failure.stop(),
            Self::Slot(SlotSelectionFailure::Stopped(stop)) => Some(stop),
            Self::Identity(_)
            | Self::Equality(_)
            | Self::Slot(_)
            | Self::Unsupported(_)
            | Self::AmbiguousClaimName { .. }
            | Self::FunctionParameterType { .. }
            | Self::FunctionResultType { .. } => None,
        }
    }

    /// Take the caller's original stop while retaining semantic selection
    /// refusals unchanged.
    pub fn into_stop(self) -> Result<filament_exact::Stop, Self> {
        match self {
            Self::NativeJoin(failure) => match failure.into_stop() {
                Ok(stop) => Ok(stop),
                Err(failure) => Err(Self::NativeJoin(Box::new(failure))),
            },
            Self::Slot(crate::SlotSelectionFailure::Stopped(stop)) => Ok(stop),
            other => Err(other),
        }
    }

    /// A structural-key failure at `form`: a stop is carried as
    /// [`Self::stopped`], any other key failure is the fault `form`.
    pub(crate) fn wire(
        form: &'static str,
    ) -> impl Fn(fsl_package_base::wire_id::WireIdError) -> Self {
        move |error| match error {
            fsl_package_base::wire_id::WireIdError::Stopped(stop) => Self::stopped(form)(stop),
            _ => fault(form).into(),
        }
    }

    /// A walker index failure at `form`: a stop is carried as
    /// [`Self::stopped`], any other preparation failure is the fault `form`.
    pub(crate) fn walker(
        form: &'static str,
    ) -> impl Fn(fsl_package_base::wire_id::WireGraphPreparationError) -> Self {
        move |error| match error {
            fsl_package_base::wire_id::WireGraphPreparationError::Stopped(stop) => {
                Self::stopped(form)(stop)
            }
            _ => fault(form).into(),
        }
    }
}

impl From<SlotSelectionFailure> for BareSelectionFailure {
    fn from(failure: SlotSelectionFailure) -> Self {
        Self::Slot(failure)
    }
}

/// One binder a slot reads.
#[derive(Debug, Eq, PartialEq)]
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
#[derive(Debug)]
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
#[derive(Debug)]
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

/// A source-model fault is the fault `invariant`; the caller's stop stays a stop.
fn source_model(
    invariant: &'static str,
) -> impl FnOnce(crate::source_model_read::SourceModelFault) -> BareSelectionFailure {
    move |failure| match failure {
        crate::source_model_read::SourceModelFault::Stopped(stop) => {
            BareSelectionFailure::stopped(invariant)(stop)
        }
        _ => fault(invariant).into(),
    }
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
#[implements("FR-226-AC-13")]
fn slot_term_using<'n>(
    node: &'n Node,
    op: ControlOperation,
    descriptor: &ProtocolSlotDescriptor,
    package: &'n CheckedPackageV2,
    admission: &preparation::SlotAdmission<'_>,
) -> Result<(&'n CheckedTerm, Site), preparation::SlotFailure> {
    use ControlOperation as Op;
    let (member, index) = (descriptor.member(), descriptor.index());
    let no = || admission.absent(descriptor);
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
    let at = |term: &'n CheckedTerm| -> Result<&'n [CheckedTerm], preparation::SlotFailure> {
        match term {
            CheckedTerm::Aggregate { members, .. } => Ok(members),
            _ => Err(fault("selected-protocol-member-is-a-list").into()),
        }
    };
    let declared = admission.names(node)?;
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
    let path: Vec<String> =
        if declared.get(1).is_some() && admission.same_text(declared[1], "run")? {
            admission.control_path(package, p, &node.node_id, descriptor)?
        } else {
            admission.path(declared.iter().skip(2).copied())?
        };
    let control = || admission.site(p, ProtocolSite::Control(&path));
    let arg = |name: &str| admission.argument(node, name)?.ok_or_else(no);
    let member_of = |term: &'n CheckedTerm, name: &str| admission.group(term, name)?.ok_or_else(no);
    // The Nth record of a tuple argument, as its Group.
    let record = |name: &str| -> Result<&'n CheckedTerm, preparation::SlotFailure> {
        at(arg(name)?)?.get(index.ok_or_else(no)?).ok_or_else(no)
    };
    let capture_name = |record: &'n CheckedTerm| -> Result<String, preparation::SlotFailure> {
        let binder = reference(member_of(record, "binder")?).ok_or_else(no)?;
        let node = admission.lookup(package, binder)?.ok_or_else(no)?;
        admission
            .group(&node.body, "name")?
            .and_then(text)
            .map(|value| admission.text(value))
            .transpose()?
            .ok_or_else(no)
    };
    let exact = |site: ProtocolSite<'_>| admission.site(p, site).map(Site::Exact);
    Ok(match (op, member) {
        (Op::Protocol, "activation.guard") => (
            member_of(arg("activation")?, "guard")?,
            exact(ProtocolSite::ActivationGuard)?,
        ),
        (Op::Protocol, "captures") => {
            let record = record("captures")?;
            let name = capture_name(record)?;
            (
                member_of(record, "initializer")?,
                exact(ProtocolSite::CaptureInitializer(&name))?,
            )
        }
        (Op::Role, "replication.until") => (
            member_of(arg("replication")?, "until")?,
            exact(ProtocolSite::RoleUntil(own()?))?,
        ),
        (Op::Channel, "ordering.key") => (
            member_of(arg("ordering")?, "key")?,
            exact(ProtocolSite::ChannelKey(own()?))?,
        ),
        (Op::Compensate, member) => {
            let name = own()?;
            let stage = |stage: &'static str, position: usize| {
                exact(ProtocolSite::CompensationBody(name, stage, position))
            };
            match member {
                "registration_captures" => (
                    member_of(record("registration_captures")?, "initializer")?,
                    stage("registration-capture", index.ok_or_else(no)?)?,
                ),
                "activation_captures" => (
                    member_of(record("activation_captures")?, "initializer")?,
                    stage("activation-capture", index.ok_or_else(no)?)?,
                ),
                "trigger.guard" => (
                    member_of(arg("trigger")?, "guard")?,
                    stage("trigger-guard", 0)?,
                ),
                "retry.relation" => (member_of(arg("retry")?, "relation")?, stage("retry", 0)?),
                "recovery.predicate" => (
                    member_of(arg("recovery")?, "predicate")?,
                    stage("recovery", 0)?,
                ),
                _ => return Err(no()),
            }
        }
        (Op::Choice, "cases.guard") => {
            let case = record("cases")?;
            let label = member_of(case, "label").and_then(|label| text(label).ok_or_else(no))?;
            (
                member_of(case, "guard")?,
                Site::Structural(admission.site(p, ProtocolSite::CaseGuard(&path, label))?),
            )
        }
        (Op::Choice | Op::Repeat, "visible") => (
            at(arg("visible")?)?
                .get(index.ok_or_else(no)?)
                .ok_or_else(no)?,
            Site::Spanned(control()?),
        ),
        (Op::Repeat, "guard") => (arg("guard")?, Site::Spanned(control()?)),
        (Op::Check, "condition") => (arg("condition")?, exact(ProtocolSite::ControlBody(&path))?),
        (
            Op::Send
            | Op::Receive
            | Op::Attempt
            | Op::Recommend
            | Op::Effect
            | Op::Event
            | Op::Commit,
            "constraint",
        ) => (arg("constraint")?, exact(ProtocolSite::ControlBody(&path))?),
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
                Site::Structural(admission.site(
                    p,
                    ProtocolSite::RelatedEnd(&path, index.ok_or_else(no)?, side),
                )?),
            )
        }
        (Op::Finish, "constraint") => {
            (arg("constraint")?, exact(ProtocolSite::FinishBody(own()?))?)
        }
        (Op::Terminal, "condition") => {
            let [condition] = at(arg("condition")?)? else {
                return Err(no());
            };
            (condition, exact(ProtocolSite::TerminalBody)?)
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
#[implements("FR-226-AC-13")]
fn tied_order_using<'n>(
    node: &'n Node,
    op: ControlOperation,
    key: &NodeKey,
    package: &'n CheckedPackageV2,
    admission: &preparation::SlotAdmission<'_>,
) -> Result<Vec<ProtocolSlotDescriptor>, preparation::SlotFailure> {
    let mut slots = Vec::new();
    let mut index = 0_usize;
    loop {
        admission.work(1)?;
        let descriptor = admission.descriptor(key, "visible", Some(index))?;
        match slot_term_using(node, op, &descriptor, package, admission) {
            Ok(_) => admission.push(&mut slots, descriptor)?,
            Err(preparation::SlotFailure::Selection(_)) => break,
            Err(original @ preparation::SlotFailure::Admission(_)) => return Err(original),
        }
        index = index
            .checked_add(1)
            .ok_or_else(|| match admission.provision() {
                Some(caller) => preparation::SlotFailure::Admission(caller.overflow()),
                None => {
                    preparation::SlotFailure::Selection(fault("protocol-visible-index-fits").into())
                }
            })?;
    }
    let descriptor = admission.descriptor(key, "guard", None)?;
    match slot_term_using(node, op, &descriptor, package, admission) {
        Ok(_) => admission.push(&mut slots, descriptor)?,
        Err(preparation::SlotFailure::Selection(_)) => {}
        Err(original @ preparation::SlotFailure::Admission(_)) => return Err(original),
    }
    if op == ControlOperation::Repeat {
        for kind in [ProtocolProofKind::Invariant, ProtocolProofKind::Variant] {
            let descriptor = admission.descriptor(key, kind.member(), None)?;
            admission.push(&mut slots, descriptor)?;
        }
    }
    Ok(slots)
}

#[implements("FR-1048-AC-4")]
fn expression_term<'n>(
    node: &'n Node,
    op: ControlOperation,
    descriptor: &ProtocolSlotDescriptor,
    package: &'n CheckedPackageV2,
    checker: bool,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<(&'n CheckedTerm, Site), preparation::SlotFailure> {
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
    slot_term_using(
        node,
        op,
        descriptor,
        package,
        &preparation::SlotAdmission::Plain(bounds, storage),
    )
}

/// A funded callable read preserves native stops separately from absence.
#[derive(Debug, thiserror::Error)]
pub enum CallableReadFailure {
    /// The world or exact declaration occurrence belongs to another selection.
    #[error("the callable does not retain the selected declaration binding")]
    InvalidBinding,
    /// The original native reader stopped.
    #[error(transparent)]
    Preparation(#[from] crate::input_preparation::InputPreparationFailure),
    /// The admitted selection or its authority is invalid.
    #[error("the callable selection is not readable: {0:?}")]
    Selection(BareSelectionFailure),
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ReaderProtocolProjection, BareSourceOperationFailure> {
        let stopped = |stop| {
            BareSourceOperationFailure::NativeJoin(Box::new(
                fsl_package_base::NativeJoinFailure::Rows(crate::row_ledger::stopped(
                    "source-operation-clause",
                )(stop)),
            ))
        };
        bounds.poll().map_err(stopped)?;
        let package = self.package();
        let (supply, _) = self.witness()?;
        let graph = wire_graph(package, bounds, storage).map_err(BareSelectionFailure::wire(
            "source-operation-clause-has-structural-keys",
        ))?;
        let anchor_key = graph
            .key(anchor, bounds, storage)
            .map_err(BareSelectionFailure::wire(
                "source-operation-anchor-has-structural-key",
            ))?;
        let malformed = || {
            BareSourceOperationFailure::Selection(
                SlotSelectionFailure::MalformedNode(anchor_key.clone()).into(),
            )
        };
        let selected = supply
            .identities
            .selected_source_operations(package, bounds, storage);
        bounds.poll().map_err(stopped)?;
        let selected = selected.map_err(|error| match error {
            filament_contract_model::SelectedSourceOperationBoundedError::Refused(_) => malformed(),
            filament_contract_model::SelectedSourceOperationBoundedError::Stopped(stop) => {
                stopped(stop)
            }
        })?;
        let read = package.source_operation_callable_bounded(&selected, anchor, bounds, storage);
        bounds.poll().map_err(stopped)?;
        let read = read.map_err(|error| match error {
            filament_contract_model::CheckedSourceOperationCallableBoundedError::Refused(_) => {
                malformed()
            }
            filament_contract_model::CheckedSourceOperationCallableBoundedError::Stopped(stop) => {
                stopped(stop)
            }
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
                    crate::internal::source_operation::is_declared_by(
                        &clause,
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
        let function_key =
            graph
                .key(&function.node_id, bounds, storage)
                .map_err(BareSelectionFailure::wire(
                    "source-operation-clause-has-structural-key",
                ))?;
        Ok(self.project_source_clause_function(&function_key, bounds, storage)?)
    }

    fn project_source_clause_function(
        &self,
        node: &NodeKey,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ReaderProtocolProjection, BareSelectionFailure> {
        let identities =
            self.source_object_effective_ids(bounds, storage)
                .map_err(source_model(
                    "source-object-rows-have-declaring-unit-identities",
                ))?;
        let declarations =
            self.source_object_declarations(bounds, storage)
                .map_err(source_model(
                    "source-object-rows-have-direct-field-declarations",
                ))?;
        self.project_selected_function_with_source_objects(
            FunctionSelector::Node(node),
            Some(&identities),
            Some(&declarations),
            true,
            bounds,
            storage,
        )?
        .ok_or_else(|| SlotSelectionFailure::MissingNode(node.clone()).into())
    }

    /// The value type of one admitted protocol binder node (FR-531).
    #[implements("FR-940-AC-6")]
    #[implements("FR-226-AC-13")]
    pub fn protocol_parameter_type(
        &self,
        binder: &CheckedNodeId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ValueType, BareSelectionFailure> {
        self.read_protocol_parameter_type(binder, false, None, bounds, storage)
    }

    /// Read against the same authenticated source identities as the enclosing inventory.
    #[implements("FR-940-AC-77")]
    pub(crate) fn protocol_parameter_type_in(
        &self,
        binder: &CheckedNodeId,
        source_object_ids: &BTreeMap<CheckedNodeId, filament_exact::EffectiveId>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ValueType, BareSelectionFailure> {
        self.read_protocol_parameter_type(binder, false, Some(source_object_ids), bounds, storage)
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ValueType, BareSelectionFailure> {
        self.read_protocol_parameter_type(binder, true, None, bounds, storage)
    }

    #[implements("FR-1048-AC-5", "FR-940-AC-77")]
    fn read_protocol_parameter_type(
        &self,
        binder: &CheckedNodeId,
        read_declaration: bool,
        source_object_ids: Option<&BTreeMap<CheckedNodeId, filament_exact::EffectiveId>>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ValueType, BareSelectionFailure> {
        let package = self.package();
        let (_supply, identities) = self.witness()?;
        let graph = wire_graph(package, bounds, storage).map_err(
            crate::BareSelectionFailure::wire("bare-package-has-structural-keys"),
        )?;
        let nodes: BTreeMap<&CheckedNodeId, &Node> = package
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let reader = TypeReader::new(
            package,
            identities,
            Some(&nodes),
            &graph,
            self.exact_type_projections(),
            source_object_ids,
            None,
        )
        .with_exact(bounds, storage);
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
                let key = graph.key(binder, bounds, storage).map_err(
                    crate::BareSelectionFailure::wire("bare-package-has-structural-keys"),
                )?;
                Err(BareSelectionFailure::Unsupported(Box::new(
                    UnsupportedView::missing_type(package.name(), key),
                )))
            }
            Err(TypeError::Fault(failure)) => Err(SlotSelectionFailure::Fault(failure).into()),
            Err(TypeError::Stopped(stop)) => {
                Err(BareSelectionFailure::stopped("bare-binder-type")(stop))
            }
            Err(TypeError::Preparation) => {
                unreachable!("the ordinary type reader has no diagnostic caller")
            }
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
    #[implements("FR-226-AC-13")]
    pub fn select_protocol_slot(
        &self,
        descriptor: &ProtocolSlotDescriptor,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareSlot, BareSelectionFailure> {
        self.select_protocol_expression(descriptor, false, bounds, storage)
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareProtocolProof, BareSelectionFailure> {
        let expression = self.select_protocol_expression(
            &ProtocolSlotDescriptor::new(repeat.clone(), kind.member(), None),
            true,
            bounds,
            storage,
        )?;
        let projection = self.project_protocol_slot(&expression, bounds, storage)?;
        let value_type = projection
            .value_type(projection.root())
            .ok_or_else(|| fault("checker-proof-has-its-admitted-value-type"))?
            .checked_copy(bounds, storage)
            .map_err(BareSelectionFailure::stopped("checker-proof-value-type"))?;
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ReaderProtocolProjection, BareSelectionFailure> {
        self.project_protocol_slot(&proof.expression, bounds, storage)
    }

    #[implements("FR-1048-AC-1", "FR-1048-AC-4")]
    fn select_protocol_expression(
        &self,
        descriptor: &ProtocolSlotDescriptor,
        checker: bool,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareSlot, BareSelectionFailure> {
        let package = self.package();
        let (_, identities) = self.witness()?;
        let graph = wire_graph(package, bounds, storage).map_err(
            crate::BareSelectionFailure::wire("bare-package-has-structural-keys"),
        )?;
        let admission = preparation::SlotAdmission::Plain(bounds, storage);
        let (node, operation) = match self
            .select_protocol_node_using(descriptor, &graph, &admission, bounds, storage)
        {
            Ok(selected) => selected,
            Err(preparation::SlotFailure::Selection(original)) => return Err(original),
            Err(preparation::SlotFailure::Admission(_)) => {
                unreachable!("ordinary node selection has no preparation caller")
            }
        };
        let walker = BareWalker::new(
            package,
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )
        .map_err(crate::BareSelectionFailure::walker(
            "bare-walker-indexes-the-package",
        ))?;
        match self.select_protocol_slot_for_node_using(
            descriptor,
            &walker,
            &graph,
            &admission,
            (node, operation),
            checker,
        ) {
            Ok(slot) => Ok(slot),
            Err(preparation::SlotFailure::Selection(original)) => Err(original),
            Err(preparation::SlotFailure::Admission(_)) => {
                unreachable!("ordinary slot selection has no preparation caller")
            }
        }
    }
    /// Prepare this owner's selected protocol slot under the actual diagnostic
    /// invocation and original world. Both products are moved into the caller's
    /// prepared cache; no world or allowance is constructed here.
    ///
    /// # Errors
    /// Original selection/refusal, native preparation or caller admission error,
    /// preserving the caller's first exact failure. A foreign world is refused
    /// before any prepared product is built.
    #[implements("FR-226-AC-13")]
    pub fn prepare_protocol_slot_with(
        &self,
        descriptor: &ProtocolSlotDescriptor,
        world: &crate::BareWorld,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(BareSlot, ReaderProtocolProjection), BareProtocolPreparationError> {
        if !world.belongs_to(self) {
            return Err(BareProtocolPreparationError::ForeignWorld);
        }
        let (_, identities) = self.witness()?;
        let walker = BareWalker::new(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )?;
        let caller = PreparationCaller::borrowing(bounds, storage);
        let admission = preparation::SlotAdmission::Provision(&caller);
        let result = (|| {
            let slot = self
                .select_protocol_slot_using(descriptor, &walker, &admission, bounds, storage)
                .map_err(|original| admission.error(original))?;
            let mut binders = Vec::new();
            for source in slot.sources() {
                let key = admission
                    .key_copy(source.binder())
                    .map_err(|original| admission.error(original))?;
                admission
                    .push(&mut binders, key)
                    .map_err(|original| admission.error(original))?;
            }
            let mut projection =
                walker.project_with(slot.root(), slot.origin(), &binders, &caller)?;
            if projection
                .has_unrepresented_types_with(world.types(), &caller)
                .map_err(|_| caller.stopped())?
            {
                let key = admission
                    .key_copy(slot.root())
                    .map_err(|original| admission.error(original))?;
                let refusal = admission
                    .missing_type(self.package().name(), key)
                    .map_err(|original| admission.error(original))?;
                return Err(admission.error(refusal));
            }
            caller.work(1).map_err(|_| caller.stopped())?;
            caller.storage(8).map_err(|_| caller.stopped())?;
            projection.bind_prepared_owner(self.owner());
            Ok((slot, projection))
        })();
        crate::reader_protocol_projection::preparation_finish(&caller, result)
    }

    #[implements("FR-226-AC-13")]
    fn select_protocol_slot_using(
        &self,
        descriptor: &ProtocolSlotDescriptor,
        walker: &BareWalker<'_>,
        admission: &preparation::SlotAdmission<'_>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareSlot, preparation::SlotFailure> {
        let graph = walker.graph();
        let (node, operation) =
            self.select_protocol_node_using(descriptor, graph, admission, bounds, storage)?;
        self.select_protocol_slot_for_node_using(
            descriptor,
            walker,
            graph,
            admission,
            (node, operation),
            false,
        )
    }

    #[implements("FR-226-AC-13")]
    fn select_protocol_node_using(
        &self,
        descriptor: &ProtocolSlotDescriptor,
        graph: &crate::wire_id::WireGraph,
        admission: &preparation::SlotAdmission<'_>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(&Node, ControlOperation), preparation::SlotFailure> {
        let package = self.package();
        let mut selected: Option<&Node> = None;
        // The ordinary selector indexed raw IDs in ascending native order,
        // then replaced equal structural keys. Preserve that last-ID choice
        // while borrowing the original records on the paid path.
        for node in &package.resolved_graph().nodes {
            admission.work(1)?;
            let key = match admission.provision() {
                Some(caller) => caller.key(graph, &node.node_id)?,
                None => graph.key(&node.node_id, bounds, storage).map_err(
                    crate::BareSelectionFailure::wire("bare-package-has-structural-keys"),
                )?,
            };
            let matches = match admission.provision() {
                Some(caller) => caller.compare_keys(&key, descriptor.node())?.is_eq(),
                None => key == *descriptor.node(),
            };
            if !matches {
                continue;
            }
            let later = match selected {
                None => true,
                Some(previous) => match admission.provision() {
                    Some(caller) => caller
                        .compare_ids(&previous.node_id, &node.node_id)?
                        .is_lt(),
                    None => previous.node_id < node.node_id,
                },
            };
            if later {
                selected = Some(node);
            }
        }
        let node = match selected {
            Some(node) => node,
            None => {
                return Err(SlotSelectionFailure::MissingNode(
                    admission.key_copy(descriptor.node())?,
                )
                .into());
            }
        };
        if !matches!(
            self.package().node_kind(&node.node_id),
            Some(CheckedNodeKind::Protocol(_))
        ) {
            return Err(admission.malformed(descriptor));
        }
        let op = control_operation(node).map_err(|_| admission.absent(descriptor))?;
        Ok((node, op))
    }

    #[implements("FR-226-AC-13")]
    fn select_protocol_slot_for_node_using(
        &self,
        descriptor: &ProtocolSlotDescriptor,
        walker: &BareWalker<'_>,
        graph: &crate::wire_id::WireGraph,
        admission: &preparation::SlotAdmission<'_>,
        slot: (&Node, ControlOperation),
        checker: bool,
    ) -> Result<BareSlot, preparation::SlotFailure> {
        let (bounds, storage) = admission.exact();
        let (node, op) = slot;
        let package = self.package();
        let (_, identities) = self
            .witness()
            .map_err(preparation::SlotFailure::Selection)?;
        let nodes = if admission.provision().is_none() {
            package
                .resolved_graph()
                .nodes
                .iter()
                .map(|node| (&node.node_id, node))
                .collect()
        } else {
            BTreeMap::new()
        };
        let reader = TypeReader::new(
            package,
            identities,
            Some(&nodes),
            graph,
            self.exact_type_projections(),
            None,
            None,
        )
        .with_preparation(admission.provision())
        .with_exact(bounds, storage)
        .with_projection_rows(walker.index.projection_rows());
        let resolve = |descriptor: &ProtocolSlotDescriptor| {
            self.resolve_protocol_slot_using(descriptor, node, op, &reader, admission, checker)
        };
        let slot = resolve(descriptor)?;
        let root =
            match admission.provision() {
                Some(caller) => caller.key(graph, slot.root)?,
                None => graph.key(slot.root, bounds, storage).map_err(
                    crate::BareSelectionFailure::wire("bare-package-has-structural-keys"),
                )?,
            };
        let visits = |root: &NodeKey,
                      sources: &[BareSource]|
         -> Result<ReaderVisitCounts, preparation::SlotFailure> {
            let mut binders = Vec::new();
            for source in sources {
                admission.push(&mut binders, admission.key_copy(&source.binder)?)?;
            }
            match admission.provision() {
                Some(caller) => {
                    admission.map_projection_result(walker.visits_with(root, &binders, caller))
                }
                None => walker
                    .visits(root, &binders)
                    .map(ReaderVisitCounts::Existing)
                    .map_err(|original| {
                        preparation::SlotFailure::Selection(walk_selection_failure(original))
                    }),
            }
        };
        let origin = match &slot.site {
            Site::Exact(name) => Some(admission.text(name)?),
            Site::Structural(name) => {
                if !visits(&root, &slot.sources)?.is_empty() {
                    Some(admission.text(name)?)
                } else {
                    None
                }
            }
            Site::Spanned(control) => {
                let prefix = admission.format(format_args!("{control} decision "))?;
                let own = visits(&root, &slot.sources)?;
                if own.is_empty() {
                    None
                } else {
                    let rows = match admission.provision() {
                        Some(caller) => {
                            admission.map_projection_result(walker.origin_rows_with(caller))?
                        }
                        None => walker
                            .origin_rows()
                            .into_iter()
                            .map(|(name, rows)| (name, ReaderVisitCounts::Existing(rows)))
                            .collect(),
                    };
                    let mut same = Vec::new();
                    for (name, rows) in &rows {
                        if rows.same(&own, admission.provision())? {
                            admission.push(&mut same, *name)?;
                        }
                    }
                    let candidates =
                        ordered_candidates_using(same.into_iter(), &prefix, admission)?;
                    let mut rank = 0_usize;
                    for other in tied_order_using(node, op, descriptor.node(), package, admission)?
                    {
                        if admission.same_text(other.member(), descriptor.member())?
                            && other.index() == descriptor.index()
                        {
                            break;
                        }
                        let sibling = match resolve(&other) {
                            Ok(value) => value,
                            Err(preparation::SlotFailure::Selection(_)) => continue,
                            Err(original @ preparation::SlotFailure::Admission(_)) => {
                                return Err(original);
                            }
                        };
                        let key = match admission.provision() {
                            Some(caller) => caller.key(graph, sibling.root)?,
                            None => match graph.key(sibling.root, bounds, storage) {
                                Ok(key) => key,
                                Err(fsl_package_base::wire_id::WireIdError::Stopped(stop)) => {
                                    return Err(admission.stopped("bare-slot-sibling-key")(stop));
                                }
                                Err(_) => continue,
                            },
                        };
                        let same_site = match &sibling.site {
                            Site::Spanned(held) => admission.same_text(held, control)?,
                            _ => false,
                        };
                        if same_site
                            && visits(&key, &sibling.sources)?.same(&own, admission.provision())?
                        {
                            rank =
                                rank.checked_add(1)
                                    .ok_or_else(|| match admission.provision() {
                                        Some(caller) => {
                                            preparation::SlotFailure::Admission(caller.overflow())
                                        }
                                        None => preparation::SlotFailure::Selection(
                                            fault("bare-slot-rank-fits").into(),
                                        ),
                                    })?;
                        }
                    }
                    match candidates.get(rank) {
                        Some(name) => Some(admission.text(name)?),
                        None => {
                            let (application, count) = own
                                .iter()
                                .next()
                                .ok_or_else(|| fault("bare-walk-holds-an-application"))?;
                            let key = match admission.provision() {
                                Some(caller) => caller.key(graph, application)?,
                                None => walker
                                    .key(application)
                                    .map_err(crate::bare_term::walk_failure)?,
                            };
                            if let Some(caller) = admission.provision() {
                                caller.work(package.name().len())?;
                                caller.storage(package.name().len())?;
                                caller.work(prefix.len())?;
                                caller.storage(prefix.trim_end().len())?;
                                caller.storage(ROWS_POINTER_BYTES)?;
                                caller.storage(256 + 256 + 8)?;
                            }
                            return Err(preparation::SlotFailure::Selection(
                                BareSelectionFailure::Unsupported(Box::new(
                                    UnsupportedView::missing_origin(
                                        package.name(),
                                        &prefix,
                                        key,
                                        count,
                                    ),
                                )),
                            ));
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

    #[implements("FR-226-AC-13")]
    fn resolve_protocol_slot_using<'node>(
        &self,
        descriptor: &ProtocolSlotDescriptor,
        node: &'node Node,
        op: ControlOperation,
        reader: &TypeReader<'node>,
        admission: &preparation::SlotAdmission<'_>,
        checker: bool,
    ) -> Result<Resolved<'node>, preparation::SlotFailure> {
        let (bounds, storage) = admission.exact();
        let package = reader.admitted;
        let graph = reader.graph;
        let nodes = reader
            .nodes
            .ok_or_else(|| fault("protocol-reader-retains-its-node-index"))?;

        let (term, site) = if checker {
            expression_term(node, op, descriptor, package, true, bounds, storage)?
        } else {
            slot_term_using(node, op, descriptor, package, admission)?
        };
        let root = reference(term)
            .ok_or_else(|| fault("selected-protocol-expression-has-a-keyed-root"))?;
        let mut found = Vec::new();
        if let Some(caller) = admission.provision() {
            let scope = CheckedTerm::Reference {
                target: caller.copy_id(root)?,
            };
            found = caller.binders(package, &scope, None)?;
        } else {
            let mut ordered = BTreeSet::new();
            let lookup = |id: &CheckedNodeId| nodes.get(id).copied();
            crate::introduced_binders::reach_term(
                &lookup,
                &CheckedTerm::Reference {
                    target: root.clone(),
                },
                None,
                &mut |parameter| {
                    ordered.insert(&parameter.node_id);
                },
                bounds,
                storage,
            )
            .map_err(BareSelectionFailure::stopped("bare-slot-binders"))?;
            for id in ordered {
                found.push(*nodes.get(id).ok_or_else(|| fault("bare-binder-is-held"))?);
            }
        }
        self.check_slot_equality_using(root, nodes, admission)?;
        let mut sources: Vec<BareSource> = Vec::new();
        for binder in found {
            let id = &binder.node_id;
            let key =
                match admission.provision() {
                    Some(caller) => caller.key(graph, id)?,
                    None => graph.key(id, bounds, storage).map_err(
                        crate::BareSelectionFailure::wire("bare-package-has-structural-keys"),
                    )?,
                };
            let name = admission
                .group(&binder.body, "name")?
                .and_then(|term| text(term));
            let level = match admission.group(&binder.body, "level")? {
                Some(term) => match admission.literal(term)?.map(|literal| literal.value) {
                    Some(filament_contract_model::CheckedLiteralValue::Integer(level)) => {
                        match admission.provision() {
                            Some(caller) => caller.integer_u64(&level)?,
                            None => level.to_u64(),
                        }
                    }
                    _ => None,
                },
                None => None,
            };
            let (Some(name), Some(level)) = (name, level) else {
                return Err(fault("bare-binder-has-a-name-and-a-level").into());
            };
            let value_type = match node_value_type(reader, id) {
                Ok(value) => value,
                Err(TypeError::Unsupported) => {
                    if let Some(caller) = admission.provision() {
                        caller.check()?;
                    }
                    return Err(admission.missing_type(package.name(), key)?);
                }
                Err(TypeError::Fault(original)) => {
                    return Err(SlotSelectionFailure::Fault(original).into());
                }
                Err(TypeError::Stopped(stop)) => {
                    return Err(BareSelectionFailure::stopped("bare-binder-type")(stop).into());
                }
                Err(TypeError::Preparation) => {
                    return Err(preparation::SlotFailure::Admission(
                        crate::reader_protocol_projection::AdmissionStopped,
                    ));
                }
            };
            let source = BareSource {
                index: 0,
                name: admission.text(name)?,
                level: usize::try_from(level).map_err(|_| fault("bare-binder-level-fits"))?,
                value_type,
                binder: key,
            };
            let mut at = sources.len();
            for (position, held) in sources.iter().enumerate() {
                admission.work(1)?;
                let order = match held.level.cmp(&source.level) {
                    std::cmp::Ordering::Equal => match admission.provision() {
                        Some(caller) => caller.compare_keys(&held.binder, &source.binder)?,
                        None => held.binder.cmp(&source.binder),
                    },
                    other => other,
                };
                if order.is_gt() {
                    at = position;
                    break;
                }
            }
            admission.work(sources.len() - at)?;
            admission.push(&mut sources, source)?;
            let last = sources.len() - 1;
            sources[at..=last].rotate_right(1);
        }
        for (index, source) in sources.iter_mut().enumerate() {
            admission.work(1)?;
            source.index = index;
        }
        Ok(Resolved {
            root,
            site,
            sources,
        })
    }

    #[implements("FR-226-AC-13")]
    fn check_slot_equality_using(
        &self,
        root: &CheckedNodeId,
        nodes: &BTreeMap<&CheckedNodeId, &Node>,
        admission: &preparation::SlotAdmission<'_>,
    ) -> Result<(), preparation::SlotFailure> {
        let Some(caller) = admission.provision() else {
            return check_equality(self.equality_decisions(), &reached(nodes, root))
                .map_err(preparation::SlotFailure::Selection);
        };
        let mut pending = Vec::new();
        admission.push(&mut pending, root)?;
        let mut seen: Vec<&CheckedNodeId> = Vec::new();
        while let Some(id) = pending.pop() {
            let mut at = 0;
            while at < seen.len() {
                match caller.compare_ids(seen[at], id)? {
                    std::cmp::Ordering::Less => at += 1,
                    _ => break,
                }
            }
            if let Some(held) = seen.get(at) {
                if caller.compare_ids(held, id)?.is_eq() {
                    continue;
                }
            }
            admission.work(seen.len() - at)?;
            admission.push(&mut seen, id)?;
            let last = seen.len() - 1;
            seen[at..=last].rotate_right(1);
            if let Some(node) = admission.lookup(self.package(), id)? {
                for target in caller.references(&node.body)? {
                    admission.push(&mut pending, target)?;
                }
            }
        }
        for application in seen {
            for (candidate, decision) in self.equality_decisions() {
                if caller.compare_ids(candidate, application)?.is_eq() {
                    if let Err(original) = decision {
                        return Err(preparation::SlotFailure::Selection(
                            BareSelectionFailure::Equality(*original),
                        ));
                    }
                    break;
                }
            }
        }
        Ok(())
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ReaderProtocolProjection, BareSelectionFailure> {
        let (_supply, identities) = self.witness()?;
        let walker = BareWalker::new(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )
        .map_err(crate::BareSelectionFailure::walker(
            "bare-walker-indexes-the-package",
        ))?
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
                WalkFailure::Stopped(stop) => BareSelectionFailure::stopped("bare-walk")(stop),
            })?;
        let world = self.world(bounds, storage)?;
        if projection
            .has_unrepresented_types(world.types(), bounds, storage)
            .map_err(crate::BareSelectionFailure::stopped(
                "bare-type-representation",
            ))?
        {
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<ReaderProtocolProjection>, BareSelectionFailure> {
        self.project_selected_function(FunctionSelector::Name(name), bounds, storage)
    }

    /// Project a file-selected pure function without identity rows, then admit
    /// only an identity-free signature and local body closure. The empty
    /// selected-identity value is the reader's explicit scalar-only mode; it
    /// is not a `ReadIdentityRows` witness.
    #[implements("FR-945-AC-4")]
    pub fn project_identity_free_function(
        &self,
        name: &str,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<ReaderProtocolProjection>, BareSelectionFailure> {
        use crate::analysis_view::AnalysisView;

        let empty = filament_contract_model::SelectedExactIdentities::default();
        let walker = BareWalker::new(
            self.package(),
            &empty,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )
        .map_err(crate::BareSelectionFailure::walker(
            "bare-walker-indexes-the-package",
        ))?;
        if let Some(function) = self.value_function(name) {
            let selected = self
                .node_key(&function.node, bounds, storage)
                .map_err(BareSelectionFailure::stopped("bare-identity-free-function-key"))?
                .ok_or_else(|| {
                    BareSelectionFailure::Identity(crate::IdentityWitnessRefusal::Unknown)
                })?;
            let parameters = walker
                .function_parameters(&function.node, &function.declaration)
                .map_err(|failure| match failure {
                    crate::CallableReadFailure::Selection(failure) => failure,
                    crate::CallableReadFailure::InvalidBinding
                    | crate::CallableReadFailure::Preparation(_) => {
                        fault("identity-free-signature-read-retains-selection").into()
                    }
                })?;
            if let Some(parameters) = parameters {
                for (position, parameter) in parameters.iter().enumerate() {
                    if !crate::bare_world::identity_free_call_type(&parameter.value_type) {
                        return Err(BareSelectionFailure::FunctionParameterType {
                            position,
                            view: Box::new(UnsupportedView::missing_type(
                                self.package().name(),
                                selected.clone(),
                            )),
                        });
                    }
                }
            }
            let result = walker
                .function_result_type(FunctionSelector::Name(name))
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
                    WalkFailure::Stopped(stop) => {
                        BareSelectionFailure::stopped("bare-identity-free-result-type")(stop)
                    }
                })?;
            if let Some(result) = result {
                if !crate::bare_world::identity_free_call_type(&result.value_type) {
                    return Err(BareSelectionFailure::FunctionResultType {
                        function: function.name,
                        view: Box::new(UnsupportedView::missing_type(
                            self.package().name(),
                            result.function_node,
                        )),
                    });
                }
            }
        }
        // Attempt the complete identity-free projection even when the
        // package has dependency views. Unused dependencies do not require an
        // identity witness; a reached identity-bearing signature or call is
        // classified by the projection itself.
        let projection = walker
            .project_function(FunctionSelector::Name(name))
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
                WalkFailure::Stopped(stop) => BareSelectionFailure::stopped("bare-walk")(stop),
            })?;
        if let Some(projected) = projection.as_ref() {
            if !projected.identity_free_call_closure() {
                if let (Some(function), Some(selected)) = (
                    projected.selected_function(),
                    projected.selected_function_node(),
                ) {
                    for (position, parameter) in function.parameters.iter().enumerate() {
                        if !crate::bare_world::identity_free_call_type(&parameter.value_type) {
                            return Err(BareSelectionFailure::FunctionParameterType {
                                position,
                                view: Box::new(UnsupportedView::missing_type(
                                    self.package().name(),
                                    selected.clone(),
                                )),
                            });
                        }
                    }
                    if !crate::bare_world::identity_free_call_type(function.result_type) {
                        return Err(BareSelectionFailure::FunctionResultType {
                            function: function.name.to_owned(),
                            view: Box::new(UnsupportedView::missing_type(
                                self.package().name(),
                                selected.clone(),
                            )),
                        });
                    }
                }
                return Err(BareSelectionFailure::Identity(
                    crate::IdentityWitnessRefusal::Missing,
                ));
            }
        }
        Ok(projection)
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<ReaderProtocolProjection>, BareSelectionFailure> {
        let key = self
            .node_key(&function.node, bounds, storage)
            .map_err(BareSelectionFailure::stopped("bare-value-function-key"))?;
        let Some(key) = key else {
            return Ok(None);
        };
        self.project_selected_function(FunctionSelector::Node(&key), bounds, storage)
    }

    /// Project the selected value function using this owner's retained world.
    /// No world or native allowance is constructed by this preparation.
    ///
    /// # Errors
    /// A foreign world or the existing typed function projection refusal.
    #[implements("FR-752-AC-26", "FR-753-AC-11")]
    pub fn project_value_function_in_world(
        &self,
        function: &crate::ValueFunction,
        declaration: &filament_semantic_value::provenance::OccurrenceKey,
        world: &crate::BareWorld,
        preparation: &mut crate::input_preparation::InputPreparation<'_>,
    ) -> Result<Option<ReaderProtocolProjection>, CallableReadFailure> {
        self.read_callable_in_world(function, declaration, world, preparation, |walker| {
            walker.project_callable_in_world(function, world)
        })
    }

    /// Read only the exact callable's parameters under the original native reader.
    ///
    /// # Errors
    /// Retains the original native stop or admitted selection failure.
    #[implements("FR-752-AC-26", "FR-753-AC-11")]
    pub fn value_function_parameters_in_world(
        &self,
        function: &crate::ValueFunction,
        declaration: &filament_semantic_value::provenance::OccurrenceKey,
        world: &crate::BareWorld,
        preparation: &mut crate::input_preparation::InputPreparation<'_>,
    ) -> Result<Option<Vec<crate::ReaderProtocolParameter>>, CallableReadFailure> {
        self.read_callable_in_world(function, declaration, world, preparation, |walker| {
            walker.function_parameters(&function.node, &function.declaration)
        })
    }

    #[implements("FR-752-AC-26", "FR-753-AC-11")]
    fn read_callable_in_world<T>(
        &self,
        function: &crate::ValueFunction,
        declaration: &filament_semantic_value::provenance::OccurrenceKey,
        world: &crate::BareWorld,
        preparation: &mut crate::input_preparation::InputPreparation<'_>,
        read: impl FnOnce(&BareWalker<'_>) -> Result<T, CallableReadFailure>,
    ) -> Result<T, CallableReadFailure> {
        use crate::input_preparation::InputPreparationFailure;
        let invalid = || CallableReadFailure::InvalidBinding;
        if !world.belongs_to(self) {
            return Err(invalid());
        }
        preparation.poll().map_err(InputPreparationFailure::from)?;
        let graph = self.package().resolved_graph();
        let graph = crate::wire_id::WireGraph::try_with_operand_rows_native(
            graph.nodes.iter().map(|node| &node.node_id),
            &graph.operand_rows,
            preparation,
        )
        .map_err(InputPreparationFailure::from)?;
        let key = graph
            .try_key_native(&function.node, preparation)
            .map_err(InputPreparationFailure::from)?;
        preparation
            .poll()
            .map_err(InputPreparationFailure::from)?;
        if !crate::wire_id::compare_node_keys_native(declaration.node(), &key, preparation)
            .map_err(InputPreparationFailure::from)?
            .is_eq()
            || declaration.origin().role().as_str() != function.declaration.role.as_wire()
            || declaration.origin().ordinal() != function.declaration.ordinal
        {
            return Err(invalid());
        }
        let (_, identities) = self.witness().map_err(CallableReadFailure::Selection)?;
        let context = std::cell::RefCell::new(preparation);
        let lookup = crate::reader_protocol_projection::LookupPreparation::new(&context);
        let walker = BareWalker::new_with_retained_graph(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            &graph,
            &lookup,
        )?;
        let result = read(&walker);
        if let Some(original) = lookup.take_failure() {
            return Err(CallableReadFailure::Preparation(original));
        }
        result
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<crate::ReaderFunctionBody>, BareSelectionFailure> {
        self.selected_function_body(FunctionSelector::Name(name), bounds, storage)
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<crate::ReaderFunctionBody>, BareSelectionFailure> {
        let key = self.node_key(&function.node, bounds, storage).map_err(
            BareSelectionFailure::stopped("bare-value-function-body-key"),
        )?;
        let Some(key) = key else {
            return Ok(None);
        };
        self.selected_function_body(FunctionSelector::Node(&key), bounds, storage)
    }

    fn selected_function_body(
        &self,
        function: FunctionSelector<'_>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<crate::ReaderFunctionBody>, BareSelectionFailure> {
        let (_, identities) = self.witness()?;
        let walker = BareWalker::new(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )
        .map_err(crate::BareSelectionFailure::walker(
            "bare-walker-indexes-the-package",
        ))?;
        walker
            .function_body(function)
            .map_err(crate::bare_term::walk_failure)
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ReaderProtocolProjection, BareSelectionFailure> {
        self.project_selected_function(FunctionSelector::Node(node), bounds, storage)?
            .ok_or_else(|| SlotSelectionFailure::MissingNode(node.clone()).into())
    }

    fn project_selected_function(
        &self,
        function: FunctionSelector<'_>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<ReaderProtocolProjection>, BareSelectionFailure> {
        self.project_selected_function_with_source_objects(
            function, None, None, false, bounds, storage,
        )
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<ReaderProtocolProjection>, BareSelectionFailure> {
        let (_, identities) = self.witness()?;
        let walker = BareWalker::new(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )
        .map_err(crate::BareSelectionFailure::walker(
            "bare-walker-indexes-the-package",
        ))?
        .with_source_objects(source_object_ids, source_object_declarations);
        let world = || {
            if include_source_objects_in_world {
                self.world_with_source_objects(bounds, storage)
            } else {
                self.world(bounds, storage)
            }
        };
        let unrepresentable = |value_type: &ValueType, types: &TypeEnvironment| {
            Ok::<_, filament_exact::Stop>(
                contains_nested_population(value_type, types, bounds, storage)?
                    || types.runtime_type(value_type, bounds, storage)?.is_none(),
            )
        };
        let stopped = crate::BareSelectionFailure::stopped("bare-function-type-representation");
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
                    WalkFailure::Stopped(stop) => BareSelectionFailure::stopped("bare-walk")(stop),
                })?
        {
            let world = world()?;
            if unrepresentable(&result.value_type, world.types()).map_err(&stopped)? {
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
                WalkFailure::Stopped(stop) => BareSelectionFailure::stopped("bare-walk")(stop),
            })?;
        let Some(projection) = projection else {
            return Ok(None);
        };
        let world = world()?;
        let selected = projection
            .selected_function_node()
            .ok_or_else(|| fault("bare-function-projection-has-entry"))?;
        if let Some(function) = projection.selected_function() {
            let mut unrepresented = None;
            for (position, parameter) in function.parameters.iter().enumerate() {
                if unrepresentable(&parameter.value_type, world.types()).map_err(&stopped)? {
                    unrepresented = Some(position);
                    break;
                }
            }
            if let Some(position) = unrepresented {
                return Err(BareSelectionFailure::FunctionParameterType {
                    position,
                    view: Box::new(UnsupportedView::missing_type(
                        self.package().name(),
                        selected.clone(),
                    )),
                });
            }
        }
        if projection
            .has_unrepresented_types(world.types(), bounds, storage)
            .map_err(crate::BareSelectionFailure::stopped(
                "bare-type-representation",
            ))?
        {
            return Err(BareSelectionFailure::Unsupported(Box::new(
                UnsupportedView::missing_type(self.package().name(), selected.clone()),
            )));
        }
        Ok(Some(projection))
    }
}

#[implements("FR-226-AC-13")]
fn walk_selection_failure(original: WalkFailure) -> BareSelectionFailure {
    match original {
        WalkFailure::Unsupported(view) => BareSelectionFailure::Unsupported(Box::new(view)),
        WalkFailure::FunctionParameterType { view, .. }
        | WalkFailure::FunctionResultType { view, .. } => BareSelectionFailure::Unsupported(view),
        WalkFailure::Equality(original) => BareSelectionFailure::Equality(original),
        WalkFailure::Fault(original) => SlotSelectionFailure::Fault(original).into(),
        WalkFailure::Stopped(stop) => BareSelectionFailure::stopped("bare-walk")(stop),
    }
}
const ROWS_POINTER_BYTES: usize = "/checked_term_data/protocol_locations".len();

/// The origins among `names` that the control's `decision` family spells with
/// `prefix` and a span, in ascending numeric `(start, end)` order, parsing
/// both as decimal integers and not comparing the names' bytes (FR-533
/// rule 4).
#[implements("FR-226-AC-13")]
#[cfg(test)]
fn ordered_candidates<'a>(names: impl Iterator<Item = &'a str>, prefix: &str) -> Vec<&'a str> {
    let (bounds, storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let admission = preparation::SlotAdmission::Plain(&bounds, &storage);
    ordered_candidates_using(names, prefix, &admission)
        .unwrap_or_else(|_| unreachable!("ordinary span ordering has no caller admission"))
}

#[implements("FR-226-AC-13")]
fn ordered_candidates_using<'a>(
    names: impl Iterator<Item = &'a str>,
    prefix: &str,
    admission: &preparation::SlotAdmission<'_>,
) -> Result<Vec<&'a str>, preparation::SlotFailure> {
    let mut spanned: Vec<((u64, u64), &str)> = Vec::new();
    for name in names {
        admission.work(name.len())?;
        admission.work(prefix.len())?;
        let Some(rest) = name.strip_prefix(prefix) else {
            continue;
        };
        admission.work(rest.len())?;
        let Some(span) = decision_span(rest) else {
            continue;
        };
        let mut at = spanned.len();
        for (position, (held, held_name)) in spanned.iter().enumerate() {
            admission.work(1)?;
            let order = match held.cmp(&span) {
                std::cmp::Ordering::Equal => {
                    admission.work(held_name.len())?;
                    admission.work(name.len())?;
                    held_name.cmp(&name)
                }
                other => other,
            };
            if order.is_gt() {
                at = position;
                break;
            }
        }
        admission.work(spanned.len() - at)?;
        admission.push(&mut spanned, (span, name))?;
        let last = spanned.len() - 1;
        spanned[at..=last].rotate_right(1);
    }
    let mut names = Vec::new();
    for (_, name) in spanned {
        admission.push(&mut names, name)?;
    }
    Ok(names)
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
