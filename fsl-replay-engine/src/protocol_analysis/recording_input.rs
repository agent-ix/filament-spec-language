// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recording facts retain either source bodies or admitted package slots.

#![expect(
    clippy::result_large_err,
    reason = "FR-895-AC-57 requires allocation-free latched refusals from fsl_engine_protocol::protocol_analysis::recording: actual RecordingRefusal/PrefixRefusal are 272/288 bytes; historical candidate minima with retained pointer/position/output are 160/176, native PrefixBudget 96. Different large-error origins require separate justification."
)]

use std::collections::BTreeMap;

use filament_checked::model::protocol::CheckedControlTree;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::CheckedBody;
use filament_exact::{NodeKey, ValueType};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{ModelCheckInput, PendingClauseForm};
use fsl_eval::simulation::protocol::{
    PackageControl, PackageJoin, PackageProgramRefusal, PackageProtocolProgram, ResolvedMemory,
};
use fsl_eval::value::ProtocolSlot;
use fsl_package::protocol_view::{self, ControlBody, ControlOperation};
use fsl_semantics::source::{
    package_deadline, package_recording_terms, recording_fifo_binder, PackageRecordingBinder,
    PackageRecordingControl, PackageRecordingEdge, PackageRecordingFacts,
};

use super::obligation_order::{NodeMember, NodeSubject};
use super::recording::RecordingRefusal;
#[cfg(feature = "test-support")]
pub use super::required_clause::form_probe;
#[doc(hidden)]
pub use super::required_clause::{
    package_replay_required_clauses, RequiredClause, RequiredRefusal,
};
use super::required_clause::{package_required_clauses, RequirementOrder};
use ix_trace_rs::implements;

fn required_form_refusal(error: PendingClauseForm) -> RecordingRefusal {
    use fsl_package::BareClauseFormRefusal;
    use fsl_semantics::{family::ClassifyFailure, source::PackageClauseRefusal};

    match error {
        PendingClauseForm::Use(BareClauseFormRefusal::NativeAllocation { requested, .. }) => {
            RecordingRefusal::native_prefix_failure(super::recording::recording_value_allocation(
                requested,
            ))
        }
        PendingClauseForm::Build(
            PackageClauseRefusal::Horizon(limit)
            | PackageClauseRefusal::Domains(ClassifyFailure::Limit(limit)),
        ) => RecordingRefusal::clause_limit_failure(limit),
        PendingClauseForm::Build(PackageClauseRefusal::Profile(_)) => {
            RecordingRefusal::unavailable("required_temporal_profile")
        }
        error => RecordingRefusal::fault("required-temporal-form", error.to_string()),
    }
}

pub(super) enum Body<'a> {
    Source(&'a CheckedBody),
    Package(ProtocolSlot),
}

impl<'a> From<&'a CheckedBody> for Body<'a> {
    fn from(body: &'a CheckedBody) -> Self {
        Self::Source(body)
    }
}

impl<'a> From<&Body<'a>> for Body<'a> {
    fn from(body: &Body<'a>) -> Self {
        match body {
            Body::Source(body) => Self::Source(body),
            Body::Package(slot) => Self::Package(slot.clone()),
        }
    }
}

pub(super) struct NodeBody<'a> {
    pub node: ProtocolNodeId,
    pub body: Body<'a>,
}

pub(super) struct Case<'a> {
    pub name: String,
    pub guard: Body<'a>,
}

pub(super) struct Choice<'a> {
    pub node: ProtocolNodeId,
    pub cases: Vec<Case<'a>>,
}

pub(super) struct Slots<'a> {
    pub bodies: Vec<NodeBody<'a>>,
    pub choices: Vec<Choice<'a>>,
    pub repeats: Vec<Repeat<'a>>,
    pub binders: SlotBinders<'a>,
    pub package_binders: Vec<fsl_package::CheckedNodeId>,
}

/// The protocol's slot binders: borrowed from the checked source, or owned
/// by the package projection that built them.
pub(super) enum SlotBinders<'a> {
    Source(&'a [filament_checked::model::protocol::CheckedSlotBinder]),
    Package(Vec<filament_checked::model::protocol::CheckedSlotBinder>),
}

impl std::ops::Deref for SlotBinders<'_> {
    type Target = [filament_checked::model::protocol::CheckedSlotBinder];

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Source(binders) => binders,
            Self::Package(binders) => binders,
        }
    }
}

/// The caller's route stop while reading recording metadata, carried.
fn route_stopped(stop: filament_exact::Stop) -> RecordingRefusal {
    RecordingRefusal::native_prefix_failure(
        fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::Stopped {
            stop,
            locus: None,
        },
    )
}

fn route_recorded(stop: fsl_foundation::stop_record::StopRecord) -> RecordingRefusal {
    RecordingRefusal::native_prefix_failure(
        fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::RecordedStop(
            Box::new(stop),
        ),
    )
}

fn route_expansion(stop: fsl_eval::simulation::ExpansionFailure) -> RecordingRefusal {
    match stop {
        fsl_eval::simulation::ExpansionFailure::Stopped(record) => route_recorded(record),
        other => RecordingRefusal::native_prefix_failure(
            fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::Expansion(
                fsl_eval::simulation::model::ModelKeyExpansionError::Expansion(other),
            ),
        ),
    }
}

/// Original source metadata or a projection of the original package loop table.
pub(super) enum Repeat<'a> {
    Source(&'a filament_checked::model::protocol::CheckedRepeat),
    Package {
        node: ProtocolNodeId,
        maximum: Option<u64>,
    },
}

/// Original source join or the same admitted package execution facts.
pub(super) enum Parallel<'a> {
    Source(&'a filament_checked::model::protocol::CheckedParallel),
    Package {
        node: ProtocolNodeId,
        join: PackageJoin,
    },
}

impl Parallel<'_> {
    #[implements("FR-895-AC-36")]
    pub(super) fn node(&self) -> ProtocolNodeId {
        match self {
            Self::Source(parallel) => parallel.node(),
            Self::Package { node, .. } => *node,
        }
    }

    #[implements("FR-895-AC-36")]
    pub(super) fn policy(&self) -> &filament_checked::model::protocol::CheckedJoinPolicy {
        match self {
            Self::Source(parallel) => parallel.policy(),
            Self::Package { join, .. } => PackageJoin::policy(join),
        }
    }

    #[implements("FR-895-AC-36")]
    pub(super) fn joined(&self) -> &[String] {
        match self {
            Self::Source(parallel) => parallel.joined(),
            Self::Package { join, .. } => PackageJoin::joined(join),
        }
    }

    #[implements("FR-895-AC-36")]
    pub(super) fn outstanding(
        &self,
    ) -> Option<filament_checked::model::protocol::CheckedOutstanding> {
        match self {
            Self::Source(parallel) => parallel.outstanding(),
            Self::Package { join, .. } => PackageJoin::outstanding(join),
        }
    }
}

impl Repeat<'_> {
    #[implements("FR-895-AC-1", "FR-990-AC-12")]
    pub(super) fn node(&self) -> ProtocolNodeId {
        match self {
            Self::Source(repeat) => repeat.node(),
            Self::Package { node, .. } => *node,
        }
    }

    #[implements("FR-895-AC-1", "FR-990-AC-12")]
    pub(super) fn maximum(&self) -> Option<u64> {
        match self {
            Self::Source(repeat) => repeat.maximum(),
            Self::Package { maximum, .. } => *maximum,
        }
    }
}

pub(super) enum Ordering<'a> {
    Unordered,
    Fifo {
        binder: Box<filament_checked::model::protocol::CheckedBinder>,
        key: Body<'a>,
    },
    PackageFifo {
        binder: fsl_package::CheckedNodeId,
        key: ProtocolSlot,
    },
}

/// Channel metadata retained for recording assessment.
pub struct Channel<'a> {
    /// Checked channel name.
    pub name: String,
    pub(super) ordering: Ordering<'a>,
    /// Checked delivery policy.
    pub delivery: filament_semantic_value::protocol::ChannelDelivery,
    /// Checked capacity policy.
    pub capacity: filament_semantic_value::protocol::ChannelCapacity,
    /// Checked overflow policy.
    pub overflow: filament_semantic_value::protocol::ChannelOverflow,
}

/// Role metadata retained for recording assessment.
pub struct Role {
    /// Checked role name.
    pub name: String,
    /// Whether the checked role is replicated.
    pub replicated: bool,
}

/// Compensation obligations and their optional package-backed program.
pub struct Obligations<'a> {
    /// Checked compensation templates.
    pub compensations: Vec<Compensation<'a>>,
    /// Package program used to resolve package-backed templates.
    pub package: Option<Box<PackageProtocolProgram<'a>>>,
}

/// A compensation template from checked source or a checked package.
pub enum Compensation<'a> {
    /// Original checked source template.
    Source(&'a filament_checked::model::protocol::CheckedCompensation),
    /// Template metadata retained from a checked package.
    Package {
        /// Template index in the package program.
        index: usize,
        /// Compensated effect node.
        effect: ProtocolNodeId,
        /// Checked commit policy.
        commit: filament_checked::model::protocol::CheckedCommit,
        /// Clock named by the template.
        clock: &'a str,
        /// Checked compensation deadline.
        within: filament_checked::model::protocol::CheckedDeadline,
    },
}

impl Compensation<'_> {
    /// Resolve the template name from its original source or package program.
    pub fn name<'view>(
        &'view self,
        obligations: &'view Obligations<'_>,
    ) -> Result<&'view str, RecordingRefusal> {
        match self {
            Self::Source(value) => Ok(value.name()),
            Self::Package { index, .. } => obligations
                .package
                .as_ref()
                .and_then(|program| program.recording_template_name(*index))
                .ok_or_else(missing_key),
        }
    }

    /// Return the compensated effect node.
    pub fn effect(&self) -> ProtocolNodeId {
        match self {
            Self::Source(value) => value.effect(),
            Self::Package { effect, .. } => *effect,
        }
    }
    pub(super) fn clock(&self) -> &str {
        match self {
            Self::Source(value) => value.clock(),
            Self::Package { clock, .. } => clock,
        }
    }
    pub(super) fn within(&self) -> filament_checked::model::protocol::CheckedDeadline {
        match self {
            Self::Source(value) => value.within(),
            Self::Package { within, .. } => *within,
        }
    }
    pub(super) fn commit(&self) -> filament_checked::model::protocol::CheckedCommit {
        match self {
            Self::Source(value) => value.commit(),
            Self::Package { commit, .. } => *commit,
        }
    }
    pub(super) fn maximum_attempts(&self, obligations: &Obligations<'_>) -> Option<u64> {
        match self {
            Self::Source(value) => Some(value.maximum_attempts()),
            Self::Package { index, .. } => obligations
                .package
                .as_ref()?
                .recording_template_attempts(*index),
        }
    }
}

/// An await control from checked source or a checked package.
pub enum Await<'a> {
    /// Original checked source control.
    Source(&'a filament_checked::model::protocol::CheckedAwait),
    /// Control metadata retained from a checked package.
    Package {
        /// Await control node.
        node: ProtocolNodeId,
        /// Clock named by the control.
        clock: &'a str,
        /// Checked await deadline.
        within: filament_checked::model::protocol::CheckedDeadline,
    },
}

impl Await<'_> {
    /// Return the await control node.
    pub fn node(&self) -> ProtocolNodeId {
        match self {
            Self::Source(value) => value.node(),
            Self::Package { node, .. } => *node,
        }
    }
    /// Return the clock named by the control.
    pub fn clock(&self) -> &str {
        match self {
            Self::Source(value) => value.clock(),
            Self::Package { clock, .. } => clock,
        }
    }
    pub(super) fn within(&self) -> filament_checked::model::protocol::CheckedDeadline {
        match self {
            Self::Source(value) => value.within(),
            Self::Package { within, .. } => *within,
        }
    }
}

/// Checked identities retained before local facade handles are assigned.
#[derive(Default)]
pub struct ProtocolOrderKeys {
    controls: BTreeMap<ProtocolNodeId, NodeSubject>,
    channels: BTreeMap<usize, NodeKey>,
    roles: BTreeMap<usize, NodeKey>,
    compensations: BTreeMap<usize, NodeKey>,
    requirements: Vec<OccurrenceKey>,
}

fn missing_key() -> RecordingRefusal {
    RecordingRefusal::fault(
        "protocol-order-key",
        "checked protocol subject has no owning structural key",
    )
}

struct DeclaringRegion {
    kind: filament_semantic_value::protocol::ProtocolNodeKind,
    path: Vec<String>,
    subject: NodeSubject,
}

#[implements("FR-895-AC-36")]
fn package_regions(
    program: &PackageProtocolProgram<'_>,
    admitted: &filament_contract_model::CheckedPackageV2,
    control: &PackageControl,
    anchor: &NodeKey,
) -> Option<Vec<(ProtocolNodeId, Option<DeclaringRegion>)>> {
    let kind = match control.operation {
        ControlOperation::Choice => filament_semantic_value::protocol::ProtocolNodeKind::Case,
        ControlOperation::Parallel => filament_semantic_value::protocol::ProtocolNodeKind::Branch,
        _ => return None,
    };
    let mut branches = control
        .branches
        .iter()
        .map(|(label, child)| {
            let native = program
                .form
                .controls
                .iter()
                .find(|candidate| candidate.id == *child)?;
            let start = admitted
                .source_map()
                .iter()
                .filter(|entry| entry.node_id == native.node.node_id)
                .flat_map(|entry| &entry.regions)
                .map(|region| region.start)
                .min()?;
            Some((label, *child, start))
        })
        .collect::<Option<Vec<_>>>()?;
    branches.sort_by_key(|(_, _, start)| *start);
    Some(
        branches
            .into_iter()
            .rev()
            .map(|(label, child, _)| {
                let mut path = control.path.clone();
                path.push(label.clone());
                (
                    child,
                    Some(DeclaringRegion {
                        kind,
                        path,
                        subject: NodeSubject {
                            anchor: anchor.clone(),
                            member: Some(NodeMember::Label(label.clone())),
                        },
                    }),
                )
            })
            .collect(),
    )
}

impl ProtocolOrderKeys {
    #[implements("FSpec-FR-737-AC-13", "FR-895-AC-62")]
    pub(super) fn compensation_subjects(&self) -> &BTreeMap<usize, NodeKey> {
        &self.compensations
    }

    pub(super) fn control_subjects(&self) -> &BTreeMap<ProtocolNodeId, NodeSubject> {
        &self.controls
    }

    /// Resolve a checked control's publication subject.
    pub fn subject(&self, node: ProtocolNodeId) -> Result<NodeSubject, RecordingRefusal> {
        self.controls.get(&node).cloned().ok_or_else(missing_key)
    }

    /// Resolve a checked channel's structural identity.
    pub fn channel(&self, index: usize) -> Result<NodeKey, RecordingRefusal> {
        self.channels.get(&index).cloned().ok_or_else(missing_key)
    }

    /// Resolve a checked role's structural identity.
    pub fn role(&self, index: usize) -> Result<NodeKey, RecordingRefusal> {
        self.roles.get(&index).cloned().ok_or_else(missing_key)
    }

    /// Resolve a compensation template's structural identity.
    pub fn compensation(&self, index: usize) -> Result<NodeKey, RecordingRefusal> {
        self.compensations
            .get(&index)
            .cloned()
            .ok_or_else(missing_key)
    }

    /// Resolve a checked requirement's exact temporal claim occurrence.
    pub fn requirement(&self, index: usize) -> Result<OccurrenceKey, RecordingRefusal> {
        self.requirements
            .get(index)
            .cloned()
            .ok_or_else(missing_key)
    }

    #[implements("FR-990-AC-12", "FR-990-AC-14")]
    fn source(
        source: &filament_checked::model::protocol::CheckedProtocol,
        owner: &fsl_package::CheckedPackage,
    ) -> Result<Self, RecordingRefusal> {
        use filament_semantic_value::protocol::ProtocolNodeKind;

        let keys = owner
            .checked()
            .protocol_node_keys(source.name())
            .ok_or_else(missing_key)?;
        let mut controls = keys
            .nodes()
            .iter()
            .map(|(node, key)| {
                (
                    *node,
                    NodeSubject {
                        anchor: key.clone(),
                        member: None,
                    },
                )
            })
            .collect::<BTreeMap<_, _>>();
        for control in source.controls().controls() {
            if controls.contains_key(&control.node()) {
                continue;
            }
            let parent = source
                .controls()
                .controls()
                .iter()
                .find(|parent| parent.children().contains(&control.node()))
                .ok_or_else(missing_key)?;
            let member = match control.kind() {
                ProtocolNodeKind::Case | ProtocolNodeKind::Branch => {
                    NodeMember::Label(control.name().to_owned())
                }
                _ if parent.kind() == ProtocolNodeKind::Await => {
                    let edge = source
                        .edges()
                        .iter()
                        .find(|edge| {
                            edge.to().node() == control.node()
                                && edge.to().port()
                                    == filament_checked::model::protocol::Port::Enter
                                && matches!(
                                    edge.kind(),
                                    filament_checked::model::protocol::EdgeKind::AwaitSuccess
                                        | filament_checked::model::protocol::EdgeKind::AwaitTimeout
                                )
                        })
                        .ok_or_else(missing_key)?;
                    match edge.kind() {
                        filament_checked::model::protocol::EdgeKind::AwaitSuccess => {
                            NodeMember::Then
                        }
                        filament_checked::model::protocol::EdgeKind::AwaitTimeout => {
                            NodeMember::Timeout
                        }
                        _ => return Err(missing_key()),
                    }
                }
                _ => return Err(missing_key()),
            };
            let anchor = keys
                .nodes()
                .get(&parent.node())
                .cloned()
                .ok_or_else(missing_key)?;
            controls.insert(
                control.node(),
                NodeSubject {
                    anchor,
                    member: Some(member),
                },
            );
        }
        if source
            .finish()
            .as_ref()
            .is_some_and(|(node, _)| !controls.contains_key(node))
        {
            return Err(missing_key());
        }
        let channels = source
            .channels()
            .iter()
            .enumerate()
            .map(|(index, channel)| {
                keys.channels()
                    .get(channel.name())
                    .cloned()
                    .map(|key| (index, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        let roles = source
            .roles()
            .iter()
            .enumerate()
            .map(|(index, role)| {
                keys.roles()
                    .get(role.name())
                    .cloned()
                    .map(|key| (index, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        let compensations = source
            .obligations()
            .compensations()
            .iter()
            .enumerate()
            .map(|(index, _)| {
                keys.compensations()
                    .get(&index)
                    .cloned()
                    .map(|key| (index, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        let requirements = source
            .requirements()
            .iter()
            .map(|requirement| {
                owner
                    .checked()
                    .temporal_clauses()
                    .get(requirement.temporal())
                    .map(|clause| {
                        OccurrenceKey::new(clause.identity().clone(), clause.claim().clone())
                    })
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            controls,
            channels,
            roles,
            compensations,
            requirements,
        })
    }
}

/// One `requires temporal` clause of a protocol, in its route's form (the
/// same pattern as [`Await`] and [`Parallel`]).
pub enum Requirement<'a> {
    /// The checked source protocol's requirement.
    Source(&'a filament_checked::model::protocol::CheckedRequirement),
    /// The admitted package's clause, resolved from its own nodes.
    Package {
        /// The clause's index among the package's temporal clauses.
        temporal: usize,
        /// The clause's package form.
        clause: Box<filament_checked::model::temporal::CheckedTemporalClause>,
        /// The clause occurrence the run reads.
        occurrence: filament_semantic_value::provenance::OccurrenceKey,
    },
}

impl Requirement<'_> {
    /// The clause's index among the package's temporal clauses.
    pub fn temporal(&self) -> usize {
        match self {
            Self::Source(requirement) => requirement.temporal(),
            Self::Package { temporal, .. } => *temporal,
        }
    }
}

/// The assessment's metadata; this is never a rebuilt source protocol.
pub struct Protocol<'a> {
    /// Checked structural identities used for publication ordering.
    pub order_keys: ProtocolOrderKeys,
    /// Checked protocol name.
    pub name: String,
    /// Whether activation is `on each`.
    pub on_each: bool,
    /// Checked compensation obligations.
    pub obligations: Obligations<'a>,
    /// Checked control tree.
    pub controls: CheckedControlTree,
    /// Mapping from package control nodes to assessment control nodes.
    pub package_control_nodes: Option<std::collections::BTreeMap<ProtocolNodeId, ProtocolNodeId>>,
    /// Checked role metadata.
    pub roles: Vec<Role>,
    /// Checked ownership declarations.
    pub owners: Vec<filament_checked::model::protocol::CheckedOwner>,
    /// Checked via declarations.
    pub vias: Vec<filament_checked::model::protocol::CheckedVia>,
    /// Checked causal edges.
    pub edges: Vec<filament_checked::model::protocol::CausalEdge>,
    /// Optional finish node and name.
    pub finish: Option<(ProtocolNodeId, String)>,
    pub(super) slots: Slots<'a>,
    /// Checked channel metadata.
    pub channels: Vec<Channel<'a>>,
    /// Checked requirements selected for assessment.
    pub requirements: Vec<Requirement<'a>>,
    /// Checked await controls.
    pub awaits: Vec<Await<'a>>,
    pub(super) parallels: Vec<Parallel<'a>>,
    /// Each checked `recommend` control and the role that owns it.
    pub recommendations: BTreeMap<ProtocolNodeId, String>,
    /// The route storage the retained package metadata holds.
    _metadata_storage: Option<filament_exact::StorageLease>,
}

impl<'a> Protocol<'a> {
    /// Build a minimal test projection around a checked control tree.
    #[cfg(test)]
    pub(super) fn test_control_tree(controls: CheckedControlTree) -> Self {
        Self {
            order_keys: ProtocolOrderKeys::default(),
            name: "P".to_owned(),
            on_each: false,
            obligations: Obligations {
                compensations: Vec::new(),
                package: None,
            },
            controls,
            package_control_nodes: None,
            roles: Vec::new(),
            owners: Vec::new(),
            vias: Vec::new(),
            edges: Vec::new(),
            finish: None,
            slots: Slots {
                bodies: Vec::new(),
                choices: Vec::new(),
                repeats: Vec::new(),
                binders: SlotBinders::Package(Vec::new()),
                package_binders: Vec::new(),
            },
            channels: Vec::new(),
            requirements: Vec::new(),
            awaits: Vec::new(),
            parallels: Vec::new(),
            recommendations: BTreeMap::new(),
            _metadata_storage: None,
        }
    }

    /// Retain recording metadata from the original checked source protocol.
    #[implements("FR-895-AC-36", "FSpec-FR-737-AC-16", "FR-895-AC-70")]
    pub fn source(
        source: &'a filament_checked::model::protocol::CheckedProtocol,
        owner: &fsl_package::CheckedPackage,
        ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> Result<Self, RecordingRefusal> {
        let order_keys = ProtocolOrderKeys::source(source, owner)?;
        Ok(Self {
            order_keys,
            name: source.name().to_owned(),
            on_each: matches!(
                source.obligations().activation(),
                filament_checked::model::protocol::CheckedActivation::OnEach { .. }
            ),
            obligations: Obligations {
                compensations: source
                    .obligations()
                    .compensations()
                    .iter()
                    .map(Compensation::Source)
                    .collect(),
                package: None,
            },
            controls: source.controls().clone(),
            package_control_nodes: None,
            roles: source
                .roles()
                .iter()
                .map(|role| Role {
                    name: role.name().to_owned(),
                    replicated: role.replicated(),
                })
                .collect(),
            owners: source.owners().to_vec(),
            vias: source.vias().to_vec(),
            edges: source.edges().to_vec(),
            finish: source.finish().map(|(node, name)| (node, name.to_owned())),
            slots: Slots {
                bodies: source
                    .slots()
                    .bodies()
                    .iter()
                    .map(|body| NodeBody {
                        node: body.node(),
                        body: Body::Source(body.body()),
                    })
                    .collect(),
                choices: source
                    .slots()
                    .choices()
                    .iter()
                    .map(|choice| Choice {
                        node: choice.node(),
                        cases: choice
                            .cases()
                            .iter()
                            .map(|case| Case {
                                name: case.name().to_owned(),
                                guard: Body::Source(case.guard()),
                            })
                            .collect(),
                    })
                    .collect(),
                repeats: source
                    .slots()
                    .repeats()
                    .iter()
                    .map(Repeat::Source)
                    .collect(),
                binders: SlotBinders::Source(source.slots().scopes().binders()),
                package_binders: Vec::new(),
            },
            channels: source
                .channels()
                .iter()
                .map(|channel| {
                    Ok(Channel {
                        name: channel.name().to_owned(),
                        ordering: match &channel.ordering() {
                            filament_checked::model::protocol::CheckedOrdering::Unordered => {
                                Ordering::Unordered
                            }
                            filament_checked::model::protocol::CheckedOrdering::Fifo(fifo) => {
                                Ordering::Fifo {
                                    binder: Box::new(
                                        recording_fifo_binder(fifo, ctx.bounds(), ctx.builder())
                                            .map_err(route_stopped)?,
                                    ),
                                    key: Body::Source(fifo.key()),
                                }
                            }
                        },
                        delivery: channel.delivery(),
                        capacity: channel.capacity().clone(),
                        overflow: channel.overflow(),
                    })
                })
                .collect::<Result<_, RecordingRefusal>>()?,
            requirements: source
                .requirements()
                .iter()
                .map(Requirement::Source)
                .collect(),
            awaits: source.awaits().iter().map(Await::Source).collect(),
            parallels: source.parallels().iter().map(Parallel::Source).collect(),
            recommendations: source
                .recommendations()
                .iter()
                .map(|recommendation| {
                    (
                        ProtocolNodeId::new(recommendation.declaration()),
                        recommendation.role().to_owned(),
                    )
                })
                .collect(),
            _metadata_storage: None,
        })
    }

    /// The finite recording slice over original admitted package controls,
    /// expression slots, compensation templates and causal edges.
    #[implements("FR-990-AC-12", "FR-990-AC-14", "FR-895-AC-36")]
    pub fn package(
        input: &ModelCheckInput<'a>,
        name: &str,
        ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> Result<Option<Self>, RecordingRefusal> {
        Self::package_metadata(input, name, true, ctx)
    }

    /// Check whether the admitted protocol lies in the supported recording slice.
    pub(super) fn package_supported(
        input: &ModelCheckInput<'a>,
        name: &str,
        ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> Result<bool, RecordingRefusal> {
        Ok(Self::package_metadata(input, name, false, ctx)?.is_some())
    }

    fn package_metadata(
        input: &ModelCheckInput<'a>,
        name: &str,
        assess_requirements: bool,
        ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> Result<Option<Self>, RecordingRefusal> {
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        let Some((program, admitted, metadata_storage)) = (|| {
        let form = input.evaluator.package_protocol(name)?;
        if form.roles.iter().any(|role| role.replicated)
            || form.controls.iter().any(|control| {
                !matches!(
                    control.operation,
                    ControlOperation::Sequence
                        | ControlOperation::Parallel
                        | ControlOperation::Choice
                        | ControlOperation::Repeat
                        | ControlOperation::Send
                        | ControlOperation::Receive
                        | ControlOperation::Check
                        | ControlOperation::Event
                        | ControlOperation::Attempt
                        | ControlOperation::Effect
                        | ControlOperation::Commit
                        | ControlOperation::Await
                )
            })
        {
            return None;
        }
        let admitted = input.admitted_package()?;
        let clause = admitted
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| &node.node_id == form.protocol.clause())?;
        if !matches!(member(&clause.body, "captures"), Some(fsl_package::CheckedTerm::Aggregate { members, .. }) if members.is_empty())
        {
            return None;
        }
        let metadata_storage = match admit_package_metadata(input, &form, ctx) {
            Ok(lease) => lease,
            Err(refusal) => return Some(Err(refusal)),
        };
        let memory = ResolvedMemory::resolve_package(&form, &[]).ok()?;
        let program = match PackageProtocolProgram::with_memory(input, form, memory, ctx) {
            Ok(program) => program,
            Err(PackageProgramRefusal::MissingIdentity(_)) => return Some(Err(missing_key())),
            Err(_) => return None,
        };
        Some(Ok((program, admitted, metadata_storage)))
        })().transpose()? else {
            return Ok(None);
        };
        let required = if assess_requirements {
            package_required_clauses(input, &program.form, RequirementOrder::Authored, ctx)
                .map_err(|error| match error {
                    RequiredRefusal::Broken => missing_key(),
                    RequiredRefusal::Unavailable(_) => {
                        RecordingRefusal::unavailable("unavailable_protocol_requirement_provenance")
                    }
                    RequiredRefusal::AmbiguousOwner => {
                        RecordingRefusal::unavailable("ambiguous_protocol_requirement_owner")
                    }
                    RequiredRefusal::Native(error) => {
                        RecordingRefusal::native_prefix_failure(error)
                    }
                    RequiredRefusal::Form(error) => required_form_refusal(*error),
                })?
        } else {
            Vec::new()
        };
        let source_controls = program
            .form
            .controls
            .iter()
            .map(|control| {
                input
                    .evaluator
                    .package_node_key(&control.node.node_id, bounds, storage)
                    .map_err(route_expansion)?
                    .map(|key| (control.id, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<BTreeMap<_, _>, _>>()?;
        let finish_key = input
            .evaluator
            .package_node_key(&program.form.finish.node.node_id, bounds, storage)
            .map_err(route_expansion)?
            .ok_or_else(missing_key)?;
        let channels = program
            .form
            .channels
            .iter()
            .enumerate()
            .map(|(index, channel)| {
                input
                    .evaluator
                    .package_node_key(&channel.node_id, bounds, storage)
                    .map_err(route_expansion)?
                    .map(|key| (index, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        let roles = program
            .roles
            .iter()
            .enumerate()
            .map(|(index, role)| {
                input
                    .evaluator
                    .package_node_key(&role.node, bounds, storage)
                    .map_err(route_expansion)?
                    .map(|key| (index, key))
                    .ok_or_else(missing_key)
            })
            .collect::<Result<_, _>>()?;
        let mut order_keys = ProtocolOrderKeys {
            channels,
            roles,
            ..ProtocolOrderKeys::default()
        };
        let capacity = required.len();
        let allocation = |bytes| {
            RecordingRefusal::native_prefix_failure(super::recording::recording_value_allocation(
                bytes,
            ))
        };
        order_keys
            .requirements
            .try_reserve_exact(capacity)
            .map_err(|_| {
                allocation(capacity.saturating_mul(core::mem::size_of::<OccurrenceKey>()))
            })?;
        let mut requirements = Vec::new();
        requirements.try_reserve_exact(capacity).map_err(|_| {
            allocation(capacity.saturating_mul(core::mem::size_of::<Requirement<'_>>()))
        })?;
        let protocol = (|| {
            for required in required {
                order_keys.requirements.push(required.occurrence.clone());
                requirements.push(Requirement::Package {
                    temporal: required.temporal,
                    clause: required.clause,
                    occurrence: required.occurrence,
                });
            }
            let mut controls = Vec::new();
            let mut ids = std::collections::BTreeMap::new();
            let mut bodies = Vec::new();
            let mut choices = Vec::new();
            let mut owners = Vec::new();
            let mut binders = Vec::new();
            let mut package_binders = vec![program.over.clone()];
            let mut pending: Vec<(ProtocolNodeId, Option<DeclaringRegion>)> =
                vec![(program.root, None)];
            while let Some((id, parent_case)) = pending.pop() {
                let control = program.controls.get(&id)?;
                if let Some(DeclaringRegion {
                    kind,
                    path,
                    subject,
                }) = parent_case
                {
                    let case_id = ProtocolNodeId::new(controls.len());
                    order_keys.controls.insert(case_id, subject);
                    controls.push(PackageRecordingControl {
                        kind,
                        name: path.last()?.clone(),
                        path,
                        children: vec![ProtocolNodeId::new(controls.len() + 1)],
                    });
                }
                let node = ProtocolNodeId::new(controls.len());
                ids.insert(id, node);
                let Some(anchor) = source_controls.get(&id).cloned() else {
                    return Some(Err(missing_key()));
                };
                order_keys.controls.insert(
                    node,
                    NodeSubject {
                        anchor: anchor.clone(),
                        member: None,
                    },
                );
                let kind = match control.operation {
                    ControlOperation::Sequence => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Sequence
                    }
                    ControlOperation::Choice => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Choice
                    }
                    ControlOperation::Repeat => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Repeat
                    }
                    ControlOperation::Parallel => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Parallel
                    }
                    ControlOperation::Send => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Send
                    }
                    ControlOperation::Receive => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Receive
                    }
                    ControlOperation::Check => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Check
                    }
                    ControlOperation::Event => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Event
                    }
                    ControlOperation::Attempt => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Attempt
                    }
                    ControlOperation::Effect => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Effect
                    }
                    ControlOperation::Commit => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Commit
                    }
                    ControlOperation::Await => {
                        filament_semantic_value::protocol::ProtocolNodeKind::Await
                    }
                    _ => return None,
                };
                controls.push(PackageRecordingControl {
                    kind,
                    name: control.name.clone(),
                    path: control.path.clone(),
                    children: Vec::new(),
                });
                // Repeat's original slot is its decision guard, retained by
                // PackageProtocolProgram; source also keeps that guard outside
                // the observation-required node-body constraints.
                if control.operation != ControlOperation::Repeat {
                    if let Some(slot) = &control.constraint {
                        bodies.push(NodeBody {
                            node,
                            body: Body::Package(slot.clone()),
                        });
                    }
                }
                if let (Some(binder), Some(value_type)) = (&control.binder, &control.binder_type) {
                    package_binders.push(binder.clone());
                    binders.push(PackageRecordingBinder {
                        node,
                        name: control.name.clone(),
                        value_type: match ValueType::checked_copy(value_type, bounds, storage) {
                            Ok(value_type) => value_type,
                            Err(stop) => return Some(Err(route_stopped(stop))),
                        },
                    });
                }
                let source_control = program
                    .form
                    .controls
                    .iter()
                    .find(|candidate| candidate.id == id)?;
                if let ControlBody::Choice { owner, cases } = &source_control.body {
                    let role = program.roles.iter().position(|role| &role.node == *owner)?;
                    owners.push((node, role));
                    let mut guarded = Vec::new();
                    for (index, (label, _)) in cases.iter().enumerate() {
                        let slot = match input.evaluator.package_protocol_slot(
                            &source_control.node.node_id,
                            "cases.guard",
                            Some(index),
                            bounds,
                            storage,
                        ) {
                            Ok(slot) => slot?,
                            Err(stop) => return Some(Err(route_expansion(stop))),
                        };
                        guarded.push(Case {
                            name: (*label).to_owned(),
                            guard: Body::Package(slot),
                        });
                    }
                    choices.push(Choice {
                        node,
                        cases: guarded,
                    });
                }
                if matches!(
                    control.operation,
                    ControlOperation::Choice | ControlOperation::Parallel
                ) {
                    pending.extend(package_regions(&program, admitted, control, &anchor)?);
                } else {
                    pending.extend(control.children.iter().rev().map(|child| (*child, None)));
                }
            }
            let children = controls
                .iter()
                .enumerate()
                .map(|(index, control)| {
                    if matches!(
                        control.kind,
                        filament_semantic_value::protocol::ProtocolNodeKind::Case
                            | filament_semantic_value::protocol::ProtocolNodeKind::Branch
                    ) {
                        return Some(control.children.clone());
                    }
                    let node = ProtocolNodeId::new(index);
                    let candidate = program
                        .controls
                        .values()
                        .find(|candidate| ids.get(&candidate.id) == Some(&node))?;
                    if matches!(
                        candidate.operation,
                        ControlOperation::Choice | ControlOperation::Parallel
                    ) {
                        candidate
                            .branches
                            .iter()
                            .map(|(label, _)| {
                                let mut path = candidate.path.clone();
                                path.push(label.clone());
                                controls
                                    .iter()
                                    .position(|control| control.path == path)
                                    .map(ProtocolNodeId::new)
                            })
                            .collect()
                    } else {
                        candidate
                            .children
                            .iter()
                            .map(|child| ids.get(child).copied())
                            .collect()
                    }
                })
                .collect::<Option<Vec<Vec<ProtocolNodeId>>>>()?;
            for (control, children) in controls.iter_mut().zip(children) {
                control.children = children;
            }
            let finish_id = ProtocolNodeId::new(controls.len());
            order_keys.controls.insert(
                finish_id,
                NodeSubject {
                    anchor: finish_key,
                    member: None,
                },
            );
            if let Some(slot) = &program.finish {
                bodies.push(NodeBody {
                    node: finish_id,
                    body: Body::Package(slot.clone()),
                });
            }
            package_binders.push(program.finish_binder.clone());
            let mut vias = Vec::new();
            let held = program
                .form
                .controls
                .iter()
                .map(|control| Some((&control.node.node_id, *ids.get(&control.id)?)))
                .collect::<Option<BTreeMap<_, _>>>()?;
            let relation =
                protocol_view::causal_relation(admitted, program.form.protocol.clause()).ok()?;
            let edges = relation
                .edges()
                .iter()
                .map(|edge| {
                    Some(PackageRecordingEdge {
                        kind: edge.kind,
                        from: (*held.get(&edge.from.node)?, edge.from.port),
                        to: (*held.get(&edge.to.node)?, edge.to.port),
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            for control in &program.form.controls {
                let node = *ids.get(&control.id)?;
                if control.operation == ControlOperation::Repeat {
                    let owner = protocol_view::repeat_owner(control.node).ok()?;
                    owners.push((
                        node,
                        program.roles.iter().position(|role| &role.node == owner)?,
                    ));
                }
                match &control.body {
                    ControlBody::Send { channel, .. } | ControlBody::Receive { channel, .. } => {
                        let channel_node = program
                            .form
                            .channels
                            .iter()
                            .find(|candidate| &candidate.node_id == *channel)?;
                        vias.push((node, channel_name(channel_node)?));
                        let endpoints = protocol_view::channel_endpoints(channel_node).ok()?;
                        let owner = if matches!(control.body, ControlBody::Send { .. }) {
                            endpoints.sender
                        } else {
                            endpoints.receiver
                        };
                        owners.push((
                            node,
                            program.roles.iter().position(|role| &role.node == owner)?,
                        ));
                    }
                    _ => {
                        if let Some(role) = program.controls.get(&control.id)?.role.as_ref() {
                            owners.push((
                                node,
                                program
                                    .roles
                                    .iter()
                                    .position(|candidate| &candidate.node == role)?,
                            ));
                        }
                    }
                }
            }
            let declarations =
                protocol_view::compensation_declarations(admitted, &program.form).ok()?;
            if declarations.len() != program.recording_template_count() {
                return Some(Err(missing_key()));
            }
            let mut compensations = Vec::with_capacity(declarations.len());
            for (index, declaration) in declarations.iter().enumerate() {
                let Some(identity) = program.recording_template_identity(index) else {
                    return Some(Err(missing_key()));
                };
                match input
                    .evaluator
                    .package_node_key(&declaration.node_id, bounds, storage)
                {
                    Ok(key) if key.as_ref() == Some(identity) => {}
                    Ok(_) => return Some(Err(missing_key())),
                    Err(stop) => return Some(Err(route_expansion(stop))),
                }
                order_keys.compensations.insert(index, identity.clone());
                let effect = *ids.get(&program.recording_template_effect(index)?)?;
                let commit = match program.recording_template_commit(index)? {
                    Some(node) => {
                        filament_checked::model::protocol::CheckedCommit::Node(*ids.get(&node)?)
                    }
                    None => filament_checked::model::protocol::CheckedCommit::Never,
                };
                let (lower, upper) = protocol_view::within(declaration).ok()?;
                let clock = protocol_view::clock_name(declaration).ok()?;
                compensations.push(Compensation::Package {
                    index,
                    effect,
                    commit,
                    clock,
                    within: package_deadline(lower, upper),
                });
            }
            let mut awaits = Vec::new();
            for control in program
                .form
                .controls
                .iter()
                .filter(|control| control.operation == ControlOperation::Await)
            {
                // The original causal relation above retains both continuations
                // and the admitted event/compensation anchor.
                protocol_view::await_anchor(control.node).ok()?;
                let (lower, upper) = protocol_view::within(control.node).ok()?;
                awaits.push(Await::Package {
                    node: *ids.get(&control.id)?,
                    clock: protocol_view::clock_name(control.node).ok()?,
                    within: package_deadline(lower, upper),
                });
            }
            let mut channels = Vec::new();
            for channel in &program.form.channels {
                let ordering = match protocol_view::channel_ordering(channel).ok()? {
                    protocol_view::ChannelOrdering::Unordered => Ordering::Unordered,
                    protocol_view::ChannelOrdering::Fifo => {
                        let (binder, key) = program.recording_channel_key(&channel.node_id)?;
                        Ordering::PackageFifo {
                            binder: binder.clone(),
                            key: key.clone(),
                        }
                    }
                };
                let queue = program.form.queues.iter().find(|queue| {
                    protocol_view::queue_channel(queue).ok() == Some(&channel.node_id)
                })?;
                let protocol_view::QueueCapacity::Literal(capacity) =
                    protocol_view::queue_capacity(queue).ok()?
                else {
                    return None;
                };
                let delivery = match protocol_view::delivery(channel).ok()? {
                    protocol_view::Delivery::Unknown => {
                        filament_semantic_value::protocol::ChannelDelivery::Unknown
                    }
                    protocol_view::Delivery::AtMostOnce => {
                        filament_semantic_value::protocol::ChannelDelivery::AtMostOnce
                    }
                    protocol_view::Delivery::AtLeastOnce => {
                        filament_semantic_value::protocol::ChannelDelivery::AtLeastOnce
                    }
                    protocol_view::Delivery::ExactlyOncePremise => {
                        filament_semantic_value::protocol::ChannelDelivery::ExactlyOncePremise
                    }
                    protocol_view::Delivery::Between { lower, upper } => {
                        filament_semantic_value::protocol::ChannelDelivery::Between { lower, upper }
                    }
                };
                let overflow = match protocol_view::queue_overflow(queue).ok()? {
                    protocol_view::Overflow::Reject => {
                        filament_semantic_value::protocol::ChannelOverflow::Reject
                    }
                    protocol_view::Overflow::Block => {
                        filament_semantic_value::protocol::ChannelOverflow::Block
                    }
                    _ => return None,
                };
                channels.push(Channel {
                    name: channel_name(channel)?,
                    ordering,
                    delivery,
                    capacity: filament_semantic_value::protocol::ChannelCapacity::Literal(capacity),
                    overflow,
                });
            }
            // Bounds come from the same executable loop table whose original
            // body/exhausted IDs and guard slot formed controls and bodies above.
            let repeats = program
                .controls
                .values()
                .filter(|control| control.operation == ControlOperation::Repeat)
                .map(|control| {
                    Some(Repeat::Package {
                        node: *ids.get(&control.id)?,
                        maximum: program.recording_repeat_maximum(control.id)?,
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            let terms = package_recording_terms(PackageRecordingFacts {
                controls,
                over_type: match ValueType::checked_copy(&program.over_type, bounds, storage) {
                    Ok(value_type) => value_type,
                    Err(stop) => return Some(Err(route_stopped(stop))),
                },
                binders,
                finish_binder_type: match ValueType::checked_copy(
                    &program.finish_binder_type,
                    bounds,
                    storage,
                ) {
                    Ok(value_type) => value_type,
                    Err(stop) => return Some(Err(route_stopped(stop))),
                },
                owners,
                vias,
                edges,
            });
            let parallels = program
                .controls
                .values()
                .filter_map(|control| {
                    PackageControl::join(control).map(|join| {
                        Some(Parallel::Package {
                            node: *ids.get(&control.id)?,
                            join: join.clone(),
                        })
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            Some(Ok(Self {
                order_keys,
                name: name.to_owned(),
                on_each: program.recording_on_each(),
                controls: terms.controls,
                package_control_nodes: Some(ids),
                roles: program
                    .roles
                    .iter()
                    .map(|role| Role {
                        name: role.name.clone(),
                        replicated: role.replicated,
                    })
                    .collect(),
                owners: terms.owners,
                vias: terms.vias,
                edges: terms.edges,
                finish: Some((
                    finish_id,
                    protocol_view::declaration(program.form.finish.node)
                        .ok()?
                        .1
                        .last()?
                        .to_string(),
                )),
                slots: Slots {
                    bodies,
                    choices,
                    repeats,
                    binders: SlotBinders::Package(terms.binders),
                    package_binders,
                },
                channels,
                requirements,
                awaits,
                parallels,
                // The package recording slice admits no `recommend` control.
                recommendations: BTreeMap::new(),
                obligations: Obligations {
                    compensations,
                    package: Some(Box::new(program)),
                },
                _metadata_storage: Some(metadata_storage),
            }))
        })();
        protocol.transpose()
    }
}

/// Lease, on the original invocation's ledger and under the caller's route,
/// the recording facade's owned rows and text before they are built.
///
/// # Errors
/// The original ledger's refusal, or the route's stop, carried.
#[implements("FR-990-AC-12")]
pub(super) fn admit_package_metadata(
    input: &ModelCheckInput<'_>,
    form: &protocol_view::ProtocolExecutionView<'_>,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<filament_exact::StorageLease, RecordingRefusal> {
    use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
    use fsl_replay_base::proof_result::native_prefix_refusal::{
        admit_recording_read_work, reserve_recording_read,
    };
    let Some(original) = input
        .package_owner()
        .and_then(|model| model.original_preparation_budget())
    else {
        return Err(RecordingRefusal::fault(
            "recording-package-original-budget",
            "package recording has no original native-join allowance",
        ));
    };
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::PreparationOutput(0),
        form: "recording-package-metadata",
    };
    let cancel = ctx.bounds().cancel();
    admit_recording_read_work(original, cancel, locus)
        .map_err(RecordingRefusal::native_prefix_failure)?;
    // Logical rows: held/local identity maps, controls, bodies, binders,
    // owners, causal edges and the retained declaration/window facades.
    let controls = form.controls.len() as u128;
    let templates = form.protocol.compensations().len() as u128;
    let roles = form.roles.len() as u128;
    let channels = form.channels.len() as u128;
    let mut repeats = 0u128;
    let mut join_rows = 0u128;
    let mut join_text = 0u128;
    for control in &form.controls {
        admit_recording_read_work(original, cancel, locus)
            .map_err(RecordingRefusal::native_prefix_failure)?;
        if control.operation == ControlOperation::Repeat {
            repeats += 1;
        }
        if let ControlBody::Parallel { join, .. } = &control.body {
            join_rows += core::mem::size_of::<Parallel<'_>>() as u128
                + 1
                + join.joined.len() as u128 * (core::mem::size_of::<String>() as u128 + 1);
            join_text += join
                .joined
                .iter()
                .map(|label| label.len() as u128)
                .sum::<u128>();
        }
    }
    let rows = controls * 15
        + templates * 3
        + roles * 3
        + channels * 4
        + 4
        + repeats * (core::mem::size_of::<Repeat<'_>>() as u128 + 1)
        + join_rows;
    let text = form
        .controls
        .iter()
        .map(|control| {
            control
                .path
                .iter()
                .map(|part| part.len() as u128)
                .sum::<u128>()
                * 3
        })
        .sum::<u128>()
        + form.name.len() as u128
        + join_text;
    let bytes = usize::try_from(rows + text).map_err(|_| {
        route_stopped(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            },
        ))
    })?;
    reserve_recording_read(original, cancel, bytes, locus)
        .map_err(RecordingRefusal::native_prefix_failure)
}

fn channel_name(channel: &filament_contract_model::CheckedSemanticNodeV2) -> Option<String> {
    let (_, path) = protocol_view::declaration(channel).ok()?;
    path.last().map(ToString::to_string)
}

fn member<'a>(
    term: &'a fsl_package::CheckedTerm,
    name: &str,
) -> Option<&'a fsl_package::CheckedTerm> {
    use fsl_package::CheckedTerm;
    let members = match term {
        CheckedTerm::Application { arguments, .. } => arguments,
        CheckedTerm::Aggregate { members, .. } => members,
        _ => return None,
    };
    members.iter().find_map(|term| match term {
        CheckedTerm::Binding {
            name: found, value, ..
        } if found.as_ref() == name => Some(value.as_ref()),
        _ => None,
    })
}

/// Checked source or package input used by recording assessment.
pub enum Input<'a, 'input> {
    /// Borrowed checked source package.
    Source(&'a fsl_package::CheckedPackage),
    /// Owned package model-check input.
    Package(Box<ModelCheckInput<'a>>),
    /// Borrowed package model-check input.
    PackageBorrowed(&'input ModelCheckInput<'a>),
}

impl<'a> Input<'a, '_> {
    #[implements("FR-895-AC-36")]
    pub(super) fn evaluator(&self) -> &dyn fsl_eval::simulation::model::ModelEvaluator {
        match self {
            Self::Source(package) => *package,
            Self::Package(input) => input.evaluator,
            Self::PackageBorrowed(input) => input.evaluator,
        }
    }

    pub(super) fn types(&self) -> &filament_semantic_value::declaration::TypeEnvironment {
        match self {
            Self::Source(package) => package.checked().scope().types(),
            Self::Package(input) => input.types,
            Self::PackageBorrowed(input) => input.types,
        }
    }
}

impl<'a> Input<'a, '_> {
    /// The same original evaluator and admitted package tables, without cloning vectors.
    pub(super) fn package_input(&self) -> Option<&ModelCheckInput<'a>> {
        match self {
            Self::Source(_) => None,
            Self::Package(input) => Some(input),
            Self::PackageBorrowed(input) => Some(input),
        }
    }
}
