// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native expression authority and correlated control decisions at fixed O.

use filament_checked::model::protocol::{CheckedJoinPolicy, CheckedProtocol, ControlStep};
use ix_trace_rs::implements;

use std::collections::BTreeMap;
use std::sync::Arc;

use filament_checked::model::protocol::ProtocolNodeId;
use filament_exact::{NodeKey, Value};
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::protocol::AccessOrdering;
use fsl_foundation::budget::{DiagnosticBudget, DiagnosticStop};
use fsl_foundation::diagnostic::{DiagnosticEvaluation, LoadBufferingWarning};
use fsl_semantics::model::object_environment::ReferenceOrigins;
use fsl_semantics::model::observation::Observation;

use filament_checked::CheckedBody;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::driver::{self, Configuration, ParallelIndex, Status, ThreadIndex, Trace};
use super::frame::Frame;
use super::producer::Producers;
use super::source::{Source, SourceStop};
use super::{topology, witness};
use crate::simulation::expansion::ExpansionStop;
use crate::simulation::footprint::{Footprint, Location};
use crate::simulation::model::{CandidateCount, ModelSimState, ModelSystem};
use crate::simulation::protocol::identity::{PathStep, ThreadPath};
use crate::simulation::protocol::program::{ChoiceGuard, LoopGuard, Program, RelatedEnds};
use crate::simulation::protocol::ProtocolRefusal;

pub(super) type Warning = LoadBufferingWarning<ModelTransition>;

/// A retained native operation result is immutable. Configuration copies
/// share this exact result, including its footprint and per-result cell facts.
pub(super) struct Effect(Arc<EffectData>);
pub(super) struct EffectData {
    pub(super) footprint: Footprint,
    pub(super) kind: Kind,
}
pub(super) enum Kind {
    Attempt {
        transition: ModelTransition,
        ordering: Option<AccessOrdering>,
        unchanged: Vec<Option<bool>>,
    },
    Fence(AccessOrdering),
    Reader,
}
impl Effect {
    pub(super) fn data(&self) -> &EffectData {
        &self.0
    }
    pub(super) fn new(data: EffectData, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        // The actual producer admits the native data before constructing it.
        // This is the separate shared holder and its initial strong reference.
        owner.retain(256 + 8).map_err(ProjectionStop::Owned)?;
        Ok(Self(Arc::new(data)))
    }
    pub(super) fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        owner.retain(8).map_err(ProjectionStop::Owned)?;
        Ok(Self(Arc::clone(&self.0)))
    }
}

pub(super) enum Stop {
    Projection(ProjectionStop),
    Source(SourceStop),
    Expansion(ExpansionStop),
    Invariant(ProtocolRefusal),
    Evaluation(Box<DiagnosticEvaluation<ReferenceOrigins>>),
    Package(super::package::Stop),
    Frame(fsl_foundation::diagnostic::DiagnosticFrameError),

    Call(filament_eval::CallFailure),

    Finding(Box<crate::simulation::model::ModelFinding>),

    Footprint(crate::simulation::model::FootprintError),
    Observation(fsl_semantics::model::observation::ObservationPreparationError),
}
impl core::fmt::Debug for Stop {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Projection(original) => {
                formatter.debug_tuple("Projection").field(original).finish()
            }
            Self::Source(original) => formatter.debug_tuple("Source").field(original).finish(),
            Self::Expansion(original) => {
                formatter.debug_tuple("Expansion").field(original).finish()
            }
            Self::Invariant(original) => {
                formatter.debug_tuple("Invariant").field(original).finish()
            }
            Self::Evaluation(original) => {
                formatter.debug_tuple("Evaluation").field(original).finish()
            }
            Self::Package(original) => formatter.debug_tuple("Package").field(original).finish(),
            Self::Frame(original) => formatter.debug_tuple("Frame").field(original).finish(),
            Self::Call(original) => formatter.debug_tuple("Call").field(original).finish(),
            Self::Finding(original) => formatter.debug_tuple("Finding").field(original).finish(),
            Self::Footprint(original) => {
                formatter.debug_tuple("Footprint").field(original).finish()
            }
            Self::Observation(original) => formatter
                .debug_tuple("Observation")
                .field(original)
                .finish(),
        }
    }
}
impl Stop {
    pub(super) fn evaluation(original: DiagnosticEvaluation<ReferenceOrigins>) -> Self {
        Self::Evaluation(Box::new(original))
    }
}
impl From<ProjectionStop> for Stop {
    fn from(value: ProjectionStop) -> Self {
        Self::Projection(value)
    }
}
impl From<SourceStop> for Stop {
    fn from(value: SourceStop) -> Self {
        Self::Source(value)
    }
}
impl From<super::package::Stop> for Stop {
    fn from(value: super::package::Stop) -> Self {
        Self::Package(value)
    }
}
impl From<ProtocolRefusal> for Stop {
    fn from(value: ProtocolRefusal) -> Self {
        Self::Invariant(value)
    }
}

/// Use the request's SAME controlled metadata construction edge to finish
/// a genuinely missing original O. No Value is returned/promoted/adopted.
/// ConstructionAdmission's first original resource stop wins unwind; an
/// authentic observer failure is moved only when that owner did not stop.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn prepare_precheck_observation(
    model: &mut ModelSystem<'_>,
    producers: &mut Producers<'_>,
    session: filament_eval::SessionLimits,
) -> Result<(), Stop> {
    // Preserve an already-owned native observation failure BEFORE generation,
    // root registration or any new diagnostic preparation. The original
    // lower cache moves its error through this actual stack-only owner loan.
    if matches!(model.prepared_precheck_context(), Some(Err(_))) {
        return producers
            .with_metadata_admission(|admission| {
                model.prepare_native_precheck_observation_with_budget(admission)
            })
            .map_err(Stop::Projection)?
            .map_err(Stop::Observation);
    }
    {
        let actual = std::cell::RefCell::new(&mut *producers);
        let failed = std::cell::RefCell::new(None);
        let construct =
            |build: &mut crate::simulation::model::DiagnosticValueBuild<'_>| match actual
                .borrow_mut()
                .construct_value(build, session)
            {
                Ok(value) => Ok(value),
                Err(super::values::ValueConstructionStop::Expansion(original)) => Err(original),
                Err(super::values::ValueConstructionStop::Projection(original)) => {
                    if failed.borrow().is_none() {
                        *failed.borrow_mut() = Some(original);
                    }
                    Err(ExpansionStop {
                        cause: crate::simulation::model::EXHAUSTED,
                        limit: None,
                        allocation_requested: None,
                        kernel: None,
                    })
                }
            };
        let first = model.prepare_precheck_state_with_constructor(&construct);
        if let Some(original) = failed.into_inner() {
            return Err(Stop::Projection(original));
        }
        if let Err(original) = first {
            // The original lower producer may have stored its actual native
            // scalar result before returning the generic expansion unwind.
            // Move that owner now, while this exact model still exists.
            if let Some(cause) = model.take_diagnostic_stop() {
                return Err(Stop::evaluation(DiagnosticEvaluation::Stopped {
                    cause,
                    location: None,
                    locus: None,
                }));
            }
            return Err(Stop::Expansion(original));
        }
    }
    // Cold FIRST registered original custody before its native clone and
    // immediately adopted any genuinely new mask. This same normal input
    // continuation also covers an existing FIRST from ordinary admission;
    // known roots are validated without payload/reference rebilling.
    if let Some(Some(state)) = model.prepared_precheck_state() {
        if let Some((indices, writes)) = state.origin_custody() {
            producers
                .retain_origin_indices(indices, writes)
                .map_err(Stop::Projection)?;
        }
    }
    producers
        .with_metadata_admission(|admission| {
            model.prepare_native_precheck_observation_with_budget(admission)
        })
        .map_err(Stop::Projection)?
        .map_err(Stop::Observation)
}

/// Each route retains its own admitted expression authority. Source positions
/// never substitute for package binder identities or runtime decision indices.
pub(super) enum Expressions<'a> {
    Source(Source<'a>),
    Package(super::package::Expressions<'a>),
}

pub(super) struct Native<'run, 'tree, 'owner> {
    pub(super) model: &'run ModelSystem<'tree>,
    pub(super) observed: &'run ModelSimState,
    pub(super) observation: &'run Observation,
    pub(super) program: &'run Program<'tree>,
    /// Actual original ProtocolSystem role universes, index-aligned with the
    /// original Program.replicated column; never reconstructed from H rows.
    pub(super) universes: &'run [Vec<filament_exact::ObjectReference>],
    /// Original selected ProtocolSystem policy, never a private H ceiling.
    pub(super) max_live_instances: u64,
    pub(super) governing: &'run BTreeMap<ProtocolNodeId, MemoryModelName>,
    /// The selected native check's actual delivery-identity read set.
    pub(super) delivery_reads: Option<&'run std::collections::BTreeSet<String>>,
    pub(super) message_reads: Option<&'run std::collections::BTreeSet<String>>,
    pub(super) protocol: Option<&'tree CheckedProtocol>,
    pub(super) expressions: Expressions<'run>,
    pub(super) owner: &'owner DiagnosticBudget,
    pub(super) points: &'run crate::value::PreparedDiagnosticPoints<'run>,
    pub(super) identity: filament_semantic_value::identity_limits::IdentityLimits,
    /// Actual prepared-context roots, admitted separately before this phase.
    /// Collection may keep their existing ledger pins, never adopt them free.
    pub(super) baseline: &'run super::values::BaselineRoots<'run>,
}

impl Native<'_, '_, '_> {
    pub(super) fn concrete_identity_labels(
        &self,
        left: &Configuration,
        right: &Configuration,
    ) -> Result<(bool, bool), ProjectionStop> {
        driver::work(self.owner, self.program.channels.len())?;
        // Until the original canonical unordered-edge lifting is consumed,
        // keep its concrete entry-order labels. This is a refinement, not an
        // exclusion or a change to the admitted queue execution policy.
        let unordered = self
            .program
            .channels
            .iter()
            .any(|channel| channel.key.is_none());
        let pending = left.queues.has_pending() || right.queues.has_pending();
        let delivery_read = self.delivery_reads.is_none_or(|reads| !reads.is_empty());
        let messages = crate::simulation::protocol::cycle::identity_is_concrete(
            self.message_reads.is_none_or(|reads| !reads.is_empty()) || delivery_read,
            pending,
        );
        let deliveries =
            crate::simulation::protocol::cycle::identity_is_concrete(delivery_read, pending);
        Ok((messages || unordered, deliveries || unordered))
    }

    pub(super) fn transitions_equal(
        &self,
        left: &ModelTransition,
        right: &ModelTransition,
    ) -> Result<bool, ProjectionStop> {
        let mut work = 1usize;
        for transition in [left, right] {
            work = work
                .checked_add(transition.operation().len())
                .and_then(|n| n.checked_add(transition.receiver().map_or(0, str::len)))
                .ok_or_else(driver::overflow)?;
            for argument in transition.arguments() {
                work = work
                    .checked_add(argument.len())
                    .and_then(|n| n.checked_add(1))
                    .ok_or_else(driver::overflow)?;
            }
        }
        driver::work(self.owner, work)?;
        Ok(left == right)
    }

    fn with_footprint_constructor<R>(
        &self,
        producers: &mut Producers<'_>,
        call: impl FnOnce(
            &crate::simulation::model::DiagnosticValueConstructor<'_>,
        ) -> Result<R, crate::simulation::model::DiagnosticFootprintError>,
    ) -> Result<R, Stop> {
        use super::values::ValueConstructionStop;
        use std::cell::RefCell;
        let producers = RefCell::new(producers);
        let failed = RefCell::new(None);
        let construct =
            |build: &mut crate::simulation::model::DiagnosticValueBuild<'_>| match producers
                .borrow_mut()
                .construct_value(build, self.session())
            {
                Ok(value) => Ok(value),
                Err(ValueConstructionStop::Expansion(original)) => Err(original),
                Err(ValueConstructionStop::Projection(original)) => {
                    if failed.borrow().is_none() {
                        *failed.borrow_mut() = Some(original);
                    }
                    Err(ExpansionStop {
                        cause: crate::simulation::model::EXHAUSTED,
                        limit: None,
                        allocation_requested: None,
                        kernel: None,
                    })
                }
            };
        let result = call(&construct);
        if let Some(original) = failed.into_inner() {
            return Err(Stop::Projection(original));
        }
        if let Some(cause) = self.model.take_diagnostic_stop() {
            return Err(Stop::evaluation(DiagnosticEvaluation::Stopped {
                cause,
                location: None,
                locus: None,
            }));
        }
        result.map_err(|error| match error {
            crate::simulation::model::DiagnosticFootprintError::Footprint(original) => {
                Stop::Footprint(original)
            }
            crate::simulation::model::DiagnosticFootprintError::Expansion(original) => {
                Stop::Expansion(original)
            }
            crate::simulation::model::DiagnosticFootprintError::Fault(original) => Stop::Frame(
                fsl_foundation::diagnostic::DiagnosticFrameError::Fault(original),
            ),
        })
    }

    /// Whether `left` and `right` are the same native location. Locations
    /// compare structurally; cancellation is observed before the comparison.
    pub(super) fn locations_equal(&self, left: &Location, right: &Location) -> Result<bool, Stop> {
        self.poll_owner()?;
        Ok(left == right)
    }

    /// Whether a write to `written` can change what a read of `read`
    /// observes ([`Location::affects`]), after observing cancellation.
    pub(super) fn location_affects(
        &self,
        written: &Location,
        read: &Location,
    ) -> Result<bool, Stop> {
        self.poll_owner()?;
        Ok(written.affects(read))
    }

    fn poll_owner(&self) -> Result<(), Stop> {
        self.owner.bounds().poll().map_err(|stop| {
            ProjectionStop::Owned(fsl_foundation::budget::BudgetStop::from(stop)).into()
        })
    }

    /// Derive the original operation's static footprint from this ACTUAL
    /// admitted call. The post candidate is used only by unchanged_cells;
    /// it never replaces the fixed supplied observation of the next call.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn operation_footprint(
        &self,
        node: ProtocolNodeId,
        outcome: &crate::simulation::model::DiagnosticOutcome<'_>,
        producers: &mut Producers<'_>,
    ) -> Result<Footprint, Stop> {
        let attempt = self.program.attempts.get(&node).ok_or_else(|| {
            ProtocolRefusal::fault("an-operation-footprint-borrows-its-original-attempt")
        })?;
        let operation = crate::simulation::model::OperationRef {
            declaring: producers.copy_effective(&attempt.declaring)?,
            receiver: producers.copy_effective(&attempt.receiver)?,
            name: &attempt.operation,
        };
        self.operation_footprint_selecting(
            &operation,
            outcome.receiver,
            outcome.arguments,
            Some(attempt.contracts.as_ref()),
            producers,
        )
    }

    /// The original all-clause selection is used by native compensation;
    /// ordinary attempt callers keep their exact selected (including empty) set.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    #[implements("FR-893-AC-6")]
    pub(super) fn operation_footprint_selecting(
        &self,
        operation: &crate::simulation::model::OperationRef<'_>,
        receiver: &filament_exact::ObjectReference,
        arguments: &[(String, filament_exact::Value)],
        selected: Option<&std::collections::BTreeSet<filament_exact::NodeKey>>,
        producers: &mut Producers<'_>,
    ) -> Result<Footprint, Stop> {
        match &self.expressions {
            Expressions::Source(_) => self.with_footprint_constructor(producers, |construct| {
                self.model.diagnostic_operation_footprint_selecting(
                    operation,
                    receiver,
                    arguments,
                    selected,
                    self.identity,
                    construct,
                )
            }),
            Expressions::Package(package) => {
                let (world, _) = package.context()?;
                self.with_footprint_constructor(producers, |construct| {
                    self.model.diagnostic_package_operation_footprint_selecting(
                        operation,
                        receiver,
                        arguments,
                        selected,
                        world,
                        package.operation_clauses,
                        self.identity,
                        construct,
                    )
                })
            }
        }
    }

    /// Original MA-1 reader derivation. A resumed interval send has already
    /// consumed its constraint; it cannot add a second initial reader access.
    /// Both routes borrow the actual prepared body and original over datum.
    pub(super) fn reader_footprint(
        &self,
        node: ProtocolNodeId,
        frame: &[Binding],
        producers: &mut Producers<'_>,
        read_constraint: bool,
    ) -> Result<Footprint, Stop> {
        if !read_constraint {
            return Ok(Footprint::default());
        }
        let source_body = self
            .program
            .events
            .get(&node)
            .map(|record| record.constraint)
            .or_else(|| {
                self.program
                    .messages
                    .get(&node)
                    .map(|message| message.record.constraint)
            })
            .or_else(|| {
                self.program
                    .recommendations
                    .get(&node)
                    .map(|recommendation| recommendation.constraint)
            })
            .flatten();
        let package_slot = match &self.expressions {
            Expressions::Source(_) => None,
            Expressions::Package(package) => package.control_slot(node)?,
        };
        if source_body.is_none() && package_slot.is_none() {
            return Ok(Footprint::default());
        }
        let over = match frame.first() {
            Some(Binding::Produced(index)) => producers.reference(*index)?,
            Some(Binding::Rejected | Binding::Unvisited) | None => None,
        };
        let over = match over.as_deref() {
            Some(Value::Reference(reference)) => Some(reference),
            _ => None,
        };
        let name = self.program.text(node)?;
        let reads = match (&self.expressions, source_body, package_slot) {
            (Expressions::Source(_), Some(body), None) => {
                let protocol = self.protocol.ok_or_else(|| {
                    ProtocolRefusal::fault("a-source-reader-has-its-original-protocol")
                })?;
                self.with_footprint_constructor(producers, |construct| {
                    self.model.diagnostic_source_node_reads(
                        name,
                        protocol,
                        body,
                        over,
                        self.identity,
                        construct,
                    )
                })?
            }
            (Expressions::Package(package), None, Some(descriptor)) => {
                let (world, _) = package.context()?;
                let selected = package.selected(descriptor)?;
                let over_key = package
                    .binder_keys
                    .first()
                    .and_then(Option::as_ref)
                    .ok_or_else(|| {
                        ProtocolRefusal::fault("a-package-reader-retains-its-original-over-binder")
                    })?;
                self.with_footprint_constructor(producers, |construct| {
                    self.model.diagnostic_package_node_reads(
                        name,
                        world,
                        &selected.slot,
                        &selected.projection,
                        over_key,
                        over,
                        self.identity,
                        construct,
                    )
                })?
            }
            _ => {
                return Err(ProtocolRefusal::fault(
                    "a-reader-footprint-uses-its-original-expression-route",
                )
                .into())
            }
        };
        let reads = reads.ok_or_else(|| {
            ProtocolRefusal::fault("a-reader-model-location-has-its-native-reference-over-input")
        })?;
        Ok(Footprint {
            reads,
            ..Footprint::default()
        })
    }

    pub(super) fn observe_summary(
        &self,
        configuration: &mut Configuration,
        thread: ThreadIndex,
        effect: &Effect,
        producers: &mut Producers<'_>,
    ) -> Result<(), driver::Stop> {
        let lineage = self.lineage(configuration, thread)?;
        let ra = self.ra_at(configuration, thread)?;
        configuration
            .summary
            .observe(thread, &lineage, ra, effect, self, producers)
    }

    /// Fund the original transition's three owned text columns before Clone.
    /// No parse, re-encoding, or identity normalization is involved.
    pub(super) fn copy_transition(
        &self,
        transition: &ModelTransition,
    ) -> Result<ModelTransition, ProjectionStop> {
        let mut bytes = 256u64.checked_add(256).ok_or_else(driver::overflow)?;
        let mut text = transition.operation().len();
        bytes = bytes.checked_add(256).ok_or_else(driver::overflow)?;
        if let Some(receiver) = transition.receiver() {
            text = text
                .checked_add(receiver.len())
                .ok_or_else(driver::overflow)?;
            bytes = bytes.checked_add(256).ok_or_else(driver::overflow)?;
        }
        for argument in transition.arguments() {
            text = text
                .checked_add(argument.len())
                .ok_or_else(driver::overflow)?;
            bytes = bytes.checked_add(256 + 8).ok_or_else(driver::overflow)?;
        }
        driver::work(self.owner, text)?;
        bytes = bytes
            .checked_add(u64::try_from(text).map_err(|_| driver::overflow())?)
            .ok_or_else(driver::overflow)?;
        self.owner.retain(bytes).map_err(ProjectionStop::Owned)?;
        Ok(transition.clone())
    }

    /// Retain the original native clause finding when the relation cannot be
    /// decided. The caller must not turn this into an empty application set.
    pub(super) fn application_finding(
        &self,
        finding: crate::simulation::model::ModelFinding,
    ) -> Result<(), Stop> {
        Err(Stop::Finding(Box::new(finding)))
    }

    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn collect<'configuration>(
        &self,
        producers: &mut Producers<'_>,
        configurations: impl Iterator<Item = &'configuration Configuration>,
        queue_contexts: &[Vec<super::queue::Queues>],
        activation: &[super::start::Roots],
    ) -> Result<(), driver::Stop> {
        let mut roots = Vec::new();
        for input in activation {
            driver::work(self.owner, 1)?;
            super::witness::reserve_one(&mut roots, self.owner, 8)?;
            roots.push(input.over);
            if let Some(trigger) = input.trigger {
                super::witness::reserve_one(&mut roots, self.owner, 8)?;
                roots.push(trigger);
            }
        }

        let mut nodes = driver::reserve(self.baseline.nodes.len(), 8, self.owner)?;
        nodes.extend_from_slice(self.baseline.nodes);
        for universe in self.universes {
            for reference in universe {
                driver::work(self.owner, 1)?;
                self.owner.retain(8).map_err(ProjectionStop::Owned)?;
                nodes
                    .try_reserve_exact(1)
                    .map_err(|_| driver::allocation::<&NodeKey>(nodes.len().saturating_add(1)))?;
                nodes.push(reference.universe().root_type());
            }
        }
        for configuration in configurations {
            configuration.visit_roots(self.owner, |root| {
                driver::work(self.owner, 1)?;
                self.owner.retain(8).map_err(ProjectionStop::Owned)?;
                roots.try_reserve_exact(1).map_err(|_| {
                    driver::allocation::<super::producer::ProducerIndex>(
                        roots.len().saturating_add(1),
                    )
                })?;
                roots.push(root);
                Ok(())
            })?;
            let mut location = |location| visit_location_nodes(location, &mut nodes, self.owner);
            configuration
                .summary
                .visit_locations(self.owner, &mut location)?;
            for event in &configuration.trace {
                driver::work(self.owner, 1)?;
                let effect = match event {
                    Trace::Produced { effect, .. }
                    | Trace::Compensation {
                        effect: Some(effect),
                        ..
                    } => Some(effect),
                    _ => None,
                };
                if let Some(effect) = effect {
                    for held in effect
                        .data()
                        .footprint
                        .reads
                        .iter()
                        .chain(&effect.data().footprint.writes)
                    {
                        location(held)?;
                    }
                }
            }
        }
        for context in queue_contexts {
            for queue in context {
                queue.visit_roots::<driver::Stop>(self.owner, |root| {
                    driver::work(self.owner, 1)?;
                    self.owner.retain(8).map_err(ProjectionStop::Owned)?;
                    roots.try_reserve_exact(1).map_err(|_| {
                        driver::allocation::<super::producer::ProducerIndex>(
                            roots.len().saturating_add(1),
                        )
                    })?;
                    roots.push(root);
                    Ok(())
                })?;
            }
        }
        let baseline = super::values::BaselineRoots {
            references: self.baseline.references,
            contracts: self.baseline.contracts,
            enum_members: self.baseline.enum_members,
            states: self.baseline.states,
            origin_environments: self.baseline.origin_environments,
            origin_indices: self.baseline.origin_indices,
            origin_writes: self.baseline.origin_writes,
            fields: self.baseline.fields,
            values: self.baseline.values,
            types: self.baseline.types,
            nodes: &nodes,
            origins: self.baseline.origins,
        };
        producers.collect(&roots, &baseline)?;
        Ok(())
    }

    pub(super) fn program(&self) -> &Program<'_> {
        self.program
    }

    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn produce(
        &self,
        configuration: &Configuration,
        thread: ThreadIndex,
        node: ProtocolNodeId,
        producers: &mut Producers<'_>,
        candidates: &mut CandidateCount,
    ) -> Result<driver::Produced, Stop> {
        let actors = super::roles::actors(self, configuration, thread, node)?;
        // Original by_owner does not call the underlying producer when the
        // selected role has no actor. This is native blocking, not a missing
        // payload/producer obligation or an exhaustively rejected value.
        if actors.as_ref().is_some_and(|(_, actors)| actors.is_empty()) {
            return Ok(driver::Produced::Deferred);
        }
        let generated = self.produce_unowned(configuration, thread, node, producers, candidates)?;
        super::roles::by_owner(generated, actors, self.owner)
    }

    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    fn produce_unowned(
        &self,
        configuration: &Configuration,
        thread: ThreadIndex,
        node: ProtocolNodeId,
        producers: &mut Producers<'_>,
        candidates: &mut CandidateCount,
    ) -> Result<driver::Produced, Stop> {
        driver::work(
            self.owner,
            self.program
                .controls
                .len()
                .checked_add(1)
                .ok_or_else(driver::overflow)?,
        )?;

        match self.program.control(node)?.step {
            ControlStep::Attempt => {
                super::operation::attempt(self, configuration, thread, node, producers, candidates)
            }
            ControlStep::Event => {
                super::record::event(self, configuration, thread, node, producers, candidates)
            }
            ControlStep::Send => {
                super::send::send(self, configuration, thread, node, producers, candidates)
            }
            ControlStep::Receive => {
                super::receive::receive(self, configuration, thread, node, producers, candidates)
            }
            ControlStep::Fence => {
                let ordering = self.program.fence_ordering(node)?;
                let effect = Effect::new(
                    EffectData {
                        footprint: Footprint::default(),
                        kind: Kind::Fence(ordering),
                    },
                    self.owner,
                )?;
                let mut alternatives = driver::reserve(1, 256, self.owner)?;
                alternatives.push(driver::Production {
                    actor: None,
                    producer: None,
                    effect,
                    queue: driver::QueueUpdate::None,
                    progress: driver::Progress::Complete,
                });
                Ok(driver::Produced::Alternatives(alternatives))
            }
            ControlStep::Sequence
            | ControlStep::Branch
            | ControlStep::Parallel
            | ControlStep::Choice
            | ControlStep::Case
            | ControlStep::Repeat
            | ControlStep::Await
            | ControlStep::Check
            | ControlStep::Finish
            | ControlStep::CompensationTemplate => {
                Err(ProtocolRefusal::fault("a-diagnostic-producer-is-a-native-event-node").into())
            }
        }
    }

    /// Native channel alternatives retain their original queue position and
    /// sender root. Equal canonical payloads are projected only after the
    /// compatible diagnostic history has been validated.
    /// Flags follow the immutable native writes iteration order, so the
    /// effect retains no duplicate Location/ObjectReference identity tree.
    #[implements("FR-226-AC-13")]
    pub(super) fn unchanged_cells(
        &self,
        footprint: &Footprint,
        outcome: &crate::simulation::model::DiagnosticOutcome<'_>,
        producers: &mut Producers<'_>,
    ) -> Result<Vec<Option<bool>>, Stop> {
        let mut unchanged = driver::capacity(footprint.writes.len(), self.owner)?;
        for location in &footprint.writes {
            driver::work(self.owner, 1)?;
            if !matches!(location, Location::Field { .. }) {
                driver::push_ready(&mut unchanged, None, 8, self.owner)?;
                continue;
            }
            let failed = std::cell::RefCell::new(None);
            let producers = std::cell::RefCell::new(&mut *producers);
            let construct =
                |build: &mut crate::simulation::model::DiagnosticValueBuild<'_>| match producers
                    .borrow_mut()
                    .construct_value(build, self.session())
                {
                    Ok(value) => Ok(value),
                    Err(super::values::ValueConstructionStop::Expansion(stop)) => Err(stop),
                    Err(super::values::ValueConstructionStop::Projection(stop)) => {
                        if failed.borrow().is_none() {
                            *failed.borrow_mut() = Some(stop);
                        }
                        Err(ExpansionStop {
                            cause: crate::simulation::model::EXHAUSTED,
                            limit: None,
                            allocation_requested: None,
                            kernel: None,
                        })
                    }
                };
            let cell = self
                .model
                .diagnostic_cell_of(self.observed, location, &construct);
            if let Some(original) = failed.into_inner() {
                return Err(Stop::Projection(original));
            }
            if let Some(original) = self.model.take_diagnostic_stop() {
                return Err(Stop::evaluation(DiagnosticEvaluation::Stopped {
                    cause: original,
                    location: None,
                    locus: None,
                }));
            }
            let flag = match cell.map_err(Stop::Expansion)? {
                None => None,
                Some(cell) => Some(super::shared_cell::cell_unchanged(
                    self.owner,
                    self.model,
                    self.observed,
                    outcome.state,
                    &cell,
                    self.identity,
                )?),
            };
            driver::push_ready(&mut unchanged, flag, 8, self.owner)?;
        }
        Ok(unchanged)
    }

    pub(super) fn queue_changes(
        &self,
        configuration: &Configuration,
        producers: &Producers<'_>,
        candidates: &mut CandidateCount,
    ) -> Result<Vec<super::queue::Change>, driver::Stop> {
        use super::queue::{Change, Entry};
        let mut alternatives = Vec::new();
        configuration.queues.visit_entries::<driver::Stop>(
            self.owner,
            |key, start, position, entries, entry| {
                let channel = self
                    .program
                    .channels
                    .get(key.channel)
                    .ok_or_else(|| ProtocolRefusal::fault("a-queue-names-a-channel"))?;
                if channel.duplicates() && entries.len() < channel.capacity {
                    candidates
                        .charge(&mut super::admission::diagnostic_context(self.owner))
                        .map_err(Stop::Expansion)?;
                    let delivery = configuration.queues.next_delivery(entry, self.owner)?;
                    let bytes =
                        self.queue_entry_bytes(&entry.message, delivery, entry.sender, producers)?;
                    let Some((_, Some(insert), None)) = configuration
                        .queues
                        .send_plan(key, start, &bytes, channel, self.owner)?
                    else {
                        return Err(ProtocolRefusal::fault(
                            "a-duplicate-with-room-has-its-native-insertion",
                        )
                        .into());
                    };
                    self.owner
                        .retain(2 * (256 + 8) + 4 * 8)
                        .map_err(ProjectionStop::Owned)?;
                    let duplicate = Arc::new(Entry {
                        send: entry.send,
                        message: Arc::clone(&entry.message),
                        delivery,
                        sender: entry.sender,
                        start: entry.start,
                        bytes: Arc::new(bytes),
                    });
                    self.owner.retain(256).map_err(ProjectionStop::Owned)?;
                    alternatives.try_reserve_exact(1).map_err(|_| {
                        driver::allocation::<Change>(alternatives.len().saturating_add(1))
                    })?;
                    alternatives.push(Change::Duplicate {
                        key: Arc::clone(key),
                        start,
                        source: position,
                        insert,
                        entry: duplicate,
                    });
                }
                if channel.loses() {
                    candidates
                        .charge(&mut super::admission::diagnostic_context(self.owner))
                        .map_err(Stop::Expansion)?;
                    self.owner.retain(256 + 8).map_err(ProjectionStop::Owned)?;
                    alternatives.try_reserve_exact(1).map_err(|_| {
                        driver::allocation::<Change>(alternatives.len().saturating_add(1))
                    })?;
                    alternatives.push(Change::Lose {
                        key: Arc::clone(key),
                        start,
                        position,
                    });
                }
                Ok(())
            },
        )?;
        Ok(alternatives)
    }

    pub(super) fn queue_key(
        &self,
        channel: usize,
        payload: super::producer::ProducerIndex,
        producers: &mut Producers<'_>,
    ) -> Result<Arc<super::queue::QueueKey>, Stop> {
        let channel_info = self
            .program
            .channels
            .get(channel)
            .ok_or_else(|| ProtocolRefusal::fault("a-message-names-a-channel"))?;
        let fifo = match &channel_info.key {
            None => None,
            Some(key) => {
                let evaluation = match key {
                    crate::simulation::protocol::program::ChannelKey::Source(body) => {
                        self.evaluate(Some(body), None, &[Binding::Produced(payload)], producers)?
                    }
                    crate::simulation::protocol::program::ChannelKey::Package { slot, .. } => {
                        let Expressions::Package(expressions) = &self.expressions else {
                            return Err(ProtocolRefusal::fault(
                                "an-admitted-channel-key-has-its-native-package",
                            )
                            .into());
                        };
                        expressions.evaluate_channel_key_with_points(
                            slot,
                            Binding::Produced(payload),
                            producers,
                            self.points,
                        )?
                    }
                };
                let DiagnosticEvaluation::Completed { value, .. } = evaluation else {
                    return Err(Stop::evaluation(evaluation));
                };
                let mut admission = super::admission::Admission::new(self.owner);
                let bytes = crate::simulation::model::encode::bounded::value_bytes(
                    &value,
                    self.model.typing(),
                    self.identity,
                    &admission.context(),
                );
                Some(admission.finish(bytes)?)
            }
        };
        self.owner.retain(256 + 8).map_err(ProjectionStop::Owned)?;
        Ok(Arc::new(super::queue::QueueKey { channel, fifo }))
    }

    pub(super) fn message_occurrence(
        &self,
        configuration: &Configuration,
        thread: ThreadIndex,
        node: ProtocolNodeId,
    ) -> Result<Arc<crate::simulation::protocol::identity::MessageOccurrence>, Stop> {
        let thread = configuration
            .threads
            .get(thread.0)
            .ok_or_else(|| ProtocolRefusal::fault("a-send-belongs-to-its-native-thread"))?;
        let text = self.program.text(node)?;
        driver::work(self.owner, text.len())?;
        self.owner
            .retain(256 + 8 + 256 + u64::try_from(text.len()).map_err(|_| driver::overflow())?)
            .map_err(ProjectionStop::Owned)?;
        admit_path(&thread.path, self.owner)?;
        let ordinal = thread.control.message_ordinal(node, self.owner)?;
        Ok(Arc::new(
            crate::simulation::protocol::identity::MessageOccurrence::new(
                thread.path.instance,
                text.to_owned(),
                thread.path.clone(),
                ordinal,
            ),
        ))
    }

    pub(super) fn queue_entry_bytes(
        &self,
        message: &crate::simulation::protocol::identity::MessageOccurrence,
        delivery: u64,
        sender: super::producer::ProducerIndex,
        producers: &Producers<'_>,
    ) -> Result<Vec<u8>, Stop> {
        super::encoding::queue_entry(self, message, delivery, sender, producers)
    }

    pub(super) fn frame(
        &self,
        configuration: &Configuration,
        thread: ThreadIndex,
        node: ProtocolNodeId,
    ) -> Result<Vec<Binding>, Stop> {
        let thread = configuration
            .threads
            .get(thread.0)
            .ok_or_else(|| ProtocolRefusal::fault("a-diagnostic-reader-has-its-native-thread"))?;
        Ok(Frame {
            over: thread.over,
            trigger: thread.trigger,
            captures: &thread.captures,
            local: &thread.bindings,
        }
        .runtime_slots(self.program, node, self.owner)?)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn evaluate(
        &self,
        source: Option<&CheckedBody>,
        package: Option<&crate::value::ProtocolSlot>,
        frame: &[Binding],
        producers: &mut Producers<'_>,
    ) -> Result<DiagnosticEvaluation<ReferenceOrigins>, Stop> {
        self.points.clear_invocation();
        match (&self.expressions, source, package) {
            (Expressions::Source(native), Some(body), _) => {
                Ok(native.evaluate_with_points(body, frame, producers, self.points)?)
            }
            (Expressions::Package(native), _, Some(slot)) => native
                .evaluate_with_points(slot, frame, producers, self.points)
                .map_err(Stop::Package),
            _ => Err(ProtocolRefusal::fault(
                "a-diagnostic-expression-has-its-route-native-authority",
            )
            .into()),
        }
    }

    /// Evaluate the checked expression in its exact stage-specific binder frame.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn stage_expression(
        &self,
        expression: &crate::simulation::protocol::program::Expression<'_>,
        frame: &[Binding],
        producers: &mut Producers<'_>,
    ) -> Result<DiagnosticEvaluation<ReferenceOrigins>, Stop> {
        use crate::simulation::protocol::program::Expression;

        match (expression, &self.expressions) {
            (Expression::Source(body), Expressions::Source(_)) => {
                self.evaluate(Some(body), None, frame, producers)
            }
            (
                Expression::Package {
                    slot, binder_keys, ..
                },
                Expressions::Package(package),
            ) => {
                self.points.clear_invocation();
                package
                    .evaluate_stage_with_points(slot, frame, binder_keys, producers, self.points)
                    .map_err(Stop::Package)
            }
            _ => Err(ProtocolRefusal::fault(
                "a-diagnostic-expression-has-its-route-native-authority",
            )
            .into()),
        }
    }

    /// Read a native stage predicate without changing the caller's candidate count.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn stage_boolean(
        &self,
        expression: &crate::simulation::protocol::program::Expression<'_>,
        frame: &[Binding],
        producers: &mut Producers<'_>,
    ) -> Result<bool, Stop> {
        Self::as_boolean(self.stage_expression(expression, frame, producers)?)
    }

    fn boolean(
        &self,
        source: Option<&CheckedBody>,
        package: Option<&crate::value::ProtocolSlot>,
        frame: &[Binding],
        producers: &mut Producers<'_>,
        candidates: &mut CandidateCount,
    ) -> Result<bool, Stop> {
        candidates
            .charge(&mut super::admission::diagnostic_context(self.owner))
            .map_err(Stop::Expansion)?;
        self.boolean_at(source, package, frame, producers)
    }

    pub(super) fn boolean_at(
        &self,
        source: Option<&CheckedBody>,
        package: Option<&crate::value::ProtocolSlot>,
        frame: &[Binding],
        producers: &mut Producers<'_>,
    ) -> Result<bool, Stop> {
        Self::as_boolean(self.evaluate(source, package, frame, producers)?)
    }

    fn as_boolean(original: DiagnosticEvaluation<ReferenceOrigins>) -> Result<bool, Stop> {
        match original {
            DiagnosticEvaluation::Completed {
                value: Value::Boolean(value),
                ..
            } => Ok(value),
            DiagnosticEvaluation::Completed { .. } => {
                Err(Stop::evaluation(DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::NonBoolean,
                    location: None,
                    locus: None,
                }))
            }
            original => Err(Stop::evaluation(original)),
        }
    }

    pub(super) fn session(&self) -> filament_eval::SessionLimits {
        match &self.expressions {
            Expressions::Source(source) => source.session,
            Expressions::Package(package) => package.session,
        }
    }

    /// The authored absence of a predicate is different from an evaluated
    /// predicate returning false. Both routes use the actual selected slot.
    pub(super) fn constraint(
        &self,
        node: ProtocolNodeId,
        source: Option<&CheckedBody>,
        frame: &[Binding],
        producers: &mut Producers<'_>,
    ) -> Result<bool, Stop> {
        let package = match &self.expressions {
            Expressions::Source(_) => None,
            Expressions::Package(package) => package.control_slot(node)?,
        };
        if source.is_none() && package.is_none() {
            return Ok(true);
        }
        self.boolean_at(source, package, frame, producers)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn ordering(&self, node: ProtocolNodeId) -> Result<Option<AccessOrdering>, Stop> {
        match &self.expressions {
            Expressions::Package(package) => {
                driver::work(
                    self.owner,
                    package
                        .controls
                        .len()
                        .checked_add(1)
                        .ok_or_else(driver::overflow)?,
                )?;
                package
                    .controls
                    .get(&node)
                    .map(|control| control.ordering)
                    .ok_or_else(|| {
                        ProtocolRefusal::fault("an-attempt-has-its-admitted-ordering").into()
                    })
            }
            Expressions::Source(_) => {
                let protocol = self.protocol.ok_or_else(|| {
                    ProtocolRefusal::fault("source-native-ordering-has-its-checked-protocol")
                })?;
                for access in protocol.memory().accesses() {
                    driver::work(self.owner, 1)?;
                    if access.node() == node {
                        return Ok(access.ordering());
                    }
                }
                // CheckedMemory contains ordering rows for attempts inside a
                // `parallel`. A checked attempt outside every parallel is
                // local and has no memory-ordering record, which means no
                // atomic ordering in its native effect.
                Ok(None)
            }
        }
    }

    pub(super) fn related(
        &self,
        node: ProtocolNodeId,
        frame: &[Binding],
        producers: &mut Producers<'_>,
    ) -> Result<bool, Stop> {
        let Some(clauses) = self.program.related.get(&node) else {
            return Ok(true);
        };
        for clause in clauses {
            driver::work(self.owner, 1)?;
            let (first, second) = match &clause.ends {
                RelatedEnds::Source([first, second]) => (
                    self.evaluate(Some(first), None, frame, producers)?,
                    self.evaluate(Some(second), None, frame, producers)?,
                ),
                RelatedEnds::Package([first, second]) => (
                    self.evaluate(None, Some(first), frame, producers)?,
                    self.evaluate(None, Some(second), frame, producers)?,
                ),
            };
            let first = match first {
                DiagnosticEvaluation::Completed {
                    value: Value::Reference(reference),
                    ..
                } => reference,
                DiagnosticEvaluation::Completed { .. } => return Ok(false),
                original => return Err(Stop::evaluation(original)),
            };
            let second = match second {
                DiagnosticEvaluation::Completed {
                    value: Value::Reference(reference),
                    ..
                } => reference,
                DiagnosticEvaluation::Completed { .. } => return Ok(false),
                original => return Err(Stop::evaluation(original)),
            };
            let mut holds = false;
            for extent in &self.observed.state().extents {
                driver::work(self.owner, 1)?;
                let mut comparison = super::admission::Admission::new(self.owner);
                if !comparison.compare(
                    extent.relationship.package.as_bytes(),
                    clause.relationship.package.as_bytes(),
                )? || !comparison.compare(
                    extent.relationship.node.as_bytes(),
                    clause.relationship.node.as_bytes(),
                )? {
                    continue;
                }
                for instance in &extent.instances {
                    if self.reference_equal(&instance.source, &first)?
                        && self.reference_equal(&instance.target, &second)?
                    {
                        holds = true;
                        break;
                    }
                }
                if holds {
                    break;
                }
            }
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn reference_equal(
        &self,
        left: &filament_exact::ObjectReference,
        right: &filament_exact::ObjectReference,
    ) -> Result<bool, Stop> {
        let mut comparison = super::admission::Admission::new(self.owner);
        if !comparison.compare(
            left.object().as_str().as_bytes(),
            right.object().as_str().as_bytes(),
        )? {
            return Ok(false);
        }
        if !fsl_semantics::model::state::StateModel::reference_identity_equal_with_work(
            left.object_type(),
            right.object_type(),
            &mut |units| {
                self.owner
                    .bounds()
                    .poll()
                    .map_err(fsl_foundation::budget::BudgetStop::from)
                    .map_err(ProjectionStop::Owned)
            },
        )? {
            return Ok(false);
        }
        crate::value::native_frame_keys_equal(
            left.universe().root_type(),
            right.universe().root_type(),
            self.owner,
        )
        .map_err(Stop::Frame)
    }

    /// Every case is evaluated in the SAME readable frame. Cases are not
    /// independent binder domains, and no unavailable input becomes false.
    #[implements("FR-226-AC-13")]
    pub(super) fn choice(
        &self,
        configuration: &Configuration,
        thread: ThreadIndex,
        node: ProtocolNodeId,
        producers: &mut Producers<'_>,
        candidates: &mut CandidateCount,
    ) -> Result<Vec<ProtocolNodeId>, Stop> {
        let cases = self
            .program
            .choices
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("a-choice-node-has-its-native-cases"))?;
        let frame = self.frame(configuration, thread, node)?;
        let mut selected = driver::capacity(cases.len(), self.owner)?;
        for (case, guard) in cases {
            driver::work(self.owner, 1)?;
            let (source, package) = match guard {
                ChoiceGuard::Source(body) => (Some(*body), None),
                ChoiceGuard::Package(slot) => (None, Some(slot)),
            };
            if self.boolean(source, package, &frame, producers, candidates)? {
                driver::push_ready(&mut selected, *case, 8, self.owner)?;
            }
        }
        Ok(selected)
    }

    pub(super) fn repeat_guard(
        &self,
        configuration: &Configuration,
        thread: ThreadIndex,
        node: ProtocolNodeId,
        producers: &mut Producers<'_>,
        candidates: &mut CandidateCount,
    ) -> Result<bool, Stop> {
        let repeat = self
            .program
            .loops
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("a-repeat-node-has-its-native-loop"))?;
        let frame = self.frame(configuration, thread, node)?;
        match &repeat.guard {
            LoopGuard::Source(body) => {
                self.boolean(Some(body), None, &frame, producers, candidates)
            }
            LoopGuard::Package => {
                let Expressions::Package(package) = &self.expressions else {
                    return Err(
                        ProtocolRefusal::fault("a-package-loop-has-package-authority").into(),
                    );
                };
                self.boolean(
                    None,
                    Some(package.control_slot(node)?.ok_or_else(|| {
                        ProtocolRefusal::fault("a-package-repeat-has-its-native-guard")
                    })?),
                    &frame,
                    producers,
                    candidates,
                )
            }
        }
    }

    /// A false check supplies no binder and does not end diagnostic structural
    /// continuation. All other native outcomes remain explicit stops.
    pub(super) fn check(
        &self,
        configuration: &Configuration,
        thread: ThreadIndex,
        node: ProtocolNodeId,
        producers: &mut Producers<'_>,
        candidates: &mut CandidateCount,
    ) -> Result<(), Stop> {
        let frame = self.frame(configuration, thread, node)?;
        let package = match &self.expressions {
            Expressions::Package(package) => package.control_slot(node)?,
            Expressions::Source(_) => None,
        };
        self.boolean(
            self.program.checks.get(&node).copied(),
            package,
            &frame,
            producers,
            candidates,
        )?;
        Ok(())
    }

    pub(super) fn fork(
        &self,
        configuration: &mut Configuration,
        parent: ThreadIndex,
        node: ProtocolNodeId,
        _producers: &mut Producers<'_>,
        candidates: &mut CandidateCount,
    ) -> Result<(), driver::Stop> {
        candidates
            .charge(&mut super::admission::diagnostic_context(self.owner))
            .map_err(Stop::Expansion)?;
        topology::fork(configuration, parent, node, self.program, self.owner)?;
        Ok(())
    }

    pub(super) fn join(
        &self,
        configuration: &mut Configuration,
        parallel: ParallelIndex,
        _producers: &mut Producers<'_>,
        candidates: &mut CandidateCount,
    ) -> Result<(), driver::Stop> {
        candidates
            .charge(&mut super::admission::diagnostic_context(self.owner))
            .map_err(Stop::Expansion)?;
        topology::join(configuration, parallel, self.program, self.owner)
    }

    #[implements("FR-206-AC-11", "FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn join_enabled(
        &self,
        configuration: &Configuration,
        index: ParallelIndex,
        producers: &mut Producers<'_>,
        candidates: &mut CandidateCount,
    ) -> Result<bool, driver::Stop> {
        self.points.clear_invocation();
        if let Some(enabled) =
            topology::join_enabled_all(configuration, index, self.program, self.owner)?
        {
            return Ok(enabled);
        }
        let parallel = configuration
            .parallels
            .get(index.0)
            .ok_or_else(|| ProtocolRefusal::fault("a-waiting-join-has-its-original-parallel"))
            .map_err(driver::Stop::Invariant)?;
        let join = self
            .program
            .joins
            .get(&parallel.node)
            .ok_or_else(|| ProtocolRefusal::fault("a-join-is-a-parallel"))
            .map_err(driver::Stop::Invariant)?;
        let mut labels: Vec<&str> = driver::capacity(join.joined.len(), self.owner)?;
        for label in &join.joined {
            // Native predicate arguments are sorted distinct UTF-8 labels.
            let mut at = 0;
            let mut duplicate = false;
            for current in &labels {
                driver::work(
                    self.owner,
                    label
                        .len()
                        .checked_add(current.len())
                        .ok_or_else(driver::overflow)?,
                )?;
                match label.as_bytes().cmp(current.as_bytes()) {
                    std::cmp::Ordering::Greater => at += 1,
                    std::cmp::Ordering::Equal => {
                        duplicate = true;
                        break;
                    }
                    std::cmp::Ordering::Less => break,
                }
            }
            if !matches!(join.policy, CheckedJoinPolicy::Predicate { .. }) {
                driver::push_ready(&mut labels, label.as_str(), 8, self.owner)?;
            } else if !duplicate {
                driver::work(self.owner, labels.len() - at)?;
                // The actual new label is ready; shifts of existing entries
                // retain their original initialized slots.
                driver::work(self.owner, 1)?;
                self.owner.retain(8).map_err(ProjectionStop::Owned)?;
                driver::capacity_room(&mut labels, 1, self.owner)?;
                labels.insert(at, label.as_str());
            }
        }
        let mut arguments = driver::capacity(labels.len(), self.owner)?;
        let mut completed = 0usize;
        for label in labels {
            let mut selected = None;
            for (branch, (candidate, _)) in join.branches.iter().enumerate() {
                driver::work(
                    self.owner,
                    label
                        .len()
                        .checked_add(candidate.len())
                        .ok_or_else(driver::overflow)?,
                )?;
                if candidate == label {
                    selected = Some(branch);
                    break;
                }
            }
            let complete = match selected {
                None => false, // Native absent joined label has no disposition.
                Some(branch) => {
                    let child = parallel
                        .children
                        .get(branch)
                        .and_then(|child| configuration.threads.get(child.0))
                        .ok_or_else(|| {
                            ProtocolRefusal::fault("a-parallel-has-its-authored-children")
                        })
                        .map_err(driver::Stop::Invariant)?;
                    matches!(child.status, Status::Complete)
                }
            };
            if complete {
                completed += 1;
            }
            driver::push_ready(&mut arguments, Value::Boolean(complete), 256, self.owner)?;
        }
        match &join.policy {
            CheckedJoinPolicy::All => Err(driver::Stop::Invariant(ProtocolRefusal::fault(
                "the-native-all-policy-is-decided-before-predicate-evaluation",
            ))),
            CheckedJoinPolicy::Any => Ok(completed >= 1),
            CheckedJoinPolicy::Quorum(required) => {
                Ok(u64::try_from(completed).is_ok_and(|completed| completed >= *required))
            }
            CheckedJoinPolicy::Predicate { function } => {
                candidates
                    .charge(&mut super::admission::diagnostic_context(self.owner))
                    .map_err(Stop::Expansion)?;
                let evaluation = match &self.expressions {
                    Expressions::Package(package) => package
                        .evaluate_join_with_points(function, arguments, producers, self.points)
                        .map_err(Stop::Package)?,
                    Expressions::Source(_) => self
                        .model
                        .evaluator()
                        .evaluate_join_predicate_with_points_diagnostic(
                            function,
                            arguments,
                            (
                                &mut super::admission::diagnostic_context(self.owner),
                                self.session(),
                                self.identity,
                            ),
                            self.owner,
                            self.points,
                        )
                        .map_err(Stop::Frame)?,
                };
                match evaluation {
                    DiagnosticEvaluation::Completed {
                        value: Value::Boolean(value),
                        ..
                    } => Ok(value),
                    DiagnosticEvaluation::Completed { .. } => {
                        Err(Stop::evaluation(DiagnosticEvaluation::Stopped {
                            cause: DiagnosticStop::NonBoolean,
                            location: None,
                            locus: None,
                        })
                        .into())
                    }
                    original => Err(Stop::evaluation(original).into()),
                }
            }
        }
    }

    /// Finish removes the actual instance's queues. A branch End has no such
    /// effect; it remains eligible for the original enclosing join policy.
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn finish(
        &self,
        configuration: &mut Configuration,
        thread: ThreadIndex,
        producers: &mut Producers<'_>,
        candidates: &mut CandidateCount,
    ) -> Result<bool, driver::Stop> {
        let target = configuration.threads.get(thread.0).ok_or_else(|| {
            driver::Stop::Invariant(ProtocolRefusal::fault("a-finish-thread-is-retained"))
        })?;
        let start = target.start;
        let instance = target.path.instance;
        for (index, other) in configuration.threads.iter().enumerate() {
            driver::work(self.owner, 1)?;
            if index != thread.0
                && other.alive
                && other.start == start
                && matches!(other.status, Status::Running | Status::Waiting(_))
            {
                return Ok(false);
            }
        }
        let finish = &self.program.finish;
        let readable = self.frame(configuration, thread, finish.node)?;
        let mut admitted = false;
        super::range::visit(
            self,
            &finish.binder.1,
            producers,
            candidates,
            |value, origins, producers, _counter| {
                let produced = producers.promote_choice(
                    super::producer::Site::Control(finish.node),
                    value,
                    origins,
                    &readable,
                )?;
                let mut frame = driver::reserve(readable.len(), 16, self.owner)?;
                frame.extend_from_slice(&readable);
                *frame.get_mut(finish.binder.0).ok_or_else(|| {
                    ProtocolRefusal::fault("a-finish-has-its-native-record-slot")
                })? = Binding::Produced(produced);
                let accepted = match &self.expressions {
                    Expressions::Source(_) => match finish.constraint {
                        Some(body) => self.boolean_at(Some(body), None, &frame, producers)?,
                        None => true,
                    },
                    Expressions::Package(package) => match package.finish {
                        Some(slot) => self.boolean_at(None, Some(slot), &frame, producers)?,
                        None => true,
                    },
                };
                admitted |= accepted;
                Ok(())
            },
        )?;
        if !admitted {
            return Ok(false);
        }
        configuration
            .queues
            .apply(super::queue::Change::Finish { start }, self.owner)?;
        for current in &mut configuration.threads {
            driver::work(self.owner, 1)?;
            if current.alive && current.start == start {
                current.status = Status::Complete;
                current.alive = false;
            }
        }
        for parallel in &mut configuration.parallels {
            driver::work(self.owner, 1)?;
            let parent = configuration
                .threads
                .get(parallel.parent.0)
                .ok_or_else(|| {
                    ProtocolRefusal::fault("a-finished-parallel-retains-its-original-parent")
                })
                .map_err(driver::Stop::Invariant)?;
            if parent.start == start {
                parallel.alive = false;
            }
        }
        // ST-9/AE-3 removes this actual native instance only. Other live
        // instances retain independent commits, roles and compensation roots.
        super::lifecycle::finish(&mut configuration.lifecycle, instance, self.owner)?;
        topology::normalize(configuration, self.program, self.owner)?;
        Ok(true)
    }

    /// Classify only this joint history. Completed branch records remain in
    /// the append-only trace even after their live runtime metadata retires.
    pub(super) fn finish_configuration(
        &self,
        configuration: &Configuration,
        warnings: &mut Vec<Warning>,
        owner: &DiagnosticBudget,
    ) -> Result<(), driver::Stop> {
        let mut projected = Vec::new();
        for (load, store) in configuration.summary.pairs(owner)? {
            witness::add_pair(
                &mut projected,
                configuration.summary.transition(*load)?,
                configuration.summary.transition(*store)?,
                owner,
            )?;
        }
        for pair in projected {
            let mut present = false;
            for previous in warnings.iter() {
                // Comparing exact endpoint identities is the final projection,
                // after the compatible history and effective outcome are known.
                driver::work(
                    owner,
                    pair_work(previous)?
                        .checked_add(pair_work(&pair)?)
                        .ok_or_else(driver::overflow)?,
                )?;
                if previous == &pair {
                    present = true;
                    break;
                }
            }
            if !present {
                owner.retain(8).map_err(ProjectionStop::Owned)?;
                warnings
                    .try_reserve_exact(1)
                    .map_err(|_| driver::allocation::<Warning>(warnings.len() + 1))?;
                warnings.push(pair);
            }
        }
        Ok(())
    }

    fn ra_at(
        &self,
        configuration: &Configuration,
        mut thread: ThreadIndex,
    ) -> Result<bool, driver::Stop> {
        for _ in 0..=configuration.parallels.len() {
            driver::work(self.owner, 1)?;
            let current = configuration.threads.get(thread.0).ok_or_else(|| {
                driver::Stop::Invariant(ProtocolRefusal::fault("a-history-thread-is-retained"))
            })?;
            let Some(parent) = current.parent else {
                return Ok(false);
            };
            let parallel = configuration.parallels.get(parent.0).ok_or_else(|| {
                driver::Stop::Invariant(ProtocolRefusal::fault(
                    "a-history-parent-parallel-is-retained",
                ))
            })?;
            driver::work(
                self.owner,
                self.governing
                    .len()
                    .checked_add(1)
                    .ok_or_else(driver::overflow)?,
            )?;
            if let Some(model) = self.governing.get(&parallel.node) {
                return Ok(*model == MemoryModelName::Ra);
            }
            thread = parallel.parent;
        }
        Err(driver::Stop::Invariant(ProtocolRefusal::fault(
            "a-private-history-parent-chain-is-acyclic",
        )))
    }

    #[implements("FR-226-AC-13")]
    fn lineage(
        &self,
        configuration: &Configuration,
        mut thread: ThreadIndex,
    ) -> Result<Vec<witness::Branch>, driver::Stop> {
        let mut lineage = driver::capacity(configuration.parallels.len(), self.owner)?;
        // Every step follows an original retained private parent edge. Native
        // thread-path/parallel ordinals are never decoded to guess this edge.
        for _ in 0..configuration.parallels.len() {
            driver::work(self.owner, 1)?;
            let current = configuration.threads.get(thread.0).ok_or_else(|| {
                driver::Stop::Invariant(ProtocolRefusal::fault("a-history-thread-is-retained"))
            })?;
            let Some(parent) = current.parent else {
                break;
            };
            let parallel = configuration.parallels.get(parent.0).ok_or_else(|| {
                driver::Stop::Invariant(ProtocolRefusal::fault(
                    "a-history-parent-parallel-is-retained",
                ))
            })?;
            let branch = current.branch.ok_or_else(|| {
                driver::Stop::Invariant(ProtocolRefusal::fault(
                    "a-history-child-has-its-authored-branch",
                ))
            })?;
            driver::work(
                self.owner,
                self.governing
                    .len()
                    .checked_add(1)
                    .ok_or_else(driver::overflow)?,
            )?;
            if self
                .governing
                .get(&parallel.node)
                .is_some_and(|model| model.is_weak())
            {
                let ready = witness::Branch {
                    parallel: witness::Parallel(parent.0),
                    branch,
                };
                driver::push_ready(&mut lineage, ready, 16, self.owner)?;
            }
            thread = parallel.parent;
        }
        if configuration
            .threads
            .get(thread.0)
            .is_some_and(|thread| thread.parent.is_some())
        {
            return Err(driver::Stop::Invariant(ProtocolRefusal::fault(
                "a-private-history-parent-chain-is-acyclic",
            )));
        }
        Ok(lineage)
    }
}

fn pair_work(pair: &Warning) -> Result<usize, ProjectionStop> {
    let Warning::LoadBufferingShape { load, store } = pair;
    let mut bytes = 1usize;
    for transition in [load, store] {
        bytes = bytes
            .checked_add(transition.operation().len())
            .and_then(|n| n.checked_add(transition.receiver().map_or(0, str::len)))
            .ok_or_else(driver::overflow)?;
        for argument in transition.arguments() {
            bytes = bytes
                .checked_add(argument.len())
                .ok_or_else(driver::overflow)?;
        }
    }
    Ok(bytes)
}

/// Fund every original path component before its ordinary native Clone.
pub(super) fn admit_path(
    path: &ThreadPath,
    owner: &DiagnosticBudget,
) -> Result<(), ProjectionStop> {
    driver::work(owner, path.steps.len())?;
    let mut bytes = 256u64;
    for step in &path.steps {
        let text = match step {
            PathStep::Branch { node, branch, .. } => node.len().checked_add(branch.len()),
            PathStep::Compensation { template, .. } => Some(template.len()),
        }
        .ok_or_else(driver::overflow)?;
        bytes = bytes
            .checked_add(256 + 8)
            .and_then(|n| n.checked_add(u64::try_from(text).ok()?))
            .ok_or_else(driver::overflow)?;
    }
    owner.retain(bytes).map_err(ProjectionStop::Owned)
}

/// The path is a flat native vector; comparison reads its exact strings and
/// ordinals without copying them or allocating an accounting surrogate.
pub(super) fn equal_path(
    left: &ThreadPath,
    right: &ThreadPath,
    owner: &DiagnosticBudget,
) -> Result<bool, ProjectionStop> {
    driver::work(owner, 1)?;
    if left.instance != right.instance || left.steps.len() != right.steps.len() {
        return Ok(false);
    }
    for (left, right) in left.steps.iter().zip(&right.steps) {
        let lengths = match (left, right) {
            (
                PathStep::Branch {
                    node: ln,
                    branch: lb,
                    ..
                },
                PathStep::Branch {
                    node: rn,
                    branch: rb,
                    ..
                },
            ) => ln
                .len()
                .checked_add(lb.len())
                .and_then(|n| n.checked_add(rn.len()))
                .and_then(|n| n.checked_add(rb.len())),
            (
                PathStep::Compensation { template: left, .. },
                PathStep::Compensation {
                    template: right, ..
                },
            ) => left.len().checked_add(right.len()),
            _ => return Ok(false),
        }
        .and_then(|n| n.checked_add(1))
        .ok_or_else(driver::overflow)?;
        driver::work(owner, lengths)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Admit both the borrowed native location-chain scan and the original
/// owner's following scan before collecting its genuine universe roots.
/// This helper neither compares identities nor changes the retention ledger.
fn visit_location_nodes<'location>(
    original: &'location Location,
    roots: &mut Vec<&'location filament_exact::NodeKey>,
    owner: &DiagnosticBudget,
) -> Result<(), driver::Stop> {
    let mut location = original;
    loop {
        driver::work(owner, 2)?;
        match location {
            Location::Protocol(
                crate::simulation::protocol::ProtocolLocation::Messages(inner)
                | crate::simulation::protocol::ProtocolLocation::Race(inner),
            ) => location = inner,
            _ => break,
        }
    }
    original.visit_nodes(|key| {
        super::witness::reserve_one(roots, owner, 8)?;
        roots.push(key);
        Ok(())
    })
}
