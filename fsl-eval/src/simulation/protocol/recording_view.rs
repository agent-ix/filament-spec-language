// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed registration facts from the native protocol state (FSpec FR-737).
//!
//! These views do not admit a lifecycle checkpoint or establish its recording
//! coverage. The recording owner obtains the state from the original system's
//! verified prefix and retains its own workflow and observation bindings.

use super::identity::ProtocolWireEncode;
use filament_canonical::Encode;
use filament_exact::{NodeKey, Value, ValueType};
use ix_trace_rs::implements;

use super::program::Template;
use super::{
    AttemptFact, Bound, Compensating, Instance, MemoryModel, ProtocolRefusal, ProtocolState,
    ProtocolSystem, ProtocolThreadDisposition, ProtocolTransition, Registered, Registration,
    Status, StepKind, Thread, ThreadPath,
};

/// A registration borrowed from one native instance and its admitted template.
#[derive(Clone, Copy)]
pub struct RecordingRegistrationView<'view> {
    key: &'view Registered,
    registration: &'view Registration,
    instance: &'view Instance,
    template: &'view Template<'view>,
    effect_node: &'view str,
}

impl<'view> RecordingRegistrationView<'view> {
    /// The template slot in this original native execution program.
    /// Registration ordinals reuse non-live slots; this does not identify a
    /// business-effect occurrence or an external workflow identity.
    #[implements("FSpec-FR-737-AC-7")]
    pub fn template_index(&self) -> usize {
        self.key.template
    }

    /// The actual static effect path bound by this admitted template, in
    /// the same original convention as BusinessEffectOccurrence::node.
    #[implements("FSpec-FR-737-AC-7")]
    pub fn effect_node(&self) -> &'view str {
        self.effect_node
    }

    /// The original checked template root when this program retains one.
    #[implements("FSpec-FR-737-AC-7")]
    pub fn template_identity(&self) -> Option<&'view NodeKey> {
        self.template.identity.as_ref()
    }

    /// The qualified name from the original admitted template.
    pub fn template(&self) -> &'view str {
        &self.template.name
    }

    /// The thread whose forward effect registered this template.
    pub fn thread(&self) -> &'view ThreadPath {
        &self.key.thread
    }

    /// This registration's native ordinal, not an external workflow identity.
    pub fn ordinal(&self) -> u64 {
        self.key.ordinal
    }

    /// The existing native lifecycle status at this checkpoint.
    pub fn status(&self) -> Status {
        self.registration.status
    }

    /// The retained registration and activation captures in native order.
    pub fn captures(&self) -> impl Iterator<Item = RecordingCaptureView<'view>> + 'view {
        self.template
            .registration
            .iter()
            .chain(&self.template.activation)
            .zip(&self.registration.captures)
            .map(|((name, _), bound)| RecordingCaptureView { name, bound })
    }

    /// The actual retained attempts, including their original outcome labels.
    pub fn attempts(&self) -> impl Iterator<Item = RecordingAttemptView<'view>> + 'view {
        self.registration
            .attempts
            .iter()
            .map(|attempt| RecordingAttemptView { attempt })
    }

    /// Running compensation threads that refer to this exact registration.
    ///
    /// A compensating record alone does not establish a live thread: its path
    /// must also name a running thread in this same native instance.
    pub fn live_compensation_threads(
        &self,
    ) -> impl Iterator<Item = RecordingCompensationThreadView<'view>> + 'view {
        let key = self.key;
        let instance = self.instance;
        instance
            .lifecycle
            .compensating
            .iter()
            .filter_map(move |(path, compensating)| {
                if &compensating.registration != key {
                    return None;
                }
                let thread = instance.threads.get(path)?;
                (thread.disposition == ProtocolThreadDisposition::Running).then_some(
                    RecordingCompensationThreadView {
                        path,
                        compensating,
                        thread,
                    },
                )
            })
    }
}

/// An existing captured value and its original native encoding.
#[derive(Clone, Copy, Debug)]
pub struct RecordingCaptureView<'view> {
    name: &'view str,
    bound: &'view Bound,
}

impl<'view> RecordingCaptureView<'view> {
    /// The capture name declared by the original template.
    pub fn name(&self) -> &'view str {
        self.name
    }

    /// The retained semantic value, absent when the native binder has no value.
    pub fn value(&self) -> Option<&'view Value> {
        self.bound.value.as_deref()
    }

    /// The original encoding, borrowed without rebuilding its value tree.
    pub fn encoding(&self) -> &'view (impl Encode + ProtocolWireEncode) {
        &self.bound.enc
    }
}

/// One actual retained compensation attempt.
#[derive(Clone, Copy, Debug)]
pub struct RecordingAttemptView<'view> {
    attempt: &'view AttemptFact,
}

impl<'view> RecordingAttemptView<'view> {
    /// The original attempt record, without allocating or decoding a copy.
    pub fn record(&self) -> &'view (impl Encode + ProtocolWireEncode) {
        &self.attempt.record
    }

    /// The original native attempt outcome, independent of later recovery.
    pub fn outcome(&self) -> &'static str {
        self.attempt.outcome
    }

    /// The retained predecessor ordinal when this attempt is a retry.
    pub fn retry_of(&self) -> Option<u64> {
        self.attempt.retry_of
    }
}

/// A running native compensation thread attached to its exact registration.
#[derive(Clone, Copy, Debug)]
pub struct RecordingCompensationThreadView<'view> {
    path: &'view ThreadPath,
    compensating: &'view Compensating,
    thread: &'view Thread,
}

impl<'view> RecordingCompensationThreadView<'view> {
    /// The original compensation thread path.
    pub fn path(&self) -> &'view ThreadPath {
        self.path
    }

    /// The native thread's disposition.
    pub fn disposition(&self) -> ProtocolThreadDisposition {
        self.thread.disposition
    }

    /// The actual number of attempts taken by this compensation thread.
    pub fn attempt_count(&self) -> u64 {
        self.compensating.count
    }

    /// The current attempt's value when the native retry state retains it.
    pub fn attempt_value(&self) -> Option<&'view Value> {
        self.compensating
            .attempt
            .as_ref()
            .and_then(|bound| bound.value.as_deref())
    }

    /// The current attempt's original encoding, when retained.
    pub fn attempt_record(&self) -> Option<&'view (impl Encode + ProtocolWireEncode)> {
        self.compensating.attempt.as_ref().map(|bound| &bound.enc)
    }
}

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    /// Native instance slots actually present in this authentic state.
    /// Iterator consumption is admitted by the original caller's scope.
    /// No external workflow identity is synthesized from these coordinates.
    #[implements("FSpec-FR-737-AC-7")]
    pub fn recording_instances<'state>(
        &self,
        state: &'state ProtocolState<M>,
    ) -> impl Iterator<Item = u64> + 'state {
        state.instances.keys().copied()
    }

    /// The authentic checked control slot held by this original program.
    /// Finish is retained separately from the ordinary control table.
    #[implements("FSpec-FR-737-AC-7")]
    pub fn recording_control_node(
        &self,
        transition: &ProtocolTransition,
    ) -> Option<filament_checked::model::protocol::ProtocolNodeId> {
        if transition.kind() == StepKind::Finish {
            return Some(self.program.finish.node);
        }
        self.program.node_of_text(transition.node()?)
    }

    /// The applicable declared record type in this original native program.
    /// This is metadata, not a claim that a transition retains a Value:
    /// unread recovery records and encoded-only attempt/activation records
    /// keep their existing absence and ownership contracts.
    #[implements("FSpec-FR-737-AC-7")]
    pub fn recording_record_type(&self, transition: &ProtocolTransition) -> Option<&ValueType> {
        match transition.kind() {
            StepKind::Activate => self
                .program
                .activation
                .as_ref()
                .map(|activation| &activation.record_type),
            StepKind::CAttempt | StepKind::CFail | StepKind::CTimeout | StepKind::CEnd => {
                let name = transition.template()?;
                let template = self
                    .program
                    .templates
                    .iter()
                    .find(|template| template.name == name)?;
                Some(if transition.kind() == StepKind::CEnd {
                    &template.recovery_type
                } else {
                    &template.attempt_type
                })
            }
            StepKind::Finish => Some(&self.program.finish.binder.1),
            StepKind::Attempt | StepKind::Event | StepKind::Send | StepKind::Receive => {
                let node = self.program.node_of_text(transition.node()?)?;
                self.program.binder_type(node)
            }
            StepKind::Recommend
            | StepKind::Duplicate
            | StepKind::Lose
            | StepKind::Fork
            | StepKind::Join
            | StepKind::Timeout
            | StepKind::Memory
            | StepKind::Fence
            | StepKind::CExpire
            | StepKind::Spawn
            | StepKind::Retire => None,
        }
    }

    /// Borrow the registrations of one native instance in the supplied state.
    ///
    /// `None` means the native instance is absent. A known instance with no
    /// registrations returns an empty iterator. The caller retains the original
    /// system/state association and validates recording coverage separately.
    /// No external workflow identity is derived from `instance`.
    ///
    /// # Errors
    ///
    /// Each iterator entry preserves the existing template lookup refusal when
    /// its native registration does not name a template in this system.
    #[implements("FSpec-FR-737-AC-7", "FSpec-FR-737-AC-8")]
    pub fn recording_registrations<'view>(
        &'view self,
        state: &'view ProtocolState<M>,
        instance: u64,
    ) -> Option<
        impl Iterator<Item = Result<RecordingRegistrationView<'view>, ProtocolRefusal>> + 'view,
    > {
        let instance = state.instances.get(&instance)?;
        Some(
            instance
                .lifecycle
                .registrations
                .iter()
                .map(move |(key, registration)| {
                    let template = self.program.template(key.template)?;
                    let effect_node = self.program.text(template.effect)?;
                    Ok(RecordingRegistrationView {
                        key,
                        registration,
                        instance,
                        template,
                        effect_node,
                    })
                }),
        )
    }

    /// The existing native recovery summary of one instance at this state.
    ///
    /// `None` distinguishes an absent instance from a known untriggered one.
    /// This query calls the lifecycle owner's classifier without decoding a
    /// state key or treating missing recording evidence as Pending.
    #[implements("FSpec-FR-736-AC-3")]
    pub fn recording_recovery_summary(
        &self,
        state: &ProtocolState<M>,
        instance: u64,
    ) -> Option<&'static str> {
        state
            .instances
            .get(&instance)
            .map(Instance::recovery_summary)
    }
}

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    /// Number of original queue containers in this live instance. It does not
    /// scan entries; callers can admit traversal before requesting the views.
    #[implements("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-11")]
    pub fn recording_queue_count(&self, state: &ProtocolState<M>, instance: u64) -> Option<usize> {
        state
            .instances
            .get(&instance)
            .map(|instance| instance.queues.len())
    }

    /// Borrow original queue entries without constructing delivery identities or
    /// interpreting their encoded bytes. Both iterator levels retain their exact
    /// source lengths, so callback admission covers empty queues and all entries.
    #[implements("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-11")]
    pub fn recording_queued_entries<'state>(
        &self,
        state: &'state ProtocolState<M>,
        instance: u64,
    ) -> Option<
        impl ExactSizeIterator<
                Item = impl ExactSizeIterator<
                    Item = (&'state super::MessageOccurrence, u64, &'state [u8]),
                > + 'state,
            > + 'state,
    > {
        let instance = state.instances.get(&instance)?;
        Some(instance.queues.values().map(|queue| {
            queue
                .iter()
                .map(|entry| (&entry.message, entry.delivery, entry.bytes.as_slice()))
        }))
    }
}
