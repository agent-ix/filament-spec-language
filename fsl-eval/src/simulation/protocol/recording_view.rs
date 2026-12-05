// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed registration facts from the native protocol state (FSpec FR-737).
//!
//! These views do not admit a lifecycle checkpoint or establish its recording
//! coverage. The recording owner obtains the state from the original system's
//! verified prefix and retains its own workflow and observation bindings.

use filament_canonical::Encode;
use filament_exact::Value;
use ix_trace_rs::implements;

use super::program::Template;
use super::{
    AttemptFact, Bound, Compensating, Disposition, Instance, MemoryModel, ProtocolRefusal,
    ProtocolState, ProtocolSystem, Registered, Registration, Status, Thread, ThreadPath,
};

/// A registration borrowed from one native instance and its admitted template.
#[derive(Clone, Copy)]
pub struct RecordingRegistrationView<'view> {
    key: &'view Registered,
    registration: &'view Registration,
    instance: &'view Instance,
    template: &'view Template<'view>,
}

impl<'view> RecordingRegistrationView<'view> {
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
            .compensating
            .iter()
            .filter_map(move |(path, compensating)| {
                if &compensating.registration != key {
                    return None;
                }
                let thread = instance.threads.get(path)?;
                (thread.disposition == Disposition::Running).then_some(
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
        self.bound.value.as_ref()
    }

    /// The original encoding, borrowed without rebuilding its value tree.
    pub fn encoding(&self) -> &'view impl Encode {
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
    pub fn record(&self) -> &'view impl Encode {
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
    pub fn disposition(&self) -> Disposition {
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
            .and_then(|bound| bound.value.as_ref())
    }

    /// The current attempt's original encoding, when retained.
    pub fn attempt_record(&self) -> Option<&'view impl Encode> {
        self.compensating.attempt.as_ref().map(|bound| &bound.enc)
    }
}

impl<M: MemoryModel> ProtocolSystem<'_, M> {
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
                .registrations
                .iter()
                .map(move |(key, registration)| {
                    let template = self.program.template(key.template)?;
                    Ok(RecordingRegistrationView {
                        key,
                        registration,
                        instance,
                        template,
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
