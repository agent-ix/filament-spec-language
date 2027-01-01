// SPDX-License-Identifier: AGPL-3.0-or-later
//! The analyzer facade over the carried protocol session (FR-895 "Stream
//! assessment"): the monitor command's protocol variant steps one record at a
//! time and reads the assessment and terminal the stream stands at.

#![expect(
    clippy::result_large_err,
    reason = "FR-895-AC-57 requires allocation-free latched refusals from fsl_engine_protocol::protocol_analysis::recording: actual RecordingRefusal/PrefixRefusal are 272/288 bytes; historical candidate minima with retained pointer/position/output are 160/176, native PrefixBudget 96. Different large-error origins require separate justification."
)]

use crate::analyze::request::RecordingCompensationLimits;
use fsl_eval::context::EvalContext;
use fsl_foundation::WorkflowInstanceKey;
use fsl_replay::TerminalRecord;
use ix_trace_rs::implements;
use serde_json::Value;

use super::recording::{
    ProtocolSession, RecordingAssessment, RecordingObligation, RecordingRefusal, SessionEvent,
    SessionLimit, SessionOpen, SessionRecord,
};

/// The bounds a stream is held to.
#[derive(Clone, Copy, Debug)]
pub struct ProtocolMonitorLimits {
    /// `monitor.retained_positions`: the most observations the stream keeps.
    pub retained_positions: u64,
    /// `observation.input_bytes`: the most bytes one observation record has.
    pub observation_input_bytes: u64,
}

impl Default for ProtocolMonitorLimits {
    #[implements("FR-895-AC-69")]
    fn default() -> Self {
        Self {
            retained_positions: 1 << 20,
            observation_input_bytes: fsl_foundation::setting::DEFAULT_OBSERVATION_INPUT_BYTES,
        }
    }
}

/// What a protocol stream opens with.
pub struct ProtocolMonitorOpen<'s> {
    /// The selected protocol's name.
    pub protocol: &'s str,
    /// The selected execution instance (FR-896).
    pub execution_instance: Option<WorkflowInstanceKey>,
    /// The bounds the stream is held to.
    pub limits: ProtocolMonitorLimits,
}

/// One record of a protocol stream.
#[derive(Clone, Debug)]
pub enum ProtocolRecord {
    /// One observation and the stream index of the send it correlates with.
    Observation {
        /// The FSpec FR-737 observation.
        observation: Value,
        /// The admitted send this receive correlates with.
        correlates: Option<usize>,
    },
    /// The recording's closure record and its covering lifecycle.
    Closure {
        /// The closure record.
        closure: Value,
        /// The covering native prefix.
        lifecycle: Option<Value>,
    },
    /// The end of the stream.
    End,
}

/// One change a step made.
#[derive(Clone, Debug)]
pub enum ProtocolEvent {
    /// A row that is new or changed.
    Row {
        /// The FR-895 row.
        row: Box<RecordingObligation>,
        /// Whether the row is final.
        settled: bool,
        /// False for a typed publication-rank update with unchanged wire evidence.
        wire_changed: bool,
    },
    /// The retention limit settled the stream `incomplete`.
    Limit {
        /// The reached limit.
        limit: SessionLimit,
    },
}

/// Where a stream stands.
pub struct ProtocolSummary<'a> {
    /// The assessment the stream publishes: the finite item's when the stream
    /// settled through it, else that of the evidence admitted so far.
    pub assessment: &'a RecordingAssessment,
    /// The terminal the stream publishes.
    pub terminal: &'a TerminalRecord,
    /// The limit that settled the stream `incomplete`, if one did.
    pub limit: Option<&'a SessionLimit>,
    /// The FR-621 entry of the finite recording item the stream settled as:
    /// its raw rows and typed record, as `native-analyze/1` writes them.
    pub item: Option<&'a Value>,
}

/// A protocol stream over an admitted package.
pub struct ProtocolMonitor<'s, 'a> {
    session: ProtocolSession<'s, 'a>,
    terminal: TerminalRecord,
    settled: Option<crate::analyze::document::SettledRun>,
}

impl<'s, 'a> ProtocolMonitor<'s, 'a> {
    /// Open a stream over the admitted package's own protocol.
    ///
    /// # Errors
    /// [`RecordingRefusal`] when the package holds no such protocol or lacks
    /// original invocation authority.
    #[implements("FR-895-AC-64")]
    #[implements("FR-289-AC-3")]
    pub fn open(
        input: &'s fsl_eval::simulation::model::ModelCheckInput<'a>,
        open: ProtocolMonitorOpen<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Self, RecordingRefusal> {
        let mut session = ProtocolSession::open_native(
            input,
            SessionOpen {
                protocol: open.protocol,
                execution_instance: open.execution_instance,
                workflow_bindings: None,
                compensation_limits: RecordingCompensationLimits::default(),
                retained_positions: open.limits.retained_positions,
                observation_input_bytes: open.limits.observation_input_bytes,
            },
            exec,
        )?;
        let completion = session
            .take_native_completion()
            .expect("fixed native open captures its actual assessment");
        let terminal =
            fsl_replay::settle::protocol_analysis::settle_recording_native(completion, None)
                .0
                .expect("an admitted native prefix retains its nonproof terminal");
        Ok(Self {
            session,
            terminal,
            settled: None,
        })
    }

    /// Take one record under the stream's route; a refused record leaves the
    /// stream as it was.
    ///
    /// # Errors
    /// [`RecordingRefusal`] for this record, or the route's stop.
    #[implements("FR-895-AC-66", "FR-644-AC-27")]
    #[implements("FR-289-AC-3")]
    pub fn step(
        &mut self,
        record: ProtocolRecord,
        exec: &mut EvalContext<'_>,
    ) -> Result<Vec<ProtocolEvent>, RecordingRefusal> {
        self.step_with_checkpoint(record, &|| {}, exec)
    }

    /// Take a record and sample the caller's clock before committing it.
    ///
    /// # Errors
    /// As [`Self::step`].
    pub fn step_with_checkpoint(
        &mut self,
        record: ProtocolRecord,
        checkpoint: &dyn Fn(),
        exec: &mut EvalContext<'_>,
    ) -> Result<Vec<ProtocolEvent>, RecordingRefusal> {
        let record = match record {
            ProtocolRecord::Observation {
                observation,
                correlates,
            } => SessionRecord::Observation {
                observation,
                correlates,
            },
            ProtocolRecord::Closure { closure, lifecycle } => {
                SessionRecord::Closure { closure, lifecycle }
            }
            ProtocolRecord::End => SessionRecord::End,
        };
        let events = self.session.step_with_checkpoint(record, checkpoint, exec)?;
        if let Some(completion) = self.session.take_native_completion() {
            self.terminal =
                fsl_replay::settle::protocol_analysis::settle_recording_native(completion, None)
                    .0
                    .expect("an admitted native prefix retains its nonproof terminal");
        }
        Ok(events
            .into_iter()
            .map(|event| match event {
                SessionEvent::Row {
                    row,
                    settled,
                    wire_changed,
                } => ProtocolEvent::Row {
                    row,
                    settled,
                    wire_changed,
                },
                SessionEvent::Limit { limit } => ProtocolEvent::Limit { limit },
            })
            .collect())
    }

    /// Where the stream stands before it settles through the finite item: a
    /// retention limit's `incomplete`, or the admitted prefix of a cancelled
    /// stream. No lifecycle is qualified here, so this summary never proves.
    #[implements("FR-895-AC-69", "FR-644-AC-34")]
    #[implements("FR-289-AC-3")]
    pub fn summary(&self) -> ProtocolSummary<'_> {
        if let Some(settled) = &self.settled {
            return ProtocolSummary {
                assessment: settled.recording_settlements.first().map_or_else(
                    || self.session.assessment(),
                    |settlement| settlement.assessment(),
                ),
                terminal: settled
                    .records
                    .first()
                    .expect("a retained finite settlement has its original item"),
                limit: None,
                item: settled.items().first(),
            };
        }
        ProtocolSummary {
            assessment: self.session.assessment(),
            terminal: &self.terminal,
            limit: self.session.limit(),
            item: None,
        }
    }

    /// The recording document of the evidence admitted so far, which the
    /// finite item settles over when the stream ends.
    pub fn recording(&self) -> Vec<u8> {
        self.session.recording()
    }

    /// The summary of a stream that settled through its package run's finite
    /// recording item ([`AdmittedProtocolMonitor::settle`]): that item's
    /// terminal, rows and FR-621 entry, so the stream publishes exactly what
    /// the finite item publishes over the same recording. An item that
    /// settled with no assessment (a decline before execution) keeps the
    /// stream's own rows beside its terminal. `None` when the run holds no item.
    ///
    /// [`AdmittedProtocolMonitor::settle`]: crate::analyze::document::AdmittedProtocolMonitor::settle
    #[implements("FR-644-AC-28", "FR-644-AC-30", "FR-895-AC-64")]
    #[implements("FR-289-AC-3")]
    pub fn settled_summary(
        &mut self,
        settled: crate::analyze::document::SettledRun,
    ) -> Option<ProtocolSummary<'_>> {
        if settled.records.is_empty() {
            return None;
        }
        self.settled = Some(settled);
        Some(self.summary())
    }

    /// Whether a closure record has been admitted.
    pub fn is_closed(&self) -> bool {
        self.session.is_closed()
    }
}
