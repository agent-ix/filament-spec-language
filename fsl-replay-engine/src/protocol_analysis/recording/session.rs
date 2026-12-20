// SPDX-License-Identifier: AGPL-3.0-or-later
//! The carried protocol session (FR-895 "Stream assessment"): the recording of
//! an open-ended stream of observations, assessed after each admitted one by
//! the finite assessment's own rule bodies.

use std::collections::BTreeMap;
use std::sync::Arc;

use filament_exact::{Bounds, StorageLease};
use fsl_eval::context::EvalContext;
use fsl_foundation::WorkflowInstanceKey;
use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use super::{
    assess_with_input, predicate_join_tables, resolve_protocol, JoinTables, RecordingAssessment,
    RecordingObligation, RecordingRefusal, RecordingSelection, RecordingVerdict,
    RequirementMonitor, FORMAT,
};
use crate::protocol_analysis::recording_input::Input as CheckedPackage;
use crate::protocol_analysis::recording_request::RecordingCompensationLimits;
use crate::protocol_analysis::recording_workflow_bindings::RecordingWorkflowBindings;

/// What a session opens with: the selected protocol, the recording header
/// selections and the limits the stream is held to.
pub struct SessionOpen<'s> {
    /// The selected protocol's name.
    pub protocol: &'s str,
    /// The selected execution instance (FR-896).
    pub execution_instance: Option<WorkflowInstanceKey>,
    /// The selected workflow bindings (FR-896).
    pub workflow_bindings: Option<RecordingWorkflowBindings>,
    /// The FSpec FR-059 compensation scope limits.
    pub compensation_limits: RecordingCompensationLimits,
    /// `monitor.retained_positions`: the most observations the session keeps.
    pub retained_positions: u64,
    /// `observation.input_bytes`: the most bytes one observation record has.
    pub observation_input_bytes: u64,
}

/// One record of the stream.
#[derive(Clone, Debug)]
pub enum SessionRecord {
    /// One FSpec FR-737 observation, and the stream index of the send it
    /// correlates with.
    Observation {
        /// The observation.
        observation: Value,
        /// The admitted send this receive correlates with, by stream index.
        correlates: Option<usize>,
    },
    /// The recording's own closure record and its covering lifecycle.
    Closure {
        /// The closure record `{state, premises}`.
        closure: Value,
        /// The covering native prefix, when the recording carries one.
        lifecycle: Option<Value>,
    },
    /// The end of the stream: adds no closure.
    End,
}

/// The limit that settled a session `incomplete`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SessionLimit {
    /// The limit's name, `node count`.
    pub limit: &'static str,
    /// The bound that was reached.
    pub value: u64,
    /// The setting that raises it.
    pub setting: &'static str,
}

/// One change a step made.
#[derive(Clone, Debug)]
pub enum SessionEvent {
    /// A new or changed row. For duplicate effects, replace evidence
    /// by duplicate observation index (the second witness).
    Row {
        /// The FR-895 row.
        row: Box<RecordingObligation>,
        /// Whether the row is final: `violated`, or any row of a closed stream.
        settled: bool,
        /// Whether the serialized FR-644 row also changed.
        wire_changed: bool,
    },
    /// The retention limit settled the session `incomplete`.
    Limit {
        /// The reached limit.
        limit: SessionLimit,
    },
}

/// The carried session. Every step re-runs the whole-document rule bodies over
/// all retained evidence; the cost is O(n) per step and O(n²) for a stream of n
/// observations, bounded by the retention limits.
pub struct ProtocolSession<'s, 'a> {
    input: &'s fsl_eval::simulation::model::ModelCheckInput<'a>,
    selection: SessionSelection<'s, 'a>,
    tables: Option<JoinTables>,
    monitor_requirement: RequirementMonitor,
    retained_positions: u64,
    observation_input_bytes: u64,
    observations: Vec<Value>,
    local_order: BTreeMap<String, Vec<usize>>,
    correlations: Vec<(usize, usize)>,
    closure: Option<Value>,
    lifecycle: Option<Value>,
    published: Vec<RecordingObligation>,
    assessment: Option<SessionAssessment>,
    limit: Option<SessionLimit>,
    completion: Option<super::native::NativeRecordingCompletion<'s, 'a, 's>>,
    /// The route storage the retained native binding holds.
    _binding_storage: Option<StorageLease>,
    /// The route storage the retained native assessment and backend hold.
    assessment_storage: Option<StorageLease>,
}

/// Original admitted stream selection. Its only native constructor is `open_native`.
pub(super) struct NativeSessionBinding<'s, 'a> {
    pub(super) index: fsl_foundation::RequestIndex,
    input: &'s fsl_eval::simulation::model::ModelCheckInput<'a>,
    name: String,
    compensation_limits: RecordingCompensationLimits,
    workflow_bindings: Option<RecordingWorkflowBindings>,
    execution_instance: Option<WorkflowInstanceKey>,
}

enum SessionSelection<'s, 'a> {
    Observed(NativeSessionBinding<'s, 'a>),
    Native(Arc<NativeSessionBinding<'s, 'a>>),
}

enum SessionAssessment {
    Observed(Box<RecordingAssessment>),
    Native(Arc<RecordingAssessment>),
}

impl SessionAssessment {
    fn get(&self) -> &RecordingAssessment {
        match self {
            Self::Observed(assessment) => assessment,
            Self::Native(assessment) => assessment,
        }
    }
}

impl<'s, 'a> SessionSelection<'s, 'a> {
    fn get(&self) -> &NativeSessionBinding<'s, 'a> {
        match self {
            Self::Observed(selection) => selection,
            Self::Native(selection) => selection,
        }
    }
}

/// Reserve, under the original invocation's ledger and the caller's route,
/// the bytes a native session retains, before it retains them.
#[implements("FR-895-AC-58", "FR-621-AC-42")]
fn capture_storage(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    bounds: &Bounds,
    bytes: usize,
) -> Result<StorageLease, RecordingRefusal> {
    let original = input.reference_budget().ok_or_else(|| {
        RecordingRefusal::unavailable("package recording requires original invocation authority")
    })?;
    let original = (Arc::clone(original.0), original.1);
    let locus = filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::AdapterRow(0),
        form: "recording_native_assessment",
    };
    fsl_replay_base::proof_result::native_prefix_refusal::reserve_recording_read(
        &original,
        bounds.cancel(),
        bytes,
        locus,
    )
    .map_err(RecordingRefusal::native_prefix_failure)
}

#[implements("FR-895-AC-58", "FR-621-AC-42")]
fn capture_backend(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    bounds: &Bounds,
) -> Result<(fsl_foundation::BackendId, StorageLease), RecordingRefusal> {
    const BACKEND: &str = "protocol-analysis";
    let lease = capture_storage(input, bounds, BACKEND.len())?;
    let mut value = String::new();
    value.try_reserve_exact(BACKEND.len()).map_err(|_| {
        RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: BACKEND.len(),
                },
            ),
        ))
    })?;
    value.push_str(BACKEND);
    Ok((fsl_foundation::BackendId::new(value), lease))
}

/// One lease for the storage two reservations hold together.
fn joined(mut lease: StorageLease, other: StorageLease) -> Result<StorageLease, RecordingRefusal> {
    lease.merge(other).map_err(|_| {
        RecordingRefusal::fault(
            "recording-session-storage",
            "one route storage holds a native session's retained bytes",
        )
    })?;
    Ok(lease)
}

fn closed_refusal(member: &'static str) -> RecordingRefusal {
    RecordingRefusal::new(
        "invalid-request",
        format!("the stream is closed: no further {member} record is admitted"),
        None,
    )
    .at_recording(format!("/{member}"))
}

/// Observe the caller's route; its stop is carried.
fn route_checkpoint(bounds: &Bounds) -> Result<(), RecordingRefusal> {
    bounds.poll().map_err(|stop| {
        RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Stopped {
            stop,
            locus: None,
        })
    })
}

impl<'s, 'a> ProtocolSession<'s, 'a> {
    /// Open a session over the admitted package's own protocol, under the
    /// caller's route. The source route is never a fallback.
    ///
    /// # Errors
    /// [`RecordingRefusal`] when the input has no original invocation
    /// authority, does not hold the protocol, the empty recording is refused,
    /// or the route stops.
    #[implements("FR-895-AC-64")]
    pub fn open(
        input: &'s fsl_eval::simulation::model::ModelCheckInput<'a>,
        open: SessionOpen<'_>,
        ctx: &mut EvalContext<'_>,
        monitor_requirement: RequirementMonitor,
    ) -> Result<Self, RecordingRefusal> {
        Self::open_with(input, open, ctx, monitor_requirement, false)
    }

    /// Open the fixed native route, retaining the original selection before any step.
    ///
    /// # Errors
    /// Returns the original selection or recording refusal, or the route's stop.
    #[implements("FR-289-AC-3", "FR-895-AC-64")]
    pub fn open_native(
        input: &'s fsl_eval::simulation::model::ModelCheckInput<'a>,
        open: SessionOpen<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, RecordingRefusal> {
        Self::open_with(input, open, ctx, super::monitor_requirement, true)
    }

    #[implements("FR-289-AC-3", "FR-895-AC-64")]
    fn open_with(
        input: &'s fsl_eval::simulation::model::ModelCheckInput<'a>,
        open: SessionOpen<'_>,
        ctx: &mut EvalContext<'_>,
        monitor_requirement: RequirementMonitor,
        native: bool,
    ) -> Result<Self, RecordingRefusal> {
        route_checkpoint(ctx.bounds())?;
        if input.reference_budget().is_none() {
            return Err(RecordingRefusal::unavailable(
                "package recording requires original invocation authority",
            ));
        }
        let package = CheckedPackage::PackageBorrowed(input);
        let protocol = resolve_protocol(&package, open.protocol, ctx)?.ok_or_else(|| {
            RecordingRefusal::new(
                "invalid-value",
                format!(
                    "protocol `{}` is not held by the checked package",
                    open.protocol
                ),
                None,
            )
        })?;
        let tables = predicate_join_tables(&package, &protocol, ctx)?;
        route_checkpoint(ctx.bounds())?;
        let binding_storage = if native {
            Some(capture_storage(
                input,
                ctx.bounds(),
                std::mem::size_of::<NativeSessionBinding<'_, '_>>()
                    + 2 * std::mem::size_of::<usize>(),
            )?)
        } else {
            None
        };
        let selection = NativeSessionBinding {
            index: fsl_foundation::RequestIndex::new(0),
            input,
            name: open.protocol.to_owned(),
            compensation_limits: open.compensation_limits,
            workflow_bindings: open.workflow_bindings,
            execution_instance: open.execution_instance,
        };
        let mut session = Self {
            input,
            selection: if native {
                SessionSelection::Native(Arc::new(selection))
            } else {
                SessionSelection::Observed(selection)
            },
            tables: Some(tables),
            monitor_requirement,
            retained_positions: open.retained_positions,
            observation_input_bytes: open.observation_input_bytes,
            observations: Vec::new(),
            local_order: BTreeMap::new(),
            correlations: Vec::new(),
            closure: None,
            lifecycle: None,
            published: Vec::new(),
            assessment: None,
            limit: None,
            completion: None,
            _binding_storage: binding_storage,
            assessment_storage: None,
        };
        let assessment = session.assess(&session.document(None, None, None), ctx)?;
        let assessment = session.capture(assessment, None, &|| {}, ctx.bounds())?;
        session.assessment = Some(assessment);
        Ok(session)
    }

    /// The assessment of the evidence admitted so far.
    pub fn assessment(&self) -> &RecordingAssessment {
        self.assessment
            .as_ref()
            .expect("a session holds the assessment of its empty recording from open")
            .get()
    }

    /// The limit that settled the session `incomplete`, if one did.
    pub fn limit(&self) -> Option<&SessionLimit> {
        self.limit.as_ref()
    }

    /// Consume the native admitted transition once. Generic sessions never issue one.
    pub fn take_native_completion(
        &mut self,
    ) -> Option<super::native::NativeRecordingCompletion<'s, 'a, 's>> {
        self.completion.take()
    }

    #[implements("FR-289-AC-3", "FR-895-AC-58")]
    fn capture(
        &mut self,
        assessment: RecordingAssessment,
        limit: Option<SessionLimit>,
        checkpoint: &dyn Fn(),
        bounds: &Bounds,
    ) -> Result<SessionAssessment, RecordingRefusal> {
        let SessionSelection::Native(binding) = &self.selection else {
            checkpoint();
            route_checkpoint(bounds)?;
            return Ok(SessionAssessment::Observed(Box::new(assessment)));
        };
        let storage = capture_storage(
            binding.input,
            bounds,
            std::mem::size_of::<RecordingAssessment>() + 2 * std::mem::size_of::<usize>(),
        )?;
        let (backend, backend_storage) = capture_backend(binding.input, bounds)?;
        let storage = joined(storage, backend_storage)?;
        let assessment = Arc::new(assessment);
        checkpoint();
        route_checkpoint(bounds)?;
        self.completion = Some(super::native::NativeRecordingCompletion::stream(
            Arc::clone(binding),
            Arc::clone(&assessment),
            limit,
            backend,
        ));
        // The retained assessment replaces the previous one, and so does its storage.
        self.assessment_storage = Some(storage);
        Ok(SessionAssessment::Native(assessment))
    }

    /// The FSpec FR-737 recording document of the evidence admitted so far:
    /// the bytes the finite recording item reads for the same evidence.
    pub fn recording(&self) -> Vec<u8> {
        self.document(None, None, None).to_string().into_bytes()
    }

    /// Whether a closure record has been admitted.
    pub fn is_closed(&self) -> bool {
        self.closure.is_some()
    }

    /// Take one record. A refused record leaves the state as it was.
    ///
    /// # Errors
    /// [`RecordingRefusal`] when the record is refused or the caller's route
    /// stopped.
    #[implements(
        "FR-895-AC-64",
        "FR-895-AC-65",
        "FR-895-AC-66",
        "FR-895-AC-68",
        "FR-895-AC-69"
    )]
    pub fn step(
        &mut self,
        record: SessionRecord,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<SessionEvent>, RecordingRefusal> {
        self.step_with_checkpoint(record, &|| {}, ctx)
    }

    /// Take a record, sampling the caller's clock before publishing its prefix.
    pub fn step_with_checkpoint(
        &mut self,
        record: SessionRecord,
        checkpoint: &dyn Fn(),
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<SessionEvent>, RecordingRefusal> {
        route_checkpoint(ctx.bounds())?;
        // FR-895-AC-69: a settled stream absorbs every later record unchanged.
        if self.limit.is_some() {
            return Ok(Vec::new());
        }
        match record {
            SessionRecord::Observation {
                observation,
                correlates,
            } => self.observe(observation, correlates, checkpoint, ctx),
            SessionRecord::Closure { closure, lifecycle } => {
                self.close(closure, lifecycle, checkpoint, ctx)
            }
            SessionRecord::End => Ok(Vec::new()),
        }
    }

    #[implements(
        "FR-289-AC-3",
        "FR-895-AC-58",
        "FR-895-AC-65",
        "FR-895-AC-68",
        "FR-895-AC-69"
    )]
    fn observe(
        &mut self,
        observation: Value,
        correlates: Option<usize>,
        checkpoint: &dyn Fn(),
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<SessionEvent>, RecordingRefusal> {
        if self.closure.is_some() {
            return Err(closed_refusal("observation"));
        }
        if self.limit.is_some() {
            return Ok(Vec::new());
        }
        let bytes = observation.to_string().len() as u64;
        if bytes > self.observation_input_bytes {
            return Err(RecordingRefusal::limit(
                "observation-input-bytes",
                format!(
                    "the observation record has {bytes} bytes, over the bound {} of observation.input_bytes",
                    self.observation_input_bytes
                ),
            ));
        }
        let next = self.observations.len();
        if next as u64 >= self.retained_positions {
            if let SessionSelection::Native(binding) = &self.selection {
                let (backend, backend_storage) = capture_backend(binding.input, ctx.bounds())?;
                let Some(SessionAssessment::Native(assessment)) = self.assessment.as_ref() else {
                    unreachable!("a native session retains its actual shared assessment")
                };
                checkpoint();
                route_checkpoint(ctx.bounds())?;
                let storage = match self.assessment_storage.take() {
                    Some(storage) => joined(storage, backend_storage)?,
                    None => backend_storage,
                };
                self.assessment_storage = Some(storage);
                self.completion = Some(super::native::NativeRecordingCompletion::stream(
                    Arc::clone(binding),
                    Arc::clone(assessment),
                    Some(SessionLimit {
                        limit: "node count",
                        value: self.retained_positions,
                        setting: "monitor.retained_positions",
                    }),
                    backend,
                ));
            } else {
                checkpoint();
                route_checkpoint(ctx.bounds())?;
            }
            self.limit = Some(SessionLimit {
                limit: "node count",
                value: self.retained_positions,
                setting: "monitor.retained_positions",
            });
            return Ok(vec![SessionEvent::Limit {
                limit: SessionLimit {
                    limit: "node count",
                    value: self.retained_positions,
                    setting: "monitor.retained_positions",
                },
            }]);
        }
        if let Some(send) = correlates {
            if send >= next {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    format!(
                        "correlates {send} names an observation not yet admitted (the next index is {next})"
                    ),
                    Some(next),
                )
                .at_recording("/correlates"));
            }
        }
        let Some(role) = observation["role"].as_str().map(str::to_owned) else {
            return Err(RecordingRefusal::new(
                "missing-member",
                "an observation names its role",
                Some(next),
            )
            .at_recording("/observation/role"));
        };
        let document = self.document(Some((&observation, &role, correlates)), None, None);
        let assessment = self.assess(&document, ctx)?;
        let assessment = self.capture(assessment, None, checkpoint, ctx.bounds())?;
        self.observations.push(observation);
        self.local_order.entry(role).or_default().push(next);
        if let Some(send) = correlates {
            self.correlations.push((send, next));
        }
        Ok(self.publish(assessment))
    }

    #[implements("FR-289-AC-3", "FR-895-AC-58", "FR-895-AC-68")]
    fn close(
        &mut self,
        closure: Value,
        lifecycle: Option<Value>,
        checkpoint: &dyn Fn(),
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<SessionEvent>, RecordingRefusal> {
        if self.closure.is_some() {
            return Err(closed_refusal("closure"));
        }
        let document = self.document(None, Some(&closure), lifecycle.as_ref());
        let assessment = self.assess(&document, ctx)?;
        let assessment = self.capture(assessment, None, checkpoint, ctx.bounds())?;
        self.closure = Some(closure);
        self.lifecycle = lifecycle;
        Ok(self.publish(assessment))
    }

    /// The recording document of the evidence admitted so far, with the
    /// candidate observation or closure appended.
    fn document(
        &self,
        candidate: Option<(&Value, &str, Option<usize>)>,
        closure: Option<&Value>,
        lifecycle: Option<&Value>,
    ) -> Value {
        let mut observations = self.observations.clone();
        let mut local_order = self.local_order.clone();
        let mut correlations = self.correlations.clone();
        if let Some((observation, role, correlates)) = candidate {
            let at = observations.len();
            observations.push(observation.clone());
            local_order.entry(role.to_owned()).or_default().push(at);
            if let Some(send) = correlates {
                correlations.push((send, at));
            }
        }
        let closure = closure
            .or(self.closure.as_ref())
            .cloned()
            .unwrap_or_else(|| json!({"state": "open", "premises": []}));
        let lifecycle = lifecycle.or(self.lifecycle.as_ref());
        let mut document = json!({
            "format": FORMAT,
            "protocol": self.selection.get().name,
            "observations": observations,
            "local_order": local_order,
            "correlations": correlations
                .iter()
                .map(|(send, receive)| json!({"send": send, "receive": receive}))
                .collect::<Vec<_>>(),
            "closure": closure,
        });
        if let Some(instance) = &self.selection.get().execution_instance {
            document["execution_instance"] = serde_json::to_value(instance).unwrap_or(Value::Null);
        }
        if let Some(lifecycle) = lifecycle {
            document["lifecycle"] = lifecycle.clone();
        }
        document
    }

    fn assess(
        &self,
        document: &Value,
        ctx: &mut EvalContext<'_>,
    ) -> Result<RecordingAssessment, RecordingRefusal> {
        let selection = RecordingSelection {
            monitor_requirement: self.monitor_requirement,
            population: None,
            capacities: &[],
            compensation_limits: &self.selection.get().compensation_limits,
            execution_instance: self.selection.get().execution_instance.as_ref(),
            workflow_bindings: self.selection.get().workflow_bindings.as_ref(),
        };
        assess_with_input(
            &CheckedPackage::PackageBorrowed(self.input),
            Some(&self.selection.get().name),
            document.to_string().as_bytes(),
            selection,
            self.tables.as_ref(),
            None,
            ctx,
        )
    }

    /// Take `assessment` as the session's and report the rows it changed.
    #[implements("FR-895-AC-66", "FR-895-AC-71")]
    #[implements("FR-644-AC-27")]
    fn publish(&mut self, assessment: SessionAssessment) -> Vec<SessionEvent> {
        let closed = self.closure.is_some();
        let events = assessment
            .get()
            .obligations
            .iter()
            .filter_map(|row| {
                let duplicate = row.duplicate_observation();
                let before = self.published.iter().find(|before| match duplicate {
                    Some(index) => before.duplicate_observation() == Some(index),
                    None => before.publication_key == row.publication_key,
                });
                let wire_changed = before.is_none_or(|before| {
                    before.verdict != row.verdict
                        || before.cause != row.cause
                        || (duplicate.is_some() && before.witness != row.witness)
                });
                // The duplicate's rank belongs to the typed publication key.
                // The wire row contains only the ordered witness indices.
                let moved =
                    before.is_some_and(|before| before.publication_key != row.publication_key);
                (wire_changed || moved).then(|| SessionEvent::Row {
                    row: Box::new(row.clone()),
                    settled: closed || row.verdict == RecordingVerdict::Violated,
                    wire_changed,
                })
            })
            .collect();
        self.published.clone_from(&assessment.get().obligations);
        self.assessment = Some(assessment);
        events
    }
}
