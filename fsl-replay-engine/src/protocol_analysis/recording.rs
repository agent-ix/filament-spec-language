// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-895: read and assess a deployed protocol recording against a checked
//! protocol. Recording deviations are verdicts; only failures to correspond
//! to the declared protocol are refusals.

#![expect(
    clippy::result_large_err,
    reason = "FR-895-AC-57 requires allocation-free latched refusals from fsl_engine_protocol::protocol_analysis::recording: actual RecordingRefusal/PrefixRefusal are 272/288 bytes; historical candidate minima with retained pointer/position/output are 160/176, native PrefixBudget 96. Different large-error origins require separate justification."
)]

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::obligation_order::{Occurrence, PublicationKey, Subject};
use super::recording_input::{
    Body, Input as CheckedPackage, Ordering, Protocol as CheckedProtocol, Requirement,
};
use super::recording_request::{
    ActivatedRoleMember, ActivatedRolePopulation, RecordingCompensationLimits,
};
use super::{native_prefix, recording_workflow_bindings::RecordingWorkflowBindings};
use filament_canonical::FixedShape;
use filament_checked::model::protocol::{
    CheckedControl, CheckedJoinPolicy, CheckedOutstanding, EdgeKind, ProtocolNodeId,
};
use filament_eval::FamilyOutcome;
use filament_exact::{Cancel, FieldValue, Integer, Outcome, Value, ValueType};
use fsl_foundation::exec::Exec;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use filament_semantic_value::protocol::ChannelDelivery;
use fsl_foundation::walk::{fold, Entered, Flow, Fold, Kids};
use fsl_foundation::WorkflowInstanceKey;
use fsl_replay_base::outcome::attempt_outcome::ConformanceAttemptOutcomeOutput;
use fsl_replay_base::outcome::recording_vocabulary::RecordingConformanceOutput;
use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal;
use fsl_semantics::model::{key::PopulationKey, object_environment::ObjectEnvironment};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

mod result_read;
pub use result_read::read_original_entry as read_original_result_entry;
mod causal_prefix;
mod effects;
use causal_prefix::causal_prefix_order_core;
pub use causal_prefix::recording_counterexample_retained_funded;
use causal_prefix::{causal_prefix_order_admitted, causal_storage, recording_prefix_bytes_funded};
use causal_prefix::{charge_comparison, compared_units, key_units, observation_units};
use causal_prefix::{offered_units, pair_units, value_bytes};
mod inputs;
mod requirements;
pub use requirements::monitor_requirement;
mod native;
mod refutation;
pub use inputs::{
    published_accounting, NativeSubject, RecordingSelection, RequirementMonitor, RequirementRoute,
    RequirementRun, RequirementVerdict,
};
use inputs::{RecordingCharges, RequirementEnv};
pub use native::{
    assess_recording_native, NativeRecordingCompletion, NativeRecordingRequest,
    NativeRecordingSystem,
};
mod lifecycle;
mod session;
pub use lifecycle::AdmittedRecording;
pub use lifecycle::RecordingNativeFacts;
pub use session::{ProtocolSession, SessionEvent, SessionLimit, SessionOpen, SessionRecord};

/// Required native admission operations selected by the original subject's caller.
pub struct NativeRecordingOperations<M: fsl_eval::simulation::protocol::MemoryModel> {
    /// Charge the original subject's work or storage at the existing call point.
    pub charge: fn(
        NativeSubject<'_, '_, M>,
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), NativeProtocolPrefixRefusal>,
    /// Admit ownership of the same JSON value before it is retained.
    pub json_ownership:
        fn(NativeSubject<'_, '_, M>, &serde_json::Value) -> Result<(), NativeProtocolPrefixRefusal>,
    /// Project an original workflow instance through its native identity owner.
    pub project_workflow_instance: NativeRecordingProjection<M, WorkflowInstanceKey>,
    /// Project an original role instance through the native fixed-shape owner.
    pub project_role_instance: NativeRecordingProjection<M, RecordingRoleInstance>,
    /// Project an original occurrence ordinal through the native fixed-shape owner.
    pub project_occurrence_ordinal: NativeRecordingProjection<M, u64>,
    /// Project closure premises through the native fixed-shape owner.
    pub project_premises: NativeRecordingProjection<M, [RecordingPremise]>,
    /// Project a compact observation index through the native fixed-shape owner.
    pub project_compact_index: NativeRecordingProjection<M, usize>,
}

/// A borrowed, funded projection for one concrete recording value type.
pub type NativeRecordingProjection<M, T> =
    fn(NativeSubject<'_, '_, M>, &T) -> Result<serde_json::Value, NativeProtocolPrefixRefusal>;

/// Required admission for raw recording reads that retain their original ledger.
pub type RecordingReadCharge = fn(
    &fsl_eval::simulation::model::ReferenceBudget,
    &filament_exact::Cancel,
    filament_contract_model::NativeJoinChargeKind,
    u128,
    filament_contract_model::NativeJoinLocus,
) -> Result<(), NativeProtocolPrefixRefusal>;

/// The kept indices, deciding position, checked node, separating witness and
/// witness JSON of one prepared recording counterexample.
pub type RecordingCounterexampleOwner = Arc<(
    Vec<usize>,
    Option<usize>,
    filament_exact::NodeKey,
    fsl_replay_base::result::SeparatingWitnessRecord,
    serde_json::Value,
)>;

/// The existing native cut and original owner retained once for publication.
#[derive(Debug)]
pub struct CheckedRecordingCounterexample {
    bytes: Vec<u8>,
    owner: RecordingCounterexampleOwner,
}

impl CheckedRecordingCounterexample {
    /// The actual native candidate bytes, without re-encoding the cut.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    /// The actual retained candidate, position, checked node, witness and semantic cut.
    pub fn owner(&self) -> &RecordingCounterexampleOwner {
        &self.owner
    }
}

/// Observations of one consumed native execution. These data cannot mint another terminal.
pub type RecordingObservations = (
    Arc<RecordingAssessment>,
    Option<Vec<Arc<RecordingAssessment>>>,
    Option<Arc<CheckedRecordingCounterexample>>,
);

/// The settled native assessment, and its raw prefixes unless preparation refused.
type SettledAndPrefixes = (
    Arc<RecordingAssessment>,
    Option<Vec<Arc<RecordingAssessment>>>,
);

/// An assessment with the admitted recording and checked protocol it was read with.
type RetainedAssessment<'a> = (
    RecordingAssessment,
    lifecycle::AdmittedRecording,
    CheckedProtocol<'a>,
);

const FORMAT: &str = fsl_foundation::wire_format::WireFormat::ProtocolRecording.as_str();

/// A verdict for one protocol obligation in a recorded execution.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum RecordingVerdict {
    /// The recording contains evidence that the obligation holds.
    Satisfied,
    /// The recording contains evidence that the obligation was violated.
    Violated,
    /// The recording does not decide the obligation.
    Pending,
}

/// A violated recording obligation and the observations that witness it.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, FixedShape)]
#[serde(rename_all = "kebab-case")]
pub enum RecordingCause {
    /// The observed action is not enabled by the protocol history.
    Unexpected,
    /// A required observation is absent from a closed recording.
    Missing,
    /// A required causal predecessor follows its target.
    Misordered,
    /// A protocol action or effect is repeated beyond its allowed identity.
    Duplicated,
    /// A receive is correlated with a different send than the protocol permits.
    WronglyCorrelated,
}

/// The identity of one obligation assessed from a recording.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, FixedShape)]
pub struct RecordingObligationId {
    /// The kind of protocol obligation.
    pub kind: String,
    /// The qualified protocol node when the obligation belongs to a node.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub node: Option<String>,
    /// The protocol instance when the obligation is instance-scoped.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub instance: Option<WorkflowInstanceKey>,
    /// The replicated role member when this is a fan-out control obligation.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub role_instance: Option<RecordingRoleInstance>,
}

/// The result for one obligation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordingObligation {
    /// The stable domain key used to order and identify this obligation.
    pub publication_key: PublicationKey,
    /// The obligation being decided.
    pub obligation: RecordingObligationId,
    /// Its verdict.
    pub verdict: RecordingVerdict,
    /// Why the obligation was violated, when it was violated.
    pub cause: Option<RecordingCause>,
    /// Observation indices that witness the verdict.
    pub witness: Vec<usize>,
    /// Distinct admitted compensation attempts, present only on compensation rows.
    pub attempt_outcomes: Option<Vec<ConformanceAttemptOutcomeOutput>>,
    /// FR-059 compensation violations in their wire-defined order.
    pub violations: Vec<String>,
    /// FR-059 inputs that may still arrive on an open recording.
    pub awaiting: Vec<String>,
}

impl RecordingObligation {
    #[implements("FR-990-AC-21", "FR-895-AC-61")]
    fn deciding_position(&self) -> Option<usize> {
        self.duplicate_observation()
            .or_else(|| self.witness.first().copied())
    }

    /// Stable stream identity of a duplicate effect. A later row for this
    /// observation replaces its evidence even when the first witness changes.
    #[implements("FR-895-AC-66", "FR-895-AC-71")]
    pub fn duplicate_observation(&self) -> Option<usize> {
        match self.publication_key.occurrence {
            Occurrence::DuplicateEffect { duplicate, .. } => Some(duplicate),
            _ => None,
        }
    }

    /// Return witnesses when required by the obligation kind or when nonempty.
    #[implements("FR-990-AC-16")]
    #[implements("FR-990-AC-21")]
    pub fn witness_output(&self) -> Option<&[usize]> {
        let required = matches!(
            self.obligation.kind.as_str(),
            "channel-premise" | "window" | "compensation" | "duplicate-effect"
        );
        (required || !self.witness.is_empty()).then_some(self.witness.as_slice())
    }
}

impl Serialize for RecordingObligation {
    #[implements("FR-990-AC-16")]
    #[implements("FR-990-AC-17")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;

        let witness = self.witness_output();
        let fields = 2
            + usize::from(self.cause.is_some())
            + usize::from(witness.is_some())
            + usize::from(self.attempt_outcomes.is_some())
            + usize::from(!self.violations.is_empty())
            + usize::from(!self.awaiting.is_empty());
        let mut row = serializer.serialize_struct("RecordingObligation", fields)?;
        row.serialize_field("obligation", &self.obligation)?;
        row.serialize_field("verdict", &self.verdict)?;
        if let Some(cause) = &self.cause {
            row.serialize_field("cause", cause)?;
        }
        if let Some(witness) = witness {
            row.serialize_field("witness", witness)?;
        }
        if let Some(attempt_outcomes) = &self.attempt_outcomes {
            row.serialize_field("attempt_outcomes", attempt_outcomes)?;
        }
        if !self.violations.is_empty() {
            row.serialize_field("violations", &self.violations)?;
        }
        if !self.awaiting.is_empty() {
            row.serialize_field("awaiting", &self.awaiting)?;
        }
        row.end()
    }
}

/// The closure facts copied from the recording.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RecordingClosure {
    /// The recorder's stated closure state.
    pub state: String,
    /// The recorder's stated premise identities.
    pub premises: Vec<RecordingPremise>,
    /// The source of this closure record.
    pub producer: &'static str,
}

/// A premise asserted by the recording's closure record.
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize, FixedShape)]
#[serde(deny_unknown_fields)]
pub struct RecordingPremise {
    /// The premise kind, such as `execution` or `branch`.
    pub kind: RecordingPremiseKind,
    /// The protocol instance key, absent when the protocol has no `on each`.
    #[serde(
        default,
        deserialize_with = "present_workflow_key",
        skip_serializing_if = "Option::is_none"
    )]
    pub instance: Option<WorkflowInstanceKey>,
    /// The checked protocol node that closes this premise.
    pub node: String,
    /// The replicated role member, present on a fan-out branch premise.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub role_instance: Option<RecordingRoleInstance>,
}

/// The closed kinds of FR-990 closure premise.
#[derive(
    Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize, FixedShape,
)]
#[serde(rename_all = "snake_case")]
pub enum RecordingPremiseKind {
    /// One protocol instance's finish terminal.
    Execution,
    /// One case, parallel branch or fan-out member.
    Branch,
    /// One registered compensation workflow.
    Workflow,
}

/// A replicated-role member reference used by an FR-990 branch premise.
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize, FixedShape)]
#[serde(deny_unknown_fields)]
pub struct RecordingRoleInstance {
    /// The reference authority.
    pub authority: String,
    /// The reference identity.
    pub identity: String,
}

/// The global result computed from the obligation verdicts and closure.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RecordingGlobalResult {
    /// `proved`, `refuted`, or `inconclusive`.
    pub label: String,
    /// The basis of the result.
    pub basis: String,
    /// Whether every obligation and closure premise was decided successfully.
    pub complete: bool,
    /// The cause for an inconclusive result.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cause: Option<String>,
}

/// An owned assessment of a protocol recording.
/// Its observations do not expose a replacement native decision.
///
/// ```compile_fail,E0616
/// use fsl_replay_engine::protocol_analysis::recording::RecordingAssessment;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn relabel(assessment: &mut RecordingAssessment) {
///     assessment.global.label = "refuted".into();
/// }
/// ```
///
/// ```compile_fail,E0599
/// use fsl_replay_engine::protocol_analysis::recording::{
///     RecordingAssessment, RecordingClosure, RecordingGlobalResult,
/// };
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn synthetic(closure: RecordingClosure, global: RecordingGlobalResult) {
///     let _ = RecordingAssessment::from_test_parts(vec![], closure, vec![], global, None);
/// }
/// ```
///
/// ```
/// use fsl_replay_engine::protocol_analysis::recording::RecordingAssessment;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn read(assessment: &RecordingAssessment) {
///     let _ = (assessment.obligations(), assessment.closure(), assessment.facts());
///     let _ = (assessment.global(), assessment.trace_position());
/// }
/// ```
#[derive(Clone, Debug, Serialize)]
pub struct RecordingAssessment {
    /// One result per obligation represented by this recording assessment.
    obligations: Vec<RecordingObligation>,
    /// The closure record copied from the recording.
    closure: RecordingClosure,
    /// Attempt, recovery and duplicate-effect facts retained from the run.
    facts: Vec<RecordingFact>,
    /// The raw arithmetic result from obligation rows and closure. Native proof
    /// publication additionally requires this assessment's original coverage facts.
    global: RecordingGlobalResult,
    /// The observation index of the first violating observation, if any.
    #[serde(skip_serializing_if = "Option::is_none")]
    trace_position: Option<usize>,
    #[serde(skip)]
    pub(super) decisive_obligation: Option<usize>,
    #[serde(skip)]
    pub(super) closure_scope_complete: bool,
    #[serde(skip)]
    pub(super) decisive_finish_absence: bool,
    /// Original admission and native coverage; wire output cannot supply or replace it.
    #[serde(skip)]
    native: Option<std::sync::Arc<RecordingNativeFacts>>,
    #[serde(skip)]
    safe_output: Option<std::sync::Arc<RecordingConformanceOutput>>,
    #[serde(skip)]
    checked_counterexample: std::sync::OnceLock<Arc<CheckedRecordingCounterexample>>,
}

impl RecordingAssessment {
    /// Constructs an observation-only folding fixture inside its owner.
    #[cfg(test)]
    fn from_test_parts(
        obligations: Vec<RecordingObligation>,
        closure: RecordingClosure,
        facts: Vec<RecordingFact>,
        global: RecordingGlobalResult,
        trace_position: Option<usize>,
    ) -> Self {
        Self {
            obligations,
            closure,
            facts,
            global,
            trace_position,
            decisive_obligation: None,
            closure_scope_complete: false,
            decisive_finish_absence: false,
            native: None,
            safe_output: None,
            checked_counterexample: std::sync::OnceLock::new(),
        }
    }

    /// Borrow the original ordered obligation observations.
    pub fn obligations(&self) -> &[RecordingObligation] {
        &self.obligations
    }

    /// Observations of the issuer's checked native cut; no settlement accepts these data.
    pub fn checked_counterexample(&self) -> Option<&CheckedRecordingCounterexample> {
        self.checked_counterexample.get().map(Arc::as_ref)
    }

    /// Borrow the original recording closure observations.
    pub fn closure(&self) -> &RecordingClosure {
        &self.closure
    }

    /// Borrow the recorded attempt and recovery observations.
    pub fn facts(&self) -> &[RecordingFact] {
        &self.facts
    }

    /// Borrow the computed global observation without relabelling it.
    pub fn global(&self) -> &RecordingGlobalResult {
        &self.global
    }

    /// The original first violating observation, when present.
    pub fn trace_position(&self) -> Option<usize> {
        self.trace_position
    }

    /// Return the retained decisive obligation, when its index is present.
    pub fn decisive_obligation(&self) -> Option<&RecordingObligation> {
        self.decisive_obligation
            .and_then(|index| self.obligations.get(index))
    }

    /// Original raw-rule eligibility, retained before publication or wire output.
    #[implements("FR-991-AC-4")]
    pub fn absence_is_eligible(&self) -> bool {
        self.trace_position.is_none()
            && self.closure.state == "closed"
            && self.decisive_obligation().is_some_and(|row| {
                row.verdict == RecordingVerdict::Violated
                    && row.cause == Some(RecordingCause::Missing)
                    && row.witness.is_empty()
            })
            && (!self.decisive_finish_absence || self.closure_scope_complete)
    }

    /// Original operation facts retained before serialization, absent for raw-only direct calls.
    pub fn native_facts(&self) -> Option<&RecordingNativeFacts> {
        self.native.as_deref()
    }
    /// Borrow the retained safe conformance output, when available.
    pub fn safe_output(&self) -> Option<&std::sync::Arc<RecordingConformanceOutput>> {
        self.safe_output.as_ref()
    }
}

/// A fact reported alongside the per-obligation assessment.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum RecordingFact {
    /// One observed operation or compensation attempt and its reported outcome.
    AttemptOutcome {
        /// The attempt's runtime identity.
        attempt: serde_json::Value,
        /// The registration when this is a compensation attempt.
        #[serde(skip_serializing_if = "Option::is_none")]
        registration: Option<serde_json::Value>,
        /// The predecessor attempt for a retry, when reported.
        #[serde(skip_serializing_if = "Option::is_none")]
        retry_of: Option<serde_json::Value>,
        /// The reported attempt outcome.
        outcome: String,
        /// The source observation index.
        observation: usize,
    },
    /// One recovery outcome associated with a registration.
    Recovery {
        /// The registration's runtime identity.
        registration: serde_json::Value,
        /// The reported recovery outcome.
        outcome: String,
        /// The source observation index.
        observation: usize,
    },
    /// Two distinct business-effect keys bound to one effect occurrence.
    DuplicateBusinessEffect {
        /// The registration created by the effect, when one exists.
        #[serde(skip_serializing_if = "Option::is_none")]
        registration: Option<serde_json::Value>,
        /// The shared effect occurrence identity.
        occurrence: RecordingEffectOccurrence,
        /// The first and newly observed business-effect keys.
        business_effect_keys: Vec<serde_json::Value>,
        /// Original observation indices in the same order as the keys.
        observations: Vec<usize>,
        /// FR-236's aggregate fact value.
        value: String,
    },
    /// One complete observation key repeated with equal binding facts.
    ReplayedObservation {
        /// The kind of runtime subject that was replayed.
        subject_kind: String,
        /// The repeated business-effect identity.
        identity: serde_json::Value,
        /// The occurrence the subject is bound to.
        occurrence: RecordingEffectOccurrence,
        /// How many equal observations were retained as one subject.
        observations: usize,
    },
    /// Two distinct deliveries of one protocol message were received.
    DuplicateDelivery {
        /// The channel that carries the message.
        channel: String,
        /// The exact message identity.
        message: serde_json::Value,
        /// The distinct delivery identities observed for this message.
        delivery_keys: Vec<serde_json::Value>,
        /// FR-236's aggregate fact value.
        value: String,
    },
}

/// The FR-894 identity of an effect occurrence in a recording.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RecordingEffectOccurrence {
    /// The protocol instance that established this effect.
    pub instance: WorkflowInstanceKey,
    /// The qualified effect node.
    pub node: String,
    /// The thread path at the effect occurrence.
    pub path: serde_json::Value,
    /// The occurrence ordinal of this effect node on the path.
    pub ordinal: u64,
}

/// Why a recording could not be read against the checked protocol.
#[derive(Clone, Debug)]
pub struct RecordingRefusal {
    cause: &'static str,
    detail: Cow<'static, str>,
    position: Option<usize>,
    kind: RefusalKind,
    header_admitted: bool,
    limit: Option<(fsl_replay_base::result::terminal_data::ModelCheckLimit, u64)>,
    pointer: Option<String>,
    native: Option<RecordingNativeFailure>,
    native_catalog: Option<CatalogCode>,
    safe_output: Option<Arc<RecordingConformanceOutput>>,
}

impl PartialEq for RecordingRefusal {
    fn eq(&self, other: &Self) -> bool {
        self.cause == other.cause
            && self.detail == other.detail
            && self.position == other.position
            && self.kind == other.kind
            && self.header_admitted == other.header_admitted
            && self.limit == other.limit
            && self.pointer == other.pointer
            && self.native == other.native
            && self.native_catalog == other.native_catalog
            && match (&self.safe_output, &other.safe_output) {
                (None, None) => true,
                (Some(left), Some(right)) => Arc::ptr_eq(left, right),
                _ => false,
            }
    }
}

impl Eq for RecordingRefusal {}

/// Test-only adapter for observing protocol recording allowance behavior.
///
/// This hides the ledger implementation from recording behavior tests so
/// migrations can replace its backend without changing their assertions.
#[cfg(any(test, feature = "test-support"))]
#[doc(hidden)]
#[derive(Clone, Debug)]
pub struct RecordingAllowanceProbe {
    budget: Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
}

/// A stable test observation of one recording allowance.
#[cfg(any(test, feature = "test-support"))]
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RecordingAllowanceSnapshot {
    /// Configured work ceiling.
    pub work_bound: u64,
    /// Configured storage ceiling.
    pub storage_bound: u64,
    /// Admitted work total.
    pub work_consumed: u64,
    /// Admitted storage total.
    pub storage_consumed: u64,
    /// Remaining work allowance.
    pub work_remaining: u64,
    /// Remaining storage allowance.
    pub storage_remaining: u64,
    /// First unpaid charge, if one was refused.
    pub first_denial: Option<filament_contract_model::NativeJoinDeniedCharge>,
    /// Locus associated with the first unpaid charge.
    pub first_denial_locus: Option<filament_contract_model::NativeJoinLocus>,
}

#[cfg(any(test, feature = "test-support"))]
impl RecordingAllowanceProbe {
    /// Create a finite test allowance with the supplied I2 bounds.
    #[must_use]
    pub fn new(work_bound: u64, storage_bound: u64) -> Self {
        Self {
            budget: Arc::new(std::sync::Mutex::new(
                filament_contract_model::NativeJoinBudget::new(work_bound, storage_bound),
            )),
        }
    }

    /// Attach this allowance to an admitted package input for the real
    /// recording entrypoint.
    #[must_use]
    pub fn attach<'a>(
        &self,
        input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    ) -> fsl_eval::simulation::model::ModelCheckInput<'a> {
        input.with_reference_budget(
            Arc::clone(&self.budget),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
    }

    /// Admit only the package metadata charge through the production metadata
    /// path, for exact-bound test observations.
    ///
    /// # Errors
    /// Returns the production metadata refusal unchanged.
    pub fn admit_metadata(
        &self,
        input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
        name: &str,
    ) -> Result<(), RecordingRefusal> {
        let input = self.attach(input.clone());
        let form = input.evaluator.package_protocol(name).ok_or_else(|| {
            RecordingRefusal::fault(
                "recording-package-original-budget",
                "metadata test input has no admitted protocol form",
            )
        })?;
        super::recording_input::admit_package_metadata(&input, &form)
    }

    /// Charge the same raw recording allowance used by recording callbacks.
    ///
    /// # Errors
    /// Returns the unchanged typed recording refusal when the charge is
    /// denied or the test allowance is unavailable.
    pub fn charge(
        &self,
        kind: filament_contract_model::NativeJoinChargeKind,
        amount: u128,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<(), RecordingRefusal> {
        let mut budget = self.budget.lock().map_err(|_| {
            RecordingRefusal::static_fault(
                "recording-package-original-budget",
                "original native-join allowance is unavailable",
            )
        })?;
        super::recording_input::raw_budget_charge(&mut budget, kind, amount, locus)
    }

    /// Poison the original allowance mutex used by the charge path.
    pub fn poison(&self) {
        let budget = Arc::clone(&self.budget);
        let poisoned = std::thread::spawn(move || {
            let _guard = budget.lock().expect("test allowance starts unpoisoned");
            panic!("poison the original recording allowance");
        })
        .join();
        assert!(poisoned.is_err() && self.budget.is_poisoned());
    }

    /// Observe the allowance through a backend-independent test structure.
    #[must_use]
    pub fn snapshot(&self) -> RecordingAllowanceSnapshot {
        let budget = self
            .budget
            .lock()
            .expect("test recording allowance remains available");
        let consumed = budget.consumed();
        let work_bound = budget.work_limit();
        let storage_bound = budget.storage_limit();
        RecordingAllowanceSnapshot {
            work_bound,
            storage_bound,
            work_consumed: consumed.work,
            storage_consumed: consumed.storage,
            work_remaining: work_bound - consumed.work,
            storage_remaining: storage_bound - consumed.storage,
            first_denial: budget.first_unpaid(),
            first_denial_locus: budget.first_unpaid_locus(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum RecordingNativeFailure {
    Join(fsl_package_base::NativeJoinFailure),
    Prefix(NativeProtocolPrefixRefusal),
    ClauseLimit(fsl_foundation::diagnostic::LimitExceeded),
}

impl std::fmt::Display for RecordingRefusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {}", self.code(), self.detail)
    }
}

impl std::error::Error for RecordingRefusal {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self.native.as_ref() {
            Some(RecordingNativeFailure::Join(error)) => Some(error),
            Some(RecordingNativeFailure::Prefix(error)) => Some(error),
            Some(RecordingNativeFailure::ClauseLimit(_)) | None => None,
        }
    }
}

/// Who a [`RecordingRefusal`] blames.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RefusalKind {
    /// The recording: `invalid_runtime_input`.
    Recording,
    /// The separately selected invocation: `invalid-request` disposition.
    Selection,
    /// Lifecycle evidence, after ordinary raw recording admission succeeds.
    LifecycleRecording,
    /// Selected lifecycle relationships, after raw recording admission succeeds.
    LifecycleSelection,
    /// Original invocation authority is unavailable to a direct caller.
    Unavailable,
    /// An original typed native stop whose catalog is retained from its owner.
    Native,
    /// A bound of the assessment: `stage_limit_exceeded`.
    Limit,
    /// The evaluator, which broke an invariant: `runtime_invariant`.
    Fault,
}

impl RecordingRefusal {
    /// Move the funded raw output with a later preparation failure.
    /// This grants neither native coverage nor a factory invocation.
    #[implements("FR-895-AC-58")]
    pub fn with_safe_output(mut self, output: Arc<RecordingConformanceOutput>) -> Self {
        self.safe_output = Some(output);
        self
    }

    #[implements("FR-895-AC-58")]
    fn take_safe_output(&mut self) -> Option<Arc<RecordingConformanceOutput>> {
        self.safe_output.take()
    }

    /// Construct a recording refusal with its cause, detail, and observation position.
    pub fn new(cause: &'static str, detail: impl Into<String>, position: Option<usize>) -> Self {
        Self {
            cause,
            detail: Cow::Owned(detail.into()),
            position,
            kind: RefusalKind::Recording,
            header_admitted: false,
            limit: None,
            pointer: None,
            native: None,
            native_catalog: None,
            safe_output: None,
        }
    }

    /// A refusal for a bound the assessment keeps, never a defect of the
    /// recording; `cause` names the bound.
    pub fn limit(cause: &'static str, detail: impl Into<String>) -> Self {
        Self {
            cause,
            detail: Cow::Owned(detail.into()),
            position: None,
            kind: RefusalKind::Limit,
            header_admitted: false,
            limit: None,
            pointer: None,
            native: None,
            native_catalog: None,
            safe_output: None,
        }
    }

    /// A protocol recording exceeded one of FR-059's bounded assessment
    /// inputs; this settles `incomplete/limit-reached` with the configured
    /// ceiling, not as an invalid recording.
    fn limit_reached(
        limit: fsl_replay_base::result::terminal_data::ModelCheckLimit,
        value: u64,
        observed: u64,
    ) -> Self {
        Self {
            cause: limit.as_str(),
            detail: Cow::Owned(format!(
                "observed {observed} exceeds the configured value {value}"
            )),
            position: None,
            kind: RefusalKind::Limit,
            header_admitted: true,
            limit: Some((limit, value)),
            pointer: None,
            native: None,
            native_catalog: None,
            safe_output: None,
        }
    }

    /// A refusal for an evaluator fault: an invariant of the checked package
    /// broke.
    pub fn fault(cause: &'static str, detail: impl Into<String>) -> Self {
        Self::fault_with_detail(cause, Cow::Owned(detail.into()))
    }

    /// Keep the established fault detail in static storage when the ledger is poisoned.
    #[implements("FR-895-AC-57")]
    pub(super) fn static_fault(cause: &'static str, detail: &'static str) -> Self {
        Self::fault_with_detail(cause, Cow::Borrowed(detail))
    }

    fn fault_with_detail(cause: &'static str, detail: Cow<'static, str>) -> Self {
        Self {
            cause,
            detail,
            position: None,
            kind: RefusalKind::Fault,
            header_admitted: false,
            limit: None,
            pointer: None,
            native: None,
            native_catalog: None,
            safe_output: None,
        }
    }

    /// Whether the assessment kept a bound the recording exceeded.
    pub fn is_limit(&self) -> bool {
        self.kind == RefusalKind::Limit
    }

    /// An ordinary raw-input refusal, before any native evidence assessment.
    pub fn is_recording_input(&self) -> bool {
        self.kind == RefusalKind::Recording
    }

    /// Whether the evaluator, not the recording, is why it was refused.
    pub fn is_fault(&self) -> bool {
        self.kind == RefusalKind::Fault
    }

    /// Whether a separately selected invocation member caused the refusal.
    pub fn is_selection(&self) -> bool {
        matches!(
            self.kind,
            RefusalKind::Selection | RefusalKind::LifecycleSelection
        )
    }

    /// Whether a direct caller lacks the original authority required here.
    pub fn is_unavailable(&self) -> bool {
        self.kind == RefusalKind::Unavailable
    }

    /// Whether a refusal was produced after raw admission by lifecycle evidence checks.
    pub fn is_lifecycle_evidence(&self) -> bool {
        matches!(
            self.kind,
            RefusalKind::LifecycleRecording | RefusalKind::LifecycleSelection
        )
    }

    fn lifecycle_evidence(cause: &'static str, pointer: String) -> Self {
        let mut refusal = Self::new(cause, "recording lifecycle evidence", None);
        refusal.kind = RefusalKind::LifecycleRecording;
        refusal.pointer = Some(pointer);
        refusal.header_admitted = true;
        refusal
    }

    /// Construct a refusal for an unavailable assessment operation.
    pub fn unavailable(detail: &'static str) -> Self {
        let mut refusal = Self::new("not-yet-implemented", detail, None);
        refusal.kind = RefusalKind::Unavailable;
        refusal
    }

    /// The original native owner refusal, including denied charge and locus.
    pub fn native_join(&self) -> Option<&fsl_package_base::NativeJoinFailure> {
        match self.native.as_ref() {
            Some(RecordingNativeFailure::Join(error)) => Some(error),
            _ => None,
        }
    }

    /// The original prefix failure, retaining its cancellation, identity and limit causes.
    pub fn native_prefix(&self) -> Option<&NativeProtocolPrefixRefusal> {
        match self.native.as_ref() {
            Some(RecordingNativeFailure::Prefix(error)) => Some(error),
            _ => None,
        }
    }

    /// The checked clause builder's original stage limit and counters.
    pub fn clause_limit(&self) -> Option<&fsl_foundation::diagnostic::LimitExceeded> {
        match self.native.as_ref() {
            Some(RecordingNativeFailure::ClauseLimit(limit)) => Some(limit),
            _ => None,
        }
    }

    pub(super) fn clause_limit_failure(limit: fsl_foundation::diagnostic::LimitExceeded) -> Self {
        let mut refusal = Self::limit("required-temporal-form", String::new());
        refusal.native_catalog = Some(limit.catalog_code());
        refusal.native = Some(RecordingNativeFailure::ClauseLimit(limit));
        refusal
    }

    /// Classify an original prefix failure without moving or cloning its owner.
    pub fn native_prefix_code(failure: &NativeProtocolPrefixRefusal) -> CatalogCode {
        Self::native_prefix_classification(failure).1
    }

    /// Original first unpaid amount, consumed count, configured ceiling and locus.
    /// The tuple starts with the existing setting that owns the denied resource.
    pub fn native_prefix_limit(
        failure: &NativeProtocolPrefixRefusal,
    ) -> Option<(
        fsl_foundation::Setting,
        u128,
        u128,
        u128,
        Option<filament_contract_model::NativeJoinLocus>,
    )> {
        use filament_contract_model::NativeJoinChargeKind as Kind;
        match failure {
            NativeProtocolPrefixRefusal::Budget {
                denied,
                consumed,
                limits,
                locus,
            } => {
                let (setting, consumed, limit) = match denied.kind {
                    Kind::Work => (
                        fsl_foundation::Setting::I2WorkUnits,
                        consumed.work,
                        limits.work,
                    ),
                    Kind::Storage => (
                        fsl_foundation::Setting::I2NativeJoinStorage,
                        consumed.storage,
                        limits.storage,
                    ),
                };
                Some((
                    setting,
                    denied.amount,
                    u128::from(consumed),
                    u128::from(limit),
                    *locus,
                ))
            }
            NativeProtocolPrefixRefusal::ReadStorage {
                attempted,
                consumed,
                limit,
                locus,
            } => Some((
                fsl_foundation::Setting::I2ReadStorageBytes,
                *attempted,
                u128::from(*consumed),
                u128::from(*limit),
                *locus,
            )),
            _ => None,
        }
    }

    #[implements("FR-895-AC-57")]
    #[implements("FR-217-AC-12")]
    fn native_prefix_classification(
        failure: &NativeProtocolPrefixRefusal,
    ) -> (RefusalKind, CatalogCode) {
        use fsl_eval::simulation::model::{ModelKeyError as K, ModelKeyExpansionError as X};
        use fsl_foundation::diagnostic::EncodingRefusal as E;
        use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal as P;
        fn key(error: &K) -> (RefusalKind, CatalogCode) {
            match error {
                K::Cancelled(_) => (
                    RefusalKind::Native,
                    CatalogCode::new("cancelled", "caller-cancelled"),
                ),
                K::Encoding(E::Limit(limit)) => (RefusalKind::Limit, limit.catalog_code()),
                K::Encoding(E::Allocation { .. }) => (
                    RefusalKind::Native,
                    fsl_foundation::diagnostic::ALLOCATION_FAILED,
                ),
                K::Fault(fault) => (RefusalKind::Fault, fault.catalog_code()),
                K::Unsupported(_)
                | K::Encoding(E::NoEncoding(_))
                | K::Origins(_)
                | K::Transition(_)
                | K::TransitionIdentity(_) => (
                    RefusalKind::Unavailable,
                    CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                ),
                K::Denied | K::SizeOverflow => (
                    RefusalKind::Native,
                    CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
                ),
            }
        }
        match failure {
            P::NumberHintMismatch { .. } => (
                RefusalKind::LifecycleRecording,
                CatalogCode::new("invalid_result", "invalid-value"),
            ),
            P::JsonRead(error) => match error {
                filament_canonical::ReadError::Limit(_) => (
                    RefusalKind::Limit,
                    CatalogCode::new(
                        "stage_limit_exceeded",
                        fsl_foundation::diagnostic::LimitKind::InputBytes.catalog_cause(),
                    ),
                ),
                filament_canonical::ReadError::Allocation { .. } => (
                    RefusalKind::Native,
                    fsl_foundation::diagnostic::ALLOCATION_FAILED,
                ),
                filament_canonical::ReadError::ReservationDenied { .. }
                | filament_canonical::ReadError::AdmissionDenied { .. } => (
                    RefusalKind::Native,
                    CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
                ),
                filament_canonical::ReadError::Malformed { .. }
                | filament_canonical::ReadError::NumberOutOfRange { .. }
                | filament_canonical::ReadError::DuplicateName { .. } => (
                    RefusalKind::LifecycleRecording,
                    CatalogCode::new("invalid_result", "invalid-value"),
                ),
                _ => (
                    RefusalKind::Fault,
                    CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                ),
            },
            P::Cancelled(_) => (
                RefusalKind::Native,
                CatalogCode::new("cancelled", "caller-cancelled"),
            ),
            P::Budget { denied, .. } => (
                RefusalKind::Limit,
                CatalogCode::new(
                    "stage_limit_exceeded",
                    match denied.kind {
                        filament_contract_model::NativeJoinChargeKind::Work => {
                            fsl_foundation::Setting::I2WorkUnits.kind().catalog_cause()
                        }
                        filament_contract_model::NativeJoinChargeKind::Storage => {
                            fsl_foundation::Setting::I2NativeJoinStorage
                                .kind()
                                .catalog_cause()
                        }
                    },
                ),
            ),
            P::ReadStorage { .. } => (
                RefusalKind::Limit,
                CatalogCode::new(
                    "stage_limit_exceeded",
                    fsl_foundation::Setting::I2ReadStorageBytes
                        .kind()
                        .catalog_cause(),
                ),
            ),
            P::Limited { .. } => (
                RefusalKind::Native,
                CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
            ),
            P::Key(error) | P::Expansion(X::Key(error)) => key(error),
            P::Expansion(X::Expansion(stop)) => (
                if stop.is_internal_failure() {
                    RefusalKind::Fault
                } else if stop.limit.is_some() {
                    RefusalKind::Limit
                } else {
                    RefusalKind::Native
                },
                stop.cause,
            ),
            P::NodeWire(fsl_foundation::node_wire::NodeWireError::Allocation) => (
                RefusalKind::Native,
                fsl_foundation::diagnostic::ALLOCATION_FAILED,
            ),
            P::NodeWire(fsl_foundation::node_wire::NodeWireError::Denied) => (
                RefusalKind::Native,
                CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
            ),
            P::NodeWire(_)
            | P::Initial { .. }
            | P::Mismatch {
                member:
                    fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixMember::SendRecord
                    | fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixMember::RecoverySummary
                    | fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixMember::PostState,
                ..
            } => (
                RefusalKind::LifecycleRecording,
                CatalogCode::new("invalid_runtime_input", "invalid-value"),
            ),
            P::StepWire(error) => {
                let cause = match error {
                    fsl_replay_base::outcome::counterexample::TemporalCounterexampleReadRefusal::MalformedWire {
                        cause: "missing-member",
                        ..
                    } => "missing-member",
                    fsl_replay_base::outcome::counterexample::TemporalCounterexampleReadRefusal::MalformedWire {
                        cause: "unknown-member",
                        ..
                    } => "unknown-member",
                    _ => "invalid-value",
                };
                (
                    RefusalKind::LifecycleRecording,
                    CatalogCode::new("invalid_runtime_input", cause),
                )
            }
            P::Mismatch {
                member: fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixMember::Transition,
                ..
            } => (
                RefusalKind::Unavailable,
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
            ),
            P::MissingBudget
            | P::MissingCancellation
            | P::ForeignBudget
            | P::ForeignCancellation
            | P::IdentityPolicy { .. }
            | P::Poisoned
            | P::Fault(_) => (
                RefusalKind::Fault,
                CatalogCode::new("runtime_invariant", "established-invariant-broken"),
            ),
        }
    }

    /// Preserve the original typed native failure and its catalog category.
    /// Lifecycle member attribution remains with the post-admission caller.
    pub fn native_prefix_failure(failure: NativeProtocolPrefixRefusal) -> Self {
        let (kind, catalog) = Self::native_prefix_classification(&failure);
        let mut refusal = Self::new("native-prefix", String::new(), None);
        refusal.kind = kind;
        refusal.native_catalog = Some(catalog);
        refusal.native = Some(RecordingNativeFailure::Prefix(failure));
        refusal
    }

    /// Retain an original native join budget denial.
    pub fn native_denial(failure: fsl_package_base::NativeJoinFailure) -> Self {
        let mut refusal = Self::limit("native-join-budget", String::new());
        refusal.native = Some(RecordingNativeFailure::Join(failure));
        refusal
    }

    /// The RFC6901 member pointer relative to the recording or selected item.
    pub fn pointer(&self) -> Option<&str> {
        self.pointer
            .as_deref()
            .or_else(|| match self.native_prefix() {
                Some(NativeProtocolPrefixRefusal::StepWire(
                    fsl_replay_base::outcome::counterexample::TemporalCounterexampleReadRefusal::MalformedWire {
                        pointer, ..
                    }
                    | fsl_replay_base::outcome::counterexample::TemporalCounterexampleReadRefusal::TraceAlphabet { pointer }
                    | fsl_replay_base::outcome::counterexample::TemporalCounterexampleReadRefusal::InvalidRuntimeInput {
                        pointer,
                        ..
                    },
                )) => Some(pointer.as_str()),
                _ => None,
            })
    }

    fn at_recording(mut self, pointer: impl Into<String>) -> Self {
        self.pointer = Some(pointer.into());
        self
    }

    fn at_selection(mut self, pointer: impl Into<String>) -> Self {
        self.kind = RefusalKind::Selection;
        self.pointer = Some(pointer.into());
        self
    }

    /// Whether the typed recording header and selected protocol were admitted
    /// before correspondence or assessment refused the item.
    pub fn header_admitted(&self) -> bool {
        self.header_admitted
    }

    /// The catalog code: `invalid_runtime_input` for a recording admission
    /// failure, `stage_limit_exceeded` for a bound, `runtime_invariant` for
    /// an evaluator fault.
    pub fn code(&self) -> CatalogCode {
        if let Some(code) = self.native_catalog {
            return code;
        }
        match self.kind {
            RefusalKind::Recording
            | RefusalKind::Selection
            | RefusalKind::LifecycleRecording
            | RefusalKind::LifecycleSelection => {
                CatalogCode::new("invalid_runtime_input", self.cause)
            }
            RefusalKind::Unavailable => {
                CatalogCode::new("unsupported_construct", "not-yet-implemented")
            }
            RefusalKind::Limit => CatalogCode::new("stage_limit_exceeded", "work-budget-exceeded"),
            RefusalKind::Fault | RefusalKind::Native => {
                CatalogCode::new("runtime_invariant", "established-invariant-broken")
            }
        }
    }

    /// The cause of the refusal: the catalog cause for a recording failure,
    /// the name of the bound or fault otherwise.
    pub fn cause(&self) -> &str {
        self.native_catalog
            .as_ref()
            .map_or(self.cause, |code| code.cause())
    }

    /// The observation index named by the refusal, when present.
    pub fn position(&self) -> Option<usize> {
        self.position
    }

    /// Return the assessment limit and its bound, when this refusal names one.
    pub fn reached_limit(
        &self,
    ) -> Option<(fsl_replay_base::result::terminal_data::ModelCheckLimit, u64)> {
        self.limit
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum ObservationKind {
    Send,
    Receive,
    Attempt,
    Effect,
    Event,
    Commit,
    CompensationAttempt,
    Recovery,
    Activate,
    Spawn,
    Retire,
    Finish,
    Case,
    Recommend,
}

impl ObservationKind {
    fn label(self) -> &'static str {
        match self {
            Self::Send => "send",
            Self::Receive => "receive",
            Self::Attempt => "attempt",
            Self::Effect => "effect",
            Self::Event => "event",
            Self::Commit => "commit",
            Self::CompensationAttempt => "compensation-attempt",
            Self::Recovery => "recovery",
            Self::Activate => "activate",
            Self::Spawn => "spawn",
            Self::Retire => "retire",
            Self::Finish => "finish",
            Self::Case => "case",
            Self::Recommend => "recommend",
        }
    }

    fn protocol_node_kind(self) -> Option<&'static str> {
        match self {
            Self::Send
            | Self::Receive
            | Self::Attempt
            | Self::Effect
            | Self::Event
            | Self::Commit
            | Self::Finish
            | Self::Case => Some(self.label()),
            // A checked `recommend` control has the event construct kind.
            Self::Recommend => Some("event"),
            Self::CompensationAttempt
            | Self::Recovery
            | Self::Activate
            | Self::Spawn
            | Self::Retire => None,
        }
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
struct RecordingDocument<'tables> {
    format: String,
    protocol: String,
    // Metadata only: the provisioned recording reference remains authoritative.
    #[serde(
        default,
        rename = "identity",
        deserialize_with = "present_recording_identity"
    )]
    _identity: Option<fsl_semantics::model::observation::DocumentRef>,
    #[serde(default, deserialize_with = "present_workflow_key")]
    execution_instance: Option<WorkflowInstanceKey>,
    #[serde(default, deserialize_with = "present_raw_evidence")]
    lifecycle: Option<serde_json::Value>,
    observations: Vec<Observation>,
    local_order: BTreeMap<String, Vec<usize>>,
    correlations: Vec<Correlation>,
    closure: ClosureDocument,
    /// The value table of each predicate join, by qualified `parallel`
    /// name, filled once the protocol is resolved.
    #[serde(skip)]
    join_tables: Cow<'tables, JoinTables>,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
struct Observation {
    kind: ObservationKind,
    #[serde(skip)]
    replay_of: Option<usize>,
    #[serde(skip)]
    checked_node: Option<ProtocolNodeId>,
    #[serde(skip)]
    compensation_definition: Option<usize>,
    node: String,
    role: String,
    #[serde(default, deserialize_with = "present_workflow_key")]
    instance: Option<WorkflowInstanceKey>,
    #[serde(default)]
    role_instance: Option<RecordingRoleInstance>,
    #[serde(default)]
    keys: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    record: Option<serde_json::Value>,
    #[serde(default)]
    outcome: Option<String>,
    #[serde(default)]
    clocks: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    occurrence: Option<EffectOccurrenceDocument>,
    #[serde(default, deserialize_with = "present_observation_evidence")]
    evidence: Option<ObservationEvidence>,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
struct EffectOccurrenceDocument {
    path: serde_json::Value,
    ordinal: u64,
}

impl Observation {
    #[implements("FR-895-AC-42", "FSpec-FR-737-AC-14")]
    fn is_forward(&self) -> bool {
        self.kind.protocol_node_kind().is_some() && self.replay_of.is_none()
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
struct Correlation {
    send: usize,
    receive: usize,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
struct ClosureDocument {
    state: String,
    #[serde(default)]
    premises: Vec<RecordingPremise>,
}

#[derive(Clone, Debug)]
struct ObservationEvidence {
    value: serde_json::Value,
    // Captured from the original borrowed RawValue, rebound to a checked byte
    // range during this same document admission. Never a semantic identity.
    source: std::ops::Range<usize>,
    relative: bool,
}

impl PartialEq for ObservationEvidence {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}
impl Eq for ObservationEvidence {}
impl std::ops::Deref for ObservationEvidence {
    type Target = serde_json::Value;
    fn deref(&self) -> &Self::Target {
        &self.value
    }
}

fn present_observation_evidence<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<ObservationEvidence>, D::Error> {
    let raw = <&'de serde_json::value::RawValue>::deserialize(decoder)?;
    let text = raw.get();
    let value = serde_json::from_str(text).map_err(serde::de::Error::custom)?;
    let start = text.as_ptr() as usize;
    let end = start
        .checked_add(text.len())
        .ok_or_else(|| serde::de::Error::custom("evidence token range overflow"))?;
    Ok(Some(ObservationEvidence {
        value,
        source: start..end,
        relative: false,
    }))
}

fn bind_evidence_ranges(
    document: &mut RecordingDocument,
    bytes: &[u8],
) -> Result<(), RecordingRefusal> {
    let base = bytes.as_ptr() as usize;
    for observation in &mut document.observations {
        let Some(evidence) = observation.evidence.as_mut() else {
            continue;
        };
        let start = evidence.source.start.checked_sub(base);
        let end = evidence.source.end.checked_sub(base);
        let (Some(start), Some(end)) = (start, end) else {
            return Err(RecordingRefusal::fault(
                "recording-raw-evidence-range",
                "evidence did not borrow this original recording",
            ));
        };
        if bytes.get(start..end).is_none() {
            return Err(RecordingRefusal::fault(
                "recording-raw-evidence-range",
                "evidence exceeds this original recording",
            ));
        }
        evidence.source = start..end;
        evidence.relative = true;
    }
    Ok(())
}

// A present null is an invalid evidence value, distinct from a missing member.
fn present_raw_evidence<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<serde_json::Value>, D::Error> {
    serde_json::Value::deserialize(decoder).map(Some)
}

fn present_recording_identity<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<fsl_semantics::model::observation::DocumentRef>, D::Error> {
    let selected = fsl_replay_base::document_selection::DocumentSelection::deserialize(decoder)?;
    if selected.authority.is_empty() || selected.identity.is_empty() {
        return Err(serde::de::Error::custom(
            "recording identity requires nonempty labels",
        ));
    }
    Ok(Some(fsl_semantics::model::observation::DocumentRef {
        authority: selected.authority,
        identity: selected.identity,
    }))
}

fn present_workflow_key<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<WorkflowInstanceKey>, D::Error> {
    WorkflowInstanceKey::deserialize(decoder).map(Some)
}

/// Assess a deployed protocol recording against the protocol in `package`.
///
/// The decoder refuses malformed recordings and correspondence defects. A
/// protocol deviation remains a `violated` result. Returned data is owned so
/// an `analyze` adapter can retain it independently of the input bytes.
///
/// # Errors
///
/// [`RecordingRefusal`] when the document is malformed, names another
/// protocol, names an undeclared role or node, has invalid local-order or
/// correlation references, or contradicts a runtime identity.
pub fn assess_recording(
    package: &fsl_package::CheckedPackage,
    bytes: &[u8],
    selected_execution_instance: Option<&WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    monitor_requirement: RequirementMonitor,
) -> Result<RecordingAssessment, RecordingRefusal> {
    assess_recording_with_population(
        package,
        bytes,
        None,
        selected_execution_instance,
        selected_workflow_bindings,
        monitor_requirement,
    )
}

/// Assess a recording incrementally (FR-895 "Incremental assessment"): feed
/// its observations one at a time, in the recording's causal order, and
/// return the assessment after each, so entry `k - 1` is the assessment of
/// the first `k` observations.
///
/// The order is the topological order of each role's local order joined with
/// the message correlations, ties by array position; the position of an
/// observation in the array never orders it. A prefix keeps the local order
/// and correlations among its own observations and is `open`, since
/// observations may still arrive; only the last prefix is the whole
/// recording with its own closure record, so the last entry equals
/// [`assess_recording`] of it.
pub fn assess_recording_incrementally(
    package: &fsl_package::CheckedPackage,
    bytes: &[u8],
    selected_execution_instance: Option<&WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    monitor_requirement: RequirementMonitor,
) -> Result<Vec<RecordingAssessment>, PrefixRefusal> {
    let source = CheckedPackage::Source(package);
    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(published_accounting(), &cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let tables = join_tables_of(&source, None, bytes, &exec)?;
    let compensation_limits = RecordingCompensationLimits::default();
    assess_prefixes(bytes, |prefix, original_indices, original_count| {
        assess_with_input(
            &source,
            None,
            prefix.to_string().as_bytes(),
            RecordingSelection {
                monitor_requirement,
                population: None,
                capacities: &[],
                compensation_limits: &compensation_limits,
                execution_instance: selected_execution_instance,
                workflow_bindings: selected_workflow_bindings,
                cancel: &cancel,
                accounting: published_accounting(),
            },
            tables.as_ref(),
            Some((original_indices, original_count)),
        )
    })
}

/// [`assess_recording_incrementally`] over any admitted protocol input,
/// assessing the selected protocol. A prefix assesses the activated
/// population of the instances it has begun.
pub fn assess_selected_prefixes(
    input: &CheckedPackage<'_, '_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
) -> Result<Vec<RecordingAssessment>, PrefixRefusal> {
    let bounds = fsl_replay_spine::route::route_bounds(selection.accounting, selection.cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let tables = join_tables_of(input, Some(selected_protocol), bytes, &exec)?;
    assess_prefixes(bytes, |prefix, original_indices, original_count| {
        let begun: BTreeSet<WorkflowInstanceKey> = prefix["observations"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|observation| WorkflowInstanceKey::read(&observation["instance"]).ok())
            .collect();
        let population = selection.population.map(|groups| {
            groups
                .iter()
                .filter(|group| population_instance(group).is_none_or(|key| begun.contains(&key)))
                .cloned()
                .collect::<Vec<_>>()
        });
        assess_with_input(
            input,
            Some(selected_protocol),
            prefix.to_string().as_bytes(),
            RecordingSelection {
                population: population.as_deref(),
                ..selection
            },
            tables.as_ref(),
            Some((original_indices, original_count)),
        )
    })
}

/// A prefix of an incrementally assessed recording that was refused.
#[derive(Debug)]
pub struct PrefixRefusal {
    /// How many observations the refused prefix holds; 0 when the recording
    /// itself is unreadable.
    pub prefix: usize,
    /// Why the prefix was refused.
    pub refusal: RecordingRefusal,
}

/// The indices of `whole`'s observations in causal order: the topological
/// order of the local orders joined with the correlations, ties by array
/// position, observations on a cycle last in array order.
/// Original causal-order entry, shared by legacy prefixes and native retention.
#[implements("FR-895-AC-58")]
fn causal_prefix_order(whole: &serde_json::Value) -> Result<Vec<usize>, RecordingRefusal> {
    let count = whole["observations"].as_array().map_or(0, Vec::len);
    causal_prefix_order_core(
        count,
        |visit| {
            let mut link = |from: Option<u64>, to: Option<u64>| {
                let (Some(from), Some(to)) = (from, to) else {
                    return Ok(());
                };
                let (Ok(from), Ok(to)) = (usize::try_from(from), usize::try_from(to)) else {
                    return Err(RecordingRefusal::new(
                        "invalid-value",
                        "causal relation index is outside the platform range",
                        None,
                    ));
                };
                if from >= count || to >= count {
                    return Err(RecordingRefusal::new(
                        "invalid-value",
                        "causal relation names an absent observation",
                        Some(from.max(to)),
                    ));
                }
                visit(from, to)
            };
            for order in whole["local_order"]
                .as_object()
                .into_iter()
                .flat_map(|orders| orders.values())
                .filter_map(serde_json::Value::as_array)
            {
                for pair in order.windows(2) {
                    link(pair[0].as_u64(), pair[1].as_u64())?;
                }
            }
            for pair in whole["correlations"].as_array().into_iter().flatten() {
                link(pair["send"].as_u64(), pair["receive"].as_u64())?;
            }
            Ok(())
        },
        &mut |_, _| Ok(()),
    )
}

#[cfg(test)]
mod bounded_input_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-896-AC-6")]
    fn prefix_assessment_refuses_a_correlation_outside_the_observation_array() {
        let bytes = br#"{"format":"fsl-recording/v1","protocol":"P","observations":[],"local_order":{},"correlations":[{"send":0,"receive":0}],"closure":{"state":"open","premises":[]}}"#;
        let refusal = assess_prefixes(bytes, |_, _, _| Ok::<_, RecordingRefusal>(()))
            .expect_err("an input relation cannot refer outside its recording");
        assert_eq!(refusal.prefix, 0);
        assert_eq!(
            refusal.refusal.code(),
            CatalogCode::new("invalid_runtime_input", "invalid-value")
        );
    }

    /// Prefix admission reads a `recommend` observation's supplied member
    /// names before typed defaults erase them.
    #[test]
    #[trace("FSpec-FR-737-AC-16")]
    fn prefix_assessment_refuses_a_recommend_member_outside_its_closed_set() {
        let honest = serde_json::json!({"kind":"recommend", "node":"P::Main::Advise",
            "role":"r", "record":{}});
        let mut cases = Vec::new();
        for (member, value) in [
            ("keys", serde_json::json!({})),
            ("clocks", serde_json::json!({})),
            ("outcome", serde_json::Value::Null),
            ("occurrence", serde_json::Value::Null),
            ("evidence", serde_json::Value::Null),
            ("keys", serde_json::json!(5)),
            ("fresh", serde_json::json!(1)),
        ] {
            let mut observation = honest.clone();
            observation[member] = value;
            cases.push((observation, "unknown-member", member));
        }
        for member in ["node", "role", "record"] {
            let mut observation = honest.clone();
            observation
                .as_object_mut()
                .expect("observation")
                .remove(member);
            cases.push((observation, "missing-member", member));
        }
        for (observation, cause, member) in cases {
            let recording = serde_json::json!({
                "format":"filament.protocol-recording/1", "protocol":"P",
                "observations":[{"kind":"event", "node":"P::Main::Ready", "role":"r"}, observation],
                "local_order":{}, "correlations":[],
                "closure":{"state":"open", "premises":[]}
            })
            .to_string();
            let refusal =
                assess_prefixes(
                    recording.as_bytes(),
                    |_, _, _| Ok::<_, RecordingRefusal>(()),
                )
                .expect_err("a recommend observation's member set is closed");
            assert_eq!(refusal.prefix, 0, "{member}");
            assert_eq!(refusal.refusal.cause(), cause, "{member}");
            assert_eq!(
                refusal.refusal.pointer(),
                Some(format!("/observations/1/{member}").as_str()),
                "{member}"
            );
        }
    }

    /// A supplied member name is escaped as a JSON Pointer token.
    #[test]
    #[trace("FSpec-FR-737-AC-16")]
    fn prefix_assessment_escapes_a_recommend_member_name_in_its_pointer() {
        let recording = serde_json::json!({
            "format":"filament.protocol-recording/1", "protocol":"P",
            "observations":[
                {"kind":"event", "node":"P::Main::Ready", "role":"r"},
                {"kind":"recommend", "node":"P::Main::Advise", "role":"r", "record":{}, "a~/b":1}
            ],
            "local_order":{}, "correlations":[],
            "closure":{"state":"open", "premises":[]}
        })
        .to_string();
        let refusal = assess_prefixes(
            recording.as_bytes(),
            |_, _, _| Ok::<_, RecordingRefusal>(()),
        )
        .expect_err("a recommend observation's member set is closed");
        assert_eq!(refusal.refusal.cause(), "unknown-member");
        assert_eq!(refusal.refusal.pointer(), Some("/observations/1/a~0~1b"));
    }
}

/// The assessment of each observation prefix, in causal order, of the
/// recording `bytes`, by `assess` over the prefix's own document.
#[implements("FSpec-FR-737-AC-16")]
fn assess_prefixes<R>(
    bytes: &[u8],
    mut assess: impl FnMut(&serde_json::Value, &[usize], usize) -> Result<R, RecordingRefusal>,
) -> Result<Vec<R>, PrefixRefusal> {
    // A `recommend` observation's member set, before typed defaults erase it.
    if let Ok(raw) = serde_json::from_slice::<serde_json::Value>(bytes) {
        lifecycle::recommend_shape(&raw, |position| position)
            .map_err(|refusal| PrefixRefusal { prefix: 0, refusal })?;
    }
    serde_json::from_slice::<RecordingDocument>(bytes).map_err(|error| PrefixRefusal {
        prefix: 0,
        refusal: RecordingRefusal::new("invalid-value", error.to_string(), None),
    })?;
    let whole: serde_json::Value =
        serde_json::from_slice(bytes).map_err(|error| PrefixRefusal {
            prefix: 0,
            refusal: RecordingRefusal::new(
                "invalid-value",
                format!("recording is not valid JSON: {error}"),
                None,
            ),
        })?;
    let order =
        causal_prefix_order(&whole).map_err(|refusal| PrefixRefusal { prefix: 0, refusal })?;
    if order.is_empty() {
        assess(&whole, &[], 0).map_err(|refusal| PrefixRefusal { prefix: 0, refusal })?;
    }
    let mut assessments = Vec::with_capacity(order.len());
    for prefix in 1..=order.len() {
        let mut document = whole.clone();
        let mut kept: Vec<usize> = order[..prefix].to_vec();
        kept.sort_unstable();
        if prefix < order.len() {
            let renumbered = |index: &serde_json::Value| {
                index
                    .as_u64()
                    .and_then(|index| kept.iter().position(|kept| *kept as u64 == index))
            };
            document["observations"] = serde_json::Value::Array(
                kept.iter()
                    .map(|index| whole["observations"][*index].clone())
                    .collect(),
            );
            if let Some(orders) = whole["local_order"].as_object() {
                document["local_order"] = orders
                    .iter()
                    .map(|(role, order)| {
                        let order: Vec<serde_json::Value> = order
                            .as_array()
                            .into_iter()
                            .flatten()
                            .filter_map(&renumbered)
                            .map(|index| serde_json::json!(index))
                            .collect();
                        (role.clone(), serde_json::Value::Array(order))
                    })
                    .collect::<serde_json::Map<_, _>>()
                    .into();
            }
            document["correlations"] = serde_json::Value::Array(
                whole["correlations"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|pair| {
                        let send = renumbered(&pair["send"])?;
                        let receive = renumbered(&pair["receive"])?;
                        Some(serde_json::json!({"send": send, "receive": receive}))
                    })
                    .collect(),
            );
            document["closure"] = serde_json::json!({"state": "open", "premises": []});
        }
        assessments.push(
            assess(&document, &kept, order.len())
                .map_err(|refusal| PrefixRefusal { prefix, refusal })?,
        );
    }
    Ok(assessments)
}

#[implements("FSpec-FR-520-AC-22", "FSpec-FR-737-AC-4", "FSpec-FR-737-AC-16")]
fn admit_workflow_identity(
    protocol: &CheckedProtocol<'_>,
    document: &mut RecordingDocument,
    selected_execution_instance: Option<&WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    original_indices: Option<(&[usize], usize)>,
) -> Result<(), RecordingRefusal> {
    if !protocol.on_each {
        if selected_workflow_bindings.is_some() {
            return Err(RecordingRefusal::new(
                "invalid-value",
                "origin recording cannot select workflow_bindings",
                None,
            )
            .at_selection("/workflow_bindings"));
        }
        let selected = selected_execution_instance.ok_or_else(|| {
            RecordingRefusal::new(
                "missing-member",
                "origin recording requires selected execution_instance",
                None,
            )
            .at_selection("/execution_instance")
        })?;
        let Some(recorded) = document.execution_instance.as_ref() else {
            return Err(RecordingRefusal::new(
                "missing-member",
                "origin recording execution_instance must equal the selection",
                None,
            )
            .at_recording("/execution_instance"));
        };
        // The kind is closed by the shared typed key reader. Compare its actual
        // authority first, then its opaque bytes, without a second key walk.
        let differing_member = if recorded.authority() != selected.authority() {
            Some("/execution_instance/authority")
        } else if recorded.identity() != selected.identity() {
            Some("/execution_instance/identity")
        } else {
            None
        };
        if let Some(pointer) = differing_member {
            return Err(RecordingRefusal::new(
                "invalid-value",
                "origin recording execution_instance must equal the selection",
                None,
            )
            .at_recording(pointer));
        }
        for (position, observation) in document.observations.iter_mut().enumerate() {
            if observation
                .instance
                .as_ref()
                .is_some_and(|key| key != selected)
            {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    "origin observation instance differs from execution_instance",
                    Some(position),
                )
                .at_recording(format!("/observations/{position}/instance")));
            }
            observation.instance = Some(selected.clone());
        }
        if let Some(position) = document
            .closure
            .premises
            .iter()
            .position(|premise| premise.instance.is_some())
        {
            return Err(RecordingRefusal::new(
                "invalid-value",
                "origin closure premises must omit instance",
                None,
            )
            .at_recording(format!("/closure/premises/{position}/instance")));
        }
        return Ok(());
    }
    if selected_execution_instance.is_some() {
        return Err(RecordingRefusal::new(
            "invalid-value",
            "on-each recording must omit origin execution_instance",
            None,
        )
        .at_selection("/execution_instance"));
    }
    if document.execution_instance.is_some() {
        return Err(RecordingRefusal::new(
            "invalid-value",
            "on-each recording must omit origin execution_instance",
            None,
        )
        .at_recording("/execution_instance"));
    }
    // An on-each observation without its own typed key is admitted: it leaves
    // relationship authority unavailable, with no default binding (FSpec
    // FR-737 "Execution binding"). Carrier relationships are lifecycle
    // evidence. They are checked only after ordinary raw rows are decided, so
    // a contradiction retains those rows.
    let _ = (selected_workflow_bindings, original_indices);

    Ok(())
}

/// Assess a recording with its optional activated role population.
pub fn assess_recording_with_population(
    package: &fsl_package::CheckedPackage,
    bytes: &[u8],
    population: Option<&[ActivatedRolePopulation]>,
    selected_execution_instance: Option<&WorkflowInstanceKey>,
    selected_workflow_bindings: Option<&RecordingWorkflowBindings>,
    monitor_requirement: RequirementMonitor,
) -> Result<RecordingAssessment, RecordingRefusal> {
    let cancel = Cancel::new();
    let compensation_limits = RecordingCompensationLimits::default();
    assess_with_input(
        &CheckedPackage::Source(package),
        None,
        bytes,
        RecordingSelection {
            monitor_requirement,
            population,
            capacities: &[],
            compensation_limits: &compensation_limits,
            execution_instance: selected_execution_instance,
            workflow_bindings: selected_workflow_bindings,
            cancel: &cancel,
            accounting: published_accounting(),
        },
        None,
        None,
    )
}

/// Assess the selected protocol using source or admitted package facts.
pub fn assess_selected_recording(
    input: &CheckedPackage<'_, '_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
) -> Result<RecordingAssessment, RecordingRefusal> {
    assess_with_input(input, Some(selected_protocol), bytes, selection, None, None)
}

/// Prepare the closed-scope candidate for native on-each qualification. The
/// conformance publisher withholds it until the native lifecycle is complete.
#[implements("FR-896-AC-6")]
fn prepare_native_on_each_candidate<M: fsl_eval::simulation::protocol::MemoryModel>(
    operations: &NativeRecordingOperations<M>,
    assessment: &mut RecordingAssessment,
    protocol: &CheckedProtocol<'_>,
    native: NativeSubject<'_, '_, M>,
) -> Result<(), RecordingRefusal> {
    if !protocol.on_each
        || assessment.global.label != "inconclusive"
        || assessment.trace_position.is_some()
        || assessment.closure.state != "closed"
        || !assessment.closure_scope_complete
    {
        return Ok(());
    }
    (operations.charge)(
        native,
        filament_contract_model::NativeJoinChargeKind::Work,
        assessment.obligations.len() as u128 + 1,
    )
    .map_err(RecordingRefusal::native_prefix_failure)?;
    if assessment
        .obligations
        .iter()
        .any(|row| row.verdict != RecordingVerdict::Satisfied)
    {
        return Ok(());
    }
    let mut charge = |kind, amount| {
        (operations.charge)(native, kind, amount).map_err(RecordingRefusal::native_prefix_failure)
    };
    assessment.global.label = lifecycle::metadata_text("proved", &mut charge)?;
    assessment.global.basis = lifecycle::metadata_text("closed-scope", &mut charge)?;
    assessment.global.cause = None;
    assessment.global.complete = true;
    Ok(())
}

/// Original recording bytes and the caller's assessment selection.
pub struct SelectedRecording<'s> {
    /// Name of the selected checked protocol.
    pub selected_protocol: &'s str,
    /// Original recording bytes.
    pub bytes: &'s [u8],
    /// Population, capacity, workflow, and monitor selection.
    pub selection: RecordingSelection<'s>,
    /// Original observation indices and count for a retained subset.
    pub original_indices: Option<(&'s [usize], usize)>,
}

/// Assess raw recording rows, retain their safe projection, then qualify against
/// the same original native subject exactly once. Native facts never enter from a caller.
#[implements("FR-895-AC-58", "FR-895-AC-61", "FR-896-AC-6")]
pub fn assess_selected_recording_native<
    'a,
    M: fsl_eval::simulation::protocol::MemoryModel + 'static,
>(
    operations: &NativeRecordingOperations<M>,
    input: &CheckedPackage<'a, '_>,
    recording: SelectedRecording<'_>,
    native: NativeSubject<'_, 'a, M>,
    before_prefix: impl FnOnce(
        &RecordingAssessment,
        &AdmittedRecording,
        Option<&filament_exact::NodeKey>,
    ) -> Result<Arc<RecordingConformanceOutput>, RecordingRefusal>,
) -> Result<Arc<RecordingAssessment>, RecordingRefusal> {
    let SelectedRecording {
        selected_protocol,
        bytes,
        selection,
        original_indices,
    } = recording;
    // The added borrowed RawValue selection scans only these original tokens;
    // admit that work before the raw owner captures any evidence ranges.
    (operations.charge)(
        native,
        filament_contract_model::NativeJoinChargeKind::Work,
        bytes.len() as u128,
    )
    .map_err(RecordingRefusal::native_prefix_failure)?;
    let (mut assessment, document, protocol) = assess_with_native_definitions(
        operations,
        input,
        SelectedRecording {
            selected_protocol,
            bytes,
            selection,
            original_indices,
        },
        None,
        native,
    )?;
    prepare_native_on_each_candidate(operations, &mut assessment, &protocol, native)?;
    let retained_indices = if let Some((indices, count)) = original_indices {
        let mut charge = |kind, amount| {
            (operations.charge)(native, kind, amount)
                .map_err(RecordingRefusal::native_prefix_failure)
        };
        let mut owned = causal_storage::<usize>(indices.len(), &mut charge)?;
        charge(
            filament_contract_model::NativeJoinChargeKind::Work,
            indices.len() as u128,
        )?;
        owned.extend_from_slice(indices);
        Some((owned, count))
    } else {
        None
    };
    let mut owner = lifecycle::retain_native(
        operations,
        (input, &protocol),
        lifecycle::NativeRetention {
            assessment,
            document,
            original_indices: retained_indices,
            selection,
        },
        native,
        before_prefix,
    )?;
    lifecycle::qualify_native(operations, &mut owner, &protocol, bytes, native)?;
    Ok(owner)
}

/// Retain every requested raw prefix before the one settled native qualification.
/// None for prefixes means preparation refused; the retained settled owner carries
/// that actual refusal and must not publish a successful empty incremental list.
#[implements(
    "FR-895-AC-58",
    "FR-895-AC-61",
    "FR-896-AC-6",
    "FSpec-FR-737-AC-10",
    "FSpec-FR-737-AC-11"
)]
pub fn assess_selected_recording_native_prefixes<
    'a,
    M: fsl_eval::simulation::protocol::MemoryModel + 'static,
>(
    operations: &NativeRecordingOperations<M>,
    input: &CheckedPackage<'a, '_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    native: NativeSubject<'_, 'a, M>,
    mut before_prefix: impl FnMut(
        &RecordingAssessment,
        &AdmittedRecording,
        Option<&filament_exact::NodeKey>,
    ) -> Result<Arc<RecordingConformanceOutput>, RecordingRefusal>,
) -> Result<SettledAndPrefixes, RecordingRefusal> {
    (operations.charge)(
        native,
        filament_contract_model::NativeJoinChargeKind::Work,
        bytes.len() as u128,
    )
    .map_err(RecordingRefusal::native_prefix_failure)?;
    let (mut assessment, document, protocol) = assess_with_native_definitions(
        operations,
        input,
        SelectedRecording {
            selected_protocol,
            bytes,
            selection,
            original_indices: None,
        },
        None,
        native,
    )?;
    prepare_native_on_each_candidate(operations, &mut assessment, &protocol, native)?;
    let count = document.observations.len();
    let mut settled = lifecycle::retain_native(
        operations,
        (input, &protocol),
        lifecycle::NativeRetention {
            assessment,
            document,
            original_indices: None,
            selection,
        },
        native,
        &mut before_prefix,
    )?;
    if settled
        .native_facts()
        .and_then(|facts| facts.owner_refusal())
        .is_some()
    {
        return Ok((settled, None));
    }
    let mut prefixes = Vec::new();
    let prepared = (|| {
        let mut charge = |kind, amount| {
            (operations.charge)(native, kind, amount)
                .map_err(RecordingRefusal::native_prefix_failure)
        };
        lifecycle::metadata_reserve(&mut prefixes, count, &mut charge)?;
        let admitted = settled
            .native_facts()
            .and_then(|facts| facts.admitted_recording())
            .ok_or_else(|| {
                RecordingRefusal::fault("recording-prefix-owner", "settled original admission")
            })?;
        let tables = admitted.join_tables.as_ref().ok_or_else(|| {
            RecordingRefusal::fault("recording-prefix-owner", "settled original predicate joins")
        })?;
        let order = causal_prefix_order_admitted(admitted, &mut charge)?;
        let mut ordered = order.iter().copied().enumerate();
        loop {
            charge(filament_contract_model::NativeJoinChargeKind::Work, 1)?;
            let Some((rank, _)) = ordered.next() else {
                break;
            };
            if rank + 1 == count {
                break;
            }
            // Each prefix owns its actual map. Retain that map by move after
            // ordinary admission; do not copy another map after the hook.
            let mut kept = causal_storage::<usize>(rank + 1, &mut charge)?;
            let mut included = order[..=rank].iter().copied();
            loop {
                charge(filament_contract_model::NativeJoinChargeKind::Work, 1)?;
                let Some(index) = included.next() else {
                    break;
                };
                charge(
                    filament_contract_model::NativeJoinChargeKind::Work,
                    kept.len() as u128 + 1,
                )?;
                let at = kept.binary_search(&index).unwrap_or_else(|at| at);
                kept.insert(at, index);
            }
            let filtered = prefix_population_funded(
                operations,
                selection.population,
                admitted,
                &kept,
                native,
            )?;
            let prefix_bytes =
                recording_prefix_bytes_funded(operations, &settled, admitted, &kept, native)?;
            let (mut raw, document, partial_protocol) = assess_with_native_definitions(
                operations,
                input,
                SelectedRecording {
                    selected_protocol,
                    bytes: &prefix_bytes,
                    selection: RecordingSelection {
                        population: filtered.as_deref(),
                        ..selection
                    },
                    original_indices: Some((&kept, count)),
                },
                Some(tables),
                native,
            )?;
            prepare_native_on_each_candidate(operations, &mut raw, &partial_protocol, native)?;
            let mut partial = lifecycle::retain_native(
                operations,
                (input, &partial_protocol),
                lifecycle::NativeRetention {
                    assessment: raw,
                    document,
                    original_indices: Some((kept, count)),
                    selection,
                },
                native,
                &mut before_prefix,
            )?;
            if let Some(error) = lifecycle::take_owner_refusal(&mut partial)? {
                return Err(error);
            }
            prefixes.push(partial);
        }
        Ok::<(), RecordingRefusal>(())
    })();
    if let Err(error) = prepared {
        lifecycle::retain_owner_refusal(&mut settled, error)?;
        return Ok((settled, None));
    }
    lifecycle::qualify_native(operations, &mut settled, &protocol, bytes, native)?;
    if count != 0 {
        prefixes.push(Arc::clone(&settled));
    }
    Ok((settled, Some(prefixes)))
}

/// The package recording reader owns admission, including repeat controls.
#[implements("FR-895-AC-46")]
pub fn package_recording_supported(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    name: &str,
) -> Result<bool, RecordingRefusal> {
    CheckedProtocol::package_supported(input, name)
}

/// The checked protocol `name` of `package`, from source or package facts.
fn resolve_protocol<'a>(
    package: &CheckedPackage<'a, '_>,
    name: &str,
) -> Result<Option<CheckedProtocol<'a>>, RecordingRefusal> {
    match package {
        CheckedPackage::Source(package) => package
            .checked()
            .protocol(name)
            .map(|protocol| CheckedProtocol::source(protocol, package))
            .transpose(),
        CheckedPackage::Package(input) => CheckedProtocol::package(input, name),
        CheckedPackage::PackageBorrowed(input) => CheckedProtocol::package(input, name),
    }
}

#[implements("FR-895-AC-58")]
fn prefix_population_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    operations: &NativeRecordingOperations<M>,
    population: Option<&[ActivatedRolePopulation]>,
    admitted: &AdmittedRecording,
    kept: &[usize],
    native: NativeSubject<'_, '_, M>,
) -> Result<Option<Vec<ActivatedRolePopulation>>, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let Some(population) = population else {
        return Ok(None);
    };
    let mut charge = |kind, amount| {
        (operations.charge)(native, kind, amount).map_err(RecordingRefusal::native_prefix_failure)
    };
    let mut result = causal_storage::<ActivatedRolePopulation>(population.len(), &mut charge)?;
    let mut groups = population.iter();
    loop {
        charge(K::Work, 1)?;
        let Some(group) = groups.next() else {
            break;
        };
        let instance = if let Some(offered) = group.instance.as_ref() {
            let mut matching = None;
            let mut indices = kept.iter();
            loop {
                charge(K::Work, 1)?;
                let Some(index) = indices.next() else {
                    break;
                };
                let Some(key) = admitted.observations[*index].instance.as_ref() else {
                    continue;
                };
                // The whole assessment already admitted this closed workflow key.
                // Project the actual original typed key through its native owner;
                // retain that funded output by MOVE rather than cloning arbitrary Json.
                let projected = (operations.project_workflow_instance)(native, key)
                    .map_err(RecordingRefusal::native_prefix_failure)?;
                charge(K::Work, 96)?;
                let object = offered.as_object().ok_or_else(|| {
                    RecordingRefusal::fault(
                        "recording-prefix-population",
                        "admitted workflow key object",
                    )
                })?;
                let authority = object
                    .get("authority")
                    .and_then(serde_json::Value::as_str)
                    .ok_or_else(|| {
                        RecordingRefusal::fault(
                            "recording-prefix-population",
                            "admitted workflow authority",
                        )
                    })?;
                let identity = object
                    .get("identity")
                    .and_then(serde_json::Value::as_array)
                    .ok_or_else(|| {
                        RecordingRefusal::fault(
                            "recording-prefix-population",
                            "admitted workflow bytes",
                        )
                    })?;
                charge(
                    K::Work,
                    authority.len() as u128
                        + key.authority().len() as u128
                        + identity.len() as u128
                        + key.identity().len() as u128,
                )?;
                if offered == &projected {
                    matching = Some(projected);
                    break;
                }
            }
            let Some(instance) = matching else {
                continue;
            };
            Some(instance)
        } else {
            None
        };
        let role = lifecycle::metadata_text(&group.role, &mut charge)?;
        let mut members = causal_storage::<ActivatedRoleMember>(group.members.len(), &mut charge)?;
        let mut source = group.members.iter();
        loop {
            charge(K::Work, 1)?;
            let Some(member) = source.next() else {
                break;
            };
            members.push(ActivatedRoleMember {
                authority: lifecycle::metadata_text(&member.authority, &mut charge)?,
                identity: lifecycle::metadata_text(&member.identity, &mut charge)?,
            });
        }
        result.push(ActivatedRolePopulation {
            role,
            instance,
            members,
        });
    }
    Ok(Some(result))
}

/// The predicate join tables of the protocol the recording `bytes` names,
/// built once for every prefix of an incremental assessment. A recording
/// whose protocol is not held leaves the refusal to the assessment itself.
fn join_tables_of(
    package: &CheckedPackage<'_, '_>,
    selected_protocol: Option<&str>,
    bytes: &[u8],
    exec: &Exec,
) -> Result<Option<JoinTables>, PrefixRefusal> {
    let named = serde_json::from_slice::<serde_json::Value>(bytes)
        .ok()
        .and_then(|whole| whole["protocol"].as_str().map(str::to_owned));
    let Some(name) = selected_protocol.map(str::to_owned).or(named) else {
        return Ok(None);
    };
    let Some(protocol) =
        resolve_protocol(package, &name).map_err(|refusal| PrefixRefusal { prefix: 0, refusal })?
    else {
        return Ok(None);
    };
    predicate_join_tables(package, &protocol, exec)
        .map(Some)
        .map_err(|refusal| PrefixRefusal { prefix: 0, refusal })
}

#[ix_trace_rs::string_edge]
#[implements("FR-895-AC-71")]
fn assess_with_input(
    package: &CheckedPackage<'_, '_>,
    selected_protocol: Option<&str>,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    join_tables: Option<&JoinTables>,
    original_indices: Option<(&[usize], usize)>,
) -> Result<RecordingAssessment, RecordingRefusal> {
    let (mut assessment, _, _) = assess_with_input_retained(
        package,
        selected_protocol,
        bytes,
        selection,
        join_tables,
        original_indices,
    )?;
    // Raw incremental callers return here, before native retention. Both
    // owners publish references in the scope of the supplied recording.
    if let Some((indices, _)) = original_indices {
        lifecycle::remap_assessment_to_original(&mut assessment, indices, &mut |_, _| Ok(()))?;
    }
    Ok(assessment)
}

#[implements("FR-895-AC-52", "FR-895-AC-58")]
fn assess_with_input_retained<'a>(
    package: &CheckedPackage<'a, '_>,
    selected_protocol: Option<&str>,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    join_tables: Option<&JoinTables>,
    original_indices: Option<(&[usize], usize)>,
) -> Result<RetainedAssessment<'a>, RecordingRefusal> {
    // The general package-only raw API historically has no cancellation token.
    // Keep that explicit legacy policy while spending its actual original
    // allowance for new clock arithmetic, as its metadata owner already does.
    let mut package_clock = |kind, amount| {
        let input = match package {
            CheckedPackage::Source(_) => return Ok(()),
            CheckedPackage::Package(input) => input.as_ref(),
            CheckedPackage::PackageBorrowed(input) => *input,
        };
        let Some((original, _)) = input.reference_budget() else {
            return Err(RecordingRefusal::fault(
                "recording-package-original-budget",
                "package raw clock has its original allowance",
            ));
        };
        let mut budget = original.lock().map_err(|_| {
            RecordingRefusal::static_fault(
                "recording-package-original-budget",
                "original raw clock allowance is unavailable",
            )
        })?;
        super::recording_input::raw_budget_charge(
            &mut budget,
            kind,
            amount,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "recording-package-clock",
            },
        )
    };
    let clock = match package {
        CheckedPackage::Source(_) => None,
        _ => Some(&mut package_clock as &mut dyn FnMut(_, _) -> _),
    };
    assess_with_input_retained_clock(
        package,
        selected_protocol,
        bytes,
        selection,
        join_tables,
        original_indices,
        clock,
    )
}

#[implements("FR-895-AC-52", "FR-895-AC-58")]
fn assess_with_input_retained_clock<'a>(
    package: &CheckedPackage<'a, '_>,
    selected_protocol: Option<&str>,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    join_tables: Option<&JoinTables>,
    original_indices: Option<(&[usize], usize)>,
    clock_charge: Option<
        &mut dyn FnMut(
            filament_contract_model::NativeJoinChargeKind,
            u128,
        ) -> Result<(), RecordingRefusal>,
    >,
) -> Result<RetainedAssessment<'a>, RecordingRefusal> {
    assess_with_input_retained_by(
        package,
        selected_protocol,
        bytes,
        selection,
        join_tables,
        original_indices,
        RecordingCharges {
            charge: &mut |_, _| Ok(()),
            definition: &mut |raw| {
                let text = lifecycle::original_definition_text(raw, bytes)?;
                fsl_foundation::node_wire::node_key_from_text(text).map_err(|error| {
                    RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::NodeWire(
                        error,
                    ))
                })
            },
            clock_charge,
        },
    )
}

#[implements("FSpec-FR-737-AC-13", "FR-895-AC-63")]
fn assess_with_native_definitions<'a, M: fsl_eval::simulation::protocol::MemoryModel>(
    operations: &NativeRecordingOperations<M>,
    package: &CheckedPackage<'a, '_>,
    recording: SelectedRecording<'_>,
    join_tables: Option<&JoinTables>,
    native: NativeSubject<'_, 'a, M>,
) -> Result<RetainedAssessment<'a>, RecordingRefusal> {
    let SelectedRecording {
        selected_protocol,
        bytes,
        selection,
        original_indices,
    } = recording;
    let NativeSubject {
        system,
        original,
        cancel,
        locus,
    } = native;
    if !lifecycle::same_original_scope(package, selected_protocol, system) {
        return Err(RecordingRefusal::fault(
            "recording-original-native-scope",
            "original selected declaration",
        ));
    }
    assess_with_input_retained_by(
        package,
        Some(selected_protocol),
        bytes,
        selection,
        join_tables,
        original_indices,
        RecordingCharges {
            charge: &mut |kind, amount| {
                (operations.charge)(native, kind, amount)
                    .map_err(RecordingRefusal::native_prefix_failure)
            },
            definition: &mut |raw| {
                (operations.charge)(
                    native,
                    filament_contract_model::NativeJoinChargeKind::Work,
                    raw.source.len() as u128,
                )
                .map_err(RecordingRefusal::native_prefix_failure)?;
                let text = lifecycle::original_definition_text(raw, bytes)?;
                native_prefix::read_native_protocol_node_key(system, original, cancel, text, locus)
                    .map_err(RecordingRefusal::native_prefix_failure)
            },
            clock_charge: None,
        },
    )
}

#[implements("FSpec-FR-737-AC-13", "FR-895-AC-63")]
#[implements("FR-895-AC-52", "FR-895-AC-58", "FSpec-FR-737-AC-16")]
fn assess_with_input_retained_by<'a>(
    package: &CheckedPackage<'a, '_>,
    selected_protocol: Option<&str>,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    join_tables: Option<&JoinTables>,
    original_indices: Option<(&[usize], usize)>,
    charges: RecordingCharges<'_, '_>,
) -> Result<RetainedAssessment<'a>, RecordingRefusal> {
    // Keep canonical duplicate admission ahead of Value-backed evidence fields.
    // This is the supplied byte extent, not a new native authority allowance.
    let extent = u64::try_from(bytes.len()).map_err(|_| {
        RecordingRefusal::new("invalid-value", "recording byte extent exceeds u64", None)
    })?;
    filament_canonical::read(bytes, extent)
        .map_err(|error| RecordingRefusal::new("invalid-value", error.to_string(), None))?;
    // A `recommend` observation's member set, before typed defaults erase it.
    if let Ok(raw) = serde_json::from_slice::<serde_json::Value>(bytes) {
        lifecycle::recommend_shape(&raw, |position| {
            original_indices
                .and_then(|(indices, _)| indices.get(position).copied())
                .unwrap_or(position)
        })?;
    }
    let mut document: RecordingDocument = serde_json::from_slice(bytes)
        .map_err(|error| RecordingRefusal::new("invalid-value", error.to_string(), None))?;
    bind_evidence_ranges(&mut document, bytes)?;
    if document.format != FORMAT {
        return Err(RecordingRefusal::new(
            "invalid-value",
            "format must be filament.protocol-recording/1",
            None,
        ));
    }
    if let Some(selected) = selected_protocol {
        if document.protocol != selected {
            return Err(RecordingRefusal::new(
                "invalid-value",
                format!(
                    "recording names protocol `{}` instead of selected protocol `{selected}`",
                    document.protocol
                ),
                None,
            ));
        }
    }
    let protocol = resolve_protocol(package, &document.protocol)?.ok_or_else(|| {
        RecordingRefusal::new(
            "invalid-value",
            format!(
                "recording names protocol `{}` not held by the checked package",
                document.protocol
            ),
            None,
        )
    })?;
    admit_workflow_identity(
        &protocol,
        &mut document,
        selection.execution_instance,
        selection.workflow_bindings,
        original_indices,
    )?;
    assess_admitted_input(
        (package, &protocol),
        document,
        selection,
        join_tables,
        bytes.len(),
        original_indices.map(|(indices, _)| indices),
        charges,
    )
    .map(|(assessment, admitted)| (assessment, admitted, protocol))
    .map_err(|mut refusal| {
        refusal.header_admitted = true;
        refusal
    })
}

#[implements("FR-990-AC-12")]
#[implements("FR-895-AC-58")]
#[implements("FSpec-FR-737-AC-13", "FR-895-AC-63")]
#[implements("FR-991-AC-4", "FSpec-FR-737-AC-16")]
#[implements("FR-895-AC-52")]
#[implements("FR-895-AC-71", "FR-990-AC-21", "FSpec-FR-059-AC-16")]
fn assess_admitted_input<'tables>(
    (package, protocol): (&CheckedPackage<'_, '_>, &CheckedProtocol<'_>),
    mut document: RecordingDocument<'tables>,
    selection: RecordingSelection<'_>,
    join_tables: Option<&'tables JoinTables>,
    input_bytes: usize,
    original_indices: Option<&[usize]>,
    RecordingCharges {
        charge,
        definition,
        clock_charge,
    }: RecordingCharges<'_, '_>,
) -> Result<(RecordingAssessment, lifecycle::AdmittedRecording), RecordingRefusal> {
    let RecordingSelection {
        monitor_requirement,
        population,
        capacities,
        compensation_limits,
        cancel,
        accounting,
        ..
    } = selection;
    let bounds = fsl_replay_spine::route::route_bounds(accounting, cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    document.join_tables = match join_tables {
        Some(tables) => Cow::Borrowed(tables),
        None => Cow::Owned(predicate_join_tables(package, protocol, &exec)?),
    };
    let mut document = document;
    let Some(closed) = admitted_closure_closed(&document.closure.state) else {
        return Err(RecordingRefusal::new(
            "invalid-value",
            "closure state must be open, closed, incomplete or contradicted",
            None,
        ));
    };
    let requirement = RequirementEnv {
        monitor: monitor_requirement,
        cancel,
        accounting,
        closed,
    };
    validate_population(protocol, &document, population)?;
    let closure_scope_complete = validate_closure_premises(protocol, &document, population)?;

    let roles: BTreeSet<&str> = protocol
        .roles
        .iter()
        .map(|role| role.name.as_str())
        .collect();
    let nodes = protocol_node_kinds(protocol);
    for (position, observation) in document.observations.iter_mut().enumerate() {
        if !roles.contains(observation.role.as_str()) {
            return Err(RecordingRefusal::new(
                "missing-name",
                format!("undeclared role `{}`", observation.role),
                Some(position),
            ));
        }
        if let Some(role_instance) = &observation.role_instance {
            if role_instance.authority.is_empty() || role_instance.identity.is_empty() {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    "role_instance requires nonempty authority and identity",
                    Some(position),
                ));
            }
            if !protocol
                .roles
                .iter()
                .find(|role| role.name == observation.role)
                .is_some_and(|role| role.replicated)
            {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    format!(
                        "static role `{}` cannot name a role_instance",
                        observation.role
                    ),
                    Some(position),
                ));
            }
        }
        let Some((expected_kind, checked_node)) = nodes.get(observation.node.as_str()) else {
            if observation.kind == ObservationKind::Recommend {
                return Err(lifecycle::unresolved_recommend_node(
                    original_indices.map_or(position, |indices| indices[position]),
                ));
            }
            return Err(RecordingRefusal::new(
                "missing-name",
                format!("unknown protocol node `{}`", observation.node),
                Some(position),
            ));
        };
        observation.checked_node = Some(*checked_node);
        if observation.kind == ObservationKind::Recommend {
            lifecycle::admit_recommend(
                protocol,
                observation,
                original_indices.map_or(position, |indices| indices[position]),
            )?;
        }
        if let Some(actual_kind) = observation.kind.protocol_node_kind() {
            if actual_kind != expected_kind {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    format!(
                        "observation kind `{}` names a `{expected_kind}` node",
                        observation.kind.label()
                    ),
                    Some(position),
                ));
            }
        }
    }
    lifecycle::admit_definitions(
        protocol,
        &mut document,
        original_indices,
        charge,
        definition,
    )?;
    validate_local_order(protocol, &document)?;
    validate_correlations(&document)?;
    let effect_keys = validate_identities(protocol, &document, original_indices)?;
    classify_forward_replays(&mut document, charge)?;
    let closure_scope_complete =
        closure_scope_complete && workflow_closure_scope_complete(protocol, &document, charge)?;
    validate_observed_population_members(protocol, &document, population)?;
    check_recording_compensation_limits(protocol, &document, compensation_limits)?;

    let mut facts = recording_facts(protocol, &document);
    let duplicate_effects = effects::assess(protocol, &document, &effect_keys, &mut facts, charge)?;
    let (mut obligations, finish_absence) = assess_obligations(
        requirement,
        package,
        protocol,
        &document,
        capacities,
        closure_scope_complete,
        &exec,
        match clock_charge {
            Some(original) => original,
            None => charge,
        },
    )?;
    add_fanout_control_obligations(protocol, &document, population, &mut obligations)?;
    obligations.extend(duplicate_effects);
    let decisive = decisive_obligation_before_publication(&obligations);
    let decisive_finish_absence = decisive.is_some_and(|index| {
        finish_absence == Some(index)
            || matches!(
                &obligations[index].publication_key.subject,
                Subject::Closure
            )
    });
    let trace_position = decisive.and_then(|index| obligations[index].deciding_position());
    let decisive_obligation = decisive.map(|index| publication_position(&obligations, index));
    let any_violated = obligations
        .iter()
        .any(|entry| entry.verdict == RecordingVerdict::Violated);
    let all_satisfied = obligations
        .iter()
        .all(|entry| entry.verdict == RecordingVerdict::Satisfied);
    let (label, basis, cause, complete) = if any_violated {
        ("refuted", "decisive-counterexample", None, false)
    } else if protocol.on_each {
        ("inconclusive", "unsettled", Some("incomplete-input"), false)
    } else if all_satisfied && document.closure.state == "closed" && closure_scope_complete {
        ("proved", "closed-scope", None, true)
    } else {
        (
            "inconclusive",
            "unsettled",
            Some(if !closure_scope_complete {
                "incomplete-closure-scope"
            } else {
                "open-history"
            }),
            false,
        )
    };
    // Publication order is applied only now, after every fact above is selected
    // (FR-990-AC-12); source and package adapters then agree.
    sort_for_publication(&mut obligations);
    let admitted = lifecycle::AdmittedRecording {
        original_indices: None,
        original_count: document.observations.len(),
        join_tables: match document.join_tables {
            Cow::Owned(tables) => Some(tables),
            Cow::Borrowed(_) => None,
        },
        recording_identity: document._identity,
        input_bytes,
        protocol: document.protocol,
        execution_instance: document.execution_instance,
        observations: document.observations,
        local_order: document.local_order,
        correlations: document.correlations,
        lifecycle: document.lifecycle,
    };
    let assessment = RecordingAssessment {
        obligations,
        facts,
        closure: RecordingClosure {
            state: document.closure.state,
            premises: document.closure.premises,
            producer: "recording",
        },
        global: RecordingGlobalResult {
            label: label.to_owned(),
            basis: basis.to_owned(),
            complete,
            cause: cause.map(str::to_owned),
        },
        trace_position,
        decisive_obligation,
        closure_scope_complete,
        decisive_finish_absence,
        native: None,
        safe_output: None,
        checked_counterexample: std::sync::OnceLock::new(),
    };
    Ok((assessment, admitted))
}

/// Refuse before constructing assessment entries when an FR-059 compensation
/// scope exceeds one of its request limits.
#[implements("FR-059-AC-11")]
#[implements("FR-636-AC-12")]
#[implements("FSpec-FR-737-AC-14")]
fn check_recording_compensation_limits(
    protocol: &CheckedProtocol<'_>,
    document: &RecordingDocument,
    limits: &RecordingCompensationLimits,
) -> Result<(), RecordingRefusal> {
    use fsl_replay_base::result::terminal_data::ModelCheckLimit;

    let check = |actual: usize,
                 supplied: Option<std::num::NonZeroU64>,
                 default: u64,
                 limit: ModelCheckLimit|
     -> Result<(), RecordingRefusal> {
        let ceiling = supplied.map_or(default, std::num::NonZeroU64::get);
        let actual = u64::try_from(actual).unwrap_or(u64::MAX);
        if actual > ceiling {
            Err(RecordingRefusal::limit_reached(limit, ceiling, actual))
        } else {
            Ok(())
        }
    };

    if !protocol.obligations.compensations.is_empty() {
        check(
            protocol.controls.controls().len(),
            limits.max_compensation_order_nodes,
            40_000,
            ModelCheckLimit::CompensationMaxOrderNodes,
        )?;
        check(
            protocol.edges.len(),
            limits.max_compensation_order_edges,
            100_000,
            ModelCheckLimit::CompensationMaxOrderEdges,
        )?;
    }

    for observation in document
        .observations
        .iter()
        .filter(|observation| observation.kind == ObservationKind::Effect)
    {
        let definitions = protocol
            .obligations
            .compensations
            .iter()
            .filter(|template| {
                protocol_node_name(protocol, template.effect().index()) == observation.node
            })
            .count();
        if definitions > 0 {
            check(
                definitions,
                limits.max_compensation_definitions,
                10_000,
                ModelCheckLimit::CompensationMaxDefinitions,
            )?;
        }
    }

    let mut registrations =
        BTreeMap::<Option<WorkflowInstanceKey>, BTreeSet<(usize, String)>>::new();
    let mut attempts =
        BTreeMap::<(Option<WorkflowInstanceKey>, Option<usize>, String), BTreeSet<String>>::new();
    for observation in &document.observations {
        match observation.kind {
            ObservationKind::Effect => {
                let Some(registration) = observation.keys.get("registration") else {
                    continue;
                };
                for (index, template) in protocol.obligations.compensations.iter().enumerate() {
                    if observation.checked_node == Some(template.effect()) {
                        registrations
                            .entry(observation.instance.clone())
                            .or_default()
                            .insert((index, registration.to_string()));
                    }
                }
            }
            ObservationKind::CompensationAttempt => {
                let (Some(registration), Some(attempt)) = (
                    observation.keys.get("registration"),
                    observation.keys.get("compensation_attempt"),
                ) else {
                    continue;
                };
                attempts
                    .entry((
                        observation.instance.clone(),
                        observation.compensation_definition,
                        registration.to_string(),
                    ))
                    .or_default()
                    .insert(attempt.to_string());
            }
            _ => {}
        }
    }
    for keys in registrations.values() {
        check(
            keys.len(),
            limits.max_compensation_registrations,
            10_000,
            ModelCheckLimit::CompensationMaxRegistrations,
        )?;
    }
    for keys in attempts.values() {
        check(
            keys.len(),
            limits.max_compensation_attempts,
            10_000,
            ModelCheckLimit::CompensationMaxAttempts,
        )?;
    }

    let identity_bytes = document.observations.iter().flat_map(|observation| {
        observation
            .instance
            .as_ref()
            .map(serde_json::to_vec)
            .into_iter()
            .chain(observation.role_instance.as_ref().map(serde_json::to_vec))
            .chain(observation.keys.values().map(serde_json::to_vec))
    });
    for bytes in identity_bytes {
        let size = bytes.map(|bytes| bytes.len()).unwrap_or(usize::MAX);
        check(
            size,
            limits.max_compensation_identity_bytes,
            65_536,
            ModelCheckLimit::CompensationMaxIdentityBytes,
        )?;
    }
    Ok(())
}

/// Select in assessment order; publication order never chooses the deciding row.
fn decisive_obligation_before_publication(obligations: &[RecordingObligation]) -> Option<usize> {
    let first_with_observation = |kind: &str, cause: Option<RecordingCause>| {
        obligations
            .iter()
            .position(|entry| {
                entry.obligation.kind == kind
                    && entry.verdict == RecordingVerdict::Violated
                    && cause.is_none_or(|cause| entry.cause == Some(cause))
            })
            .filter(|index| !obligations[*index].witness.is_empty())
    };
    first_with_observation("causal-edge", Some(RecordingCause::Misordered))
        .or_else(|| first_with_observation("causal-order", None))
        .or_else(|| {
            obligations
                .iter()
                .position(|entry| entry.verdict == RecordingVerdict::Violated)
        })
}

fn publication_compare(
    left: &RecordingObligation,
    right: &RecordingObligation,
) -> std::cmp::Ordering {
    left.publication_key.compare(
        left.obligation.instance.as_ref(),
        left.obligation.role_instance.as_ref(),
        &right.publication_key,
        right.obligation.instance.as_ref(),
        right.obligation.role_instance.as_ref(),
    )
}

/// Locate the actual selected row in the stable publication permutation without
/// copying its checked identity or allocating a second row owner.
fn publication_position(obligations: &[RecordingObligation], selected: usize) -> usize {
    obligations
        .iter()
        .enumerate()
        .filter(|(index, entry)| {
            let order = publication_compare(entry, &obligations[selected]);
            order.is_lt() || (order.is_eq() && *index < selected)
        })
        .count()
}

/// Order obligations by their checked publication key; equal rows are all kept.
#[implements("FR-990-AC-12", "FR-990-AC-13", "FR-990-AC-14")]
pub(super) fn sort_for_publication(obligations: &mut [RecordingObligation]) {
    obligations.sort_by(publication_compare);
}

fn recording_member(member: &ActivatedRoleMember) -> RecordingRoleInstance {
    RecordingRoleInstance {
        authority: member.authority.clone(),
        identity: member.identity.clone(),
    }
}

fn population_instance(group: &ActivatedRolePopulation) -> Option<WorkflowInstanceKey> {
    group
        .instance
        .as_ref()
        .and_then(|value| WorkflowInstanceKey::read(value).ok())
}

fn validate_population(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    population: Option<&[ActivatedRolePopulation]>,
) -> Result<(), RecordingRefusal> {
    let Some(population) = population else {
        return Ok(());
    };
    let on_each = protocol.on_each;
    let mut groups = BTreeSet::new();
    for group in population {
        let Some(role) = protocol.roles.iter().find(|role| role.name == group.role) else {
            return Err(RecordingRefusal::new(
                "missing-name",
                format!(
                    "activated population names undeclared role `{}`",
                    group.role
                ),
                None,
            ));
        };
        if !role.replicated {
            return Err(RecordingRefusal::new(
                "invalid-value",
                format!(
                    "static role `{}` cannot have an activated population",
                    group.role
                ),
                None,
            ));
        }
        if group.role.is_empty()
            || group
                .instance
                .as_ref()
                .is_some_and(|instance| WorkflowInstanceKey::read(instance).is_err())
            || group
                .members
                .iter()
                .any(|member| member.authority.is_empty() || member.identity.is_empty())
        {
            return Err(RecordingRefusal::new(
                "invalid-value",
                "activated population role, instance, authority and identity must be nonempty",
                None,
            ));
        }
        if group.instance.is_some() != on_each {
            return Err(RecordingRefusal::new(
                "invalid-value",
                "activated population instance must match the protocol activation scope",
                None,
            ));
        }
        if !groups.insert((group.role.as_str(), population_instance(group))) {
            return Err(RecordingRefusal::new(
                "invalid-value",
                format!("activated population repeats role `{}`", group.role),
                None,
            ));
        }
        let members: BTreeSet<_> = group.members.iter().collect();
        if members.len() != group.members.len() {
            return Err(RecordingRefusal::new(
                "invalid-value",
                format!(
                    "activated population repeats a member of role `{}`",
                    group.role
                ),
                None,
            ));
        }
    }
    let required_roles = protocol
        .controls
        .controls()
        .iter()
        .filter(|control| {
            control.kind() == filament_semantic_value::protocol::ProtocolNodeKind::Branch
        })
        .flat_map(|control| {
            let node = format!("{}::{}", protocol.name, control.path().join("::"));
            protocol.owners.iter().filter_map(move |owner| {
                let role = protocol.roles.get(owner.role())?;
                (role.replicated
                    && protocol_node_name(protocol, owner.node().index())
                        .starts_with(&format!("{node}::")))
                .then_some(role.name.as_str())
            })
        })
        .collect::<BTreeSet<_>>();
    let recorded_instances = document
        .observations
        .iter()
        .filter_map(|observation| observation.instance.clone())
        .collect::<BTreeSet<_>>();
    if on_each
        && document
            .observations
            .iter()
            .any(|observation| observation.instance.is_none())
    {
        return Err(RecordingRefusal::new(
            "invalid-value",
            "an on-each recording observation has no instance key",
            None,
        ));
    }
    for group in population {
        if let Some(instance) = population_instance(group) {
            if !recorded_instances.contains(&instance) {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    format!(
                        "activated population for role `{}` names unrecorded instance {instance:?}",
                        group.role
                    ),
                    None,
                ));
            }
        }
    }
    let instance_groups: BTreeSet<Option<&WorkflowInstanceKey>> = if on_each {
        recorded_instances.iter().map(Some).collect()
    } else {
        BTreeSet::from([None])
    };
    for instance in instance_groups {
        for role in &required_roles {
            if !population.iter().any(|group| {
                group.role.as_str() == *role && population_instance(group).as_ref() == instance
            }) {
                let detail = instance.map_or_else(
                    || format!("activated population has no entry for fan-out role `{role}`"),
                    |instance| {
                        format!(
                            "activated population has no entry for fan-out role `{role}` in instance {instance:?}"
                        )
                    },
                );
                return Err(RecordingRefusal::new("missing-member", detail, None));
            }
        }
    }
    Ok(())
}

fn validate_observed_population_members(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    population: Option<&[ActivatedRolePopulation]>,
) -> Result<(), RecordingRefusal> {
    let Some(population) = population else {
        return Ok(());
    };
    for observation in &document.observations {
        let Some(member) = &observation.role_instance else {
            continue;
        };
        let replicated = protocol
            .roles
            .iter()
            .find(|role| role.name == observation.role)
            .is_some_and(|role| role.replicated);
        if !replicated {
            continue;
        }
        let listed = population.iter().any(|group| {
            group.role == observation.role
                && (!protocol.on_each
                    || population_instance(group).as_ref() == observation.instance.as_ref())
                && group.members.iter().any(|candidate| {
                    candidate.authority == member.authority && candidate.identity == member.identity
                })
        });
        if !listed {
            return Err(RecordingRefusal::new(
                "invalid-value",
                format!(
                    "recording observation at `{}` names role `{}` member {}:{} outside the activated population",
                    observation.node, observation.role, member.authority, member.identity
                ),
                None,
            ));
        }
    }
    Ok(())
}

/// The replicated roles that own a node beneath the control `node`.
fn fanout_roles_under<'p>(protocol: &'p CheckedProtocol, node: &str) -> BTreeSet<&'p str> {
    protocol
        .owners
        .iter()
        .filter_map(|owner| {
            let role = protocol.roles.get(owner.role())?;
            if !role.replicated
                || !protocol_node_name(protocol, owner.node().index())
                    .starts_with(&format!("{node}::"))
            {
                return None;
            }
            Some(role.name.as_str())
        })
        .collect()
}

/// Whether a `case` or `branch` control of `protocol` fans out over a
/// replicated role.
fn has_fanout_scope(protocol: &CheckedProtocol) -> bool {
    protocol.controls.controls().iter().any(|control| {
        matches!(
            control.kind(),
            filament_semantic_value::protocol::ProtocolNodeKind::Case
                | filament_semantic_value::protocol::ProtocolNodeKind::Branch
        ) && !fanout_roles_under(
            protocol,
            &format!("{}::{}", protocol.name, control.path().join("::")),
        )
        .is_empty()
    })
}

#[ix_trace_rs::string_edge]
#[implements("FR-990-AC-6")]
fn validate_closure_premises(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    population: Option<&[ActivatedRolePopulation]>,
) -> Result<bool, RecordingRefusal> {
    if document.closure.state != "closed" {
        // FR-990-AC-9: an unstated population leaves the scope incomplete
        // whatever the closure state.
        return Ok(!(population.is_none() && has_fanout_scope(protocol)));
    }
    let on_each = protocol.on_each;
    let instances = if on_each {
        document
            .observations
            .iter()
            .filter_map(|observation| observation.instance.clone())
            .map(Some)
            .collect::<BTreeSet<_>>()
    } else {
        BTreeSet::from([None])
    };
    if on_each
        && document
            .observations
            .iter()
            .any(|observation| observation.instance.is_none())
    {
        return Err(RecordingRefusal::new(
            "invalid-value",
            "an on-each recording observation has no instance key",
            None,
        ));
    }

    let mut expected = BTreeSet::new();
    let mut has_unresolved_fanout_scope = false;
    let Some((_, finish)) = &protocol.finish else {
        return Err(RecordingRefusal::new(
            "established-invariant-broken",
            "the checked protocol has no finish terminal",
            None,
        ));
    };
    let finish_node = format!("{}::{finish}", protocol.name);
    for instance in &instances {
        expected.insert(RecordingPremise {
            kind: RecordingPremiseKind::Execution,
            instance: instance.clone(),
            node: finish_node.clone(),
            role_instance: None,
        });
        for control in protocol.controls.controls() {
            if !matches!(
                control.kind(),
                filament_semantic_value::protocol::ProtocolNodeKind::Case
                    | filament_semantic_value::protocol::ProtocolNodeKind::Branch
            ) {
                continue;
            }
            let node = format!("{}::{}", protocol.name, control.path().join("::"));
            let fanout_roles = fanout_roles_under(protocol, &node);
            let members = document
                .observations
                .iter()
                .filter(|observation| {
                    (!on_each || observation.instance == *instance)
                        && fanout_roles.contains(observation.role.as_str())
                        && observation.node.starts_with(&format!("{node}::"))
                })
                .collect::<Vec<_>>();
            if fanout_roles.is_empty() {
                expected.insert(RecordingPremise {
                    kind: RecordingPremiseKind::Branch,
                    instance: instance.clone(),
                    node,
                    role_instance: None,
                });
            } else {
                let mut role_instances = BTreeSet::new();
                if let Some(population) = population {
                    for role in &fanout_roles {
                        for entry in population.iter().filter(|entry| {
                            entry.role == *role
                                && population_instance(entry).as_ref() == instance.as_ref()
                        }) {
                            role_instances.extend(entry.members.iter().map(recording_member));
                        }
                    }
                } else {
                    has_unresolved_fanout_scope = true;
                    for observation in members {
                        let Some(role_instance) = &observation.role_instance else {
                            return Err(RecordingRefusal::new(
                                "invalid-value",
                                format!(
                                    "fan-out observation at `{}` has no role_instance",
                                    observation.node
                                ),
                                None,
                            ));
                        };
                        role_instances.insert(role_instance.clone());
                    }
                }
                for role_instance in role_instances {
                    expected.insert(RecordingPremise {
                        kind: RecordingPremiseKind::Branch,
                        instance: instance.clone(),
                        node: node.clone(),
                        role_instance: Some(role_instance),
                    });
                }
            }
        }
    }

    for observation in &document.observations {
        if observation.kind != ObservationKind::Effect {
            continue;
        }
        let Some(template) = protocol.obligations.compensations.iter().find(|template| {
            protocol_node_name(protocol, template.effect().index()) == observation.node
        }) else {
            continue;
        };
        if !observation.keys.contains_key("registration") {
            return Err(RecordingRefusal::new(
                "invalid-value",
                format!(
                    "compensation registration at `{}` has no registration key",
                    observation.node
                ),
                None,
            ));
        }
        let identity = RecordingPremise {
            kind: RecordingPremiseKind::Workflow,
            instance: if on_each {
                observation.instance.clone()
            } else {
                None
            },
            node: observation.node.clone(),
            role_instance: None,
        };
        expected.insert(identity);
        let _ = template;
    }

    let actual = &document.closure.premises;
    let actual_set: BTreeSet<_> = actual.iter().cloned().collect();
    if actual.len() != actual_set.len() {
        return Err(RecordingRefusal::new(
            "invalid-value",
            "closure premise set contains a duplicate premise",
            None,
        ));
    }
    if actual_set != expected {
        let missing: Vec<_> = expected.difference(&actual_set).cloned().collect();
        let extra: Vec<_> = actual_set.difference(&expected).cloned().collect();
        return Err(RecordingRefusal::new(
            "invalid-value",
            format!(
                "closure premise set does not match protocol scope (missing: {missing:?}; extra: {extra:?})"
            ),
            None,
        ));
    }

    let unresolved_fanout =
        population.is_none() && actual.iter().any(|premise| premise.role_instance.is_some());
    Ok(!unresolved_fanout && !has_unresolved_fanout_scope && !(on_each && instances.is_empty()))
}

/// Count actual admitted workflow subjects, rather than equal replay rows.
/// Contradictory complete-key facts have already refused in identity admission.
#[implements("FSpec-FR-737-AC-14", "FR-895-AC-62", "FR-991-AC-4")]
fn workflow_closure_scope_complete(
    protocol: &CheckedProtocol<'_>,
    document: &RecordingDocument<'_>,
    charge: &mut dyn FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<bool, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind::Work;
    if document.closure.state != "closed" || protocol.obligations.compensations.is_empty() {
        return Ok(true);
    }
    let mut observations = document.observations.iter().enumerate();
    loop {
        charge(Work, 1)?;
        let Some((position, observation)) = observations.next() else {
            break;
        };
        if observation.kind != ObservationKind::Effect {
            continue;
        }
        charge(Work, protocol.obligations.compensations.len() as u128 + 1)?;
        if !protocol
            .obligations
            .compensations
            .iter()
            .any(|template| Some(template.effect()) == observation.checked_node)
        {
            continue;
        }
        let mut previous = document.observations[..position].iter();
        loop {
            charge(Work, 1)?;
            let Some(previous) = previous.next() else {
                break;
            };
            if previous.kind != ObservationKind::Effect
                || previous.checked_node != observation.checked_node
            {
                continue;
            }
            charge_comparison(previous, Some(observation), charge)?;
            if previous.instance == observation.instance
                && !lifecycle::replay(previous, observation)
            {
                // One FR990 premise cannot close two distinct registrations.
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Classify equal admitted actions in role order, not observation-array order.
/// The representative precedes every alias in the original causal relation.
#[implements("FR-895-AC-42", "FSpec-FR-737-AC-14", "FR-895-AC-62")]
fn classify_forward_replays(
    document: &mut RecordingDocument<'_>,
    charge: &mut dyn FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<(), RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind::Work;
    let observations = &mut document.observations;
    let mut orders = document.local_order.values();
    loop {
        charge(Work, 1)?;
        let Some(order) = orders.next() else {
            break;
        };
        let mut positions = order.iter().copied().enumerate();
        loop {
            charge(Work, 1)?;
            let Some((rank, position)) = positions.next() else {
                break;
            };
            let observation = &observations[position];
            if observation.kind.protocol_node_kind().is_none() {
                continue;
            }
            charge_comparison(observation, None, charge)?;
            if lifecycle::replay_identity(observation).is_none() {
                continue;
            }
            let mut replay_of = None;
            let mut previous_positions = order[..rank].iter();
            loop {
                charge(Work, 1)?;
                let Some(previous) = previous_positions.next() else {
                    break;
                };
                let earlier = &observations[*previous];
                if earlier.kind != observation.kind
                    || earlier.checked_node != observation.checked_node
                {
                    continue;
                }
                charge_comparison(earlier, Some(observation), charge)?;
                if lifecycle::replay(earlier, observation) {
                    replay_of = Some(*previous);
                    break;
                }
            }
            observations[position].replay_of = replay_of;
        }
    }
    Ok(())
}

#[implements("FR-894-AC-3", "FR-894-AC-5")]
fn recording_facts(protocol: &CheckedProtocol, document: &RecordingDocument) -> Vec<RecordingFact> {
    let mut facts = Vec::new();

    for (position, observation) in document.observations.iter().enumerate() {
        match observation.kind {
            ObservationKind::Attempt => {
                if let (Some(attempt), Some(outcome)) = (
                    observation.keys.get("attempt"),
                    observation.outcome.as_ref(),
                ) {
                    facts.push(RecordingFact::AttemptOutcome {
                        attempt: attempt.clone(),
                        registration: None,
                        retry_of: observation.keys.get("retry_of").cloned(),
                        outcome: outcome.clone(),
                        observation: position,
                    });
                }
            }
            ObservationKind::CompensationAttempt => {
                if let (Some(attempt), Some(outcome)) = (
                    observation.keys.get("compensation_attempt"),
                    observation.outcome.as_ref(),
                ) {
                    facts.push(RecordingFact::AttemptOutcome {
                        attempt: attempt.clone(),
                        registration: observation.keys.get("registration").cloned(),
                        retry_of: observation.keys.get("retry_of").cloned(),
                        outcome: outcome.clone(),
                        observation: position,
                    });
                }
            }
            ObservationKind::Recovery => {
                if let (Some(registration), Some(outcome)) = (
                    observation.keys.get("registration"),
                    observation.outcome.as_ref(),
                ) {
                    facts.push(RecordingFact::Recovery {
                        registration: registration.clone(),
                        outcome: outcome.clone(),
                        observation: position,
                    });
                }
            }
            _ => {}
        }
    }

    for duplicate in duplicate_deliveries(protocol, document) {
        facts.push(RecordingFact::DuplicateDelivery {
            channel: duplicate.channel,
            message: duplicate.message,
            delivery_keys: duplicate.delivery_keys,
            value: "duplicate".to_owned(),
        });
    }

    facts
}

struct DuplicateDeliveryEvidence {
    channel: String,
    message: serde_json::Value,
    delivery_keys: Vec<serde_json::Value>,
}

fn duplicate_deliveries(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
) -> Vec<DuplicateDeliveryEvidence> {
    let mut received = BTreeMap::<
        (String, String),
        (serde_json::Value, BTreeMap<String, serde_json::Value>),
    >::new();
    for pair in &document.correlations {
        let send = &document.observations[pair.send];
        let receive = &document.observations[pair.receive];
        let (Some(message), Some(received_message), Some(delivery)) = (
            send.keys.get("message"),
            receive.keys.get("message"),
            receive.keys.get("delivery"),
        ) else {
            continue;
        };
        if message != received_message {
            continue;
        }
        let Some(channel) = channel_for_send(protocol, send) else {
            continue;
        };
        let deliveries = received
            .entry((channel.to_owned(), message.to_string()))
            .or_insert_with(|| (message.clone(), BTreeMap::new()));
        deliveries
            .1
            .entry(delivery.to_string())
            .or_insert_with(|| delivery.clone());
    }

    received
        .into_iter()
        .filter_map(|((channel_name, _), (message, deliveries))| {
            let declared = protocol
                .channels
                .iter()
                .any(|entry| entry.name == channel_name);
            if deliveries.len() < 2 || !declared {
                return None;
            }
            Some(DuplicateDeliveryEvidence {
                channel: channel_name,
                message,
                delivery_keys: deliveries.into_values().collect(),
            })
        })
        .collect()
}

fn channel_for_send<'a>(protocol: &'a CheckedProtocol, send: &Observation) -> Option<&'a str> {
    let via = protocol.vias.iter().find(|via| {
        send.node
            .ends_with(&protocol_node_name(protocol, via.node().index()))
    })?;
    Some(via.channel())
}

fn protocol_node_kinds(protocol: &CheckedProtocol) -> BTreeMap<String, (String, ProtocolNodeId)> {
    let mut nodes = BTreeMap::new();
    for control in protocol.controls.controls() {
        nodes.insert(
            format!("{}::{}", protocol.name, control.path().join("::")),
            (control.kind().label().to_owned(), control.node()),
        );
    }
    if let Some((node, finish)) = &protocol.finish {
        nodes.insert(
            format!("{}::{}", protocol.name, finish),
            ("finish".to_owned(), *node),
        );
    }
    nodes
}

fn protocol_node_ids(protocol: &CheckedProtocol) -> BTreeMap<String, ProtocolNodeId> {
    let mut nodes = BTreeMap::new();
    for control in protocol.controls.controls() {
        nodes.insert(
            format!("{}::{}", protocol.name, control.path().join("::")),
            control.node(),
        );
    }
    if let Some((node, finish)) = &protocol.finish {
        nodes.insert(format!("{}::{finish}", protocol.name), *node);
    }
    nodes
}

fn validate_local_order(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
) -> Result<(), RecordingRefusal> {
    let roles: BTreeSet<&str> = protocol
        .roles
        .iter()
        .map(|role| role.name.as_str())
        .collect();
    let mut seen = BTreeSet::new();
    let mut ordered_positions = BTreeSet::new();
    for (role, positions) in &document.local_order {
        if !roles.contains(role.as_str()) {
            return Err(RecordingRefusal::new(
                "missing-name",
                format!("local_order names undeclared role `{role}`"),
                None,
            ));
        }
        for position in positions {
            if *position >= document.observations.len() {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    format!("/local_order/{role} names absent observation {position}"),
                    Some(*position),
                ));
            }
            if !seen.insert((role, position)) {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    format!("/local_order/{role} repeats observation {position}"),
                    Some(*position),
                ));
            }
            if !ordered_positions.insert(*position) {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    format!("observation {position} occurs in multiple local orders"),
                    Some(*position),
                ));
            }
            if document.observations[*position].role != *role {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    format!("/local_order/{role} contradicts observation role"),
                    Some(*position),
                ));
            }
        }
    }
    if ordered_positions.len() != document.observations.len() {
        return Err(RecordingRefusal::new(
            "invalid-value",
            "local_order must place every observation exactly once",
            None,
        ));
    }
    Ok(())
}

fn validate_correlations(document: &RecordingDocument) -> Result<(), RecordingRefusal> {
    let mut receives = BTreeSet::new();
    for (index, pair) in document.correlations.iter().enumerate() {
        let send = document.observations.get(pair.send);
        let receive = document.observations.get(pair.receive);
        if !matches!(send.map(|entry| entry.kind), Some(ObservationKind::Send))
            || !matches!(
                receive.map(|entry| entry.kind),
                Some(ObservationKind::Receive)
            )
        {
            return Err(RecordingRefusal::new(
                "invalid-value",
                format!("/correlations/{index} must pair a send with a receive"),
                None,
            ));
        }
        if !receives.insert(pair.receive) {
            return Err(RecordingRefusal::new(
                "invalid-value",
                format!("/correlations/{index} repeats a receive"),
                Some(pair.receive),
            ));
        }
    }
    Ok(())
}

#[implements("FR-895-AC-47")]
#[implements("FR-895-AC-53")]
#[implements("FSpec-FR-737-AC-14", "FR-895-AC-62")]
#[implements("FR-895-AC-71", "FSpec-FR-059-AC-16")]
fn validate_identities(
    protocol: &CheckedProtocol<'_>,
    document: &RecordingDocument,
    original_indices: Option<&[usize]>,
) -> Result<BTreeMap<usize, effects::EffectKey>, RecordingRefusal> {
    let mut effect_keys = BTreeMap::new();
    let mut facts = BTreeMap::<
        (
            String,
            String,
            Option<WorkflowInstanceKey>,
            Option<usize>,
            Option<String>,
        ),
        &Observation,
    >::new();
    let compensation_effect_nodes = protocol
        .obligations
        .compensations
        .iter()
        .map(|template| protocol_node_name(protocol, template.effect().index()))
        .collect::<BTreeSet<_>>();
    let mut registration_effects =
        BTreeMap::<(Option<WorkflowInstanceKey>, String), serde_json::Value>::new();
    let mut messages =
        BTreeMap::<String, (Option<WorkflowInstanceKey>, Option<serde_json::Value>)>::new();
    let mut deliveries = BTreeMap::<String, (String, Option<WorkflowInstanceKey>)>::new();
    for (position, observation) in document.observations.iter().enumerate() {
        match observation.kind {
            ObservationKind::Send | ObservationKind::Receive => {
                let (Some(message_key), Some(delivery_key)) = (
                    observation.keys.get("message"),
                    observation.keys.get("delivery"),
                ) else {
                    return Err(RecordingRefusal::new(
                        "invalid-value",
                        "send and receive observations require message and delivery keys",
                        Some(position),
                    ));
                };
                let message = message_key.to_string();
                let message_facts = (observation.instance.clone(), observation.record.clone());
                if let Some(existing) = messages.get(&message) {
                    if existing != &message_facts {
                        return Err(RecordingRefusal::new(
                            "invalid-value",
                            "message key is reused with contradictory facts",
                            Some(position),
                        ));
                    }
                } else {
                    messages.insert(message.clone(), message_facts);
                }
                let delivery = delivery_key.to_string();
                let delivery_facts = (message, observation.instance.clone());
                if let Some(existing) = deliveries.get(&delivery) {
                    if existing != &delivery_facts {
                        return Err(RecordingRefusal::new(
                            "invalid-value",
                            "delivery key is reused with contradictory facts",
                            Some(position),
                        ));
                    }
                } else {
                    deliveries.insert(delivery, delivery_facts);
                }
            }
            ObservationKind::Attempt if !observation.keys.contains_key("attempt") => {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    "attempt observation requires an attempt key",
                    Some(position),
                ));
            }
            ObservationKind::Effect
                if !observation.keys.contains_key("business_effect")
                    || !observation.keys.contains_key("attempt")
                    || observation.instance.is_none()
                    || observation.occurrence.is_none() =>
            {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    "effect observation requires instance, occurrence, attempt and business-effect identities",
                    Some(position),
                ));
            }
            ObservationKind::Effect => {
                let original = original_indices.map_or(position, |indices| indices[position]);
                let key = effects::read_key(&observation.keys["business_effect"], original)?;
                effect_keys.insert(position, key);
            }
            ObservationKind::CompensationAttempt
                if !observation.keys.contains_key("compensation_attempt")
                    || !observation.keys.contains_key("registration") =>
            {
                return Err(RecordingRefusal::new(
                    "invalid-value",
                    "compensation attempt requires attempt and registration keys",
                    Some(position),
                ));
            }
            ObservationKind::CompensationAttempt => {
                let Some(outcome) = observation.outcome.as_deref() else {
                    return Err(RecordingRefusal::new(
                        "missing-member",
                        "compensation attempt requires its original outcome",
                        Some(position),
                    ));
                };
                if !ConformanceAttemptOutcomeOutput::is_valid_outcome(outcome) {
                    return Err(RecordingRefusal::new(
                        "invalid-value",
                        "compensation attempt outcome is not an FR-236 label",
                        Some(position),
                    ));
                }
            }
            _ => {}
        }
        if observation.kind == ObservationKind::Effect
            && compensation_effect_nodes.contains(&observation.node)
        {
            if let Some(registration) = observation.keys.get("registration") {
                let key = (observation.instance.clone(), registration.to_string());
                let binding = serde_json::json!({
                    "node": observation.node,
                    "role": observation.role,
                    "role_instance": observation.role_instance,
                    "occurrence": observation.occurrence,
                });
                if registration_effects
                    .get(&key)
                    .is_some_and(|existing| existing != &binding)
                {
                    return Err(RecordingRefusal::new(
                        "invalid-value",
                        "registration key is reused with conflicting binding facts",
                        Some(position),
                    ));
                }
                registration_effects.entry(key).or_insert(binding);
            }
        }
        let identity_kind = match observation.kind {
            ObservationKind::Attempt => Some("attempt"),
            ObservationKind::Effect => Some("business_effect"),
            ObservationKind::CompensationAttempt => Some("compensation_attempt"),
            ObservationKind::Activate => Some("registration-activation"),
            ObservationKind::Recovery => Some("registration-recovery"),
            _ => None,
        };
        if let Some(key_name) = identity_kind {
            let raw_key = if matches!(
                observation.kind,
                ObservationKind::Activate | ObservationKind::Recovery
            ) {
                "registration"
            } else {
                key_name
            };
            if let Some(key) = observation.keys.get(raw_key) {
                let identity = key.to_string();
                let qualified = matches!(
                    observation.kind,
                    ObservationKind::CompensationAttempt
                        | ObservationKind::Activate
                        | ObservationKind::Recovery
                );
                let map_key = (
                    key_name.to_owned(),
                    identity,
                    qualified.then(|| observation.instance.clone()).flatten(),
                    qualified
                        .then_some(observation.compensation_definition)
                        .flatten(),
                    qualified
                        .then(|| {
                            observation
                                .keys
                                .get("registration")
                                .map(serde_json::Value::to_string)
                        })
                        .flatten(),
                );
                if let Some(previous) = facts.get(&map_key) {
                    if let Some(member) = lifecycle::first_difference(previous, observation) {
                        return Err(RecordingRefusal::new(
                            "invalid-value",
                            format!("runtime key `{key_name}` has conflicting facts"),
                            Some(position),
                        )
                        .at_recording(format!("/observations/{position}/{member}")));
                    }
                } else {
                    facts.insert(map_key, observation);
                }
            }
        }
    }
    Ok(effect_keys)
}

fn observation_subject(
    protocol: &CheckedProtocol<'_>,
    name: &str,
) -> Result<super::obligation_order::NodeSubject, RecordingRefusal> {
    let node = protocol_node_ids(protocol)
        .get(name)
        .copied()
        .ok_or_else(|| {
            RecordingRefusal::fault(
                "obligation-subject",
                "admitted observation has no checked subject",
            )
        })?;
    protocol.order_keys.subject(node)
}

/// Resolve both checked edge endpoints into a publication key for this occurrence.
#[implements("FR-990-AC-13", "FR-990-AC-14")]
pub fn edge_publication_key(
    protocol: &CheckedProtocol<'_>,
    edge: &filament_checked::model::protocol::CausalEdge,
    occurrence: Occurrence,
) -> Result<PublicationKey, RecordingRefusal> {
    Ok(PublicationKey::new(
        Subject::CompiledEdge {
            source: protocol.order_keys.subject(edge.from().node())?,
            source_port: edge.from().port(),
            target: protocol.order_keys.subject(edge.to().node())?,
            target_port: edge.to().port(),
            kind: edge.kind(),
        },
        occurrence,
    ))
}

#[ix_trace_rs::string_edge]
#[implements("FR-895-AC-42")]
#[implements("FR-990-AC-12", "FR-990-AC-13", "FR-990-AC-14")]
#[implements("FR-895-AC-47", "FR-895-AC-48", "FR-895-AC-49", "FR-895-AC-50")]
#[implements("FR-990-AC-15")]
#[implements("FR-991-AC-4")]
#[implements("FR-895-AC-52", "FR-895-AC-58")]
fn assess_obligations(
    requirement: RequirementEnv<'_>,
    package: &CheckedPackage,
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    capacities: &[fsl_eval::model_subject::CapacityBinding],
    closure_scope_complete: bool,
    exec: &Exec,
    charge: &mut dyn FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<(Vec<RecordingObligation>, Option<usize>), RecordingRefusal> {
    let mut obligations = Vec::new();
    let observed_nodes = observation_enabledness_obligations(protocol, document, &mut obligations)?;
    correlation_obligations(protocol, document, &mut obligations)?;
    compiled_edge_obligations(protocol, document, &mut obligations)?;
    control_obligations(package, protocol, document, exec, &mut obligations)?;
    compensation_window_obligations(protocol, document, &mut obligations, charge)?;
    await_window_obligations(protocol, document, &mut obligations, charge)?;
    compensation_registration_obligations(protocol, document, &mut obligations)?;
    requirement_obligations(requirement, package, protocol, document, &mut obligations)?;
    channel_premise_obligations(package, protocol, document, exec, capacities, &mut obligations)?;
    let finish_absence = constraint_obligations(
        package,
        protocol,
        document,
        exec,
        &observed_nodes,
        &mut obligations,
    )?;
    closure_obligations(
        protocol,
        document,
        &observed_nodes,
        closure_scope_complete,
        &mut obligations,
    )?;
    Ok((obligations, finish_absence))
}

#[ix_trace_rs::string_edge]
#[implements("FR-895-AC-42")]
fn observation_enabledness_obligations(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    obligations: &mut Vec<RecordingObligation>,
) -> Result<BTreeMap<String, Vec<usize>>, RecordingRefusal> {
    let mut observed_nodes = BTreeMap::<String, Vec<usize>>::new();
    for (position, observation) in document.observations.iter().enumerate() {
        if observation.is_forward() {
            observed_nodes
                .entry(observation.node.clone())
                .or_default()
                .push(position);
        }
        let enabled = observation_enabled(protocol, document, position);
        obligations.push(RecordingObligation {
            publication_key: PublicationKey::new(
                Subject::Enabledness(observation_subject(protocol, &observation.node)?),
                Occurrence::Observed(position),
            ),
            obligation: RecordingObligationId {
                kind: "enabledness".to_owned(),
                node: Some(observation.node.clone()),
                instance: observation.instance.clone(),
                role_instance: None,
            },
            verdict: match enabled {
                Some(true) => RecordingVerdict::Satisfied,
                Some(false) => RecordingVerdict::Violated,
                None => RecordingVerdict::Pending,
            },
            cause: (enabled == Some(false)).then_some(RecordingCause::Unexpected),
            witness: vec![position],
            attempt_outcomes: None,
            violations: Vec::new(),
            awaiting: Vec::new(),
        });
    }
    Ok(observed_nodes)
}

#[ix_trace_rs::string_edge]
#[implements("FR-990-AC-12")]
fn correlation_obligations(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    obligations: &mut Vec<RecordingObligation>,
) -> Result<(), RecordingRefusal> {
    for correlation in &document.correlations {
        let send = &document.observations[correlation.send];
        let receive = &document.observations[correlation.receive];
        let correctly_correlated = correlation_matches(protocol, send, receive);
        let misordered = correctly_correlated
            && causally_after(protocol, document, correlation.send, correlation.receive);
        obligations.push(RecordingObligation {
            publication_key: PublicationKey::new(
                Subject::Communication {
                    source: observation_subject(protocol, &send.node)?,
                    target: observation_subject(protocol, &receive.node)?,
                },
                Occurrence::Communication {
                    send: correlation.send,
                    receive: correlation.receive,
                },
            ),
            obligation: RecordingObligationId {
                kind: "causal-order".to_owned(),
                node: Some(format!("{} -> {}", send.node, receive.node)),
                instance: send.instance.clone().or_else(|| receive.instance.clone()),
                role_instance: None,
            },
            verdict: if !correctly_correlated || misordered {
                RecordingVerdict::Violated
            } else {
                RecordingVerdict::Satisfied
            },
            cause: if !correctly_correlated {
                Some(RecordingCause::WronglyCorrelated)
            } else if misordered {
                Some(RecordingCause::Misordered)
            } else {
                None
            },
            witness: vec![correlation.receive, correlation.send],
            attempt_outcomes: None,
            violations: Vec::new(),
            awaiting: Vec::new(),
        });
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FR-990-AC-12")]
#[implements("FR-990-AC-13")]
fn compiled_edge_obligations(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    obligations: &mut Vec<RecordingObligation>,
) -> Result<(), RecordingRefusal> {
    // One obligation for every compiled FR-052 edge, independently of the
    // runtime message-correlation obligations above.
    for edge in &protocol.edges {
        if !matches!(edge.kind(), EdgeKind::Message | EdgeKind::Effect) {
            continue;
        }
        let source_name = protocol_node_name(protocol, edge.from().node().index());
        let target_name = protocol_node_name(protocol, edge.to().node().index());
        let instances = recording_instances(document);
        for instance in instances {
            let instance_filter = instance.as_ref();
            let sources = document
                .observations
                .iter()
                .enumerate()
                .filter(|(_, entry)| {
                    entry.is_forward()
                        && entry.node == source_name
                        && entry.instance.as_ref() == instance_filter
                })
                .collect::<Vec<_>>();
            let targets = document
                .observations
                .iter()
                .enumerate()
                .filter(|(_, entry)| {
                    entry.is_forward()
                        && entry.node == target_name
                        && entry.instance.as_ref() == instance_filter
                })
                .collect::<Vec<_>>();
            let pairs = match edge.kind() {
                EdgeKind::Message => document
                    .correlations
                    .iter()
                    .filter_map(|pair| {
                        let send = document.observations.get(pair.send)?;
                        let receive = document.observations.get(pair.receive)?;
                        (send.node == source_name
                            && receive.node == target_name
                            && send.instance.as_ref() == instance_filter
                            && receive.instance.as_ref() == instance_filter)
                            .then_some((pair.send, pair.receive))
                    })
                    .collect::<Vec<_>>(),
                EdgeKind::Effect => targets
                    .iter()
                    .filter_map(|(target_pos, target)| {
                        sources
                            .iter()
                            .find(|(_, source)| {
                                source.keys.get("attempt") == target.keys.get("attempt")
                            })
                            .map(|(source_pos, _)| (*source_pos, *target_pos))
                    })
                    .collect::<Vec<_>>(),
                _ => Vec::new(),
            };
            let pairs = if pairs.is_empty() && !sources.is_empty() && !targets.is_empty() {
                vec![(sources[0].0, targets[0].0)]
            } else {
                pairs
            };
            if pairs.is_empty() {
                let source_enabled =
                    control_path_enabled(protocol, document, &source_name, instance.as_ref());
                let target_enabled =
                    control_path_enabled(protocol, document, &target_name, instance.as_ref());
                if source_enabled == Some(false) || target_enabled == Some(false) {
                    continue;
                }
                let (verdict, cause) = if document.closure.state == "closed"
                    && source_enabled == Some(true)
                    && target_enabled == Some(true)
                {
                    (RecordingVerdict::Violated, Some(RecordingCause::Missing))
                } else {
                    (RecordingVerdict::Pending, None)
                };
                obligations.push(RecordingObligation {
                    publication_key: edge_publication_key(
                        protocol,
                        edge,
                        Occurrence::NoObservation,
                    )?,
                    obligation: RecordingObligationId {
                        kind: "causal-edge".to_owned(),
                        node: Some(format!("{source_name} -> {target_name}")),
                        instance: instance.clone(),
                        role_instance: None,
                    },
                    verdict,
                    cause,
                    witness: Vec::new(),
                    attempt_outcomes: None,
                    violations: Vec::new(),
                    awaiting: Vec::new(),
                });
                continue;
            }
            for (source_pos, target_pos) in pairs {
                let send_receive_mismatch = edge.kind() == EdgeKind::Message
                    && !correlation_matches(
                        protocol,
                        &document.observations[source_pos],
                        &document.observations[target_pos],
                    );
                let misordered = causally_after(protocol, document, source_pos, target_pos);
                obligations.push(RecordingObligation {
                    publication_key: edge_publication_key(
                        protocol,
                        edge,
                        Occurrence::EdgeObserved {
                            source: source_pos,
                            target: target_pos,
                        },
                    )?,
                    obligation: RecordingObligationId {
                        kind: "causal-edge".to_owned(),
                        node: Some(format!("{source_name} -> {target_name}")),
                        instance: instance.clone(),
                        role_instance: None,
                    },
                    verdict: if send_receive_mismatch || misordered {
                        RecordingVerdict::Violated
                    } else {
                        RecordingVerdict::Satisfied
                    },
                    cause: if send_receive_mismatch {
                        Some(RecordingCause::WronglyCorrelated)
                    } else if misordered {
                        Some(RecordingCause::Misordered)
                    } else {
                        None
                    },
                    witness: vec![target_pos, source_pos],
                    attempt_outcomes: None,
                    violations: Vec::new(),
                    awaiting: Vec::new(),
                });
            }
        }
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FR-990-AC-14")]
#[implements("FR-895-AC-3")]
#[implements("FR-895-AC-36")]
fn control_obligations(
    package: &CheckedPackage,
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    exec: &Exec,
    obligations: &mut Vec<RecordingObligation>,
) -> Result<(), RecordingRefusal> {
    for control in protocol.controls.controls() {
        let is_decision = matches!(
            control.kind().label(),
            "choice" | "repeat" | "parallel" | "check"
        );
        if !is_decision {
            continue;
        }
        let qualified = format!("{}::{}", protocol.name, control.path().join("::"));
        let closure_closed = document.closure.state == "closed";
        for instance in recording_instances(document) {
            let path_enabled =
                control_path_enabled(protocol, document, &qualified, instance.as_ref());
            if path_enabled == Some(false) {
                continue;
            }
            let decisions = document
                .observations
                .iter()
                .enumerate()
                .filter(|(_, observation)| {
                    observation.kind == ObservationKind::Case
                        && observation.node.starts_with(&format!("{qualified}::"))
                        && observation.instance == instance
                })
                .collect::<Vec<_>>();
            let choice_verdict = if control.kind().label() != "choice" || decisions.is_empty() {
                None
            } else {
                let positions = decisions.iter().map(|(position, _)| *position).collect();
                let mut grouped =
                    BTreeMap::<Option<RecordingRoleInstance>, Vec<(usize, &Observation)>>::new();
                for (position, observation) in &decisions {
                    grouped
                        .entry(observation.role_instance.clone())
                        .or_default()
                        .push((*position, observation));
                }
                let choice = protocol
                    .slots
                    .choices
                    .iter()
                    .find(|choice| choice.node == control.node());
                let mut guard_failed = false;
                let mut guard_pending = false;
                for group in grouped.values() {
                    // A repeated choice's each recorded case has its own
                    // guard result at that observation's causal position.
                    for (position, observation) in group {
                        let Some(choice) = choice else {
                            guard_failed = true;
                            continue;
                        };
                        let Some(case_name) = observation.node.rsplit("::").next() else {
                            guard_failed = true;
                            continue;
                        };
                        let Some(case) = choice.cases.iter().find(|case| case.name == case_name)
                        else {
                            guard_failed = true;
                            continue;
                        };
                        match evaluate_body(
                            package,
                            protocol,
                            document,
                            &case.guard,
                            observation.instance.as_ref(),
                            &observation.role,
                            observation.role_instance.as_ref(),
                            *position,
                            exec,
                        ) {
                            Some(true) => {}
                            Some(false) => guard_failed = true,
                            None => guard_pending = true,
                        }
                    }
                }
                let result = if guard_failed {
                    Some(false)
                } else if guard_pending {
                    None
                } else {
                    Some(true)
                };
                Some((positions, result))
            };
            let check_verdict = if control.kind().label() == "check" {
                let body = protocol
                    .slots
                    .bodies
                    .iter()
                    .find(|body| body.node == control.node());
                let owner_role = protocol
                    .owners
                    .iter()
                    .find(|owner| owner.node() == control.node())
                    .and_then(|owner| protocol.roles.get(owner.role()))
                    .map(|role| role.name.as_str());
                body.map(|body| {
                    let control_index = protocol
                        .controls
                        .controls()
                        .iter()
                        .position(|candidate| candidate.node() == control.node())
                        .unwrap_or_default();
                    let prior_nodes = protocol
                        .controls
                        .controls()
                        .iter()
                        .take(control_index)
                        .map(|candidate| {
                            format!("{}::{}", protocol.name, candidate.path().join("::"))
                        })
                        .collect::<BTreeSet<_>>();
                    let order = causal_topological_order(protocol, document);
                    let ranks = order
                        .iter()
                        .enumerate()
                        .map(|(rank, position)| (*position, rank))
                        .collect::<BTreeMap<_, _>>();
                    let latest = document
                        .observations
                        .iter()
                        .enumerate()
                        .filter(|(_, observation)| {
                            owner_role.is_none_or(|role| observation.role == role)
                                && prior_nodes.contains(&observation.node)
                                && observation.instance == instance
                        })
                        .max_by_key(|(position, _)| ranks.get(position).copied());
                    match latest {
                        Some((position, _)) => {
                            let observation = &document.observations[position];
                            (
                                Some(position),
                                evaluate_body(
                                    package,
                                    protocol,
                                    document,
                                    &body.body,
                                    instance.as_ref(),
                                    &observation.role,
                                    observation.role_instance.as_ref(),
                                    position,
                                    exec,
                                ),
                            )
                        }
                        None => (None, None),
                    }
                })
            } else {
                None
            };
            let repeat_verdict = if control.kind().label() == "repeat" {
                let repeat = protocol
                    .slots
                    .repeats
                    .iter()
                    .find(|repeat| repeat.node() == control.node());
                repeat.map(|repeat| {
                    repeat_control_verdict(protocol, document, control, repeat.maximum(), &instance)
                })
            } else {
                None
            };
            let parallel_verdict = if control.kind().label() == "parallel" {
                let parallel = protocol
                    .parallels
                    .iter()
                    .find(|parallel| parallel.node() == control.node());
                parallel.map(|parallel| {
                    let branch_names = control
                        .children()
                        .iter()
                        .filter_map(|child| protocol.controls.control(*child))
                        .map(|branch| format!("{}::{}", protocol.name, branch.path().join("::")))
                        .collect::<Vec<_>>();
                    let branch_states = branch_names
                        .iter()
                        .map(|branch| {
                            branch_completion(
                                protocol,
                                document,
                                &qualified,
                                branch,
                                instance.as_ref(),
                            )
                        })
                        .collect::<Vec<_>>();
                    let completed_branches = branch_states
                        .iter()
                        .filter(|completed| **completed == Some(true))
                        .count();
                    let undecided_branches = branch_states
                        .iter()
                        .filter(|completed| completed.is_none())
                        .count();
                    let policy_holds = match &parallel.policy() {
                        CheckedJoinPolicy::All => {
                            if completed_branches == branch_names.len() {
                                Some(true)
                            } else if completed_branches + undecided_branches < branch_names.len() {
                                Some(false)
                            } else {
                                None
                            }
                        }
                        CheckedJoinPolicy::Any => {
                            if completed_branches > 0 {
                                Some(true)
                            } else if undecided_branches == 0 {
                                Some(false)
                            } else {
                                None
                            }
                        }
                        CheckedJoinPolicy::Quorum(count) => {
                            usize::try_from(*count).ok().and_then(|required| {
                                if completed_branches >= required {
                                    Some(true)
                                } else if completed_branches + undecided_branches < required {
                                    Some(false)
                                } else {
                                    None
                                }
                            })
                        }
                        CheckedJoinPolicy::Predicate { function } => {
                            let mut labels = parallel.joined().to_vec();
                            labels.sort();
                            let arguments = labels
                                .iter()
                                .map(|label| {
                                    let branch = control
                                        .children()
                                        .iter()
                                        .filter_map(|child| protocol.controls.control(*child))
                                        .find(|branch| branch.name() == *label)?;
                                    let branch_qualified =
                                        format!("{}::{}", protocol.name, branch.path().join("::"));
                                    branch_completion(
                                        protocol,
                                        document,
                                        &qualified,
                                        &branch_qualified,
                                        instance.as_ref(),
                                    )
                                    .map(Value::Boolean)
                                })
                                .collect::<Option<Vec<_>>>();
                            arguments.and_then(|arguments| {
                                package
                                    .evaluator()
                                    .evaluate_join_predicate(
                                        function,
                                        arguments,
                                        exec,
                                    )
                                    .ok()
                                    .and_then(|evaluation| match evaluation.outcome {
                                        FamilyOutcome::Evaluated(Outcome::Completed(
                                            Value::Boolean(value),
                                        )) => Some(value),
                                        _ => None,
                                    })
                            })
                        }
                    };
                    if policy_holds == Some(true) {
                        (RecordingVerdict::Satisfied, None, Vec::new())
                    } else if policy_holds == Some(false) && closure_closed {
                        (
                            RecordingVerdict::Violated,
                            Some(RecordingCause::Missing),
                            Vec::new(),
                        )
                    } else {
                        (RecordingVerdict::Pending, None, Vec::new())
                    }
                })
            } else {
                None
            };
            let (verdict, cause, witness) = match choice_verdict {
                Some((positions, Some(true))) => (RecordingVerdict::Satisfied, None, positions),
                Some((positions, Some(false))) => (
                    RecordingVerdict::Violated,
                    Some(RecordingCause::Unexpected),
                    positions,
                ),
                Some((positions, None)) => (RecordingVerdict::Pending, None, positions),
                None if check_verdict.is_some() => match check_verdict.unwrap_or((None, None)) {
                    (Some(position), Some(true)) => {
                        (RecordingVerdict::Satisfied, None, vec![position])
                    }
                    (Some(position), Some(false)) => (
                        RecordingVerdict::Violated,
                        Some(RecordingCause::Unexpected),
                        vec![position],
                    ),
                    (Some(position), None) => (RecordingVerdict::Pending, None, vec![position]),
                    (None, _) if closure_closed && path_enabled == Some(true) => (
                        RecordingVerdict::Violated,
                        Some(RecordingCause::Missing),
                        Vec::new(),
                    ),
                    (None, _) => (RecordingVerdict::Pending, None, Vec::new()),
                },
                None if repeat_verdict.is_some() => {
                    repeat_verdict.unwrap_or((RecordingVerdict::Pending, None, Vec::new()))
                }
                None if parallel_verdict.is_some() => {
                    parallel_verdict.unwrap_or((RecordingVerdict::Pending, None, Vec::new()))
                }
                None if closure_closed && path_enabled == Some(true) => (
                    RecordingVerdict::Violated,
                    Some(RecordingCause::Missing),
                    Vec::new(),
                ),
                None => (RecordingVerdict::Pending, None, Vec::new()),
            };
            obligations.push(RecordingObligation {
                publication_key: PublicationKey::new(
                    Subject::Control(protocol.order_keys.subject(control.node())?),
                    Occurrence::Static,
                ),
                obligation: RecordingObligationId {
                    kind: if control.kind().label() == "parallel" {
                        "join"
                    } else {
                        "control"
                    }
                    .to_owned(),
                    node: Some(qualified.clone()),
                    instance: instance.clone(),
                    role_instance: None,
                },
                verdict,
                cause,
                witness,
                attempt_outcomes: None,
                violations: Vec::new(),
                awaiting: Vec::new(),
            });
        }
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FR-990-AC-13")]
#[implements("FR-895-AC-52")]
#[implements("FR-895-AC-62")]
#[implements("FR-895-AC-58")]
fn compensation_window_obligations(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    obligations: &mut Vec<RecordingObligation>,
    charge: &mut dyn FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<(), RecordingRefusal> {
    let closure_closed = document.closure.state == "closed";
    for (template_index, template) in protocol.obligations.compensations.iter().enumerate() {
        let effect_name = protocol_node_name(protocol, template.effect().index());
        let mut attempts = document.observations.iter().enumerate();
        loop {
            charge(filament_contract_model::NativeJoinChargeKind::Work, 1)?;
            let Some((position, observation)) = attempts.next() else {
                break;
            };
            if observation.kind != ObservationKind::CompensationAttempt
                || observation.compensation_definition != Some(template_index)
                || observation.node != effect_name
                || recording_window_replayed(document, position, charge)?
            {
                continue;
            }
            let reading = recording_clock_within(
                observation.clocks.get(template.clock()),
                template.within(),
                charge,
            )?;
            let (verdict, cause) = match reading {
                Some(true) => (RecordingVerdict::Satisfied, None),
                Some(false) => (RecordingVerdict::Violated, Some(RecordingCause::Unexpected)),
                None if closure_closed => {
                    (RecordingVerdict::Violated, Some(RecordingCause::Missing))
                }
                None => (RecordingVerdict::Pending, None),
            };
            obligations.push(RecordingObligation {
                publication_key: PublicationKey::new(
                    Subject::Window {
                        node: protocol.order_keys.subject(template.effect())?,
                        declaring: protocol.order_keys.compensation(template_index)?,
                    },
                    Occurrence::Observed(position),
                ),
                obligation: RecordingObligationId {
                    kind: "window".to_owned(),
                    node: Some(effect_name.clone()),
                    instance: observation.instance.clone(),
                    role_instance: None,
                },
                verdict,
                cause,
                witness: reading.map(|_| position).into_iter().collect(),
                attempt_outcomes: None,
                violations: Vec::new(),
                awaiting: Vec::new(),
            });
        }
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FR-990-AC-13")]
#[implements("FR-895-AC-52")]
#[implements("FR-895-AC-58")]
fn await_window_obligations(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    obligations: &mut Vec<RecordingObligation>,
    charge: &mut dyn FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<(), RecordingRefusal> {
    let closure_closed = document.closure.state == "closed";
    for await_clause in &protocol.awaits {
        let node = protocol_node_name(protocol, await_clause.node().index());
        for instance in recording_instances(document) {
            let path_enabled = control_path_enabled(protocol, document, &node, instance.as_ref());
            if path_enabled == Some(false) {
                continue;
            }
            let observed: Vec<_> = document
                .observations
                .iter()
                .enumerate()
                .filter(|(_, observation)| {
                    (observation.node == node || observation.node.starts_with(&format!("{node}::")))
                        && observation.instance == instance
                })
                .collect();
            if observed.is_empty() {
                obligations.push(RecordingObligation {
                    publication_key: PublicationKey::new(
                        Subject::Window {
                            node: protocol.order_keys.subject(await_clause.node())?,
                            declaring: protocol.order_keys.subject(await_clause.node())?.anchor,
                        },
                        Occurrence::NoObservation,
                    ),
                    obligation: RecordingObligationId {
                        kind: "window".to_owned(),
                        node: Some(node.clone()),
                        instance: instance.clone(),
                        role_instance: None,
                    },
                    verdict: if closure_closed && path_enabled == Some(true) {
                        RecordingVerdict::Violated
                    } else {
                        RecordingVerdict::Pending
                    },
                    cause: (closure_closed && path_enabled == Some(true))
                        .then_some(RecordingCause::Missing),
                    witness: Vec::new(),
                    attempt_outcomes: None,
                    violations: Vec::new(),
                    awaiting: Vec::new(),
                });
            }
            for (position, observation) in observed {
                if recording_window_replayed(document, position, charge)? {
                    continue;
                }
                let reading = recording_clock_within(
                    observation.clocks.get(await_clause.clock()),
                    await_clause.within(),
                    charge,
                )?;
                let (verdict, cause) = match reading {
                    Some(true) => (RecordingVerdict::Satisfied, None),
                    Some(false) => (RecordingVerdict::Violated, Some(RecordingCause::Unexpected)),
                    None if closure_closed => {
                        (RecordingVerdict::Violated, Some(RecordingCause::Missing))
                    }
                    None => (RecordingVerdict::Pending, None),
                };
                obligations.push(RecordingObligation {
                    publication_key: PublicationKey::new(
                        Subject::Window {
                            node: protocol.order_keys.subject(await_clause.node())?,
                            declaring: protocol.order_keys.subject(await_clause.node())?.anchor,
                        },
                        Occurrence::Observed(position),
                    ),
                    obligation: RecordingObligationId {
                        kind: "window".to_owned(),
                        node: Some(node.clone()),
                        instance: observation.instance.clone(),
                        role_instance: None,
                    },
                    verdict,
                    cause,
                    witness: reading.map(|_| position).into_iter().collect(),
                    attempt_outcomes: None,
                    violations: Vec::new(),
                    awaiting: Vec::new(),
                });
            }
        }
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FR-990-AC-13")]
#[implements("FR-895-AC-47", "FR-895-AC-48", "FR-895-AC-49", "FR-895-AC-50")]
#[implements("FR-990-AC-15")]
#[implements("FSpec-FR-059-AC-10")]
#[implements("FR-895-AC-51")]
#[implements("FR-990-AC-17")]
#[implements("FR-895-AC-62")]
fn compensation_registration_obligations(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    obligations: &mut Vec<RecordingObligation>,
) -> Result<(), RecordingRefusal> {
    for (template_index, template) in protocol.obligations.compensations.iter().enumerate() {
        let effect_name = protocol_node_name(protocol, template.effect().index());
        let mut registrations = BTreeMap::<
            (Option<WorkflowInstanceKey>, String),
            (
                serde_json::Value,
                Option<WorkflowInstanceKey>,
                Vec<usize>,
                usize,
            ),
        >::new();
        for (position, observation) in document.observations.iter().enumerate() {
            if observation.kind != ObservationKind::Effect || observation.node != effect_name {
                continue;
            }
            let Some(registration) = observation.keys.get("registration") else {
                continue;
            };
            registrations
                .entry((observation.instance.clone(), registration.to_string()))
                .and_modify(|group| group.3 = group.3.min(position))
                .or_insert_with(|| {
                    (
                        registration.clone(),
                        observation.instance.clone(),
                        Vec::new(),
                        position,
                    )
                });
        }
        for (position, observation) in document.observations.iter().enumerate() {
            if !matches!(
                observation.kind,
                ObservationKind::CompensationAttempt | ObservationKind::Recovery
            ) || observation.compensation_definition != Some(template_index)
                || observation.node != effect_name
            {
                continue;
            }
            let Some(registration) = observation.keys.get("registration") else {
                continue;
            };
            registrations
                .entry((observation.instance.clone(), registration.to_string()))
                .or_insert_with(|| {
                    (
                        registration.clone(),
                        observation.instance.clone(),
                        Vec::new(),
                        position,
                    )
                });
        }
        let mut seen_attempts = BTreeSet::new();
        for (position, observation) in document.observations.iter().enumerate() {
            if observation.kind != ObservationKind::CompensationAttempt
                || observation.compensation_definition != Some(template_index)
                || observation.node != effect_name
            {
                continue;
            }
            let Some(registration) = observation.keys.get("registration") else {
                continue;
            };
            let attempt_identity = observation
                .keys
                .get("compensation_attempt")
                .map(ToString::to_string)
                .unwrap_or_default();
            if !seen_attempts.insert((
                observation.instance.clone(),
                registration.to_string(),
                attempt_identity,
            )) {
                continue;
            }
            registrations
                .entry((observation.instance.clone(), registration.to_string()))
                .and_modify(|group| group.3 = group.3.min(position))
                .or_insert_with(|| {
                    (
                        registration.clone(),
                        observation.instance.clone(),
                        Vec::new(),
                        position,
                    )
                })
                .2
                .push(position);
        }
        for (_, (registration, instance, attempts, registration_position)) in registrations {
            let effect_position = document
                .observations
                .iter()
                .enumerate()
                .find(|(_, observation)| {
                    observation.kind == ObservationKind::Effect
                        && observation.instance == instance
                        && observation.keys.get("registration") == Some(&registration)
                        && observation.node == effect_name
                })
                .map(|(position, _)| position);
            let distinct_attempts = attempts
                .iter()
                .filter_map(|position| {
                    document.observations[*position]
                        .keys
                        .get("compensation_attempt")
                        .map(ToString::to_string)
                })
                .collect::<BTreeSet<_>>();
            let within_limit = u64::try_from(distinct_attempts.len()).is_ok_and(|count| {
                template
                    .maximum_attempts(&protocol.obligations)
                    .is_some_and(|maximum| count <= maximum)
            });
            let commit_position = match template.commit() {
                filament_checked::model::protocol::CheckedCommit::Never => None,
                filament_checked::model::protocol::CheckedCommit::Node(node) => {
                    let commit_name = protocol_node_name(protocol, node.index());
                    document
                        .observations
                        .iter()
                        .enumerate()
                        .find(|(_, observation)| {
                            observation.kind == ObservationKind::Commit
                                && observation.node == commit_name
                                && observation.instance == instance
                        })
                        .map(|(position, _)| position)
                }
            };
            let registration_after_commit = effect_position
                .zip(commit_position)
                .is_some_and(|(effect, commit)| causally_after(protocol, document, effect, commit));
            let after_commit = commit_position.is_some_and(|commit| {
                attempts
                    .iter()
                    .any(|attempt| causally_after(protocol, document, *attempt, commit))
            });
            let mut seen_recoveries = BTreeSet::new();
            let recoveries = document
                .observations
                .iter()
                .enumerate()
                .filter(|(_, observation)| {
                    observation.kind == ObservationKind::Recovery
                        && observation.compensation_definition == Some(template_index)
                        && observation.instance == instance
                        && observation.keys.get("registration") == Some(&registration)
                })
                .filter(|(_, observation)| {
                    let identity = (
                        observation.instance.clone(),
                        observation
                            .keys
                            .get("registration")
                            .map(ToString::to_string),
                    );
                    seen_recoveries.insert(identity)
                })
                .collect::<Vec<_>>();
            let mut witness = effect_position.into_iter().collect::<Vec<_>>();
            let mut compensation_observations = attempts.clone();
            compensation_observations.extend(recoveries.iter().map(|(position, _)| *position));
            compensation_observations.sort_unstable();
            witness.extend(compensation_observations);
            witness.extend(commit_position);
            let attempt_outcomes = attempts
                .iter()
                .map(|position| ConformanceAttemptOutcomeOutput {
                    observation: *position,
                    outcome: document.observations[*position]
                        .outcome
                        .clone()
                        .expect("compensation attempt outcomes were admitted"),
                })
                .collect();
            let mut violations = Vec::new();
            if registration_after_commit {
                violations.push("registration-after-commit".to_owned());
            }
            let compensation_before_effect = match effect_position {
                Some(effect) => attempts
                    .iter()
                    .any(|attempt| !causally_after(protocol, document, *attempt, effect)),
                None => document.closure.state == "closed" && !attempts.is_empty(),
            };
            if compensation_before_effect {
                violations.push("compensation-before-forward-effect".to_owned());
            }
            if after_commit {
                violations.push("compensation-after-commit".to_owned());
            }
            if !within_limit {
                violations.push("retry-bound-exceeded".to_owned());
            }
            let mut awaiting = Vec::new();
            if document.closure.state != "closed" {
                if effect_position.is_none() {
                    awaiting.push("registration".to_owned());
                    awaiting.push("forward-effect".to_owned());
                }
                if attempts.is_empty() {
                    awaiting.push("compensation-effect".to_owned());
                }
                if matches!(
                    template.commit(),
                    filament_checked::model::protocol::CheckedCommit::Node(_)
                ) && commit_position.is_none()
                {
                    awaiting.push("commit".to_owned());
                }
            }
            let recovery_valid = recoveries.iter().all(|(_, recovery)| {
                matches!(
                    recovery.outcome.as_deref(),
                    Some("successful" | "failed" | "timed-out" | "pending")
                )
            });
            let settled = !recoveries.is_empty();
            let recovery_pending = recoveries
                .iter()
                .any(|(_, recovery)| recovery.outcome.as_deref() == Some("pending"));
            let activated = document.observations.iter().any(|observation| {
                observation.kind == ObservationKind::Activate
                    && observation.compensation_definition == Some(template_index)
                    && observation.instance == instance
                    && observation.keys.get("registration") == Some(&registration)
            });
            let missing_recovery = !settled
                && (!attempts.is_empty() || activated)
                && document.closure.state == "closed";
            let violation = !violations.is_empty();
            let pending = !violation
                && (recovery_pending
                    || (!awaiting.is_empty())
                    || (!settled && document.closure.state != "closed" && recovery_valid));
            obligations.push(RecordingObligation {
                publication_key: PublicationKey::new(
                    Subject::Compensation {
                        effect: protocol.order_keys.subject(template.effect())?,
                        template: protocol.order_keys.compensation(template_index)?,
                    },
                    Occurrence::Observed(registration_position),
                ),
                obligation: RecordingObligationId {
                    kind: "compensation".to_owned(),
                    node: Some(effect_name.clone()),
                    instance,
                    role_instance: None,
                },
                verdict: if pending {
                    RecordingVerdict::Pending
                } else if violation || !recovery_valid || missing_recovery {
                    RecordingVerdict::Violated
                } else {
                    RecordingVerdict::Satisfied
                },
                cause: if violation
                    && violations
                        .iter()
                        .any(|violation| violation != "retry-bound-exceeded")
                {
                    Some(RecordingCause::Misordered)
                } else if violation || !recovery_valid {
                    Some(RecordingCause::Unexpected)
                } else if pending {
                    None
                } else if missing_recovery {
                    Some(RecordingCause::Missing)
                } else {
                    None
                },
                witness,
                attempt_outcomes: Some(attempt_outcomes),
                violations,
                awaiting,
            });
        }
    }
    Ok(())
}

/// The admitted closure record's state read once into the typed fact the
/// assessment branches on: `Some(true)` for `closed`, `Some(false)` for
/// `open`, `incomplete` or `contradicted`, `None` for any other spelling.
#[ix_trace_rs::string_edge]
#[implements("FR-895-AC-67")]
fn admitted_closure_closed(state: &str) -> Option<bool> {
    match state {
        "closed" => Some(true),
        "open" | "incomplete" | "contradicted" => Some(false),
        _ => None,
    }
}

#[implements("FR-895-AC-8", "FR-895-AC-67")]
fn requirement_obligations(
    requirement_env: RequirementEnv<'_>,
    package: &CheckedPackage,
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    obligations: &mut Vec<RecordingObligation>,
) -> Result<(), RecordingRefusal> {
    for (requirement_index, requirement) in protocol.requirements.iter().enumerate() {
        let result =
            requirement_verdict(requirement_env, package, requirement, protocol, document)?;
        let (verdict, cause) = match result {
            Some(result) => result,
            _ if requirement_env.closed => {
                (RecordingVerdict::Violated, Some(RecordingCause::Missing))
            }
            _ => (RecordingVerdict::Pending, None),
        };
        obligations.push(RecordingObligation {
            publication_key: PublicationKey::new(
                Subject::Requirement(protocol.order_keys.requirement(requirement_index)?),
                Occurrence::Static,
            ),
            obligation: RecordingObligationId {
                kind: "requirement".to_owned(),
                node: Some(format!("temporal:{}", requirement.temporal())),
                instance: None,
                role_instance: None,
            },
            verdict,
            cause,
            witness: Vec::new(),
            attempt_outcomes: None,
            violations: Vec::new(),
            awaiting: Vec::new(),
        });
    }
    Ok(())
}

/// The verdict of one requirement clause over the recording's records, read
/// through the route the package gives: the source package's checked clause, or
/// the admitted package's own.
#[implements("FR-895-AC-67")]
fn requirement_verdict(
    env: RequirementEnv<'_>,
    package: &CheckedPackage,
    requirement: &Requirement<'_>,
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
) -> Result<RequirementVerdict, RecordingRefusal> {
    let closed = env.closed;
    let ordered = causal_topological_order(protocol, document);
    let (route, subject, name) = match (package, requirement) {
        (CheckedPackage::Source(source), Requirement::Source(requirement)) => {
            let Some(clause) = source
                .checked()
                .temporal_clauses()
                .get(requirement.temporal())
            else {
                return Ok(None);
            };
            let subject = clause.clause().over().1.clone();
            let types = source.checked().scope().types();
            let samples: Vec<Value> = ordered
                .iter()
                .filter_map(|position| {
                    document.observations[*position]
                        .record
                        .as_ref()
                        .and_then(|record| recording_value(record, &subject, types))
                })
                .collect();
            if samples.is_empty() {
                return Ok(None);
            }
            (
                RequirementRoute::Source {
                    package: source,
                    samples,
                },
                subject,
                clause.clause().name(),
            )
        }
        (
            CheckedPackage::Package(_) | CheckedPackage::PackageBorrowed(_),
            Requirement::Package {
                clause, occurrence, ..
            },
        ) => {
            let input = match package {
                CheckedPackage::Package(input) => input.as_ref(),
                CheckedPackage::PackageBorrowed(input) => *input,
                CheckedPackage::Source(_) => return Ok(None),
            };
            let Some(owner) = input.package_owner() else {
                return Ok(None);
            };
            let subject = clause.over().1.clone();
            let mut records = Vec::new();
            for position in &ordered {
                let Some(record) = document.observations[*position].record.as_ref() else {
                    continue;
                };
                // A record of another type is no sample of this clause; a typed
                // sample the package form cannot carry is refused, never dropped.
                let Some(value) = recording_value(record, &subject, input.types) else {
                    continue;
                };
                let json = match input.enum_members {
                    Some(members) => {
                        fsl_eval::simulation::model::typed_value_json_with_enum_members(
                            &value,
                            input.types,
                            &[],
                            members,
                        )
                    }
                    None => {
                        fsl_eval::simulation::model::typed_value_json(&value, input.types, &[], &[])
                    }
                };
                let text = json.as_ref().and_then(sample_document_text);
                let Some(text) = text else {
                    return Err(RecordingRefusal::unavailable(
                        "a requirement sample whose record has a nested or composite field is not carried by the package route",
                    )
                    .at_recording(format!("/observations/{position}/record")));
                };
                records.push(text);
            }
            if records.is_empty() {
                return Ok(None);
            }
            (
                RequirementRoute::Package {
                    owner,
                    clause,
                    key: occurrence.node(),
                    records,
                    budget: input
                        .reference_budget()
                        .map(|(budget, _)| std::sync::Arc::clone(budget)),
                },
                subject,
                clause.name(),
            )
        }
        _ => return Ok(None),
    };
    (env.monitor)(RequirementRun {
        route,
        name,
        subject,
        closed,
        cancel: env.cancel,
        accounting: env.accounting,
    })
}

#[ix_trace_rs::string_edge]
#[implements("FR-895-AC-26")]
#[implements("FSpec-FR-059-AC-14")]
fn channel_premise_obligations(
    package: &CheckedPackage,
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    exec: &Exec,
    capacities: &[fsl_eval::model_subject::CapacityBinding],
    obligations: &mut Vec<RecordingObligation>,
) -> Result<(), RecordingRefusal> {
    for (channel_index, channel) in protocol.channels.iter().enumerate() {
        let resolved_capacity = match &channel.capacity {
            filament_semantic_value::protocol::ChannelCapacity::Literal(value) => Some(*value),
            filament_semantic_value::protocol::ChannelCapacity::Symbolic(name) => capacities
                .iter()
                .find(|binding| binding.name == *name)
                .map(|binding| binding.value),
        };
        let mut sends = document
            .observations
            .iter()
            .enumerate()
            .filter(|(_, observation)| {
                observation.kind == ObservationKind::Send
                    && channel_for_send(protocol, observation) == Some(channel.name.as_str())
            })
            .map(|(position, _)| position)
            .collect::<Vec<_>>();
        let mut receives = document
            .observations
            .iter()
            .enumerate()
            .filter(|(_, observation)| {
                observation.kind == ObservationKind::Receive
                    && channel_for_send(protocol, observation) == Some(channel.name.as_str())
            })
            .map(|(position, _)| position)
            .collect::<Vec<_>>();
        sends.sort_unstable();
        receives.sort_unstable();
        let mut delivered = BTreeMap::<usize, Vec<usize>>::new();
        for pair in &document.correlations {
            if sends.contains(&pair.send) && receives.contains(&pair.receive) {
                delivered.entry(pair.send).or_default().push(pair.receive);
            }
        }
        let mut violated = None;
        let mut witness = Vec::new();
        let mut undecided = false;
        let occupancy_undecided = match channel.overflow {
            filament_semantic_value::protocol::ChannelOverflow::Reject
            | filament_semantic_value::protocol::ChannelOverflow::Block => {
                document.closure.state != "closed"
            }
            filament_semantic_value::protocol::ChannelOverflow::Loss(_) => true,
        };
        if let Some(pair) = document
            .correlations
            .iter()
            .filter(|pair| receives.contains(&pair.receive))
            .filter_map(|pair| {
                let send = document.observations.get(pair.send)?;
                let send_channel = channel_for_send(protocol, send)?;
                let receive = document.observations.get(pair.receive)?;
                let same_message = send.keys.get("message") == receive.keys.get("message");
                (send_channel != channel.name || !same_message).then_some(pair)
            })
            .min_by_key(|pair| pair.receive)
        {
            violated = Some(RecordingCause::WronglyCorrelated);
            witness.extend([pair.receive, pair.send]);
        }
        let (minimum, maximum) = match channel.delivery {
            ChannelDelivery::Unknown => (None, None),
            ChannelDelivery::AtMostOnce => (Some(0), Some(1)),
            ChannelDelivery::AtLeastOnce => (Some(1), None),
            ChannelDelivery::ExactlyOncePremise => (Some(1), Some(1)),
            ChannelDelivery::Between { lower, upper } => (Some(lower), Some(upper)),
        };
        if violated.is_none() {
            if let Some(maximum) = maximum {
                if let Some(send) = sends.iter().find(|send| {
                    delivered.get(send).is_some_and(|items| {
                        let count = items
                            .iter()
                            .filter_map(|position| {
                                document.observations[*position].keys.get("delivery")
                            })
                            .map(serde_json::Value::to_string)
                            .collect::<BTreeSet<_>>()
                            .len();
                        u64::try_from(count).unwrap_or(u64::MAX) > maximum
                    })
                }) {
                    violated = Some(RecordingCause::Duplicated);
                    let mut deliveries = delivered
                        .get(send)
                        .into_iter()
                        .flatten()
                        .copied()
                        .collect::<Vec<_>>();
                    deliveries.sort_unstable();
                    witness.extend(deliveries);
                    witness.push(*send);
                }
            }
        }
        if violated.is_none() && !matches!(channel.ordering, Ordering::Unordered) {
            let mut keyed_pairs = BTreeMap::<String, Vec<(usize, usize)>>::new();
            for (send, delivered_receives) in &delivered {
                let value = evaluate_fifo_channel_key(package, document, &channel.ordering, *send, exec)
                    .map(|value| format!("key:{value:?}"));
                let Some(value) = value else {
                    undecided = true;
                    continue;
                };
                if let Some(receive) = delivered_receives.iter().min() {
                    keyed_pairs
                        .entry(value.clone())
                        .or_default()
                        .push((*send, *receive));
                }
            }
            let mut fifo_violations = Vec::new();
            for pairs in keyed_pairs.values() {
                for (first_index, (first_send, first_receive)) in pairs.iter().enumerate() {
                    for (second_send, second_receive) in pairs.iter().skip(first_index + 1) {
                        if causally_after(protocol, document, *second_send, *first_send)
                            && causally_after(protocol, document, *first_receive, *second_receive)
                        {
                            fifo_violations.push((
                                (*first_send, *second_send),
                                vec![*second_receive, *first_receive, *first_send, *second_send],
                            ));
                        }
                        if causally_after(protocol, document, *first_send, *second_send)
                            && causally_after(protocol, document, *second_receive, *first_receive)
                        {
                            fifo_violations.push((
                                (*first_send, *second_send),
                                vec![*first_receive, *second_receive, *second_send, *first_send],
                            ));
                        }
                    }
                }
            }
            fifo_violations.sort_by_key(|(send_pair, _)| *send_pair);
            if let Some((_, evidence)) = fifo_violations.into_iter().next() {
                violated = Some(RecordingCause::Misordered);
                witness = evidence;
            }
        }
        if violated.is_none()
            && matches!(
                channel.overflow,
                filament_semantic_value::protocol::ChannelOverflow::Reject
                    | filament_semantic_value::protocol::ChannelOverflow::Block
            )
        {
            if let Some(capacity) = resolved_capacity {
                let receives_count = u64::try_from(receives.len()).unwrap_or(u64::MAX);
                let count_limit = capacity.saturating_add(receives_count);
                if u64::try_from(sends.len()).unwrap_or(u64::MAX) > count_limit {
                    let offset = usize::try_from(capacity)
                        .unwrap_or(usize::MAX)
                        .saturating_add(receives.len());
                    if let Some(send) = sends.get(offset) {
                        violated = Some(RecordingCause::Unexpected);
                        witness.push(*send);
                    }
                }
            }
        }
        if violated.is_none() {
            if let Some(minimum) = minimum {
                for send in &sends {
                    let count = delivered.get(send).map_or(0, |items| {
                        items
                            .iter()
                            .filter_map(|position| {
                                document.observations[*position].keys.get("delivery")
                            })
                            .map(serde_json::Value::to_string)
                            .collect::<BTreeSet<_>>()
                            .len()
                    });
                    let count = u64::try_from(count).unwrap_or(u64::MAX);
                    if count < minimum {
                        if document.closure.state == "closed" {
                            violated = Some(RecordingCause::Missing);
                            witness.push(*send);
                            break;
                        }
                        undecided = true;
                    }
                }
            }
        }
        let (verdict, cause) = if let Some(cause) = violated {
            (RecordingVerdict::Violated, Some(cause))
        } else if undecided
            || document.closure.state != "closed"
            || channel.delivery == ChannelDelivery::Unknown
            || occupancy_undecided
            || (matches!(
                channel.capacity,
                filament_semantic_value::protocol::ChannelCapacity::Symbolic(_)
            ) && resolved_capacity.is_none())
        {
            (RecordingVerdict::Pending, None)
        } else {
            (RecordingVerdict::Satisfied, None)
        };
        obligations.push(RecordingObligation {
            publication_key: PublicationKey::new(
                Subject::Channel(protocol.order_keys.channel(channel_index)?),
                Occurrence::Static,
            ),
            obligation: RecordingObligationId {
                kind: "channel-premise".to_owned(),
                node: Some(channel.name.clone()),
                instance: None,
                role_instance: None,
            },
            verdict,
            cause,
            witness,
            attempt_outcomes: None,
            violations: Vec::new(),
            awaiting: Vec::new(),
        });
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FR-990-AC-13")]
#[implements("FR-991-AC-4")]
fn constraint_obligations(
    package: &CheckedPackage,
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    exec: &Exec,
    observed_nodes: &BTreeMap<String, Vec<usize>>,
    obligations: &mut Vec<RecordingObligation>,
) -> Result<Option<usize>, RecordingRefusal> {
    let mut finish_absence = None;
    let instances = recording_instances(document);
    for body in &protocol.slots.bodies {
        let node = protocol_node_name(protocol, body.node.index());
        for instance in &instances {
            let path_enabled = control_path_enabled(protocol, document, &node, instance.as_ref());
            if path_enabled == Some(false) {
                continue;
            }
            let positions = observed_nodes
                .get(&node)
                .into_iter()
                .flatten()
                .copied()
                .filter(|position| document.observations[*position].instance == *instance)
                .collect::<Vec<_>>();
            if positions.is_empty() {
                let (verdict, cause) =
                    if document.closure.state == "closed" && path_enabled == Some(true) {
                        (RecordingVerdict::Violated, Some(RecordingCause::Missing))
                    } else {
                        (RecordingVerdict::Pending, None)
                    };
                if finish_absence.is_none()
                    && verdict == RecordingVerdict::Violated
                    && protocol
                        .finish
                        .as_ref()
                        .is_some_and(|(finish, _)| *finish == body.node)
                {
                    // The actual checked body ID, rather than its rendered name,
                    // associates this first missing Finish row before sorting.
                    finish_absence = Some(obligations.len());
                }
                obligations.push(RecordingObligation {
                    publication_key: PublicationKey::new(
                        Subject::Constraint(protocol.order_keys.subject(body.node)?),
                        Occurrence::NoObservation,
                    ),
                    obligation: RecordingObligationId {
                        kind: "constraint".to_owned(),
                        node: Some(node.clone()),
                        instance: instance.clone(),
                        role_instance: None,
                    },
                    verdict,
                    cause,
                    witness: Vec::new(),
                    attempt_outcomes: None,
                    violations: Vec::new(),
                    awaiting: Vec::new(),
                });
                continue;
            }
            for position in positions {
                let observation = &document.observations[position];
                let (verdict, cause) = match evaluate_body(
                    package,
                    protocol,
                    document,
                    &body.body,
                    observation.instance.as_ref(),
                    &observation.role,
                    observation.role_instance.as_ref(),
                    position,
                    exec,
                ) {
                    Some(true) => (RecordingVerdict::Satisfied, None),
                    Some(false) => (RecordingVerdict::Violated, Some(RecordingCause::Unexpected)),
                    None => (RecordingVerdict::Pending, None),
                };
                obligations.push(RecordingObligation {
                    publication_key: PublicationKey::new(
                        Subject::Constraint(protocol.order_keys.subject(body.node)?),
                        Occurrence::Observed(position),
                    ),
                    obligation: RecordingObligationId {
                        kind: "constraint".to_owned(),
                        node: Some(node.clone()),
                        instance: instance.clone(),
                        role_instance: None,
                    },
                    verdict,
                    cause,
                    witness: vec![position],
                    attempt_outcomes: None,
                    violations: Vec::new(),
                    awaiting: Vec::new(),
                });
            }
        }
    }
    Ok(finish_absence)
}

#[ix_trace_rs::string_edge]
#[implements("FR-895-AC-3")]
fn closure_obligations(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    observed_nodes: &BTreeMap<String, Vec<usize>>,
    closure_scope_complete: bool,
    obligations: &mut Vec<RecordingObligation>,
) -> Result<(), RecordingRefusal> {
    let instances = recording_instances(document);
    for instance in instances {
        let finish = protocol.finish.as_ref().and_then(|(_, name)| {
            let qualified = format!("{}::{}", protocol.name, name);
            observed_nodes.get(&qualified)
        });
        let finish_enabled = protocol.finish.as_ref().map(|_| true).unwrap_or(false);
        let finish_seen = finish.is_some_and(|positions| {
            positions.iter().any(|position| {
                document.observations[*position].kind == ObservationKind::Finish
                    && document.observations[*position].instance == instance
            })
        });
        let (verdict, cause, witness) = if finish_seen
            && document.closure.state == "closed"
            && finish_enabled
            && closure_scope_complete
        {
            (
                RecordingVerdict::Satisfied,
                None,
                finish.cloned().unwrap_or_default(),
            )
        } else if document.closure.state == "closed" && finish_enabled && closure_scope_complete {
            (
                RecordingVerdict::Violated,
                Some(RecordingCause::Missing),
                Vec::new(),
            )
        } else {
            (RecordingVerdict::Pending, None, Vec::new())
        };
        obligations.push(RecordingObligation {
            publication_key: PublicationKey::new(Subject::Closure, Occurrence::Static),
            obligation: RecordingObligationId {
                kind: "closure".to_owned(),
                node: None,
                instance,
                role_instance: None,
            },
            verdict,
            cause,
            witness,
            attempt_outcomes: None,
            violations: Vec::new(),
            awaiting: Vec::new(),
        });
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FR-990-AC-7", "FR-990-AC-8", "FR-990-AC-14")]
fn add_fanout_control_obligations(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    population: Option<&[ActivatedRolePopulation]>,
    obligations: &mut Vec<RecordingObligation>,
) -> Result<(), RecordingRefusal> {
    let on_each = protocol.on_each;
    let instances = recording_instances(document);
    for control in protocol.controls.controls() {
        if control.kind() != filament_semantic_value::protocol::ProtocolNodeKind::Branch {
            continue;
        }
        let node = format!("{}::{}", protocol.name, control.path().join("::"));
        let fanout_roles = protocol
            .owners
            .iter()
            .filter_map(|owner| {
                let role = protocol.roles.get(owner.role())?;
                (role.replicated
                    && protocol_node_name(protocol, owner.node().index())
                        .starts_with(&format!("{node}::")))
                .then_some(role.name.as_str())
            })
            .collect::<BTreeSet<_>>();
        for instance in &instances {
            for role in &fanout_roles {
                let mut members = BTreeSet::new();
                if let Some(population) = population {
                    for group in population.iter().filter(|group| {
                        group.role == *role
                            && (!on_each
                                || population_instance(group).as_ref() == instance.as_ref())
                    }) {
                        members.extend(group.members.iter().map(recording_member));
                    }
                } else {
                    members.extend(
                        document
                            .observations
                            .iter()
                            .filter(|observation| {
                                observation.instance == *instance
                                    && observation.role == *role
                                    && observation.node.starts_with(&format!("{node}::"))
                            })
                            .filter_map(|observation| observation.role_instance.clone()),
                    );
                }
                for member in members {
                    let observed = document
                        .observations
                        .iter()
                        .enumerate()
                        .filter(|(_, observation)| {
                            observation.instance == *instance
                                && observation.role == *role
                                && observation.role_instance.as_ref() == Some(&member)
                                && observation.node.starts_with(&format!("{node}::"))
                        })
                        .map(|(position, _)| position)
                        .collect::<Vec<_>>();
                    let reaches_join = !observed.is_empty()
                        && document.closure.premises.iter().any(|premise| {
                            premise.kind == RecordingPremiseKind::Branch
                                && premise.instance.as_ref()
                                    == on_each.then_some(instance.as_ref()).flatten()
                                && premise.node == node
                                && premise.role_instance.as_ref() == Some(&member)
                        });
                    let (verdict, cause) = if population.is_none() {
                        (RecordingVerdict::Pending, None)
                    } else if reaches_join {
                        (RecordingVerdict::Satisfied, None)
                    } else if document.closure.state == "closed" && population.is_some() {
                        (RecordingVerdict::Violated, Some(RecordingCause::Missing))
                    } else {
                        (RecordingVerdict::Pending, None)
                    };
                    obligations.push(RecordingObligation {
                        publication_key: PublicationKey::new(
                            Subject::Control(protocol.order_keys.subject(control.node())?),
                            Occurrence::Static,
                        ),
                        obligation: RecordingObligationId {
                            kind: "control".to_owned(),
                            node: Some(node.clone()),
                            instance: on_each.then(|| instance.clone()).flatten(),
                            role_instance: Some(member),
                        },
                        verdict,
                        cause,
                        witness: observed,
                        attempt_outcomes: None,
                        violations: Vec::new(),
                        awaiting: Vec::new(),
                    });
                }
            }
        }
    }
    Ok(())
}

fn recording_instances(document: &RecordingDocument) -> BTreeSet<Option<WorkflowInstanceKey>> {
    let mut instances = document
        .observations
        .iter()
        .map(|observation| observation.instance.clone())
        .collect::<BTreeSet<_>>();
    if instances.is_empty() {
        if let Some(instance) = &document.execution_instance {
            instances.insert(Some(instance.clone()));
        }
    }
    instances
}

/// Whether `later` is constrained to follow `earlier` by local orders and
/// message correlations. Observation-array position contributes no edge.
fn causally_after(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    later: usize,
    earlier: usize,
) -> bool {
    let mut edges = vec![Vec::new(); document.observations.len()];
    for order in document.local_order.values() {
        for pair in order.windows(2) {
            if let [from, to] = pair {
                edges[*from].push(*to);
            }
        }
    }
    for pair in &document.correlations {
        let send = &document.observations[pair.send];
        let receive = &document.observations[pair.receive];
        if correlation_matches(protocol, send, receive) {
            edges[pair.send].push(pair.receive);
        }
    }
    let mut pending = vec![earlier];
    let mut visited = BTreeSet::new();
    while let Some(at) = pending.pop() {
        if at == later {
            return true;
        }
        if visited.insert(at) {
            pending.extend(edges[at].iter().copied());
        }
    }
    false
}

fn causal_topological_order(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
) -> Vec<usize> {
    let mut edges = vec![BTreeSet::new(); document.observations.len()];
    let mut indegree = vec![0usize; document.observations.len()];
    for order in document.local_order.values() {
        for pair in order.windows(2) {
            if let [from, to] = pair {
                if edges[*from].insert(*to) {
                    indegree[*to] += 1;
                }
            }
        }
    }
    for pair in &document.correlations {
        let send = &document.observations[pair.send];
        let receive = &document.observations[pair.receive];
        if correlation_matches(protocol, send, receive) && edges[pair.send].insert(pair.receive) {
            indegree[pair.receive] += 1;
        }
    }
    let sort_key = |position: usize| {
        let observation = &document.observations[position];
        (
            observation.instance.clone(),
            observation.role.clone(),
            observation.node.clone(),
            format!("{:?}", observation.keys),
        )
    };
    let mut ready = BTreeSet::new();
    for (position, degree) in indegree.iter().enumerate() {
        if *degree == 0 {
            ready.insert((sort_key(position), position));
        }
    }
    let mut ordered = Vec::with_capacity(document.observations.len());
    while let Some((key, position)) = ready.pop_first() {
        let _ = key;
        ordered.push(position);
        for target in edges[position].iter().copied() {
            indegree[target] -= 1;
            if indegree[target] == 0 {
                ready.insert((sort_key(target), target));
            }
        }
    }
    // A causal cycle is itself an observed violation. Keep a deterministic
    // total walk for downstream checks that need every observation; the
    // causal-order obligations still report the cycle independently.
    if ordered.len() < document.observations.len() {
        let seen: BTreeSet<_> = ordered.iter().copied().collect();
        let mut cyclic: Vec<_> = (0..document.observations.len())
            .filter(|position| !seen.contains(position))
            .collect();
        cyclic.sort_by_key(|position| sort_key(*position));
        ordered.extend(cyclic);
    }
    ordered
}

fn correlation_matches(
    protocol: &CheckedProtocol,
    send: &Observation,
    receive: &Observation,
) -> bool {
    let same_message = send.keys.contains_key("message")
        && send.keys.get("message") == receive.keys.get("message");
    let same_instance = send.instance.is_some() && send.instance == receive.instance;
    let send_channel = channel_for_send(protocol, send);
    let receive_channel = channel_for_send(protocol, receive);
    same_message && same_instance && send_channel.is_some() && send_channel == receive_channel
}

pub(crate) fn recording_value(
    value: &serde_json::Value,
    value_type: &ValueType,
    types: &filament_semantic_value::declaration::TypeEnvironment,
) -> Option<Value> {
    fold(
        &mut RecordingValue::<fsl_eval::simulation::protocol::Sc> {
            types,
            native: None,
            original_bytes: 0,
        },
        (value, value_type),
    )
    .ok()
}

fn recording_value_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: &serde_json::Value,
    value_type: &ValueType,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    native: &crate::protocol_analysis::ProducerNativeProtocolPrefixView<'_, M>,
    original_bytes: usize,
) -> Result<Option<Value>, NativeProtocolPrefixRefusal> {
    use fsl_foundation::walk::{fold_reserved, Reservation, ReservationDenied, ReservationRefusal};
    struct Original<'v, 'p, M: fsl_eval::simulation::protocol::MemoryModel> {
        view: &'v crate::protocol_analysis::ProducerNativeProtocolPrefixView<'p, M>,
        failure: Option<NativeProtocolPrefixRefusal>,
    }
    impl<M: fsl_eval::simulation::protocol::MemoryModel> Reservation for Original<'_, '_, M> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            let result = self
                .view
                .admit_work(1)
                .and_then(|()| self.view.admit_owned_storage(bytes as u128));
            match result {
                Ok(()) => Ok(()),
                Err(error) => {
                    self.failure = Some(error);
                    Err(ReservationDenied)
                }
            }
        }
    }
    native.admit_work(1)?;
    let mut reservation = Original {
        view: native,
        failure: None,
    };
    let result = fold_reserved(
        &mut RecordingValue {
            types,
            native: Some(native),
            original_bytes,
        },
        (value, value_type),
        &mut reservation,
    );
    if let Some(error) = reservation.failure {
        return Err(error);
    }
    match result {
        Ok(Ok(value)) => Ok(Some(value)),
        Ok(Err(None)) => Ok(None),
        Ok(Err(Some(error))) => Err(error),
        Err(ReservationRefusal::Allocation { requested }) => {
            Err(recording_value_allocation(requested))
        }
        Err(ReservationRefusal::Denied { .. }) => Err(NativeProtocolPrefixRefusal::Fault(
            "original fold denial retained by its reservation",
        )),
    }
}

pub(super) fn recording_value_allocation(requested: usize) -> NativeProtocolPrefixRefusal {
    NativeProtocolPrefixRefusal::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
        fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
    ))
}

/// The existing supplied-record decoder; native mode borrows its original scope.
struct RecordingValue<'t, 'v, 'p, M: fsl_eval::simulation::protocol::MemoryModel> {
    types: &'t filament_semantic_value::declaration::TypeEnvironment,
    native: Option<&'v crate::protocol_analysis::ProducerNativeProtocolPrefixView<'p, M>>,
    original_bytes: usize,
}

enum Built<'t> {
    Present(&'t ValueType),
    Record(&'t filament_exact::NodeKey, Vec<&'t str>),
    AdmittedRecord(&'t filament_exact::NodeKey, Vec<FieldValue>, Vec<usize>),
}

type RecordingValueError = Option<NativeProtocolPrefixRefusal>;

impl<M: fsl_eval::simulation::protocol::MemoryModel> RecordingValue<'_, '_, '_, M> {
    fn work(&self, units: u128) -> Result<(), RecordingValueError> {
        if let Some(native) = self.native {
            native.admit_work(units).map_err(Some)?;
        }
        Ok(())
    }
    fn storage(&self, units: u128) -> Result<(), RecordingValueError> {
        if let Some(native) = self.native {
            native.admit_owned_storage(units).map_err(Some)?;
        }
        Ok(())
    }
    fn reserve<T>(
        &self,
        values: &mut Vec<T>,
        additional: usize,
    ) -> Result<(), RecordingValueError> {
        if let Some(native) = self.native {
            native.reserve_items(values, additional).map_err(Some)?;
        }
        Ok(())
    }
    fn child<'a, 'b, 't>(
        &self,
        kids: &mut Kids<'a, 'b, (&'t serde_json::Value, &'t ValueType)>,
        node: (&'t serde_json::Value, &'t ValueType),
    ) -> Result<(), RecordingValueError> {
        if self.native.is_some() {
            // The outer reserved walk retains the typed refusal details. The
            // callback sees only the marker error and leaves that owner intact.
            let _ = kids.try_push(node);
        } else {
            kids.push(node);
        }
        Ok(())
    }
}

impl<'t, M: fsl_eval::simulation::protocol::MemoryModel> Fold for RecordingValue<'t, '_, '_, M> {
    type Node = (&'t serde_json::Value, &'t ValueType);
    type Frame = Built<'t>;
    type Out = Value;
    type Err = RecordingValueError;

    fn enter(
        &mut self,
        (value, value_type): Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Built<'t>, Value>, Self::Err> {
        // Fixed fold enter/exit/result-stack operations, before their traversal.
        self.work(8)?;
        if self.native.is_some()
            && !matches!(
                value_type,
                ValueType::Boolean
                    | ValueType::Integer
                    | ValueType::Int(_)
                    | ValueType::String
                    | ValueType::Reference(_)
                    | ValueType::Composite(_)
            )
        {
            return Err(Some(NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::Unsupported(
                    "native supplied record type",
                ),
            )));
        }
        let leaf = match (value, value_type) {
            (serde_json::Value::Bool(value), ValueType::Boolean) => Some(Value::Boolean(*value)),
            (serde_json::Value::Number(number), ValueType::Integer | ValueType::Int(_)) => {
                // Both primitive conversions are bounded by this actual original
                // recording extent, including Serde's arbitrary-precision branch.
                self.work(2 * self.original_bytes as u128 + 2)?;
                let value = number
                    .as_i64()
                    .map(Integer::from)
                    .or_else(|| number.as_u64().map(Integer::from));
                if let (Some(native), Some(value), ValueType::Int(bounds)) =
                    (self.native, value.as_ref(), value_type)
                {
                    native
                        .admit_work(
                            (bounds.lower().magnitude_bits() as u128
                                + bounds.upper().magnitude_bits() as u128
                                + 63)
                                / 32
                                + 1,
                        )
                        .map_err(Some)?;
                    if !bounds.contains(value) {
                        return Err(None);
                    }
                }
                value.map(Value::Integer)
            }
            (serde_json::Value::String(value), ValueType::String) => {
                if self.native.is_some() {
                    self.work(value.len() as u128)?;
                    self.storage(value.len() as u128)?;
                    let mut copied = String::new();
                    copied
                        .try_reserve_exact(value.len())
                        .map_err(|_| Some(recording_value_allocation(value.len())))?;
                    copied.push_str(value);
                    Some(Value::String(copied))
                } else {
                    Some(Value::String(value.clone()))
                }
            }
            (_, ValueType::Reference(declared)) if self.native.is_some() => {
                let native = self.native.ok_or(None)?;
                let object = value.as_object().ok_or(None)?;
                self.work(object.len() as u128 + 1)?;
                if object.len() != 1 {
                    return Err(None);
                }
                self.work(10)?;
                let reference = object
                    .get("reference")
                    .and_then(serde_json::Value::as_object)
                    .ok_or(None)?;
                self.work(reference.len() as u128 + 1)?;
                if reference.len() != 2 {
                    return Err(None);
                }
                self.work(32)?;
                let population = reference
                    .get("population")
                    .and_then(serde_json::Value::as_str)
                    .ok_or(None)?;
                let key = reference
                    .get("key")
                    .and_then(serde_json::Value::as_str)
                    .ok_or(None)?;
                native
                    .recording_reference(&PopulationKey::decode(population.into()), key, declared)
                    .map_err(Some)?
                    .map(Value::Reference)
            }
            (_, ValueType::Option(_)) if self.native.is_some() => {
                return Err(Some(NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::Unsupported(
                        "native supplied Option record admission",
                    ),
                )));
            }
            (serde_json::Value::Null, ValueType::Option(payload)) => {
                Some(filament_exact::OptionValue::none((**payload).clone()))
            }
            (value, ValueType::Option(payload)) => {
                self.child(kids, (value, &**payload))?;
                return Ok(Entered::Open(Built::Present(payload)));
            }
            (value, ValueType::Composite(key)) => {
                let declaration = if let Some(native) = self.native {
                    self.types
                        .composite_with_work(key.clone(), &mut || native.admit_work(1))
                        .map_err(Some)?
                        .ok_or(None)?
                } else {
                    self.types.composite(key.clone()).ok_or(None)?
                };
                let filament_semantic_value::declaration::CompositeShape::Record(fields) =
                    declaration.shape()
                else {
                    if self.native.is_some() {
                        return Err(Some(NativeProtocolPrefixRefusal::Key(
                            fsl_eval::simulation::model::ModelKeyError::Unsupported(
                                "native supplied composite shape",
                            ),
                        )));
                    }
                    return Err(None);
                };
                let values = value.as_object().ok_or(None)?;
                let mut supplied_names = values.keys();
                loop {
                    self.work(1)?;
                    let Some(name) = supplied_names.next() else {
                        break;
                    };
                    self.work((name.len() as u128 + 1) * (fields.len() as u128 + 1))?;
                    if !fields.iter().any(|field| field.name() == name) {
                        return Err(None);
                    }
                }
                if self.native.is_some() {
                    let mut slots = Vec::new();
                    let mut positions = Vec::new();
                    self.reserve(&mut slots, fields.len())?;
                    self.reserve(&mut positions, fields.len())?;
                    self.storage(
                        (fields.len() as u128) * std::mem::size_of::<FieldValue>() as u128,
                    )?;
                    let mut declared_fields = fields.iter().enumerate();
                    loop {
                        self.work(8)?;
                        let Some((position, field)) = declared_fields.next() else {
                            break;
                        };
                        let height = usize::BITS - values.len().leading_zeros();
                        self.work((field.name().len() as u128 + 1) * (height as u128 + 2))?;
                        let supplied = values.get(field.name());
                        match supplied {
                            None if field.presence() == filament_exact::Presence::Required => {
                                return Err(None);
                            }
                            None => slots.push(FieldValue::Absent),
                            Some(serde_json::Value::Null)
                                if field.presence() == filament_exact::Presence::Optional =>
                            {
                                slots.push(FieldValue::Null)
                            }
                            Some(member) => {
                                slots.push(FieldValue::Absent);
                                positions.push(position);
                                self.child(kids, (member, field.value_type()))?;
                            }
                        }
                    }
                    return Ok(Entered::Open(Built::AdmittedRecord(key, slots, positions)));
                }
                let mut names = Vec::new();
                for field in fields {
                    let Some(member) = values.get(field.name()) else {
                        continue;
                    };
                    names.push(field.name());
                    kids.push((member, field.value_type()));
                }
                return Ok(Entered::Open(Built::Record(key, names)));
            }
            _ => None,
        };
        leaf.map(Entered::Done).ok_or(None)
    }

    fn exit(&mut self, built: Built<'t>, kids: &mut [Value]) -> Result<Value, Self::Err> {
        match built {
            Built::Present(payload) => {
                let value = kids.first_mut().map(take_value).ok_or(None)?;
                filament_exact::OptionValue::present(payload.clone(), value).map_err(|_| None)
            }
            Built::Record(key, names) => {
                let supplied = names
                    .into_iter()
                    .zip(kids.iter_mut())
                    .map(|(name, value)| (name, FieldValue::Present(take_value(value))))
                    .collect();
                self.types.record(key.clone(), supplied).map_err(|_| None)
            }
            Built::AdmittedRecord(key, mut slots, positions) => {
                self.work(positions.len() as u128 + slots.len() as u128 + 1)?;
                if kids.len() != positions.len() {
                    return Err(Some(NativeProtocolPrefixRefusal::Fault(
                        "admitted record child slots",
                    )));
                }
                for (position, value) in positions.into_iter().zip(kids.iter_mut()) {
                    slots[position] = FieldValue::Present(take_value(value));
                }
                if slots.capacity() != slots.len() {
                    self.storage((slots.len() * std::mem::size_of::<FieldValue>()) as u128)?;
                }
                let native = self.native.ok_or(Some(NativeProtocolPrefixRefusal::Fault(
                    "native admitted-record construction retains original scope",
                )))?;
                // Each slot has the original declaration's admitted field type
                // and presence. The pinned kernel owner funds its own exact
                // occurrence work, drop metadata and shared-node allocation.
                filament_exact::from_admitted_slots_with_funding(
                    key.clone(),
                    slots.into_boxed_slice(),
                    &mut |request| match request {
                        filament_exact::ValueFundingRequest::Work { units } => {
                            native.admit_work(u128::from(units))
                        }
                        filament_exact::ValueFundingRequest::Reserve { bytes } => {
                            native.admit_owned_storage(bytes as u128)
                        }
                        filament_exact::ValueFundingRequest::InitializePayload {
                            retention,
                            initialized_bytes,
                        } => match retention {
                            filament_exact::ValueRetention::Temporary => {
                                native.admit_work(initialized_bytes as u128)
                            }
                            filament_exact::ValueRetention::Kept => {
                                native.admit_owned_storage(initialized_bytes as u128)
                            }
                        },
                        filament_exact::ValueFundingRequest::InitializeInteger {
                            previous_limbs32,
                            initialized_limbs32,
                        } => {
                            let before = (previous_limbs32 as u128).div_ceil(2) * 8;
                            let after = (previous_limbs32 as u128 + initialized_limbs32 as u128)
                                .div_ceil(2)
                                * 8;
                            native.admit_owned_storage(after - before)
                        }
                    },
                )
                .map_err(|failure| {
                    Some(match failure {
                        filament_exact::ValueFundingError::Policy(error) => error,
                        filament_exact::ValueFundingError::Allocation { requested } => {
                            recording_value_allocation(requested)
                        }
                        filament_exact::ValueFundingError::Capacity { .. } => {
                            NativeProtocolPrefixRefusal::Key(
                                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                            )
                        }
                    })
                })
            }
        }
    }
}

/// Move a finished child's value out of the walk's result stack, which the
/// walk truncates right after.
fn take_value(value: &mut Value) -> Value {
    core::mem::replace(value, Value::Boolean(false))
}

#[allow(
    clippy::too_many_arguments,
    reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
)]
fn evaluate_body_value<'a>(
    package: &CheckedPackage,
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    body: impl Into<Body<'a>>,
    instance: Option<&WorkflowInstanceKey>,
    role: &str,
    role_instance: Option<&RecordingRoleInstance>,
    before: usize,
    exec: &Exec,
) -> Option<Value> {
    evaluate_body_value_with_exec(
        package,
        protocol,
        document,
        body,
        instance,
        role,
        role_instance,
        before,
        exec,
    )
}

/// Evaluate an admitted FIFO key against the payload recorded by one send.
#[implements("FSpec-FR-059-AC-14")]
fn evaluate_fifo_channel_key(
    package: &CheckedPackage<'_, '_>,
    document: &RecordingDocument,
    ordering: &Ordering<'_>,
    send: usize,
    exec: &Exec,
) -> Option<Value> {
    let record = document.observations.get(send)?.record.as_ref()?;
    let evaluation = match (package, ordering) {
        (
            CheckedPackage::Source(package),
            Ordering::Fifo {
                binder,
                key: Body::Source(key),
            },
        ) => {
            let payload = recording_value(
                record,
                binder.value_type(),
                package.checked().scope().types(),
            )?;
            fsl_eval::value::evaluate_protocol_slot(
                package,
                key,
                vec![Some(payload)],
                &ObjectEnvironment::default(),
                exec,
            )
            .ok()?
        }
        (package, Ordering::PackageFifo { binder, key }) => {
            let input = package.package_input()?;
            use fsl_eval::value::{
                ProtocolSlotEvaluation, ProtocolSuppliedValue, ProtocolSupply, SuppliedValue,
            };
            let value_type = input
                .evaluator
                .package_protocol_parameter_type(binder)
                .ok()?;
            let payload = recording_value(record, &value_type, input.types)?;
            let binder = input.evaluator.package_node_key(binder)?;
            let required = input.evaluator.package_protocol_slot_binders(key)?;
            if required.iter().any(|key| key != &binder) {
                return None;
            }
            let supply = ProtocolSupply {
                binders: required
                    .into_iter()
                    .map(|key| {
                        (
                            key,
                            ProtocolSuppliedValue::from(SuppliedValue::Value(payload.clone())),
                        )
                    })
                    .collect(),
                observation: None,
            };
            match input
                .evaluator
                .evaluate_package_protocol_slot(key, &supply, exec)
                .ok()?
            {
                ProtocolSlotEvaluation::Evaluated(evaluation, _) => evaluation,
                ProtocolSlotEvaluation::Unavailable { .. } => return None,
            }
        }
        _ => return None,
    };
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => Some(value),
        _ => None,
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "one recording predicate binds its causal position, protocol frame and evaluator context"
)]
fn evaluate_body_value_with_exec<'a>(
    package: &CheckedPackage,
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    body: impl Into<Body<'a>>,
    instance: Option<&WorkflowInstanceKey>,
    role: &str,
    role_instance: Option<&RecordingRoleInstance>,
    before: usize,
    exec: &Exec,
) -> Option<Value> {
    let types = package.types();
    let order = causal_topological_order(protocol, document);
    let ranks = order
        .iter()
        .enumerate()
        .map(|(rank, position)| (*position, rank))
        .collect::<BTreeMap<_, _>>();
    let before_rank = *ranks.get(&before)?;
    let mut frame = vec![None; protocol.slots.binders.len()];
    for (slot, binder) in protocol.slots.binders.iter().enumerate() {
        let Some(node) = binder.node() else {
            continue;
        };
        let binder_role = protocol
            .owners
            .iter()
            .find(|owner| owner.node() == node)
            .and_then(|owner| protocol.roles.get(owner.role()));
        let binder_is_replicated = binder_role.is_some_and(|owner| owner.replicated);
        if binder_is_replicated && binder_role.is_some_and(|owner| owner.name != role) {
            continue;
        }
        let binder_role_instance = if binder_is_replicated {
            Some(role_instance?)
        } else {
            None
        };
        let node_name = protocol_node_name(protocol, node.index());
        let source_position = order
            .iter()
            .copied()
            .filter(|position| ranks.get(position).is_some_and(|rank| *rank <= before_rank))
            .filter(|position| {
                let observation = &document.observations[*position];
                observation.is_forward()
                    && observation.node == node_name
                    && observation.instance.as_ref() == instance
                    && binder_role.is_none_or(|owner| observation.role == owner.name)
                    && (!binder_is_replicated
                        || observation.role_instance.as_ref() == binder_role_instance)
            })
            .max_by_key(|position| ranks.get(position).copied());
        let Some(source) = source_position.map(|position| &document.observations[position]) else {
            continue;
        };
        let Some(record) = source.record.as_ref() else {
            continue;
        };
        frame[slot] = recording_value(record, binder.value_type(), types);
    }
    let body = body.into();
    let evaluation = match (package, body) {
        (CheckedPackage::Source(package), Body::Source(body)) => {
            fsl_eval::value::evaluate_protocol_slot(
                package,
                body,
                frame,
                &ObjectEnvironment::default(),
                exec,
            )
            .ok()?
        }
        (package, Body::Package(slot)) => {
            let input = package.package_input()?;
            use fsl_eval::value::{
                ProtocolSlotEvaluation, ProtocolSuppliedValue, ProtocolSupply, SuppliedValue,
            };
            let required = input.evaluator.package_protocol_slot_binders(&slot)?;
            let binders = protocol
                .slots
                .package_binders
                .iter()
                .zip(frame)
                .filter_map(|(node, value)| {
                    let key = input.evaluator.package_node_key(node)?;
                    required.contains(&key).then(|| {
                        (
                            key,
                            ProtocolSuppliedValue::from(match value {
                                Some(value) => SuppliedValue::Value(value),
                                None => SuppliedValue::Unavailable(CatalogCode::new(
                                    "missing_declaration",
                                    "missing-name",
                                )),
                            }),
                        )
                    })
                })
                .collect();
            match input
                .evaluator
                .evaluate_package_protocol_slot(
                    &slot,
                    &ProtocolSupply {
                        binders,
                        observation: None,
                    },
                    exec,
                )
                .ok()?
            {
                ProtocolSlotEvaluation::Evaluated(evaluation, _) => evaluation,
                ProtocolSlotEvaluation::Unavailable { .. } => return None,
            }
        }
        _ => return None,
    };
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => Some(value),
        _ => None,
    }
}

/// Caller-selected execution, workflow bindings, and compensation limits for a
/// recording assessment of admitted package slots.
#[cfg(feature = "test-support")]
pub struct RecordingPackageSelection<'execution, 'bindings, 'limits> {
    /// Original selected execution instance, when one was selected.
    pub execution_instance: Option<&'execution WorkflowInstanceKey>,
    /// Original workflow bindings associated with the selected execution.
    pub workflow_bindings: Option<&'bindings RecordingWorkflowBindings>,
    /// Caller-owned compensation limits used by the recording assessor.
    pub compensation_limits: &'limits RecordingCompensationLimits,
}

/// Assess original admitted package slots through the recording domain owner.
///
/// # Errors
/// Preserves the selected assessor's typed admission and resource refusals.
#[cfg(feature = "test-support")]
pub fn recording_assessment_package(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingPackageSelection<'_, '_, '_>,
    cancel: &Cancel,
    monitor_requirement: RequirementMonitor,
) -> Result<RecordingAssessment, RecordingRefusal> {
    let RecordingPackageSelection {
        execution_instance: selected_execution_instance,
        workflow_bindings: selected_workflow_bindings,
        compensation_limits,
    } = selection;
    if input.reference_budget().is_none() {
        return Err(RecordingRefusal::unavailable(
            "package recording requires original invocation authority",
        ));
    }
    assess_selected_recording(
        &CheckedPackage::Package(Box::new(input.clone())),
        selected_protocol,
        bytes,
        RecordingSelection {
            monitor_requirement,
            population: None,
            capacities: &[],
            compensation_limits,
            execution_instance: selected_execution_instance,
            workflow_bindings: selected_workflow_bindings,
            cancel,
            accounting: published_accounting(),
        },
    )
}

/// Read one recording predicate through the source assessment's real frame
/// construction and evaluator, exposing its caller-owned context for parity tests.
#[cfg(feature = "test-support")]
pub fn recording_predicate_source(
    package: &fsl_package::CheckedPackage,
    bytes: &[u8],
    node: &str,
    position: usize,
    exec: &Exec,
) -> Result<Option<Value>, RecordingRefusal> {
    recording_predicate(
        &CheckedPackage::Source(package),
        bytes,
        node,
        position,
        exec,
    )
}

/// Read the same predicate from admitted package slots, with no source graph.
#[cfg(feature = "test-support")]
pub fn recording_predicate_package(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    bytes: &[u8],
    node: &str,
    position: usize,
    exec: &Exec,
) -> Result<Option<Value>, RecordingRefusal> {
    if input.reference_budget().is_none() {
        return Err(RecordingRefusal::unavailable(
            "package recording requires original invocation authority",
        ));
    }
    recording_predicate(
        &CheckedPackage::Package(Box::new(input.clone())),
        bytes,
        node,
        position,
        exec,
    )
}

#[cfg(feature = "test-support")]
fn recording_predicate(
    input: &CheckedPackage<'_, '_>,
    bytes: &[u8],
    node: &str,
    position: usize,
    exec: &Exec,
) -> Result<Option<Value>, RecordingRefusal> {
    let Ok(document) = serde_json::from_slice::<RecordingDocument>(bytes) else {
        return Ok(None);
    };
    let Some(protocol) = resolve_protocol(input, &document.protocol)? else {
        return Ok(None);
    };
    Ok((|| {
        let observation = document.observations.get(position)?;
        let body = protocol
            .slots
            .bodies
            .iter()
            .find(|body| protocol_node_name(&protocol, body.node.index()) == node)
            .map(|body| &body.body)
            .or_else(|| {
                protocol.slots.choices.iter().find_map(|choice| {
                    let name = protocol_node_name(&protocol, choice.node.index());
                    choice
                        .cases
                        .iter()
                        .find(|case| format!("{name}::{}", case.name) == node)
                        .map(|case| &case.guard)
                })
            })?;
        evaluate_body_value_with_exec(
            input,
            &protocol,
            &document,
            body,
            observation.instance.as_ref(),
            &observation.role,
            observation.role_instance.as_ref(),
            position,
            exec,
        )
    })())
}

#[allow(
    clippy::too_many_arguments,
    reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
)]
fn evaluate_body<'a>(
    package: &CheckedPackage,
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    body: impl Into<Body<'a>>,
    instance: Option<&WorkflowInstanceKey>,
    role: &str,
    role_instance: Option<&RecordingRoleInstance>,
    before: usize,
    exec: &Exec,
) -> Option<bool> {
    match evaluate_body_value(
        package,
        protocol,
        document,
        body,
        instance,
        role,
        role_instance,
        before,
        exec,
    )? {
        Value::Boolean(value) => Some(value),
        _ => None,
    }
}

fn branch_completion(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    parallel_node: &str,
    branch_node: &str,
    instance: Option<&WorkflowInstanceKey>,
) -> Option<bool> {
    let premise_instance = protocol.on_each.then_some(instance).flatten();
    let fanout_roles = protocol
        .owners
        .iter()
        .filter_map(|owner| {
            let role = protocol.roles.get(owner.role())?;
            if !role.replicated
                || !protocol_node_name(protocol, owner.node().index())
                    .starts_with(&format!("{branch_node}::"))
            {
                return None;
            }
            Some(role.name.as_str())
        })
        .collect::<BTreeSet<_>>();

    if fanout_roles.is_empty() {
        return Some(document.closure.premises.iter().any(|premise| {
            premise.kind == RecordingPremiseKind::Branch
                && premise.instance.as_ref() == premise_instance
                && premise.node == branch_node
                && premise.role_instance.is_none()
        }));
    }

    let mut members = BTreeSet::new();
    for observation in document.observations.iter().filter(|observation| {
        observation.instance.as_ref() == instance
            && fanout_roles.contains(observation.role.as_str())
            && observation.node.starts_with(&format!("{parallel_node}::"))
    }) {
        let Some(role_instance) = &observation.role_instance else {
            return None;
        };
        members.insert(role_instance.clone());
    }
    if members.is_empty() {
        return None;
    }

    Some(members.iter().all(|role_instance| {
        document.closure.premises.iter().any(|premise| {
            premise.kind == RecordingPremiseKind::Branch
                && premise.instance.as_ref() == premise_instance
                && premise.node == branch_node
                && premise.role_instance.as_ref() == Some(role_instance)
        })
    }))
}

/// Whether a recorded action has the branch decision required by its checked
/// control ancestry before it occurs.
#[ix_trace_rs::string_edge]
#[implements("FR-895-AC-42")]
fn observation_enabled(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    position: usize,
) -> Option<bool> {
    // A fully equal admitted replay denotes the representative's same action,
    // including its occurrence number and the predecessors of that action.
    let position = document.observations[position]
        .replay_of
        .unwrap_or(position);
    let observation = &document.observations[position];
    if !observation_owned_by(protocol, observation) {
        return Some(false);
    }
    if observation.kind == ObservationKind::Finish {
        let finish_is_declared = protocol
            .finish
            .as_ref()
            .is_some_and(|(_, name)| format!("{}::{}", protocol.name, name) == observation.node);
        let occurrences = document
            .observations
            .iter()
            .filter(|entry| {
                entry.is_forward()
                    && entry.node == observation.node
                    && entry.instance == observation.instance
            })
            .count();
        return Some(finish_is_declared && occurrences == 1);
    }
    let Some(target) = protocol.controls.controls().iter().find(|control| {
        format!("{}::{}", protocol.name, control.path().join("::")) == observation.node
    }) else {
        return Some(false);
    };
    let occurrence_limit = control_repeat_limit(protocol, target);
    let occurrences = document
        .observations
        .iter()
        .filter(|entry| {
            entry.is_forward()
                && entry.node == observation.node
                && entry.instance == observation.instance
        })
        .filter(|entry| entry.role_instance == observation.role_instance)
        .count();
    if !u64::try_from(occurrences).is_ok_and(|count| count <= occurrence_limit) {
        return Some(false);
    }
    if target.kind().label() == "case" {
        let choice_path = &target.path()[..target.path().len().saturating_sub(1)];
        let choice_name = format!("{}::{}", protocol.name, choice_path.join("::"));
        let selected_cases = document
            .observations
            .iter()
            .filter(|entry| {
                entry.kind == ObservationKind::Case
                    && entry.instance == observation.instance
                    && entry.role_instance == observation.role_instance
                    && entry.node.starts_with(&format!("{choice_name}::"))
            })
            .count();
        if !u64::try_from(selected_cases).is_ok_and(|count| count <= occurrence_limit) {
            return Some(false);
        }
    }
    let Some(root) = protocol.controls.root() else {
        return Some(false);
    };
    let mut ancestry = Vec::new();
    if !control_path(protocol, root.node(), target.node(), &mut ancestry) {
        return Some(false);
    }
    for (index, ancestor) in ancestry.iter().enumerate() {
        if ancestor.kind().label() != "choice" {
            continue;
        }
        let selected_case = ancestry[index + 1..]
            .iter()
            .find(|entry| entry.kind().label() == "case");
        let Some(selected_case) = selected_case else {
            continue;
        };
        if observation.kind == ObservationKind::Case && selected_case.node() == target.node() {
            continue;
        }
        let case_name = format!("{}::{}", protocol.name, selected_case.path().join("::"));
        let choice_name = format!("{}::{}", protocol.name, ancestor.path().join("::"));
        let selected = document
            .observations
            .iter()
            .enumerate()
            .filter(|(index, entry)| {
                entry.kind == ObservationKind::Case
                    && entry.node.starts_with(&format!("{choice_name}::"))
                    && entry.instance == observation.instance
                    && entry.role_instance == observation.role_instance
                    && begun_before(protocol, document, position, *index)
            })
            .collect::<Vec<_>>();
        if selected.is_empty() {
            return Some(false);
        }
        let repeat_limit = control_repeat_limit(protocol, ancestor);
        if !u64::try_from(selected.len()).is_ok_and(|count| count <= repeat_limit) {
            return Some(false);
        }
        if selected.len() > 1 && repeat_limit == 1 {
            return Some(false);
        }
        if selected.iter().any(|(_, entry)| entry.node != case_name) {
            // The recording has no iteration association for descendants.
            // Mixed repeated choices cannot safely prove or refute this path.
            return None;
        }
        let Some((case_position, _)) = selected.iter().find(|(_, entry)| entry.node == case_name)
        else {
            return Some(false);
        };
        if !causally_after(protocol, document, position, *case_position) {
            return Some(false);
        }
    }
    if matches!(
        observation.kind,
        ObservationKind::Send
            | ObservationKind::Receive
            | ObservationKind::Event
            | ObservationKind::Attempt
            | ObservationKind::Effect
            | ObservationKind::Commit
    ) {
        if after_cancel(protocol, document, position, &ancestry) {
            return Some(false);
        }
        match earlier_steps_precede(protocol, document, position, &ancestry) {
            Some(true) => {}
            decided => return decided,
        }
    }
    Some(true)
}

/// Whether every causal predecessor of the observation at `position` that a
/// `sequence` supplies, whatever its role or kind, was observed in the same
/// instance causally before it (FR-895 "Enabledness"; ADR-027 CI-1). What
/// each earlier sibling supplies is [`collect_predecessors`].
///
/// A predecessor never observed leaves the answer open (`None`) until the
/// closure is `closed`, where it is `Some(false)`. A predecessor observed but
/// not ordered before the step is `Some(false)` at once, as is one the step
/// itself causally precedes: order between two observations present is fixed
/// when both are, so nothing can repair either.
#[ix_trace_rs::string_edge]
#[implements("FR-895-AC-42")]
fn earlier_steps_precede(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    position: usize,
    ancestry: &[&filament_checked::model::protocol::CheckedControl],
) -> Option<bool> {
    let observation = &document.observations[position];
    let order = causal_topological_order(protocol, document);
    let rank = |index: &usize| order.iter().position(|entry| entry == index);
    let same_instance =
        |index: usize| document.observations[index].instance == observation.instance;
    // The level of the body of the innermost `repeat` this step runs in.
    let body_level = ancestry
        .windows(2)
        .rposition(|pair| {
            pair[0].kind().label() == "repeat"
                && pair[0].children().first() == Some(&pair[1].node())
        })
        .map(|index| index + 1);
    let mut own: Vec<usize> = (0..document.observations.len())
        .filter(|index| {
            document.observations[*index].is_forward()
                && document.observations[*index].node == observation.node
                && same_instance(*index)
        })
        .collect();
    own.sort_by_key(rank);
    // The step's occurrence number at the level being walked; above a `case`
    // it becomes the iteration the case was taken in.
    let mut occurrence = own
        .iter()
        .position(|index| *index == position)
        .map_or(1, |nth| nth + 1);
    let mut preds = Vec::new();
    for level in (0..ancestry.len().saturating_sub(1)).rev() {
        let (parent, child) = (ancestry[level], ancestry[level + 1]);
        let in_body = body_level.is_some_and(|body| level >= body);
        if in_body && child.kind().label() == "case" {
            let name = qualified_name(protocol, child);
            let taken = choice_observations(protocol, document, position, parent);
            occurrence = taken
                .iter()
                .enumerate()
                .filter(|(_, index)| document.observations[**index].node == name)
                .nth(occurrence - 1)
                .map_or(occurrence, |(nth, _)| nth + 1);
        }
        if parent.kind().label() == "sequence" {
            // A choice before a repeat body's nested control belongs to that
            // step only when the recording identifies its outer iteration.
            let body_repeat = level.checked_sub(1).and_then(|repeat_level| {
                let repeat = ancestry[repeat_level];
                (repeat.kind().label() == "repeat"
                    && repeat.children().first() == Some(&parent.node()))
                .then_some(repeat_level)
            });
            let choice_iteration_unknown = body_repeat.is_some_and(|repeat_level| {
                repeat_iteration(protocol, document, position, ancestry, repeat_level).is_none()
            });
            for sibling in parent
                .children()
                .iter()
                .take_while(|sibling| **sibling != child.node())
            {
                let skip_ambiguous_choice = choice_iteration_unknown
                    && protocol.controls.control(*sibling).is_some_and(|control| {
                        control.kind().label() == "choice"
                            && !choice_observations(protocol, document, position, control)
                                .is_empty()
                    });
                if skip_ambiguous_choice {
                    continue;
                }
                collect_predecessors(
                    protocol,
                    document,
                    position,
                    *sibling,
                    in_body.then_some(occurrence),
                    &mut preds,
                );
            }
        } else if parent.kind().label() == "repeat"
            && parent.children().get(1) == Some(&child.node())
        {
            // The `exhausted` path runs once after the last iteration.
            last_iteration(protocol, document, position, parent, &mut preds);
        }
    }
    let closed = document.closure.state == "closed";
    let mut answer = Some(true);
    for pred in &preds {
        let (name, last) = match pred {
            Predecessor::Node(name) => (name, None),
            Predecessor::Last(name, occurrence) => (name, Some(*occurrence)),
            Predecessor::Undecided => {
                // A choice whose taken case is not observed: undecided
                // until the closure is closed.
                if closed {
                    return Some(false);
                }
                answer = None;
                continue;
            }
        };
        let mut observed: Vec<usize> = (0..document.observations.len())
            .filter(|index| {
                *index != position
                    && document.observations[*index].is_forward()
                    && document.observations[*index].node == *name
                    && same_instance(*index)
            })
            .collect();
        if let Some(occurrence) = last {
            // The n-th occurrence of the step, by causal order: each
            // iteration is judged on its own occurrence, and an earlier
            // iteration never satisfies a later one.
            observed.sort_by_key(rank);
            observed = observed.get(occurrence - 1).copied().into_iter().collect();
        }
        if observed
            .iter()
            .any(|index| causally_after(protocol, document, position, *index))
        {
            continue;
        }
        if !observed.is_empty() || closed {
            return Some(false);
        }
        answer = None;
    }
    answer
}

/// A causal predecessor of a step, as an earlier `sequence` sibling supplies it.
#[cfg_attr(test, derive(Clone, Debug, PartialEq))]
enum Predecessor {
    /// A step, by qualified node name.
    Node(String),
    /// The n-th occurrence of a step, by qualified node name: the step as
    /// run in the n-th iteration of the `repeat` around it.
    Last(String, usize),
    /// A `choice` none of whose cases was observed.
    Undecided,
}

/// The qualified name of `control`.
fn qualified_name(protocol: &CheckedProtocol, control: &CheckedControl) -> String {
    format!("{}::{}", protocol.name, control.path().join("::"))
}

/// Whether the observation at `index` is the one at `position` or causally
/// before it.
fn begun_before(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    position: usize,
    index: usize,
) -> bool {
    index == position || causally_after(protocol, document, position, index)
}

/// The observations of the cases of `choice` in the instance of the
/// observation at `position` that begin causally before it, in causal order:
/// one per time the choice was taken.
fn choice_observations(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    position: usize,
    choice: &CheckedControl,
) -> Vec<usize> {
    let cases: Vec<String> = choice
        .children()
        .iter()
        .filter_map(|child| protocol.controls.control(*child))
        .map(|case| qualified_name(protocol, case))
        .collect();
    let order = causal_topological_order(protocol, document);
    let instance = &document.observations[position].instance;
    let mut taken: Vec<usize> = (0..document.observations.len())
        .filter(|index| {
            let entry = &document.observations[*index];
            entry.instance == *instance
                && cases.contains(&entry.node)
                && begun_before(protocol, document, position, *index)
        })
        .collect();
    taken.sort_by_key(|index| order.iter().position(|entry| entry == index));
    taken
}

/// How many iterations of the part of a `repeat` body at `node` begin
/// causally before the observation at `position`: the most occurrences of
/// any step, or of any `choice`, that precede it.
fn iteration_count(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    position: usize,
    node: ProtocolNodeId,
) -> usize {
    let mut count = IterationCount {
        protocol,
        document,
        position,
    };
    let Ok(iterations) = fold(&mut count, node);
    iterations
}

/// The walk of [`iteration_count`]: a `sequence` is the most of its
/// children's counts, a `parallel` the most of its branches' children's,
/// and a step or `choice` counts its own occurrences.
struct IterationCount<'r, 'p, 'tables> {
    protocol: &'r CheckedProtocol<'p>,
    document: &'r RecordingDocument<'tables>,
    position: usize,
}

impl Fold for IterationCount<'_, '_, '_> {
    type Node = ProtocolNodeId;
    type Frame = ();
    type Out = usize;
    type Err = core::convert::Infallible;

    #[implements("FR-895-AC-42", "FSpec-FR-737-AC-14")]
    #[ix_trace_rs::string_edge]
    fn enter(
        &mut self,
        node: ProtocolNodeId,
        kids: &mut Kids<'_, '_, ProtocolNodeId>,
    ) -> Result<Entered<(), usize>, Self::Err> {
        let (protocol, document, position) = (self.protocol, self.document, self.position);
        let Some(control) = protocol.controls.control(node) else {
            return Ok(Entered::Done(0));
        };
        Ok(match control.kind().label() {
            "send" | "receive" | "event" | "attempt" | "effect" | "commit" => {
                let name = qualified_name(protocol, control);
                let instance = &document.observations[position].instance;
                Entered::Done(
                    (0..document.observations.len())
                        .filter(|index| {
                            let entry = &document.observations[*index];
                            entry.is_forward()
                                && entry.node == name
                                && entry.instance == *instance
                                && begun_before(protocol, document, position, *index)
                        })
                        .count(),
                )
            }
            "sequence" => {
                kids.extend(control.children().iter().copied());
                Entered::Open(())
            }
            "choice" => {
                Entered::Done(choice_observations(protocol, document, position, control).len())
            }
            "parallel" => {
                kids.extend(
                    control
                        .children()
                        .iter()
                        .filter_map(|branch| protocol.controls.control(*branch))
                        .flat_map(|branch| branch.children().iter().copied()),
                );
                Entered::Open(())
            }
            _ => Entered::Done(0),
        })
    }

    fn exit(&mut self, (): (), kids: &mut [usize]) -> Result<usize, Self::Err> {
        Ok(kids.iter().copied().max().unwrap_or(0))
    }
}

/// The predecessors a `repeat` supplies to the step at `position` after it,
/// or to a step of its `exhausted` path: the steps of the last iteration
/// begun causally before the step, each `choice` in it by the case taken in
/// that iteration, none for zero iterations. An iteration begun concurrently
/// with the step is judged on its own steps, not as a predecessor. The
/// `exhausted` path is an alternative exit that runs once after the last
/// iteration, not part of an iteration.
fn last_iteration(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    position: usize,
    repeat: &CheckedControl,
    out: &mut Vec<Predecessor>,
) {
    let mut walk = Predecessors {
        protocol,
        document,
        position,
        out,
    };
    if let Some(body) = walk.last_iteration(repeat) {
        let Ok(()) = fold(&mut walk, body);
    }
}

/// The predecessors `node` supplies to the later step at `position` (FR-895
/// "Enabledness", ADR-027 CI-1); `occurrence` is the iteration of the
/// `repeat` the later step runs in or follows, when it is in or after one. A
/// `sequence` supplies every child. A `choice` supplies the case actually
/// taken, as its `case` observation and body, and no untaken case. A
/// `parallel` supplies the steps of every branch its join requires: every
/// branch under `join all`, otherwise the branches whose steps were all
/// observed. A `repeat` supplies [`last_iteration`] and, when it ran, its
/// `exhausted` path. An `await` supplies none.
fn collect_predecessors(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    position: usize,
    node: ProtocolNodeId,
    occurrence: Option<usize>,
    out: &mut Vec<Predecessor>,
) {
    let mut walk = Predecessors {
        protocol,
        document,
        position,
        out,
    };
    let Ok(()) = fold(&mut walk, Reach::Node(node, occurrence, true));
}

/// One branch of a `parallel`, as the step at some position sees it.
struct BranchSteps {
    /// The branch label.
    label: String,
    /// The steps the branch supplies as predecessors.
    steps: Vec<Predecessor>,
    /// Whether every step was observed causally before the step.
    done: bool,
}

/// A node of the [`Predecessors`] walk.
#[derive(Clone, Copy)]
enum Reach<'r> {
    /// The predecessors a control supplies, with the iteration of the
    /// `repeat` the later step runs in or follows, and whether the control is
    /// a rule-1 `sequence` predecessor: an earlier sibling of the step's
    /// sequence or reached from one through nested sequences only.
    Node(ProtocolNodeId, Option<usize>, bool),
    /// A case a `choice` took, read without an iteration: its `case`
    /// observation, then its children's predecessors.
    Case(&'r CheckedControl),
    /// A branch of a `parallel`: its children's predecessors.
    Branch(&'r CheckedControl, Option<usize>),
}

/// What an open node of the [`Predecessors`] walk does after its children.
enum Gather<'r> {
    /// Nothing: its children pushed their predecessors in order.
    Plain,
    /// A `repeat`: its last iteration's predecessors, then those of its
    /// `exhausted` path from `exhausted` on `out`, kept only when that path
    /// ran. `body` is set while the last iteration's walk is still to finish.
    Repeat { body: bool, exhausted: usize },
    /// A `parallel`: its branches' steps start at `start` on `out`, and
    /// `ends` holds where each finished branch's steps end.
    Parallel {
        control: &'r CheckedControl,
        labels: Vec<String>,
        start: usize,
        ends: Vec<usize>,
    },
}

/// The walk of [`collect_predecessors`] and [`last_iteration`] on an explicit
/// heap stack. Every node pushes its predecessors onto `out` in the order the
/// recursive definition does; a `repeat` and a `parallel` remember where
/// their parts start on `out` and keep or drop them when they finish.
struct Predecessors<'r, 'p, 'o, 'tables> {
    protocol: &'r CheckedProtocol<'p>,
    document: &'r RecordingDocument<'tables>,
    position: usize,
    out: &'o mut Vec<Predecessor>,
}

impl<'r> Predecessors<'r, '_, '_, '_> {
    /// The node of the last iteration of `repeat` begun causally before the
    /// step: its body with that iteration, or `None` for zero iterations.
    fn last_iteration(&self, repeat: &CheckedControl) -> Option<Reach<'r>> {
        let body = repeat.children().first()?;
        let iterations = iteration_count(self.protocol, self.document, self.position, *body);
        (iterations > 0).then_some(Reach::Node(*body, Some(iterations), false))
    }

    /// How many observations of the step `name` the instance holds.
    #[implements("FR-895-AC-42", "FSpec-FR-737-AC-14")]
    fn count(&self, name: &str) -> usize {
        let instance = &self.document.observations[self.position].instance;
        self.document
            .observations
            .iter()
            .filter(|entry| entry.is_forward() && entry.node == name && entry.instance == *instance)
            .count()
    }

    /// Whether every step a `parallel` branch supplies was observed causally
    /// before the step.
    #[implements("FR-895-AC-42", "FSpec-FR-737-AC-14")]
    fn done(&self, steps: &[Predecessor]) -> bool {
        let (protocol, document, position) = (self.protocol, self.document, self.position);
        let instance = &document.observations[position].instance;
        let begun = |name: &str, needed: usize| {
            (0..document.observations.len())
                .filter(|index| {
                    let entry = &document.observations[*index];
                    entry.is_forward()
                        && entry.node == name
                        && entry.instance == *instance
                        && begun_before(protocol, document, position, *index)
                })
                .count()
                >= needed
        };
        steps.iter().all(|step| match step {
            Predecessor::Node(name) => begun(name, 1),
            Predecessor::Last(name, occurrence) => begun(name, *occurrence),
            Predecessor::Undecided => false,
        })
    }
}

impl<'r> Fold for Predecessors<'r, '_, '_, '_> {
    type Node = Reach<'r>;
    type Frame = Gather<'r>;
    type Out = ();
    type Err = core::convert::Infallible;

    #[ix_trace_rs::string_edge]
    #[implements("FR-895-AC-70")]
    fn enter(
        &mut self,
        reach: Reach<'r>,
        kids: &mut Kids<'_, '_, Reach<'r>>,
    ) -> Result<Entered<Gather<'r>, ()>, Self::Err> {
        let protocol = self.protocol;
        let (node, occurrence, rule_one) = match reach {
            Reach::Case(case) => {
                self.out
                    .push(Predecessor::Node(qualified_name(protocol, case)));
                kids.extend(
                    case.children()
                        .iter()
                        .map(|child| Reach::Node(*child, None, false)),
                );
                return Ok(Entered::Open(Gather::Plain));
            }
            Reach::Branch(branch, occurrence) => {
                kids.extend(
                    branch
                        .children()
                        .iter()
                        .map(|child| Reach::Node(*child, occurrence, false)),
                );
                return Ok(Entered::Open(Gather::Plain));
            }
            Reach::Node(node, occurrence, rule_one) => (node, occurrence, rule_one),
        };
        let Some(control) = protocol.controls.control(node) else {
            return Ok(Entered::Done(()));
        };
        Ok(match control.kind().label() {
            "send" | "receive" | "event" | "attempt" | "effect" | "commit" => {
                // Only a rule-1 sequence predecessor may be exempt: one under
                // a choice, parallel or repeat keeps that control's rule.
                if rule_one
                    && lifecycle::unordered_recommendation(
                        protocol,
                        self.document,
                        self.position,
                        control.node(),
                    )
                {
                    return Ok(Entered::Done(()));
                }
                let name = qualified_name(protocol, control);
                self.out.push(match occurrence {
                    None => Predecessor::Node(name),
                    Some(occurrence) => Predecessor::Last(name, occurrence),
                });
                Entered::Done(())
            }
            "sequence" => {
                kids.extend(
                    control
                        .children()
                        .iter()
                        .map(|child| Reach::Node(*child, occurrence, rule_one)),
                );
                Entered::Open(Gather::Plain)
            }
            "choice" => match occurrence {
                None => {
                    let mut taken = false;
                    for case in control
                        .children()
                        .iter()
                        .filter_map(|child| protocol.controls.control(*child))
                    {
                        if self.count(&qualified_name(protocol, case)) > 0 {
                            taken = true;
                            kids.push(Reach::Case(case));
                        }
                    }
                    if taken {
                        Entered::Open(Gather::Plain)
                    } else {
                        self.out.push(Predecessor::Undecided);
                        Entered::Done(())
                    }
                }
                Some(occurrence) => {
                    let document = self.document;
                    let taken = choice_observations(protocol, document, self.position, control);
                    let Some(index) = taken.get(occurrence - 1) else {
                        self.out.push(Predecessor::Undecided);
                        return Ok(Entered::Done(()));
                    };
                    let case_name = document.observations[*index].node.clone();
                    let times = taken[..occurrence]
                        .iter()
                        .filter(|other| document.observations[**other].node == case_name)
                        .count();
                    let case = control
                        .children()
                        .iter()
                        .filter_map(|child| protocol.controls.control(*child))
                        .find(|case| qualified_name(protocol, case) == case_name);
                    self.out.push(Predecessor::Last(case_name, times));
                    kids.extend(
                        case.iter()
                            .flat_map(|case| case.children())
                            .map(|child| Reach::Node(*child, Some(times), false)),
                    );
                    Entered::Open(Gather::Plain)
                }
            },
            "parallel" => {
                // A branch counts only when all its steps were observed
                // causally before the step: under `outstanding continue` the
                // others may finish after the join.
                let mut labels = Vec::new();
                for branch in control
                    .children()
                    .iter()
                    .filter_map(|child| protocol.controls.control(*child))
                {
                    labels.push(branch.name().to_owned());
                    kids.push(Reach::Branch(branch, occurrence));
                }
                Entered::Open(Gather::Parallel {
                    control,
                    labels,
                    start: self.out.len(),
                    ends: Vec::new(),
                })
            }
            "repeat" => {
                let body = self.last_iteration(control);
                kids.extend(body);
                kids.extend(
                    control
                        .children()
                        .iter()
                        .skip(1)
                        .map(|child| Reach::Node(*child, None, false)),
                );
                Entered::Open(Gather::Repeat {
                    body: body.is_some(),
                    exhausted: self.out.len(),
                })
            }
            _ => Entered::Done(()),
        })
    }

    fn after_child(&mut self, gather: &mut Gather<'r>, (): &()) -> Result<Flow, Self::Err> {
        match gather {
            Gather::Repeat { body, exhausted } if *body => {
                *body = false;
                *exhausted = self.out.len();
            }
            Gather::Parallel { ends, .. } => ends.push(self.out.len()),
            Gather::Plain | Gather::Repeat { .. } => {}
        }
        Ok(Flow::Continue)
    }

    fn exit(&mut self, gather: Gather<'r>, _: &mut [()]) -> Result<(), Self::Err> {
        match gather {
            Gather::Plain => {}
            Gather::Repeat { exhausted, .. } => {
                let ran = self.out[exhausted..].iter().any(|step| match step {
                    Predecessor::Node(name) => self.count(name) > 0,
                    _ => false,
                });
                if !ran {
                    self.out.truncate(exhausted);
                }
            }
            Gather::Parallel {
                control,
                labels,
                start,
                ends,
            } => {
                let mut rest = self.out.split_off(start);
                let mut branches = Vec::with_capacity(labels.len());
                for (index, label) in labels.into_iter().enumerate().rev() {
                    let from = index
                        .checked_sub(1)
                        .map_or(start, |previous| ends[previous]);
                    let steps = rest.split_off(from - start);
                    let done = self.done(&steps);
                    branches.push(BranchSteps { label, steps, done });
                }
                branches.reverse();
                let reached = join_reached(self.protocol, self.document, control, &branches);
                for branch in branches {
                    // A join not yet reached needs every branch's steps; a
                    // reached one needs those that completed before the step.
                    if !reached || branch.done {
                        self.out.extend(branch.steps);
                    }
                }
            }
        }
        Ok(())
    }
}

/// Whether the join of the `parallel` `control` is reached when the
/// `branches` marked done have completed: `all`, every branch; `any`, one;
/// `quorum(n)`, `n`; `predicate(f)`, `f` true over the joined branches'
/// completion in their sorted label order (FR-218 "Predicate joins",
/// ADR-027 ST-7).
fn join_reached(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    control: &CheckedControl,
    branches: &[BranchSteps],
) -> bool {
    let completed = branches.iter().filter(|branch| branch.done).count();
    let policy = protocol
        .parallels
        .iter()
        .find(|parallel| parallel.node() == control.node());
    match policy.map(|parallel| parallel.policy()) {
        None | Some(CheckedJoinPolicy::All) => completed == branches.len(),
        Some(CheckedJoinPolicy::Any) => completed >= 1,
        Some(CheckedJoinPolicy::Quorum(needed)) => {
            usize::try_from(*needed).is_ok_and(|needed| completed >= needed)
        }
        Some(CheckedJoinPolicy::Predicate { .. }) => {
            let mut labels = policy
                .map(|parallel| parallel.joined().to_vec())
                .unwrap_or_default();
            labels.sort();
            // The table exists only for at most `MAX_PREDICATE_JOIN_LABELS`
            // labels, so the mask cannot overflow.
            let mask = labels
                .iter()
                .take(MAX_PREDICATE_JOIN_LABELS)
                .enumerate()
                .fold(0usize, |mask, (bit, label)| {
                    let finished = branches
                        .iter()
                        .any(|branch| branch.label == *label && branch.done);
                    mask | (usize::from(finished) << bit)
                });
            document
                .join_tables
                .get(&qualified_name(protocol, control))
                .and_then(|table| table.get(mask))
                .copied()
                .unwrap_or(false)
        }
    }
}

/// Every qualified node name at or below `node`.
fn subtree_nodes(protocol: &CheckedProtocol, node: ProtocolNodeId, out: &mut BTreeSet<String>) {
    let mut pending = vec![node];
    while let Some(node) = pending.pop() {
        let Some(control) = protocol.controls.control(node) else {
            continue;
        };
        out.insert(qualified_name(protocol, control));
        pending.extend(control.children().iter().rev());
    }
}

/// Whether this repeat's own main-sequence steps exceed its maximum, grouped
/// by each enclosing repeat iteration that the recording determines.
#[ix_trace_rs::string_edge]
#[implements("FR-895-AC-45")]
fn repeat_control_verdict(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    control: &CheckedControl,
    maximum: Option<u64>,
    instance: &Option<WorkflowInstanceKey>,
) -> (RecordingVerdict, Option<RecordingCause>, Vec<usize>) {
    let pending = || (RecordingVerdict::Pending, None, Vec::new());
    let Some(body_id) = control.children().first() else {
        return pending();
    };
    let Some(body) = protocol.controls.control(*body_id) else {
        return pending();
    };
    if body.kind().label() != "sequence" {
        return pending();
    }
    let Some(root) = protocol.controls.root() else {
        return pending();
    };
    let mut repeat_path = Vec::new();
    if !control_path(protocol, root.node(), control.node(), &mut repeat_path) {
        return pending();
    }
    let enclosing_repeats = repeat_path
        .iter()
        .enumerate()
        .take(repeat_path.len().saturating_sub(1))
        .filter_map(|(level, ancestor)| {
            (ancestor.kind().label() == "repeat"
                && ancestor.children().first().copied()
                    == repeat_path.get(level + 1).map(|child| child.node()))
            .then_some(level)
        })
        .collect::<Vec<_>>();
    let is_step = |label: &str| {
        matches!(
            label,
            "send" | "receive" | "event" | "attempt" | "effect" | "commit"
        )
    };
    let mut grouped = BTreeMap::<Vec<usize>, BTreeMap<String, Vec<usize>>>::new();
    for child in body.children() {
        let Some(counter) = protocol.controls.control(*child) else {
            continue;
        };
        if !is_step(counter.kind().label()) {
            continue;
        }
        let name = qualified_name(protocol, counter);
        let mut counter_path = Vec::new();
        if !control_path(protocol, root.node(), counter.node(), &mut counter_path) {
            continue;
        }
        for (position, observation) in document.observations.iter().enumerate() {
            if !observation.is_forward()
                || observation.node != name
                || observation.instance != *instance
            {
                continue;
            }
            let mut key = Vec::with_capacity(enclosing_repeats.len());
            let mut determined = true;
            for level in &enclosing_repeats {
                if counter_path.get(*level).map(|entry| entry.node())
                    != repeat_path.get(*level).map(|entry| entry.node())
                {
                    determined = false;
                    break;
                }
                let Some(iteration) =
                    repeat_iteration(protocol, document, position, &counter_path, *level)
                else {
                    determined = false;
                    break;
                };
                key.push(iteration);
            }
            // Rule 31 makes an unknown enclosing iteration a missed
            // over-limit finding, never evidence for a duplicated repeat.
            if determined {
                grouped
                    .entry(key)
                    .or_default()
                    .entry(name.clone())
                    .or_default()
                    .push(position);
            }
        }
    }
    if grouped.is_empty() {
        return pending();
    }
    let mut witness = grouped
        .values()
        .flat_map(|counters| counters.values().flatten().copied())
        .collect::<Vec<_>>();
    witness.sort_unstable();
    witness.dedup();
    let over_limit = maximum.and_then(|maximum| {
        grouped
            .values()
            .flat_map(|counters| counters.values())
            .find(|positions| u64::try_from(positions.len()).is_ok_and(|count| count > maximum))
            .cloned()
    });
    if let Some(mut over_limit) = over_limit {
        over_limit.sort_unstable();
        (
            RecordingVerdict::Violated,
            Some(RecordingCause::Duplicated),
            over_limit,
        )
    } else {
        (RecordingVerdict::Satisfied, None, witness)
    }
}

/// The iteration of the `repeat` at `repeat_level` of `ancestry` that the
/// observation at `index` runs in, when the recording determines it.
///
/// Only a step that runs exactly once in every iteration fixes an iteration:
/// a step on the `repeat` body's main sequence, not under a `case`, a
/// `parallel` branch or another `repeat`. The iteration is the number of
/// observations of each such step that lies at or before the observation's
/// path in program order, counted causally at or before the observation. It
/// is not determined (`None`) when no such step lies at or before the path,
/// when any of them was not observed at or before the observation, or when
/// they disagree.
#[ix_trace_rs::string_edge]
#[implements("FR-895-AC-45", "FSpec-FR-737-AC-14")]
fn repeat_iteration(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    index: usize,
    ancestry: &[&filament_checked::model::protocol::CheckedControl],
    repeat_level: usize,
) -> Option<usize> {
    let instance = &document.observations[index].instance;
    let body = ancestry.get(repeat_level + 1)?;
    let on_path = ancestry.get(repeat_level + 2)?;
    if body.kind().label() != "sequence" {
        return None;
    }
    let end = body
        .children()
        .iter()
        .position(|child| *child == on_path.node())?;
    let counters: Vec<String> = body.children()[..=end]
        .iter()
        .copied()
        .filter_map(|child| protocol.controls.control(child))
        .filter(|control| {
            matches!(
                control.kind().label(),
                "send" | "receive" | "event" | "attempt" | "effect" | "commit"
            )
        })
        .map(|control| qualified_name(protocol, control))
        .collect();
    let mut counts = counters.iter().map(|name| {
        (0..document.observations.len())
            .filter(|other| {
                let seen = &document.observations[*other];
                seen.is_forward()
                    && seen.node == *name
                    && seen.instance == *instance
                    && causally_after(protocol, document, index, *other)
            })
            .count()
    });
    let first = counts.next().filter(|count| *count > 0)?;
    counts.all(|count| count == first).then_some(first)
}

/// Whether the step at `position` runs in a branch of a `parallel` whose
/// `outstanding cancel` join has fired: the join step cancels the running
/// branches and a cancelled thread takes no further step (ADR-027 ST-7). The
/// join step may fire at any point after the policy holds, so the step is
/// after the cancel only when an observation of a step after the `parallel`,
/// which needs its join, or of `finish`, causally precedes it. A step after
/// the `parallel` that also lies in the body of a `repeat` the `parallel`
/// runs in counts only when it runs in the same iteration of that `repeat`
/// as the step does, and is not matched when either iteration is not
/// determined ([`repeat_iteration`]): a missed violation, never a false one.
#[ix_trace_rs::string_edge]
fn after_cancel(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    position: usize,
    ancestry: &[&filament_checked::model::protocol::CheckedControl],
) -> bool {
    let instance = &document.observations[position].instance;
    let Some(root) = protocol.controls.root() else {
        return false;
    };
    (0..ancestry.len().saturating_sub(1)).any(|level| {
        let parallel = ancestry[level];
        let cancels = parallel.kind().label() == "parallel"
            && protocol.parallels.iter().any(|entry| {
                entry.node() == parallel.node()
                    && entry.outstanding() == Some(CheckedOutstanding::Cancel)
            });
        if !cancels {
            return false;
        }
        // The repeats whose body holds this `parallel`, outermost first.
        let repeats: Vec<usize> = (0..level)
            .filter(|candidate| {
                ancestry[*candidate].kind().label() == "repeat"
                    && ancestry[*candidate].children().first()
                        == Some(&ancestry[candidate + 1].node())
            })
            .collect();
        // The steps after this `parallel` in every enclosing sequence.
        let mut after = BTreeSet::new();
        for outer in 0..level {
            if ancestry[outer].kind().label() != "sequence" {
                continue;
            }
            for sibling in ancestry[outer]
                .children()
                .iter()
                .skip_while(|sibling| **sibling != ancestry[outer + 1].node())
                .skip(1)
            {
                subtree_nodes(protocol, *sibling, &mut after);
            }
        }
        let own: Vec<Option<usize>> = repeats
            .iter()
            .map(|repeat| repeat_iteration(protocol, document, position, ancestry, *repeat))
            .collect();
        document
            .observations
            .iter()
            .enumerate()
            .any(|(index, entry)| {
                if entry.instance != *instance
                    || !causally_after(protocol, document, position, index)
                {
                    return false;
                }
                if entry.kind == ObservationKind::Finish {
                    return true;
                }
                if !after.contains(&entry.node) {
                    return false;
                }
                let Some(target) = protocol
                    .controls
                    .controls()
                    .iter()
                    .find(|control| qualified_name(protocol, control) == entry.node)
                else {
                    return false;
                };
                let mut path = Vec::new();
                if !control_path(protocol, root.node(), target.node(), &mut path) {
                    return false;
                }
                repeats.iter().zip(&own).all(|(repeat, own)| {
                    // Only a repeat whose body also holds the step matters.
                    let holds = path.get(*repeat).map(|control| control.node())
                        == Some(ancestry[*repeat].node())
                        && path.get(repeat + 1).map(|control| control.node())
                            == Some(ancestry[repeat + 1].node());
                    !holds
                        || own.is_some_and(|own| {
                            repeat_iteration(protocol, document, index, &path, *repeat) == Some(own)
                        })
                })
            })
    })
}

/// How many labels a `join predicate` may name: its completion table holds
/// one evaluation per subset of them (FR-895 rule 19).
pub const MAX_PREDICATE_JOIN_LABELS: usize = 10;

/// The value tables of the predicate joins of a protocol, by qualified
/// `parallel` name.
pub(super) type JoinTables = BTreeMap<String, Vec<bool>>;

/// The value table of each `join predicate(f)` of `protocol`: for each
/// subset of the joined labels (sorted, bit `i` set when label `i` has
/// finished) whether `f` holds over those completions. A join naming more
/// than [`MAX_PREDICATE_JOIN_LABELS`] labels is refused before any
/// evaluation, since its table holds one evaluation per subset. An admitted
/// join function is total, pure and Boolean (FR-218, FSpec FR-146), so an
/// evaluation that fails is an evaluator fault, refused as one.
///
/// Source and package inputs select the same evaluator interface over their
/// checked function identities.
#[implements("FR-895-AC-34", "FR-895-AC-36")]
fn predicate_join_tables(
    package: &CheckedPackage<'_, '_>,
    protocol: &CheckedProtocol,
    exec: &Exec,
) -> Result<JoinTables, RecordingRefusal> {
    let mut tables = BTreeMap::new();
    for parallel in &protocol.parallels {
        let CheckedJoinPolicy::Predicate { function } = &parallel.policy() else {
            continue;
        };
        let Some(control) = protocol.controls.control(parallel.node()) else {
            continue;
        };
        let name = qualified_name(protocol, control);
        let labels = parallel.joined().len();
        if labels > MAX_PREDICATE_JOIN_LABELS {
            return Err(RecordingRefusal::limit(
                "predicate-join-label-bound",
                format!(
                    "join `{name}` names {labels} labels; a predicate join names at most \
                     {MAX_PREDICATE_JOIN_LABELS}"
                ),
            ));
        }
        let fault = |detail: String| RecordingRefusal::fault("predicate-join-evaluation", detail);
        let table = (0..1usize << labels)
            .map(|mask| {
                let arguments = (0..labels)
                    .map(|bit| Value::Boolean(mask >> bit & 1 == 1))
                    .collect();
                let evaluation = package
                    .evaluator()
                    .evaluate_join_predicate(function, arguments, exec)
                    .map_err(|error| fault(format!("join `{name}`: {error:?}")))?;
                match evaluation.outcome {
                    FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) => {
                        Ok(value)
                    }
                    other => Err(fault(format!(
                        "join `{name}`: its predicate gave {other:?}, not a Boolean"
                    ))),
                }
            })
            .collect::<Result<Vec<bool>, RecordingRefusal>>()?;
        tables.insert(name, table);
    }
    Ok(tables)
}

#[ix_trace_rs::string_edge]
#[implements("FR-895-AC-1", "FR-990-AC-12")]
fn control_repeat_limit(protocol: &CheckedProtocol, target: &CheckedControl) -> u64 {
    protocol
        .controls
        .controls()
        .iter()
        .filter(|control| {
            control.kind().label() == "repeat"
                && control.path().len() < target.path().len()
                && target.path().starts_with(control.path())
        })
        .filter_map(|control| {
            protocol
                .slots
                .repeats
                .iter()
                .find(|repeat| repeat.node() == control.node())
                .map(|repeat| repeat.maximum().unwrap_or(u64::MAX))
        })
        .fold(1, u64::saturating_mul)
}

#[ix_trace_rs::string_edge]
fn control_path_enabled(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    node_name: &str,
    instance: Option<&WorkflowInstanceKey>,
) -> Option<bool> {
    let target =
        protocol.controls.controls().iter().find(|control| {
            format!("{}::{}", protocol.name, control.path().join("::")) == node_name
        })?;
    let root = protocol.controls.root()?;
    let mut ancestry = Vec::new();
    if !control_path(protocol, root.node(), target.node(), &mut ancestry) {
        return None;
    }
    for (index, ancestor) in ancestry.iter().enumerate() {
        if ancestor.kind().label() != "choice" {
            continue;
        }
        let Some(expected_case) = ancestry[index + 1..]
            .iter()
            .find(|entry| entry.kind().label() == "case")
        else {
            continue;
        };
        let choice_name = format!("{}::{}", protocol.name, ancestor.path().join("::"));
        let selected = document
            .observations
            .iter()
            .filter(|observation| {
                observation.kind == ObservationKind::Case
                    && observation.instance.as_ref() == instance
                    && observation.node.starts_with(&format!("{choice_name}::"))
            })
            .collect::<Vec<_>>();
        if selected.is_empty() {
            return None;
        }
        let repeat_limit = control_repeat_limit(protocol, ancestor);
        if !u64::try_from(selected.len()).is_ok_and(|count| count <= repeat_limit) {
            return Some(false);
        }
        let expected_name = format!("{}::{}", protocol.name, expected_case.path().join("::"));
        if selected.len() == 1 && selected[0].node != expected_name {
            return Some(false);
        }
        if selected.iter().any(|case| case.node != expected_name) {
            // A repeated choice may take different cases on different
            // iterations. The recording format does not pair each action
            // with an iteration, so keep this path unresolved.
            return None;
        }
    }
    Some(true)
}

#[ix_trace_rs::string_edge]
fn observation_owned_by(protocol: &CheckedProtocol, observation: &Observation) -> bool {
    let node_ids = protocol_node_ids(protocol);
    let Some(node) = node_ids.get(&observation.node).copied() else {
        return false;
    };
    let mut owner = protocol
        .owners
        .iter()
        .find(|entry| entry.node() == node)
        .map(|entry| entry.role());

    if owner.is_none() && observation.kind == ObservationKind::Case {
        if let Some(case) = protocol.controls.control(node) {
            owner = case.path()[..case.path().len().saturating_sub(1)]
                .iter()
                .enumerate()
                .rev()
                .find_map(|(index, _)| {
                    let ancestor = protocol.controls.controls().iter().find(|control| {
                        control.path() == &case.path()[..=index]
                            && control.kind().label() == "choice"
                    })?;
                    protocol
                        .owners
                        .iter()
                        .find(|entry| entry.node() == ancestor.node())
                        .map(|entry| entry.role())
                });
        }
    }

    if owner.is_none() && observation.kind == ObservationKind::Effect {
        let attempt = protocol
            .edges
            .iter()
            .find(|edge| edge.kind() == EdgeKind::Effect && edge.to().node() == node);
        if let Some(attempt) = attempt {
            owner = protocol
                .owners
                .iter()
                .find(|entry| entry.node() == attempt.from().node())
                .map(|entry| entry.role());
        }
    }

    owner.is_none_or(|role| {
        protocol
            .roles
            .get(role)
            .is_some_and(|declared| declared.name == observation.role)
    })
}

fn control_path<'protocol>(
    protocol: &'protocol CheckedProtocol,
    current: ProtocolNodeId,
    target: ProtocolNodeId,
    path: &mut Vec<&'protocol CheckedControl>,
) -> bool {
    let Some(control) = protocol.controls.control(current) else {
        return false;
    };
    path.push(control);
    if current == target {
        return true;
    }
    // A depth-first search on an explicit stack: `next[i]` is the next child
    // to try of the `i`-th control this call pushed, so the path grows and
    // shrinks as the recursive search's did.
    let base = path.len() - 1;
    let mut next = vec![0];
    while let Some(&at) = next.last() {
        let open = path[base + next.len() - 1];
        let Some(child) = open.children().get(at) else {
            next.pop();
            path.pop();
            continue;
        };
        if let Some(slot) = next.last_mut() {
            *slot += 1;
        }
        let Some(control) = protocol.controls.control(*child) else {
            continue;
        };
        path.push(control);
        if *child == target {
            return true;
        }
        next.push(0);
    }
    false
}

fn protocol_node_name(protocol: &CheckedProtocol, node: usize) -> String {
    let name = protocol
        .controls
        .controls()
        .iter()
        .find(|control| control.node().index() == node)
        .map(|control| control.path().join("::"))
        .or_else(|| {
            protocol
                .finish
                .as_ref()
                .filter(|(finish, _)| finish.index() == node)
                .map(|(_, name)| name.clone())
        })
        .unwrap_or_default();
    format!("{}::{name}", protocol.name)
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    fn original_native_denial(kind: filament_contract_model::NativeJoinChargeKind) {
        use filament_contract_model::{
            NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
        };
        use filament_semantic_value::catalog::CatalogCoded;
        use std::error::Error;
        let mut original = NativeJoinBudget::new(3, 7);
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(7),
            form: "recording-package-metadata",
        };
        let (paid, attempt, bound, actual, setting) = match kind {
            NativeJoinChargeKind::Work => (2, 2, 3, 4, "i2.work_units"),
            NativeJoinChargeKind::Storage => (5, 3, 7, 8, "i2.native_join_storage"),
        };
        original.accounted_charge(kind, paid, locus).unwrap();
        let denied = original.accounted_charge(kind, attempt, locus).unwrap_err();
        let later = original
            .accounted_charge(
                NativeJoinChargeKind::Work,
                999,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(99),
                    form: "later-refused-copy",
                },
            )
            .unwrap_err();
        assert_eq!(denied, later);
        let row = fsl_package::NativeRowError::from_budget(&original).unwrap();
        let refusal = RecordingRefusal::native_denial(
            fsl_package_base::NativeJoinFailure::Rows(row).with_budget(&original),
        );
        assert!(refusal.is_limit());
        assert!(!refusal.is_fault());
        assert_eq!(
            refusal.code(),
            CatalogCode::new("stage_limit_exceeded", "work-budget-exceeded")
        );
        let failure = refusal.native_join().unwrap();
        let fsl_package_base::NativeJoinCause::Rows(row) = failure.native() else {
            panic!("original row refusal must survive");
        };
        assert_eq!(row.denied(), Some(denied));
        assert_eq!(row.locus(), Some(locus));
        assert_eq!(row.configured_bound(), Some(bound));
        let fields = failure.limit().unwrap().catalog_fields().unwrap();
        assert_eq!(fields["setting"], setting);
        assert_eq!(fields["bound"], bound.to_string());
        assert_eq!(fields["actual"], actual.to_string());
        let source = refusal.source().expect("existing typed owner source");
        assert!(source
            .downcast_ref::<fsl_package_base::NativeJoinFailure>()
            .is_some());
        assert!(
            source.source().is_some(),
            "native limit must retain the original owner in its source chain"
        );
    }

    #[test]
    #[trace("FR-531-AC-30")]
    fn recording_native_work_denial_keeps_original_first_charge_and_locus() {
        original_native_denial(filament_contract_model::NativeJoinChargeKind::Work);
    }

    #[test]
    #[trace("FR-531-AC-30")]
    fn recording_native_storage_denial_keeps_original_first_charge_and_locus() {
        original_native_denial(filament_contract_model::NativeJoinChargeKind::Storage);
    }

    #[test]
    #[trace("FR-991-AC-4", "FR-531-AC-30")]
    fn recording_raw_charge_preserves_large_attempt_and_first_denial() {
        use filament_contract_model::{
            NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
        };
        use filament_semantic_value::catalog::CatalogCoded;
        use std::error::Error;

        let probe = RecordingAllowanceProbe::new(11, 17);
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "recording-package-clock",
        };
        probe.charge(NativeJoinChargeKind::Work, 4, locus).unwrap();
        let before_denial = probe.snapshot();
        assert_eq!(
            (before_denial.work_bound, before_denial.storage_bound),
            (11, 17)
        );
        assert_eq!(before_denial.work_consumed, 4);
        assert_eq!(before_denial.work_remaining, 7);
        assert_eq!(before_denial.storage_consumed, 0);
        assert_eq!(before_denial.storage_remaining, 17);

        let attempted = u128::from(u64::MAX) + 23;
        let refusal = probe
            .charge(NativeJoinChargeKind::Work, attempted, locus)
            .unwrap_err();
        let snapshot = probe.snapshot();
        let first = snapshot.first_denial.unwrap();
        assert_eq!(first.kind, NativeJoinChargeKind::Work);
        assert_eq!(first.amount, attempted);
        assert_eq!(snapshot.first_denial_locus, Some(locus));
        assert_eq!(snapshot.work_consumed, 4);
        assert_eq!(snapshot.work_remaining, 7);
        assert_eq!(snapshot.storage_consumed, 0);
        assert_eq!(snapshot.storage_remaining, 17);

        let later = probe
            .charge(
                NativeJoinChargeKind::Storage,
                2,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::Package,
                    form: "later-recording-charge",
                },
            )
            .unwrap_err();
        assert_eq!(later, refusal);
        assert_eq!(
            refusal.to_string(),
            "stage_limit_exceeded/work-budget-exceeded: "
        );

        let failure = refusal.native_join().unwrap();
        let fsl_package_base::NativeJoinCause::Rows(row) = failure.native() else {
            panic!("large recording charge must retain its original row refusal");
        };
        assert_eq!(row.denied(), Some(first));
        assert_eq!(row.locus(), Some(locus));
        assert_eq!(row.configured_bound(), Some(11));
        let fields = failure.limit().unwrap().catalog_fields().unwrap();
        assert_eq!(fields["setting"], "i2.work_units");
        assert_eq!(fields["bound"], "11");
        assert_eq!(
            fields["actual"],
            (u128::from(4_u64) + attempted).to_string()
        );
        assert!(refusal.source().unwrap().source().is_some());
    }

    #[test]
    #[trace("FSpec-FR-520-AC-22", "FSpec-FR-287-AC-1", "FSpec-FR-287-AC-6")]
    fn workflow_key_members_are_closed_nonnull_and_duplicate_rejecting() {
        let key = serde_json::json!({
            "authority":"recording-test", "kind":"workflow-instance", "identity":[0,255,128]
        });
        let document = serde_json::json!({
            "format":FORMAT, "protocol":"P", "execution_instance":key,
            "observations":[{"kind":"event", "node":"P::Ready", "role":"r", "instance":key}],
            "local_order":{"r":[0]}, "correlations":[], "closure":{"state":"open", "premises":[]}
        });
        let admitted: RecordingDocument = serde_json::from_value(document.clone()).unwrap();
        assert_eq!(
            admitted.execution_instance.as_ref().unwrap().identity(),
            &[0, 255, 128]
        );
        for bad in [
            serde_json::Value::Null,
            serde_json::json!("w-1"),
            serde_json::json!({"authority":"recording-test", "kind":"workflow-instance", "identity":[]}),
            serde_json::json!({"authority":"recording-test", "kind":"workflow-instance", "identity":[0], "ordinal":0}),
        ] {
            let mut header = document.clone();
            header["execution_instance"] = bad.clone();
            assert!(serde_json::from_value::<RecordingDocument>(header).is_err());
            let mut observation = document.clone();
            observation["observations"][0]["instance"] = bad;
            assert!(serde_json::from_value::<RecordingDocument>(observation).is_err());
        }
        let duplicate = document.to_string().replace(
            "\"identity\":[0,255,128]",
            "\"identity\":[0,255,128],\"identity\":[1]",
        );
        assert!(serde_json::from_str::<RecordingDocument>(&duplicate).is_err());
    }

    /// FR-896-AC-6: a refusal of the prefix of `k` observations stops the
    /// incremental assessment and is reported with that `k`.
    #[trace("TC-2531", "FR-896-AC-6")]
    #[test]
    fn a_refused_prefix_is_reported_with_its_index() {
        let recording = serde_json::json!({
            "format": "filament.protocol-recording/1", "protocol": "P",
            "observations": [
                {"kind":"event", "node": "a", "role":"r"},
                {"kind":"event", "node": "b", "role":"r"},
                {"kind":"event", "node": "c", "role":"r"}
            ],
            "local_order": {}, "correlations": [],
            "closure": {"state": "closed", "premises": []}
        })
        .to_string();
        for refused_at in 1..=3 {
            let seen = std::cell::Cell::new(0);
            let refusal = assess_prefixes(recording.as_bytes(), |prefix, _, _| {
                seen.set(prefix["observations"].as_array().map_or(0, Vec::len));
                if seen.get() == refused_at {
                    Err(RecordingRefusal::new("invalid-value", "refused", None))
                } else {
                    Ok(RecordingAssessment {
                        obligations: Vec::new(),
                        closure: RecordingClosure {
                            state: "open".to_owned(),
                            premises: Vec::new(),
                            producer: "test",
                        },
                        facts: Vec::new(),
                        global: RecordingGlobalResult {
                            label: "inconclusive".to_owned(),
                            basis: "recording".to_owned(),
                            complete: false,
                            cause: None,
                        },
                        trace_position: None,
                        decisive_obligation: None,
                        closure_scope_complete: false,
                        decisive_finish_absence: false,
                        native: None,
                        safe_output: None,
                        checked_counterexample: std::sync::OnceLock::new(),
                    })
                }
            })
            .expect_err("the refused prefix stops the assessment");
            assert_eq!(refusal.prefix, refused_at);
            assert_eq!(seen.get(), refused_at, "later prefixes are not assessed");
        }
    }
}

/// The control-tree walks and the recording value reader against the
/// recursive bodies they replace, and at a depth that overflows those bodies
/// on a small stack.
#[cfg(test)]
mod walk_tests {
    use super::super::recording_input::{Obligations, Slots};
    use super::*;
    use filament_checked::model::protocol::CheckedControl;
    use filament_exact::{NodeKey, PathSegment, Presence};
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
    };
    use filament_semantic_value::protocol::ProtocolNodeKind;
    use ix_trace_rs::trace;

    #[trace("FR-990-AC-12")]
    #[test]
    fn decisive_obligation_preserves_causal_precedence_and_absence_across_publication() {
        let row = |anchor: &str, kind: &str, cause, witness: Vec<usize>| RecordingObligation {
            publication_key: PublicationKey::new(
                Subject::Control(super::super::obligation_order::NodeSubject {
                    anchor: NodeKey::new("fixture", vec![PathSegment::Text(anchor.into())], 0)
                        .unwrap(),
                    member: None,
                }),
                Occurrence::Static,
            ),
            obligation: RecordingObligationId {
                kind: kind.into(),
                node: None,
                instance: None,
                role_instance: None,
            },
            verdict: RecordingVerdict::Violated,
            cause: Some(cause),
            witness,
            attempt_outcomes: None,
            violations: Vec::new(),
            awaiting: Vec::new(),
        };
        let mut rows = vec![
            row("a", "control", RecordingCause::Unexpected, vec![1]),
            row("z", "causal-edge", RecordingCause::Misordered, vec![3, 2]),
            row("a", "control", RecordingCause::Unexpected, vec![0]),
        ];
        let selected = decisive_obligation_before_publication(&rows).unwrap();
        assert_eq!(selected, 1, "causal violation keeps assessment precedence");
        let retained = publication_position(&rows, selected);
        sort_for_publication(&mut rows);
        assert_eq!(
            retained, 2,
            "publication independently orders checked subjects"
        );
        assert_eq!(rows[retained].witness, [3, 2]);
        assert_eq!(rows[0].witness, [1], "equal-key rows preserve stable order");
        assert_eq!(rows[1].witness, [0]);

        let mut absent = vec![
            row("z", "closure", RecordingCause::Missing, Vec::new()),
            row("a", "control", RecordingCause::Unexpected, vec![4]),
        ];
        let selected = decisive_obligation_before_publication(&absent).unwrap();
        let retained = publication_position(&absent, selected);
        sort_for_publication(&mut absent);
        assert_eq!(retained, 1);
        assert!(
            absent[retained].witness.is_empty(),
            "absence acquires no observation sentinel"
        );
        assert_eq!(absent[retained].cause, Some(RecordingCause::Missing));
    }

    const SMALL_STACK: usize = 512 * 1024;

    fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(run)
            .expect("the thread starts")
            .join()
            .expect("no overflow or panic on a 512 KiB stack")
    }

    // The recursive bodies the walks replace, kept as the oracles they are
    // compared with.

    fn iteration_count_recursive(
        protocol: &CheckedProtocol,
        document: &RecordingDocument,
        position: usize,
        node: ProtocolNodeId,
    ) -> usize {
        let Some(control) = protocol.controls.control(node) else {
            return 0;
        };
        let counts = |children: &[ProtocolNodeId]| {
            children
                .iter()
                .map(|child| iteration_count_recursive(protocol, document, position, *child))
                .max()
                .unwrap_or(0)
        };
        match control.kind().label() {
            "send" | "receive" | "event" | "attempt" | "effect" | "commit" => {
                let name = qualified_name(protocol, control);
                let instance = &document.observations[position].instance;
                (0..document.observations.len())
                    .filter(|index| {
                        let entry = &document.observations[*index];
                        entry.node == name
                            && entry.instance == *instance
                            && begun_before(protocol, document, position, *index)
                    })
                    .count()
            }
            "sequence" => counts(control.children()),
            "choice" => choice_observations(protocol, document, position, control).len(),
            "parallel" => control
                .children()
                .iter()
                .filter_map(|branch| protocol.controls.control(*branch))
                .map(|branch| counts(branch.children()))
                .max()
                .unwrap_or(0),
            _ => 0,
        }
    }

    fn last_iteration_recursive(
        protocol: &CheckedProtocol,
        document: &RecordingDocument,
        position: usize,
        repeat: &CheckedControl,
        out: &mut Vec<Predecessor>,
    ) {
        let Some(body) = repeat.children().first() else {
            return;
        };
        let iterations = iteration_count_recursive(protocol, document, position, *body);
        if iterations > 0 {
            collect_predecessors_recursive(
                protocol,
                document,
                position,
                *body,
                Some(iterations),
                out,
            );
        }
    }

    fn collect_predecessors_recursive(
        protocol: &CheckedProtocol,
        document: &RecordingDocument,
        position: usize,
        node: ProtocolNodeId,
        occurrence: Option<usize>,
        out: &mut Vec<Predecessor>,
    ) {
        let Some(control) = protocol.controls.control(node) else {
            return;
        };
        let name = qualified_name(protocol, control);
        let instance = &document.observations[position].instance;
        let count = |name: &str| {
            document
                .observations
                .iter()
                .filter(|entry| entry.node == name && entry.instance == *instance)
                .count()
        };
        let step = |name: String| match occurrence {
            None => Predecessor::Node(name),
            Some(occurrence) => Predecessor::Last(name, occurrence),
        };
        match control.kind().label() {
            "send" | "receive" | "event" | "attempt" | "effect" | "commit" => out.push(step(name)),
            "sequence" => {
                for child in control.children() {
                    collect_predecessors_recursive(
                        protocol, document, position, *child, occurrence, out,
                    );
                }
            }
            "choice" => match occurrence {
                None => {
                    let mut taken = false;
                    for case in control
                        .children()
                        .iter()
                        .filter_map(|child| protocol.controls.control(*child))
                    {
                        let case_name = qualified_name(protocol, case);
                        if count(&case_name) > 0 {
                            taken = true;
                            out.push(Predecessor::Node(case_name));
                            for child in case.children() {
                                collect_predecessors_recursive(
                                    protocol, document, position, *child, None, out,
                                );
                            }
                        }
                    }
                    if !taken {
                        out.push(Predecessor::Undecided);
                    }
                }
                Some(occurrence) => {
                    let taken = choice_observations(protocol, document, position, control);
                    let Some(index) = taken.get(occurrence - 1) else {
                        out.push(Predecessor::Undecided);
                        return;
                    };
                    let case_name = document.observations[*index].node.clone();
                    let times = taken[..occurrence]
                        .iter()
                        .filter(|other| document.observations[**other].node == case_name)
                        .count();
                    let case = control
                        .children()
                        .iter()
                        .filter_map(|child| protocol.controls.control(*child))
                        .find(|case| qualified_name(protocol, case) == case_name);
                    out.push(Predecessor::Last(case_name, times));
                    for child in case.iter().flat_map(|case| case.children()) {
                        collect_predecessors_recursive(
                            protocol,
                            document,
                            position,
                            *child,
                            Some(times),
                            out,
                        );
                    }
                }
            },
            "parallel" => {
                let branches =
                    parallel_branches_recursive(protocol, document, position, control, occurrence);
                let reached = join_reached(protocol, document, control, &branches);
                for branch in branches {
                    if !reached || branch.done {
                        out.extend(branch.steps);
                    }
                }
            }
            "repeat" => {
                last_iteration_recursive(protocol, document, position, control, out);
                let mut exhausted = Vec::new();
                for child in control.children().iter().skip(1) {
                    collect_predecessors_recursive(
                        protocol,
                        document,
                        position,
                        *child,
                        None,
                        &mut exhausted,
                    );
                }
                let ran = exhausted.iter().any(|step| match step {
                    Predecessor::Node(name) => count(name) > 0,
                    _ => false,
                });
                if ran {
                    out.extend(exhausted);
                }
            }
            _ => {}
        }
    }

    fn parallel_branches_recursive(
        protocol: &CheckedProtocol,
        document: &RecordingDocument,
        position: usize,
        control: &CheckedControl,
        occurrence: Option<usize>,
    ) -> Vec<BranchSteps> {
        let instance = &document.observations[position].instance;
        let begun = |name: &str, needed: usize| {
            (0..document.observations.len())
                .filter(|index| {
                    let entry = &document.observations[*index];
                    entry.node == name
                        && entry.instance == *instance
                        && begun_before(protocol, document, position, *index)
                })
                .count()
                >= needed
        };
        control
            .children()
            .iter()
            .filter_map(|child| protocol.controls.control(*child))
            .map(|branch| {
                let mut steps = Vec::new();
                for child in branch.children() {
                    collect_predecessors_recursive(
                        protocol, document, position, *child, occurrence, &mut steps,
                    );
                }
                let done = steps.iter().all(|step| match step {
                    Predecessor::Node(name) => begun(name, 1),
                    Predecessor::Last(name, occurrence) => begun(name, *occurrence),
                    Predecessor::Undecided => false,
                });
                BranchSteps {
                    label: branch.name().to_owned(),
                    steps,
                    done,
                }
            })
            .collect()
    }

    fn subtree_nodes_recursive(
        protocol: &CheckedProtocol,
        node: ProtocolNodeId,
        out: &mut BTreeSet<String>,
    ) {
        let Some(control) = protocol.controls.control(node) else {
            return;
        };
        out.insert(qualified_name(protocol, control));
        for child in control.children() {
            subtree_nodes_recursive(protocol, *child, out);
        }
    }

    fn control_path_recursive<'protocol>(
        protocol: &'protocol CheckedProtocol,
        current: ProtocolNodeId,
        target: ProtocolNodeId,
        path: &mut Vec<&'protocol CheckedControl>,
    ) -> bool {
        let Some(control) = protocol.controls.control(current) else {
            return false;
        };
        path.push(control);
        if current == target {
            return true;
        }
        for child in control.children() {
            if control_path_recursive(protocol, *child, target, path) {
                return true;
            }
        }
        path.pop();
        false
    }

    fn recording_value_recursive(
        value: &serde_json::Value,
        value_type: &ValueType,
        types: &TypeEnvironment,
    ) -> Option<Value> {
        match (value, value_type) {
            (serde_json::Value::Bool(value), ValueType::Boolean) => Some(Value::Boolean(*value)),
            (serde_json::Value::Number(value), ValueType::Integer | ValueType::Int(_)) => value
                .as_i64()
                .map(|value| Value::Integer(Integer::from(value)))
                .or_else(|| {
                    value
                        .as_u64()
                        .map(|value| Value::Integer(Integer::from(value)))
                }),
            (serde_json::Value::String(value), ValueType::String) => {
                Some(Value::String(value.clone()))
            }
            (serde_json::Value::Null, ValueType::Option(payload)) => {
                Some(filament_exact::OptionValue::none((**payload).clone()))
            }
            (value, ValueType::Option(payload)) => {
                let value = recording_value_recursive(value, payload, types)?;
                filament_exact::OptionValue::present((**payload).clone(), value).ok()
            }
            (serde_json::Value::Object(values), ValueType::Composite(key)) => {
                let declaration = types.composite(key.clone())?;
                let CompositeShape::Record(fields) = declaration.shape() else {
                    return None;
                };
                if values
                    .keys()
                    .any(|name| !fields.iter().any(|field| field.name() == name))
                {
                    return None;
                }
                let mut supplied = Vec::new();
                for field in fields {
                    let Some(member) = values.get(field.name()) else {
                        continue;
                    };
                    let value = recording_value_recursive(member, field.value_type(), types)?;
                    supplied.push((field.name(), FieldValue::Present(value)));
                }
                types.record(key.clone(), supplied).ok()
            }
            _ => None,
        }
    }

    // Builders.

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
        }
    }

    /// A protocol `P` that holds only the control tree `controls`, whose
    /// first control is the root.
    pub(super) fn protocol(controls: Vec<CheckedControl>) -> CheckedProtocol<'static> {
        CheckedProtocol {
            order_keys: Default::default(),
            name: "P".to_owned(),
            on_each: false,
            obligations: Obligations {
                compensations: Vec::new(),
                package: None,
            },
            controls: filament_checked::construct::checked_control_tree(controls),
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
                binders: Vec::new(),
                package_binders: Vec::new(),
            },
            channels: Vec::new(),
            requirements: Vec::new(),
            awaits: Vec::new(),
            parallels: Vec::new(),
            recommendations: BTreeMap::new(),
        }
    }

    /// A control named `n<node>` (qualified `P::n<node>`).
    fn control(node: usize, kind: ProtocolNodeKind, children: Vec<usize>) -> CheckedControl {
        filament_checked::construct::checked_control(
            ProtocolNodeId::new(node),
            kind,
            format!("n{node}"),
            vec![format!("n{node}")],
            children.into_iter().map(ProtocolNodeId::new).collect(),
            false,
        )
    }

    /// A recording of the named observations, in one instance, causally
    /// ordered as listed.
    fn document(observations: &[(&str, String)]) -> RecordingDocument<'static> {
        let observations: Vec<_> = observations
            .iter()
            .map(|(kind, node)| serde_json::json!({"kind": kind, "node": node, "role": "r"}))
            .collect();
        let order: Vec<usize> = (0..observations.len()).collect();
        serde_json::from_value(serde_json::json!({
            "format": "filament.protocol-recording/1",
            "protocol": "P",
            "observations": observations,
            "local_order": {"r": order},
            "correlations": [],
            "closure": {"state": "open"}
        }))
        .expect("the recording reads")
    }

    /// A random control of at most `depth` levels, appended to `controls`
    /// after its parent (tree order). One child reference in about thirty
    /// names no control.
    fn random_control(
        rng: &mut Rng,
        controls: &mut Vec<CheckedControl>,
        depth: usize,
        budget: &mut usize,
    ) -> usize {
        let node = controls.len();
        let leaf = depth == 0 || *budget == 0;
        *budget = budget.saturating_sub(1);
        let kind = if leaf {
            [
                ProtocolNodeKind::Event,
                ProtocolNodeKind::Send,
                ProtocolNodeKind::Fence,
            ][rng.below(3)]
        } else {
            [
                ProtocolNodeKind::Event,
                ProtocolNodeKind::Attempt,
                ProtocolNodeKind::Sequence,
                ProtocolNodeKind::Sequence,
                ProtocolNodeKind::Choice,
                ProtocolNodeKind::Parallel,
                ProtocolNodeKind::Repeat,
                ProtocolNodeKind::Await,
            ][rng.below(8)]
        };
        controls.push(control(node, kind, Vec::new()));
        let mut children = Vec::new();
        let child = |rng: &mut Rng, controls: &mut Vec<CheckedControl>, budget: &mut usize| {
            if rng.below(30) == 0 {
                usize::MAX - rng.below(3)
            } else {
                random_control(rng, controls, depth - 1, budget)
            }
        };
        match kind {
            ProtocolNodeKind::Sequence | ProtocolNodeKind::Await => {
                for _ in 0..rng.below(4) {
                    children.push(child(rng, controls, budget));
                }
            }
            ProtocolNodeKind::Choice | ProtocolNodeKind::Parallel => {
                let inner = if kind == ProtocolNodeKind::Choice {
                    ProtocolNodeKind::Case
                } else {
                    ProtocolNodeKind::Branch
                };
                for _ in 0..1 + rng.below(3) {
                    let at = controls.len();
                    controls.push(control(at, inner, Vec::new()));
                    let mut inner_children = Vec::new();
                    for _ in 0..rng.below(3) {
                        inner_children.push(child(rng, controls, budget));
                    }
                    controls[at] = control(at, controls[at].kind(), inner_children);
                    children.push(at);
                }
            }
            ProtocolNodeKind::Repeat => {
                for _ in 0..1 + rng.below(2) {
                    children.push(child(rng, controls, budget));
                }
            }
            _ => {}
        }
        controls[node] = control(node, kind, children.clone());
        node
    }

    /// Every walk of the control tree equals the recursive body it
    /// replaces, at every observation and node, on random trees that hold
    /// every control kind, missing children, choices taken more than once
    /// and repeats with and without an `exhausted` path.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn the_control_walks_match_the_recursive_bodies() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut nonempty = 0;
        for _ in 0..600 {
            let mut controls = Vec::new();
            let mut budget = 24;
            let depth = 1 + rng.below(6);
            random_control(&mut rng, &mut controls, depth, &mut budget);
            let protocol = protocol(controls);
            let names: Vec<(&str, String)> = protocol
                .controls
                .controls()
                .iter()
                .filter_map(|control| match control.kind() {
                    ProtocolNodeKind::Event
                    | ProtocolNodeKind::Send
                    | ProtocolNodeKind::Attempt => {
                        Some(("event", qualified_name(&protocol, control)))
                    }
                    ProtocolNodeKind::Case => Some(("case", qualified_name(&protocol, control))),
                    _ => None,
                })
                .collect();
            if names.is_empty() {
                continue;
            }
            let observed: Vec<_> = (0..1 + rng.below(10))
                .map(|_| names[rng.below(names.len())].clone())
                .collect();
            let document = document(&observed);
            let mut nodes: Vec<ProtocolNodeId> = protocol
                .controls
                .controls()
                .iter()
                .map(|control| control.node())
                .collect();
            nodes.push(ProtocolNodeId::new(usize::MAX));
            let root = ProtocolNodeId::new(0);
            for position in 0..document.observations.len() {
                for node in &nodes {
                    assert_eq!(
                        iteration_count(&protocol, &document, position, *node),
                        iteration_count_recursive(&protocol, &document, position, *node)
                    );
                    for occurrence in [None, Some(1), Some(2), Some(3)] {
                        let (mut walked, mut recursive) = (Vec::new(), Vec::new());
                        collect_predecessors(
                            &protocol,
                            &document,
                            position,
                            *node,
                            occurrence,
                            &mut walked,
                        );
                        collect_predecessors_recursive(
                            &protocol,
                            &document,
                            position,
                            *node,
                            occurrence,
                            &mut recursive,
                        );
                        nonempty += usize::from(!walked.is_empty());
                        assert_eq!(walked, recursive, "{node:?} {occurrence:?}");
                    }
                    if let Some(repeat) = protocol.controls.control(*node) {
                        let (mut walked, mut recursive) =
                            (vec![Predecessor::Undecided], vec![Predecessor::Undecided]);
                        last_iteration(&protocol, &document, position, repeat, &mut walked);
                        last_iteration_recursive(
                            &protocol,
                            &document,
                            position,
                            repeat,
                            &mut recursive,
                        );
                        assert_eq!(walked, recursive);
                    }
                }
            }
            let (mut walked, mut recursive) = (BTreeSet::new(), BTreeSet::new());
            subtree_nodes(&protocol, root, &mut walked);
            subtree_nodes_recursive(&protocol, root, &mut recursive);
            assert_eq!(walked, recursive);
            for target in &nodes {
                let (mut walked, mut recursive) = (Vec::new(), Vec::new());
                let found = control_path(&protocol, root, *target, &mut walked);
                assert_eq!(
                    found,
                    control_path_recursive(&protocol, root, *target, &mut recursive)
                );
                let ids = |path: &[&CheckedControl]| {
                    path.iter()
                        .map(|control| control.node())
                        .collect::<Vec<_>>()
                };
                assert_eq!(ids(&walked), ids(&recursive));
            }
        }
        assert!(nonempty > 1000, "the trees supply predecessors: {nonempty}");
    }

    /// The depth of the control-tree deep tests. `CheckedControlTree::control`
    /// finds a node by a linear scan, so a walk over `n` nodes costs `n^2`
    /// comparisons whatever the walk does; 20,000 levels is far past what the
    /// recursive bodies survive on 512 KiB and still quick.
    const TREE_DEPTH: usize = 20_000;

    /// A chain of `TREE_DEPTH` nested `kind` controls around one event, the
    /// event last; and a recording of that event.
    fn deep_chain(
        kind: ProtocolNodeKind,
    ) -> (CheckedProtocol<'static>, RecordingDocument<'static>) {
        let tree = deep_tree(|_| kind);
        let recording = document(&[("event", format!("P::n{TREE_DEPTH}"))]);
        (tree, recording)
    }

    /// A 20,000-deep `sequence` chain: the predecessors, the iteration
    /// count, the subtree and the path to the innermost step walk on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn a_deep_sequence_chain_walks_on_a_small_stack() {
        on_small_stack(|| {
            let (tree, recording) = deep_chain(ProtocolNodeKind::Sequence);
            let root = ProtocolNodeId::new(0);
            let mut out = Vec::new();
            collect_predecessors(&tree, &recording, 0, root, Some(1), &mut out);
            assert_eq!(out, [Predecessor::Last(format!("P::n{TREE_DEPTH}"), 1)]);
            assert_eq!(iteration_count(&tree, &recording, 0, root), 1);
            let mut nodes = BTreeSet::new();
            subtree_nodes(&tree, root, &mut nodes);
            assert_eq!(nodes.len(), TREE_DEPTH + 1);
            let mut path = Vec::new();
            assert!(control_path(
                &tree,
                root,
                ProtocolNodeId::new(TREE_DEPTH),
                &mut path
            ));
            assert_eq!(path.len(), TREE_DEPTH + 1);
            path.clear();
            assert!(!control_path(
                &tree,
                root,
                ProtocolNodeId::new(usize::MAX),
                &mut path
            ));
            assert!(path.is_empty());
        });
    }

    /// A chain of `TREE_DEPTH` controls, the `node`-th of kind
    /// `kind(node)` with the one child `node + 1`, ending in an event.
    fn deep_tree(kind: impl Fn(usize) -> ProtocolNodeKind) -> CheckedProtocol<'static> {
        let mut controls: Vec<CheckedControl> = (0..TREE_DEPTH)
            .map(|node| control(node, kind(node), vec![node + 1]))
            .collect();
        controls.push(control(TREE_DEPTH, ProtocolNodeKind::Event, Vec::new()));
        protocol(controls)
    }

    /// 20,000 nested `repeat`s (each body a `sequence` of an observed step
    /// and the next `repeat`), `parallel`s (through their branches) and taken
    /// `choice`s (through their cases) supply their predecessors on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn deep_repeat_parallel_and_choice_nests_walk_on_a_small_stack() {
        on_small_stack(|| {
            let step = format!("P::n{TREE_DEPTH}");
            let recording = document(&[("event", step.clone())]);

            // Repeat, sequence [step, repeat], ..., each body run once.
            let mut controls: Vec<CheckedControl> = (0..TREE_DEPTH)
                .map(|node| {
                    if node % 2 == 0 {
                        control(node, ProtocolNodeKind::Repeat, vec![node + 1])
                    } else {
                        let next = if node + 1 < TREE_DEPTH {
                            vec![TREE_DEPTH, node + 1]
                        } else {
                            vec![TREE_DEPTH]
                        };
                        control(node, ProtocolNodeKind::Sequence, next)
                    }
                })
                .collect();
            controls.push(control(TREE_DEPTH, ProtocolNodeKind::Event, Vec::new()));
            let repeats = protocol(controls);
            let mut out = Vec::new();
            collect_predecessors(
                &repeats,
                &recording,
                0,
                ProtocolNodeId::new(0),
                None,
                &mut out,
            );
            assert_eq!(out.len(), TREE_DEPTH / 2);
            assert!(out
                .iter()
                .all(|step_of| *step_of == Predecessor::Last(step.clone(), 1)));

            // Parallel, branch, parallel, branch, ..., the step.
            let parallels = deep_tree(|node| {
                if node % 2 == 0 {
                    ProtocolNodeKind::Parallel
                } else {
                    ProtocolNodeKind::Branch
                }
            });
            let mut out = Vec::new();
            collect_predecessors(
                &parallels,
                &recording,
                0,
                ProtocolNodeId::new(0),
                None,
                &mut out,
            );
            assert_eq!(out, [Predecessor::Node(step.clone())]);

            // Choice, case, choice, case, ..., the step; every case observed.
            let choices = deep_tree(|node| {
                if node % 2 == 0 {
                    ProtocolNodeKind::Choice
                } else {
                    ProtocolNodeKind::Case
                }
            });
            let cases: Vec<_> = (1..TREE_DEPTH)
                .step_by(2)
                .map(|case| ("case", format!("P::n{case}")))
                .collect();
            let taken = document(&cases);
            let mut out = Vec::new();
            collect_predecessors(&choices, &taken, 0, ProtocolNodeId::new(0), None, &mut out);
            assert_eq!(out.len(), TREE_DEPTH / 2 + 1);
            assert_eq!(out.last(), Some(&Predecessor::Node(step)));
        });
    }

    fn node_key(seed: usize) -> NodeKey {
        NodeKey::new("fixture", vec![PathSegment::Text(format!("r{seed}"))], 0)
            .expect("a fixture node identity is well formed")
    }

    /// Random JSON for a random type over two records, compared with the
    /// recursive reader: the value read, or no value, agree.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn recording_values_match_the_recursive_reader() {
        let field =
            |name: &str, value_type| FieldDeclaration::new(name, value_type, Presence::Required);
        let types = TypeEnvironment::new(
            [
                CompositeDeclaration::new(
                    node_key(0),
                    "A",
                    CompositeShape::Record(vec![
                        field("x", ValueType::Integer),
                        field("y", ValueType::option(ValueType::Composite(node_key(1)))),
                    ]),
                ),
                CompositeDeclaration::new(
                    node_key(1),
                    "B",
                    CompositeShape::Record(vec![
                        field("s", ValueType::String),
                        field("b", ValueType::option(ValueType::Boolean)),
                    ]),
                ),
                CompositeDeclaration::new(
                    node_key(2),
                    "T",
                    CompositeShape::Tuple(vec![ValueType::Boolean]),
                ),
            ],
            [],
        )
        .expect("the records admit");
        fn random_type(rng: &mut Rng, depth: usize) -> ValueType {
            match if depth == 0 {
                rng.below(4)
            } else {
                rng.below(7)
            } {
                0 => ValueType::Boolean,
                1 => ValueType::Integer,
                2 => ValueType::String,
                3 => ValueType::Composite(node_key(rng.below(4))),
                _ => ValueType::option(random_type(rng, depth - 1)),
            }
        }
        fn random_json(rng: &mut Rng, depth: usize) -> serde_json::Value {
            match if depth == 0 {
                rng.below(5)
            } else {
                rng.below(7)
            } {
                0 => serde_json::Value::Null,
                1 => serde_json::json!(rng.below(2) == 0),
                2 => serde_json::json!(rng.below(100)),
                3 => serde_json::json!("text"),
                4 => serde_json::json!(-3),
                _ => {
                    let mut object = serde_json::Map::new();
                    for name in ["x", "y", "s", "b", "z"] {
                        if rng.below(3) == 0 {
                            object.insert(name.to_owned(), random_json(rng, depth - 1));
                        }
                    }
                    serde_json::Value::Object(object)
                }
            }
        }
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        let mut read = 0;
        for _ in 0..5000 {
            let value_type = random_type(&mut rng, 4);
            let json = random_json(&mut rng, 3);
            let walked = recording_value(&json, &value_type, &types);
            let recursive = recording_value_recursive(&json, &value_type, &types);
            read += usize::from(recursive.is_some());
            assert_eq!(
                format!("{walked:?}"),
                format!("{recursive:?}"),
                "{json} {value_type:?}"
            );
        }
        assert!(read > 500, "the cases read: {read}");
    }

    /// The depth of the `Option` chain test. Each present `Option` value
    /// compares its payload type with the declared one, which is linear in
    /// the remaining depth (filament-exact `OptionValue::present`), so the
    /// whole read is quadratic in the depth whatever the walk does.
    const OPTION_DEPTH: usize = 20_000;

    /// A scalar under 20,000 nested `Option` types reads on a 512 KiB stack:
    /// the type chain drives the walk without any JSON nesting.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn a_deep_option_type_reads_a_scalar_on_a_small_stack() {
        on_small_stack(|| {
            let mut value_type = ValueType::Boolean;
            for _ in 0..OPTION_DEPTH {
                value_type = ValueType::option(value_type);
            }
            let types = TypeEnvironment::new([], []).expect("an empty environment admits");
            let value = recording_value(&serde_json::json!(true), &value_type, &types)
                .expect("a present chain reads");
            let mut layers = 0;
            let mut at = &value;
            while let Value::Option(option) = at {
                layers += 1;
                at = option.payload().expect("each layer is present");
            }
            assert_eq!(layers, OPTION_DEPTH);
            assert!(matches!(at, Value::Boolean(true)));
        });
    }

    /// The depth of the nested record test. Each record admits its field
    /// value against the declared type (filament-semantic-value
    /// `TypeEnvironment::record`), which is linear in the remaining depth, so
    /// the whole read is quadratic in the depth whatever the walk does.
    const RECORD_DEPTH: usize = 2_000;

    /// A record nested 2,000 deep through `Option` fields, its JSON built in
    /// code, reads on a 512 KiB stack; the JSON is taken apart level by level
    /// afterwards so its own drop does not recurse.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn a_deep_record_reads_on_a_small_stack() {
        on_small_stack(|| {
            let records = (0..RECORD_DEPTH).map(|level| {
                let next = if level + 1 == RECORD_DEPTH {
                    ValueType::Boolean
                } else {
                    ValueType::option(ValueType::Composite(node_key(level + 1)))
                };
                CompositeDeclaration::new(
                    node_key(level),
                    format!("R{level}"),
                    CompositeShape::Record(vec![FieldDeclaration::new(
                        "next",
                        next,
                        Presence::Required,
                    )]),
                )
            });
            let types = TypeEnvironment::new(records, []).expect("the records admit");
            let mut json = serde_json::json!({"next": true});
            for _ in 1..RECORD_DEPTH {
                // Moved in, not `json!`, which serializes its operand by
                // reference and so recurses through it.
                let mut object = serde_json::Map::new();
                object.insert("next".to_owned(), json);
                json = serde_json::Value::Object(object);
            }
            let value = recording_value(&json, &ValueType::Composite(node_key(0)), &types);
            assert!(value.is_some(), "the nested record reads");
            while let serde_json::Value::Object(mut object) = json {
                json = object.remove("next").unwrap_or(serde_json::Value::Null);
            }
        });
    }
}
/// Assess once and compare the original decisive key before its facade drops.
/// Legacy source comparison preserves its existing non-native raw semantics.
#[implements("FR-991-AC-4")]
#[implements("FR-895-AC-52", "FR-895-AC-58")]
pub fn assess_selected_recording_against_decision(
    read_charge: RecordingReadCharge,
    original: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    selected_protocol: &str,
    bytes: &[u8],
    selection: RecordingSelection<'_>,
    expected: &filament_exact::NodeKey,
    cancel: &filament_exact::Cancel,
) -> Result<(RecordingAssessment, bool), RecordingRefusal> {
    let input = if let Some(package) = original.source_package() {
        CheckedPackage::Source(package)
    } else {
        if original.reference_budget().is_none() {
            return Err(RecordingRefusal::unavailable(
                "package recording replay requires original invocation authority",
            ));
        }
        CheckedPackage::PackageBorrowed(original)
    };
    // One actual expected-decision comparison owns this replay preparation.
    let locus = filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::PreparationSelection(0),
        form: "recording_replay_deciding_node",
    };
    let clock_original = original
        .reference_budget()
        .map(|(budget, limits)| (std::sync::Arc::clone(budget), limits));
    let mut clock_charge = |kind, amount| {
        let Some(owner) = clock_original.as_ref() else {
            return Err(RecordingRefusal::fault(
                "recording-replay-clock-owner",
                "funded replay clocks retain their original allowance",
            ));
        };
        read_charge(owner, cancel, kind, amount, locus)
            .map_err(RecordingRefusal::native_prefix_failure)
    };
    let clock = original
        .reference_budget()
        .map(|_| &mut clock_charge as &mut dyn FnMut(_, _) -> _);
    let (assessment, _admitted, protocol) = assess_with_input_retained_clock(
        &input,
        Some(selected_protocol),
        bytes,
        selection,
        None,
        None,
        clock,
    )?;
    let matches = if let Some((ledger, _)) = original.reference_budget() {
        let mut budget = ledger.lock().map_err(|_| {
            RecordingRefusal::static_fault(
                "recording-original-budget",
                "original raw allowance is unavailable",
            )
        })?;
        // This public replay performs one expected-node selection comparison.
        // Zero is its actual comparison order, not a request/output row index.
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::PreparationSelection(0),
            form: "recording_replay_deciding_node",
        };
        let mut charge = |kind, amount| {
            super::recording_input::raw_budget_charge(&mut budget, kind, amount, locus)
        };
        match lifecycle::deciding_key(&assessment, &protocol, &mut charge)? {
            Some(actual) => lifecycle::same_definition(actual, expected, &mut charge)?,
            None => false,
        }
    } else {
        // A checked Source World may legitimately have no native ledger. Use
        // the original allocation-free Exact Eq policy, without a fictitious
        // funding callback, native owner or native authority claim.
        lifecycle::deciding_key_legacy(&assessment, &protocol)
            .is_some_and(|actual| actual == expected)
    };
    Ok((assessment, matches))
}

struct RecordingClockReservation<'a, 'policy> {
    charge: &'a mut (dyn FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>
                 + 'policy),
    failure: Option<RecordingRefusal>,
}
impl RecordingClockReservation<'_, '_> {
    #[implements("FR-895-AC-52", "FR-895-AC-58")]
    fn pay(
        &mut self,
        kind: filament_contract_model::NativeJoinChargeKind,
        units: u128,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.failure.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        match (self.charge)(kind, units) {
            Ok(()) => Ok(()),
            Err(error) => {
                self.failure = Some(error);
                Err(filament_exact::ReservationDenied)
            }
        }
    }
}
impl filament_exact::Reservation for RecordingClockReservation<'_, '_> {
    #[implements("FR-895-AC-52", "FR-895-AC-58")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.pay(
            filament_contract_model::NativeJoinChargeKind::Storage,
            bytes as u128,
        )
    }
    #[implements("FR-895-AC-52", "FR-895-AC-58")]
    fn mechanical_work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.pay(
            filament_contract_model::NativeJoinChargeKind::Work,
            u128::from(units),
        )
    }
    #[implements("FR-895-AC-52", "FR-895-AC-58")]
    fn initialize_integer(
        &mut self,
        previous_limbs32: usize,
        initialized_limbs32: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        let before = (previous_limbs32 as u128).div_ceil(2) * 8;
        let after = (previous_limbs32 as u128 + initialized_limbs32 as u128).div_ceil(2) * 8;
        self.pay(
            filament_contract_model::NativeJoinChargeKind::Storage,
            after - before,
        )
    }
    #[implements("FR-895-AC-52", "FR-895-AC-58")]
    fn initialize_payload(
        &mut self,
        retention: filament_exact::ValueRetention,
        bytes: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        let kind = match retention {
            filament_exact::ValueRetention::Temporary => {
                filament_contract_model::NativeJoinChargeKind::Work
            }
            filament_exact::ValueRetention::Kept => {
                filament_contract_model::NativeJoinChargeKind::Storage
            }
        };
        self.pay(kind, bytes as u128)
    }
}

/// The actual u64 endpoint is always inline in Exact's i128 carrier. Admit
/// the same initialized numeric length before its allocation-free conversion.
#[implements("FR-895-AC-52", "FR-895-AC-58")]
fn recording_clock_endpoint(
    value: u64,
    reservation: &mut impl filament_exact::Reservation,
) -> Result<filament_exact::Integer, filament_exact::IntegerReserveError> {
    reservation.mechanical_work(1)?;
    let limbs = (64 - value.leading_zeros()).max(1).div_ceil(32) as usize;
    reservation.initialize_integer(0, limbs)?;
    Ok(filament_exact::Integer::from(value))
}

#[implements("FR-895-AC-52", "FR-895-AC-58")]
fn recording_clock_exact<T>(
    result: Result<T, filament_exact::IntegerReserveError>,
    reservation: &mut RecordingClockReservation<'_, '_>,
) -> Result<T, RecordingRefusal> {
    if let Some(error) = reservation.failure.take() {
        return Err(error);
    }
    result.map_err(|error| match error {
        filament_exact::IntegerReserveError::Allocation { requested } => {
            RecordingRefusal::native_prefix_failure(recording_value_allocation(requested))
        }
        filament_exact::IntegerReserveError::Denied => RecordingRefusal::fault(
            "recording-clock-admission",
            "numeric reservation retains its original denial",
        ),
    })
}

#[implements("FR-895-AC-52", "FR-895-AC-58")]
fn recording_clock_funding(
    request: filament_exact::ValueFundingRequest,
    charge: &mut dyn FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<(), RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    use filament_exact::ValueFundingRequest as R;
    match request {
        R::Work { units } => charge(K::Work, u128::from(units)),
        R::Reserve { bytes } => charge(K::Storage, bytes as u128),
        R::InitializePayload {
            retention,
            initialized_bytes,
        } => match retention {
            filament_exact::ValueRetention::Temporary => charge(K::Work, initialized_bytes as u128),
            filament_exact::ValueRetention::Kept => charge(K::Storage, initialized_bytes as u128),
        },
        R::InitializeInteger {
            previous_limbs32,
            initialized_limbs32,
        } => {
            let before = (previous_limbs32 as u128).div_ceil(2) * 8;
            let after = (previous_limbs32 as u128 + initialized_limbs32 as u128).div_ceil(2) * 8;
            charge(K::Storage, after - before)
        }
    }
}

#[implements("FR-895-AC-52", "FR-895-AC-58")]
fn recording_clock_funding_error(
    error: filament_exact::ValueFundingError<RecordingRefusal>,
) -> RecordingRefusal {
    match error {
        filament_exact::ValueFundingError::Policy(error) => error,
        filament_exact::ValueFundingError::Allocation { requested } => {
            RecordingRefusal::native_prefix_failure(recording_value_allocation(requested))
        }
        filament_exact::ValueFundingError::Capacity { .. } => {
            RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            ))
        }
    }
}

/// Read the original exact scalar spelling without changing clock causality.
/// Source's legacy policy and an actual invocation's original allowance remain
/// the existing raw owner's callback; this helper creates no budget or context.
#[implements("FR-895-AC-52", "FR-895-AC-58")]
fn recording_clock_within(
    value: Option<&serde_json::Value>,
    within: filament_checked::model::protocol::CheckedDeadline,
    charge: &mut dyn FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<Option<bool>, RecordingRefusal> {
    use filament_exact::Rational;
    let Some(value) = value else {
        return Ok(None);
    };
    charge(filament_contract_model::NativeJoinChargeKind::Work, 1)?;
    let text = match value {
        serde_json::Value::String(text) => text.as_str(),
        serde_json::Value::Number(number) => number.as_str(),
        _ => return Ok(None),
    };
    let mut reservation = RecordingClockReservation {
        charge,
        failure: None,
    };
    let parsed = fsl_foundation::scalar_wire::rational_reserved(text, &mut reservation);
    let Some(reading) = recording_clock_exact(parsed, &mut reservation)? else {
        return Ok(None);
    };
    let endpoint = recording_clock_endpoint(1, &mut reservation);
    let one = recording_clock_exact(endpoint, &mut reservation)?;
    let endpoint = recording_clock_endpoint(within.lower(), &mut reservation);
    let lower = recording_clock_exact(endpoint, &mut reservation)?;
    let endpoint = recording_clock_endpoint(within.upper(), &mut reservation);
    let upper = recording_clock_exact(endpoint, &mut reservation)?;
    let lower = Rational::new_reserved(&lower, &one, &mut reservation);
    let lower = match lower {
        Ok(value) => value,
        Err(filament_exact::RationalReserveError::Reserve(error)) => {
            return recording_clock_exact::<Option<bool>>(Err(error), &mut reservation);
        }
        Err(filament_exact::RationalReserveError::ZeroDenominator(_)) => {
            return Err(RecordingRefusal::fault(
                "recording-clock-endpoint",
                "an actual integer endpoint has denominator one",
            ));
        }
    };
    let upper = Rational::new_reserved(&upper, &one, &mut reservation);
    let upper = match upper {
        Ok(value) => value,
        Err(filament_exact::RationalReserveError::Reserve(error)) => {
            return recording_clock_exact::<Option<bool>>(Err(error), &mut reservation);
        }
        Err(filament_exact::RationalReserveError::ZeroDenominator(_)) => {
            return Err(RecordingRefusal::fault(
                "recording-clock-endpoint",
                "an actual integer endpoint has denominator one",
            ));
        }
    };
    let mut before = |request| recording_clock_funding(request, reservation.charge);
    let after_lower = reading
        .compare_with_funding(&lower, &mut before)
        .map_err(recording_clock_funding_error)?;
    let before_upper = reading
        .compare_with_funding(&upper, &mut before)
        .map_err(recording_clock_funding_error)?;
    Ok(Some(!after_lower.is_lt() && !before_upper.is_gt()))
}

#[cfg(test)]
mod exact_clock_funding_tests {
    use super::*;
    use filament_contract_model::{
        NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
    };
    use ix_trace_rs::trace;
    use std::sync::{Arc, Mutex};

    #[test]
    #[trace("FR-895-AC-52", "FR-895-AC-58")]
    fn exact_clock_read_keeps_original_first_work_and_inline_storage_denials() {
        let value = serde_json::json!("1/2");
        for (kind, work, storage, amount) in [
            (NativeJoinChargeKind::Work, 0, 100_000, 1),
            (NativeJoinChargeKind::Storage, 100_000, 0, 8),
        ] {
            let original = (
                Arc::new(Mutex::new(NativeJoinBudget::new(work, storage))),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            let cancel = filament_exact::Cancel::new();
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(0),
                form: "recording-clock-value",
            };
            let mut charge = |kind, amount| {
                fsl_replay_base::proof_result::native_prefix_refusal::admit_recording_read_charge(
                    &original, &cancel, kind, amount, locus,
                )
                .map_err(RecordingRefusal::native_prefix_failure)
            };
            let error = recording_clock_within(
                Some(&value),
                filament_checked::construct::checked_deadline(0, 1),
                &mut charge,
            )
            .unwrap_err();
            let actual = error.native_prefix().expect("actual original source");
            let NativeProtocolPrefixRefusal::Budget {
                denied,
                locus: actual_locus,
                ..
            } = actual
            else {
                panic!("original budget refusal, got {actual:?}");
            };
            assert_eq!(denied.kind, kind);
            assert_eq!(denied.amount, amount);
            assert_eq!(*actual_locus, Some(locus));
            assert_eq!(original.0.lock().unwrap().first_unpaid(), Some(*denied));
            assert!(std::error::Error::source(&error)
                .unwrap()
                .downcast_ref::<NativeProtocolPrefixRefusal>()
                .is_some());
            cancel.cancel(filament_exact::CancelCause::Requested);
            let repeated = recording_clock_within(
                Some(&value),
                filament_checked::construct::checked_deadline(0, 1),
                &mut charge,
            )
            .unwrap_err();
            assert_eq!(
                repeated.native_prefix(),
                Some(actual),
                "the paid owner keeps its first original denial before later cancellation"
            );
        }
    }
}

/// One qualified subject has one window; unkeyed events still denote distinct
/// observations. Ordinary identity admission has already refused contradictions.
#[implements("FR-895-AC-52", "FR-895-AC-62", "FSpec-FR-737-AC-14")]
fn recording_window_replayed(
    document: &RecordingDocument<'_>,
    position: usize,
    charge: &mut dyn FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<bool, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind::Work;
    let observation = &document.observations[position];
    charge_comparison(observation, None, charge)?;
    if lifecycle::replay_identity(observation).is_none() {
        return Ok(false);
    }
    let mut earlier = document.observations[..position].iter();
    loop {
        charge(Work, 1)?;
        let Some(previous) = earlier.next() else {
            break;
        };
        if previous.kind != observation.kind
            || previous.checked_node != observation.checked_node
            || previous.compensation_definition != observation.compensation_definition
        {
            continue;
        }
        charge_comparison(previous, Some(observation), charge)?;
        if lifecycle::replay(previous, observation) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The package evaluator's sample document of a record value: its field map,
/// each field in the one-key form `{family: value}` (FR-181). `None` for a value
/// that is not a record of scalar-family fields.
fn sample_document_text(typed: &serde_json::Value) -> Option<String> {
    let fields = typed.get("fields")?.as_array()?;
    let mut document = serde_json::Map::new();
    for field in fields {
        let name = field.get("name")?.as_str()?;
        let value = field.get("value")?;
        let family = value.get("type")?.as_str()?;
        let mut tagged = serde_json::Map::new();
        tagged.insert(family.to_owned(), value.get("value")?.clone());
        document.insert(name.to_owned(), serde_json::Value::Object(tagged));
    }
    let bytes = filament_canonical::to_vec(
        &serde_json::Value::Object(document),
        filament_canonical::Limits::new(1 << 24),
    )
    .ok()?;
    String::from_utf8(bytes).ok()
}
