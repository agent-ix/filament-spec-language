// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original recording evidence admission and retained native-reference facts.

use std::collections::BTreeMap;

use filament_exact::NodeKey;
use fsl_replay_base::outcome::counterexample::ProtocolWireStep;
use fsl_replay_base::outcome::recording_vocabulary::{
    ConformanceInstanceRecoveryOutput, ConformanceRecoveryOutcome, RecordingConformanceOutput,
};
use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixMember;
use ix_trace_rs::implements;
use serde_json::{Map, Value};

use super::super::native_prefix::{read_native_protocol_node_key, read_native_protocol_step_owned};
use super::{key_units, Observation, ObservationKind, RecordingRefusal};

/// Original admitted recording fields moved from the raw assessor, before wire output.
/// Closure and decided rows remain owned by the same RecordingAssessment.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmittedRecording {
    pub(super) original_indices: Option<Vec<usize>>,
    pub(super) original_count: usize,
    pub(super) join_tables: Option<super::JoinTables>,
    pub(super) input_bytes: usize,
    pub(super) recording_identity: Option<fsl_semantics::model::observation::DocumentRef>,
    pub(super) protocol: String,
    pub(super) execution_instance: Option<fsl_foundation::WorkflowInstanceKey>,
    pub(super) observations: Vec<Observation>,
    pub(super) local_order: BTreeMap<String, Vec<usize>>,
    pub(super) correlations: Vec<super::Correlation>,
    pub(super) lifecycle: Option<Value>,
}

impl AdmittedRecording {
    /// The actual local observation count of this admitted prefix owner.
    #[implements("FR-895-AC-61")]
    pub fn observation_count(&self) -> usize {
        self.observations.len()
    }
}

/// Opaque owned facts produced by the original recording operation before wire output.
/// This type has no public constructor and accepts no result JSON as evidence.
#[derive(Debug, Eq, PartialEq)]
pub struct RecordingNativeFacts {
    admitted: Option<AdmittedRecording>,
    original_count: usize,
    selected: Option<SelectedWorkflow>,
    authority: NativeAuthority,
    lifecycle: Option<PreparedLifecycle>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum SelectedWorkflow {
    Origin(fsl_foundation::WorkflowInstanceKey),
    OnEach(Option<super::RecordingWorkflowBindings>),
}

/// The native-join storage one assessment's prepared handles are charged.
const PREPARED_HANDLES_STORAGE: u128 = (std::mem::size_of::<super::RecordingAssessment>()
    + std::mem::size_of::<RecordingNativeFacts>()
    + 4 * std::mem::size_of::<usize>()) as u128;

#[derive(Clone, Debug, Eq, PartialEq)]
enum NativeAuthority {
    Incomplete {
        source: Option<NativeProtocolPrefixRefusal>,
    },
    EvidenceRefused(RecordingRefusal),
    OriginalStopped(NativeProtocolPrefixRefusal),
    OwnerRefused(RecordingRefusal),
    Complete {
        horizon: usize,
        summaries: std::sync::Arc<Vec<ConformanceInstanceRecoveryOutput>>,
        registrations: Vec<CoveredRegistration>,
    },
}

/// Owned provenance of actual covered native registrations; never caller facts.
#[derive(Clone, Debug, Eq, PartialEq)]
struct CoveredRegistration {
    definition: NodeKey,
    creation: usize,
    effect_observation: usize,
    activation_observation: Option<usize>,
    attempt_observations: Vec<usize>,
    captures: usize,
    live_threads: usize,
    status: fsl_eval::simulation::protocol::Status,
}

impl RecordingNativeFacts {
    pub(super) fn admitted_recording(&self) -> Option<&AdmittedRecording> {
        self.admitted.as_ref()
    }
    pub(super) fn original_observation_count(&self) -> usize {
        self.original_count
    }

    /// A precise post-admission evidence refusal, alongside the retained raw rows.
    pub fn evidence_refusal(&self) -> Option<&RecordingRefusal> {
        match &self.authority {
            NativeAuthority::EvidenceRefused(error) => Some(error),
            _ => None,
        }
    }

    /// Original native failure that prevented a covering prefix, without inventing an input fault.
    pub fn prefix_refusal(&self) -> Option<&NativeProtocolPrefixRefusal> {
        match &self.authority {
            NativeAuthority::Incomplete { source } => source.as_ref(),
            NativeAuthority::EvidenceRefused(error) => error.native_prefix(),
            NativeAuthority::OriginalStopped(error) => Some(error),
            NativeAuthority::OwnerRefused(error) => error.native_prefix(),
            NativeAuthority::Complete { .. } => None,
        }
    }

    /// The original refusal classified as stopped.
    pub fn stopped(&self) -> Option<&NativeProtocolPrefixRefusal> {
        match &self.authority {
            NativeAuthority::OriginalStopped(error) => Some(error),
            _ => None,
        }
    }
    /// The owner refusal that stopped recording preparation, if one did.
    pub fn owner_refusal(&self) -> Option<&RecordingRefusal> {
        match &self.authority {
            NativeAuthority::OwnerRefused(error) => Some(error),
            _ => None,
        }
    }

    /// Share the original funded supplement without copying instance keys or rows.
    pub fn instance_recovery_handle(
        &self,
    ) -> Option<&std::sync::Arc<Vec<ConformanceInstanceRecoveryOutput>>> {
        match &self.authority {
            NativeAuthority::Complete { summaries, .. } => Some(summaries),
            _ => None,
        }
    }

    /// Only complete native coverage makes final owner summaries publishable.
    pub fn instance_recovery(&self) -> Option<&[ConformanceInstanceRecoveryOutput]> {
        match &self.authority {
            NativeAuthority::Complete { summaries, .. } => Some(summaries.as_slice()),
            _ => None,
        }
    }
}

/// Verify the recording facade and native system borrow the exact original declaration owner.
pub(super) fn same_original_scope<M: fsl_eval::simulation::protocol::MemoryModel>(
    input: &super::CheckedPackage<'_, '_>,
    protocol: &str,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
) -> bool {
    let actual = system.model().input();
    if system.protocol_name() != protocol {
        return false;
    }
    match input {
        super::CheckedPackage::Source(source) => {
            actual
                .reference_source_owner()
                .is_some_and(|owner| std::ptr::eq(*source, owner))
                && source
                    .checked()
                    .protocol(protocol)
                    .is_some_and(|selected| std::ptr::eq(selected, system.protocol()))
        }
        input @ (super::CheckedPackage::Package(_) | super::CheckedPackage::PackageBorrowed(_)) => {
            let Some(input) = input.package_input() else {
                return false;
            };
            match (
                input.package_owner(),
                actual.package_owner(),
                input.admitted_package(),
                actual.admitted_package(),
            ) {
                (Some(expected), Some(actual), Some(expected_package), Some(actual_package)) => {
                    std::ptr::eq(expected, actual) && std::ptr::eq(expected_package, actual_package)
                }
                _ => false,
            }
        }
    }
}

const MAX_SELECTOR: u64 = (1_u64 << 53) - 1;

#[derive(Clone, Debug)]
pub(super) struct PreparedLifecycle {
    pub initial_state: usize,
    pub steps: Vec<ProtocolWireStep>,
    initial_pointer: String,
    step_fact_pointers: Vec<String>,
    post_state_pointers: Vec<String>,
    /// Full original indices; no prefix slicing rewrites this correspondence.
    pub by_observation: Vec<Option<usize>>,
    pub binding_positions: Vec<Option<usize>>,
    evidence: EvidenceIndex,
}

impl PartialEq for PreparedLifecycle {
    #[implements("FR-217-AC-12")]
    fn eq(&self, other: &Self) -> bool {
        self.initial_state == other.initial_state
            && self.by_observation == other.by_observation
            && self.binding_positions == other.binding_positions
            && self.evidence == other.evidence
            && self.steps.len() == other.steps.len()
            && self.steps.iter().zip(&other.steps).all(|(a, b)| {
                a.pointer() == b.pointer()
                    && a.transition() == b.transition()
                    && a.send_record() == b.send_record()
                    && a.recovery_summary() == b.recovery_summary()
                    && a.post_state() == b.post_state()
            })
    }
}
impl Eq for PreparedLifecycle {}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct EvidenceIndex(Vec<(usize, Evidence)>);
impl EvidenceIndex {
    fn get(&self, index: &usize) -> Option<&Evidence> {
        self.0
            .iter()
            .find(|(position, _)| position == index)
            .map(|(_, value)| value)
    }
    fn iter(&self) -> impl Iterator<Item = (&usize, &Evidence)> {
        self.0.iter().map(|(index, value)| (index, value))
    }
    fn len(&self) -> usize {
        self.0.len()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Evidence {
    Activation {
        definition: NodeKey,
        definition_index: Option<usize>,
        trigger: usize,
        checkpoint: usize,
    },
    Recovery {
        definition: NodeKey,
        checkpoint: usize,
    },
}

impl Evidence {
    pub(super) fn definition(&self) -> &NodeKey {
        match self {
            Self::Activation { definition, .. } | Self::Recovery { definition, .. } => definition,
        }
    }
    pub(super) fn checkpoint(&self) -> usize {
        match self {
            Self::Activation { checkpoint, .. } | Self::Recovery { checkpoint, .. } => *checkpoint,
        }
    }
}

fn fail(cause: &'static str, pointer: impl Into<String>) -> RecordingRefusal {
    RecordingRefusal::lifecycle_evidence(cause, pointer.into())
}

fn token(value: &str) -> String {
    value.replace('~', "~0").replace('/', "~1")
}

pub(super) fn replay_identity(observation: &Observation) -> Option<(&'static str, &Value)> {
    let key = match observation.kind {
        ObservationKind::Send => "message",
        ObservationKind::Receive => "delivery",
        ObservationKind::Attempt => "attempt",
        ObservationKind::Effect => "business_effect",
        ObservationKind::CompensationAttempt => "compensation_attempt",
        ObservationKind::Activate | ObservationKind::Recovery => "registration",
        _ => return None,
    };
    observation.keys.get(key).map(|value| (key, value))
}

/// Equal complete-key facts alone nominate replay; the native match still proves its action.
#[implements("FSpec-FR-737-AC-14")]
pub(super) fn replay(left: &Observation, right: &Observation) -> bool {
    left.kind == right.kind
        && left.instance == right.instance
        && left.compensation_definition == right.compensation_definition
        && (!matches!(
            left.kind,
            ObservationKind::CompensationAttempt
                | ObservationKind::Activate
                | ObservationKind::Recovery
        ) || left.keys.get("registration") == right.keys.get("registration"))
        && replay_identity(left).is_some_and(|identity| replay_identity(right) == Some(identity))
        && binding_difference(left, right).is_none()
}

#[implements("FSpec-FR-737-AC-7")]
fn atomic_candidate(
    left: usize,
    right: usize,
    left_kind: ObservationKind,
    right_kind: ObservationKind,
    prepared: &PreparedLifecycle,
) -> bool {
    if left_kind == right_kind {
        if left_kind != ObservationKind::Activate {
            return false;
        }
        let (
            Some(Evidence::Activation {
                definition_index: Some(a),
                trigger: ta,
                checkpoint: ca,
                ..
            }),
            Some(Evidence::Activation {
                definition_index: Some(b),
                trigger: tb,
                checkpoint: cb,
                ..
            }),
        ) = (prepared.evidence.get(&left), prepared.evidence.get(&right))
        else {
            return false;
        };
        return a != b
            && ta == tb
            && ca == cb
            && prepared.by_observation[left].is_some()
            && prepared.by_observation[left] == prepared.by_observation[right]
            && prepared.by_observation[left] == prepared.by_observation[*ta];
    }
    prepared.evidence.iter().any(|(activation, annotation)| {
        let Evidence::Activation { trigger, .. } = annotation else {
            return false;
        };
        let Some(step) = prepared.by_observation[*activation] else {
            return false;
        };
        if prepared.by_observation[*trigger] != Some(step)
            || prepared.by_observation[left] != Some(step)
            || prepared.by_observation[right] != Some(step)
        {
            return false;
        }
        // Nominate the genuine three-role fold, including its effect/trigger edge.
        // The original callback must still prove the effect and activation delta.
        let role = |index, kind| {
            index == *activation || index == *trigger || kind == ObservationKind::Effect
        };
        role(left, left_kind)
            && role(right, right_kind)
            && (left == *activation
                || right == *activation
                || left == *trigger
                || right == *trigger)
    })
}

/// The binding entry of the first duplicate, in supplied binding order, of
/// the observations bound to `step`: its second entry.
#[implements("FSpec-FR-737-AC-17", "FR-895-AC-56")]
fn first_duplicate_entry<E>(
    prepared: &PreparedLifecycle,
    step: usize,
    admit_work: impl FnOnce(u128) -> Result<(), E>,
) -> Result<Option<usize>, E> {
    admit_work(prepared.by_observation.len() as u128 + 1)?;
    let mut first = None;
    let mut second = None;
    for position in prepared
        .by_observation
        .iter()
        .zip(&prepared.binding_positions)
        .filter_map(|(bound, entry)| entry.filter(|_| *bound == Some(step)))
    {
        if first.is_none_or(|minimum| position < minimum) {
            second = first.replace(position);
        } else if second.is_none_or(|next| position < next) {
            second = Some(position);
        }
    }
    Ok(second)
}

/// Preserve each raw causal edge; equal-step contraction is only a candidate until native roles prove it.
#[implements("FSpec-FR-737-AC-17", "FR-895-AC-56")]
pub(super) fn preserve_causality(
    document: &AdmittedRecording,
    original_indices: &[usize],
    prepared: &PreparedLifecycle,
    charge: &mut MetadataCharge<'_>,
) -> Result<(), RecordingRefusal> {
    let mut compare = |from: usize, to: usize| {
        let Some(left) = document.observations.get(from) else {
            return Ok(());
        };
        let Some(right) = document.observations.get(to) else {
            return Ok(());
        };
        super::charge_comparison(left, Some(right), charge)?;
        let original_left = original_indices[from];
        let original_right = original_indices[to];
        let (Some(a), Some(b)) = (
            prepared.by_observation[original_left],
            prepared.by_observation[original_right],
        ) else {
            return Ok(());
        };
        if a > b
            || (a == b
                && !replay(left, right)
                && !atomic_candidate(
                    original_left,
                    original_right,
                    left.kind,
                    right.kind,
                    prepared,
                ))
        {
            let entry = |original: usize| {
                prepared.binding_positions[original].ok_or_else(|| {
                    RecordingRefusal::fault(
                        "recording-lifecycle-binding",
                        "a bound observation lost its original pair",
                    )
                })
            };
            // A reversed edge names the later observation's binding; two
            // observations of one step name the later supplied binding entry,
            // whatever the observations' order. For a `recommend` step it is
            // the first duplicate among all its entries, in supplied binding
            // order (FSpec FR-737-AC-17).
            let position = if a == b && left.kind == ObservationKind::Recommend {
                first_duplicate_entry(prepared, a, |units| charge(ChargeKind::Work, units))?
                    .ok_or_else(|| {
                        RecordingRefusal::fault(
                            "recording-lifecycle-binding",
                            "a duplicate binding lost its entries",
                        )
                    })?
            } else if a == b {
                entry(original_left)?.max(entry(original_right)?)
            } else {
                entry(original_right)?
            };
            let pair = metadata_index("/lifecycle/bindings", position, charge)?;
            Err(fail(
                "invalid-value",
                metadata_member(&pair, "transition", charge)?,
            ))
        } else {
            Ok(())
        }
    };
    for order in document.local_order.values() {
        for pair in order.windows(2) {
            compare(pair[0], pair[1])?;
        }
    }
    for pair in &document.correlations {
        compare(pair.send, pair.receive)?;
    }
    // A complete replay identity denotes one physical action even if no raw
    // local-order edge connects its two admitted occurrences.
    for (right, observation) in document.observations.iter().enumerate() {
        for (left, previous) in document.observations[..right].iter().enumerate() {
            super::charge_comparison(previous, Some(observation), charge)?;
            if replay(previous, observation) {
                let a = prepared.by_observation[original_indices[left]];
                let b = prepared.by_observation[original_indices[right]];
                if a.is_some() && b.is_some() && a != b {
                    let position =
                        prepared.binding_positions[original_indices[right]].ok_or_else(|| {
                            RecordingRefusal::fault(
                                "recording-lifecycle-binding",
                                "a replay lost its original binding pair",
                            )
                        })?;
                    let pair = metadata_index("/lifecycle/bindings", position, charge)?;
                    return Err(fail(
                        "invalid-value",
                        metadata_member(&pair, "transition", charge)?,
                    ));
                }
            }
        }
    }
    Ok(())
}

/// First unequal admitted binding member in FR-737's declared diagnostic order.
#[implements("FSpec-FR-737-AC-14")]
pub(super) fn first_difference(left: &Observation, right: &Observation) -> Option<String> {
    binding_difference(left, right).map(|(member, key)| match key {
        Some(key) => format!("{member}/{}", token(key)),
        None => member.to_owned(),
    })
}

/// Borrow the exact first different member; equality never formats a diagnostic.
#[implements("FSpec-FR-737-AC-14")]
fn binding_difference<'a>(
    left: &'a Observation,
    right: &'a Observation,
) -> Option<(&'static str, Option<&'a str>)> {
    for (name, differs) in [
        ("kind", left.kind != right.kind),
        ("node", left.node != right.node),
        ("role", left.role != right.role),
        ("instance", left.instance != right.instance),
        ("role_instance", left.role_instance != right.role_instance),
    ] {
        if differs {
            return Some((name, None));
        }
    }
    if let Some(key) = left
        .keys
        .keys()
        .chain(right.keys.keys())
        .filter(|key| left.keys.get(*key) != right.keys.get(*key))
        .min()
    {
        return Some(("keys", Some(key)));
    }
    for (name, differs) in [
        ("record", left.record != right.record),
        ("outcome", left.outcome != right.outcome),
    ] {
        if differs {
            return Some((name, None));
        }
    }
    if let Some(key) = left
        .clocks
        .keys()
        .chain(right.clocks.keys())
        .filter(|key| left.clocks.get(*key) != right.clocks.get(*key))
        .min()
    {
        return Some(("clocks", Some(key)));
    }
    match (&left.occurrence, &right.occurrence) {
        (Some(a), Some(b)) if a.path != b.path => return Some(("occurrence/path", None)),
        (Some(a), Some(b)) if a.ordinal != b.ordinal => {
            return Some(("occurrence/ordinal", None));
        }
        (None, Some(_)) | (Some(_), None) => return Some(("occurrence", None)),
        _ => {}
    }
    if left.kind == ObservationKind::CompensationAttempt
        && right.kind == ObservationKind::CompensationAttempt
        && left.compensation_definition.is_some()
        && left.compensation_definition == right.compensation_definition
    {
        return None;
    }
    if left.evidence != right.evidence {
        match (
            left.evidence.as_ref().map(|evidence| &evidence.value),
            right.evidence.as_ref().map(|evidence| &evidence.value),
        ) {
            (Some(Value::Object(a)), Some(Value::Object(b))) => {
                for field in ["definition", "trigger", "checkpoint"] {
                    if a.get(field) != b.get(field) {
                        return Some(("evidence", Some(field)));
                    }
                }
                if let Some(key) = a
                    .keys()
                    .chain(b.keys())
                    .filter(|key| a.get(*key) != b.get(*key))
                    .min()
                {
                    return Some(("evidence", Some(key)));
                }
            }
            _ => return Some(("evidence", None)),
        }
    }
    None
}

/// Shape-valid selections do not supply workflow-start or lifecycle coverage.
/// Missing entries await authority; contradictory supplied entries have typed blame.
#[implements("FSpec-FR-520-AC-23", "FSpec-FR-737-AC-11", "FSpec-FR-737-AC-16")]
pub(super) fn admit_carrier_with(
    document: &AdmittedRecording,
    original_indices: &[usize],
    original_count: usize,
    selected: Option<&super::RecordingWorkflowBindings>,
    lifecycle: Option<&PreparedLifecycle>,
    charge: &mut MetadataCharge<'_>,
) -> Result<bool, RecordingRefusal> {
    let Some(selected) = selected else {
        return Ok(false);
    };
    let invalid = |entry: usize, members: &[&str], charge: &mut MetadataCharge<'_>| {
        let mut pointer = metadata_index("/workflow_bindings/entries", entry, charge)?;
        for member in members {
            pointer = metadata_member(&pointer, member, charge)?;
        }
        let mut refusal = RecordingRefusal::lifecycle_evidence("invalid-value", pointer);
        refusal.kind = super::RefusalKind::LifecycleSelection;
        Ok::<_, RecordingRefusal>(refusal)
    };
    for (entry, binding) in selected.entries().iter().enumerate() {
        charge(ChargeKind::Work, entry as u128 + 1)?;
        if binding.observation() >= original_count
            || selected.entries()[..entry]
                .iter()
                .any(|previous| previous.observation() == binding.observation())
        {
            return Err(invalid(entry, &["observation"], charge)?);
        }
    }
    let mut complete = selected.entries().len() == original_count;
    for (observation, original) in document.observations.iter().zip(original_indices) {
        charge(ChargeKind::Work, selected.entries().len() as u128 + 1)?;
        let Some((entry, binding)) = selected
            .entries()
            .iter()
            .enumerate()
            .find(|(_, binding)| binding.observation() == *original)
        else {
            complete = false;
            continue;
        };
        let supplied = observation.instance.as_ref();
        charge(
            ChargeKind::Work,
            (binding.instance().authority().len()
                + binding.instance().identity().len()
                + selected.authority().as_str().len()
                + supplied.map_or(0, |key| key.authority().len() + key.identity().len()))
                as u128
                + 1,
        )?;
        if binding.instance().authority() != selected.authority().as_str() {
            return Err(invalid(entry, &["instance", "authority"], charge)?);
        }
        if supplied.is_some_and(|key| key != binding.instance()) {
            return Err(invalid(entry, &["instance"], charge)?);
        }
        // A missing observation key withholds authority, but the supplied
        // selection must still agree with the prefix.
        complete &= supplied.is_some();
        let Some(lifecycle) = lifecycle else {
            complete = false;
            continue;
        };
        if binding.activation() >= lifecycle.steps.len() {
            return Err(invalid(entry, &["activation"], charge)?);
        }
    }
    Ok(complete)
}

#[cfg(test)]
fn admit_carrier(
    document: &AdmittedRecording,
    indices: &[usize],
    count: usize,
    selected: Option<&super::RecordingWorkflowBindings>,
    lifecycle: Option<&PreparedLifecycle>,
) -> Result<bool, RecordingRefusal> {
    // Structural-only tests never construct native authority.
    admit_carrier_with(
        document,
        indices,
        count,
        selected,
        lifecycle,
        &mut |_, _| Ok(()),
    )
}


use filament_contract_model::NativeJoinChargeKind as ChargeKind;
type MetadataCharge<'a> = dyn FnMut(ChargeKind, u128) -> Result<(), RecordingRefusal> + 'a;

#[implements("FR-895-AC-58")]
pub(super) fn metadata_text(
    value: &str,
    charge: &mut MetadataCharge<'_>,
) -> Result<String, RecordingRefusal> {
    charge(ChargeKind::Work, value.len() as u128 + 1)?;
    charge(ChargeKind::Storage, value.len() as u128)?;
    let mut result = String::new();
    result.try_reserve_exact(value.len()).map_err(|_| {
        RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: value.len(),
                },
            ),
        ))
    })?;
    result.push_str(value);
    Ok(result)
}
fn metadata_member(
    base: &str,
    member: &str,
    charge: &mut MetadataCharge<'_>,
) -> Result<String, RecordingRefusal> {
    charge(ChargeKind::Work, member.len() as u128 + 1)?;
    let escapes = member
        .bytes()
        .filter(|byte| matches!(byte, b'~' | b'/'))
        .count();
    let length = base
        .len()
        .checked_add(1)
        .and_then(|length| length.checked_add(member.len()))
        .and_then(|length| length.checked_add(escapes))
        .ok_or_else(|| {
            RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            ))
        })?;
    charge(ChargeKind::Storage, length as u128)?;
    let mut result = String::new();
    result.try_reserve_exact(length).map_err(|_| {
        RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: length },
            ),
        ))
    })?;
    result.push_str(base);
    result.push('/');
    for ch in member.chars() {
        match ch {
            '~' => result.push_str("~0"),
            '/' => result.push_str("~1"),
            ch => result.push(ch),
        }
    }
    Ok(result)
}
fn metadata_index(
    base: &str,
    index: usize,
    charge: &mut MetadataCharge<'_>,
) -> Result<String, RecordingRefusal> {
    use std::fmt::Write;
    // Reserve the real maximum index text capacity before std's stack formatter.
    let length = base.len().checked_add(21).ok_or_else(|| {
        RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
        ))
    })?;
    charge(ChargeKind::Work, length as u128)?;
    charge(ChargeKind::Storage, length as u128)?;
    let mut result = String::new();
    result.try_reserve_exact(length).map_err(|_| {
        RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: length },
            ),
        ))
    })?;
    write!(&mut result, "{base}/{index}")
        .map_err(|_| RecordingRefusal::fault("recording-pointer", "admitted String writer"))?;
    Ok(result)
}
fn metadata_failure(
    cause: &'static str,
    pointer: &str,
    charge: &mut MetadataCharge<'_>,
) -> Result<RecordingRefusal, RecordingRefusal> {
    Ok(RecordingRefusal::lifecycle_evidence(
        cause,
        metadata_text(pointer, charge)?,
    ))
}
fn metadata_closed<'a>(
    value: &'a Value,
    fields: &[&str],
    pointer: &str,
    charge: &mut MetadataCharge<'_>,
) -> Result<&'a Map<String, Value>, RecordingRefusal> {
    charge(ChargeKind::Work, 1)?;
    let Some(map) = value.as_object() else {
        return Err(metadata_failure("invalid-value", pointer, charge)?);
    };
    let height = usize::BITS - map.len().leading_zeros();
    for field in fields {
        charge(
            ChargeKind::Work,
            ((field.len() + 1) as u128) * (2 * height as u128 + 1),
        )?;
        if !map.contains_key(*field) {
            return Err(RecordingRefusal::lifecycle_evidence(
                "missing-member",
                metadata_member(pointer, field, charge)?,
            ));
        }
    }
    let mut keys = map.keys();
    loop {
        charge(ChargeKind::Work, 1)?;
        let Some(key) = keys.next() else {
            break;
        };
        charge(
            ChargeKind::Work,
            fields
                .iter()
                .map(|field| key.len().min(field.len()) as u128 + 1)
                .sum(),
        )?;
        if !fields.contains(&key.as_str()) {
            return Err(RecordingRefusal::lifecycle_evidence(
                "unknown-member",
                metadata_member(pointer, key, charge)?,
            ));
        }
    }
    Ok(map)
}
fn metadata_selector(
    value: &Value,
    pointer: &str,
    charge: &mut MetadataCharge<'_>,
) -> Result<usize, RecordingRefusal> {
    charge(ChargeKind::Work, 1)?;
    match value
        .as_u64()
        .filter(|value| *value <= MAX_SELECTOR)
        .and_then(|value| usize::try_from(value).ok())
    {
        Some(value) => Ok(value),
        None => Err(metadata_failure("invalid-value", pointer, charge)?),
    }
}
pub(super) fn metadata_reserve<T>(
    values: &mut Vec<T>,
    extra: usize,
    charge: &mut MetadataCharge<'_>,
) -> Result<(), RecordingRefusal> {
    charge(ChargeKind::Work, 1)?;
    let needed = values.len().checked_add(extra).ok_or_else(|| {
        RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
        ))
    })?;
    if needed > values.capacity() {
        let capacity = values
            .capacity()
            .checked_mul(2)
            .map(|capacity| capacity.max(needed))
            .ok_or_else(|| {
                RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                ))
            })?;
        let bytes = capacity
            .checked_mul(std::mem::size_of::<T>())
            .ok_or_else(|| {
                RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                ))
            })?;
        charge(ChargeKind::Storage, bytes as u128)?;
        values
            .try_reserve_exact(capacity - values.len())
            .map_err(|_| {
                RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: bytes },
                    ),
                ))
            })?;
    }
    Ok(())
}

/// Raw declaration identity is admitted before any row or native evidence phase.
#[implements(
    "FSpec-FR-737-AC-13",
    "FSpec-FR-737-AC-14",
    "FR-895-AC-62",
    "FR-895-AC-63"
)]
pub(super) fn admit_definitions(
    protocol: &super::CheckedProtocol<'_>,
    document: &mut super::RecordingDocument<'_>,
    original_indices: Option<&[usize]>,
    charge: &mut MetadataCharge<'_>,
    reader: &mut dyn FnMut(&super::ObservationEvidence) -> Result<NodeKey, RecordingRefusal>,
) -> Result<(), RecordingRefusal> {
    let mut observations = document.observations.iter_mut().enumerate();
    loop {
        charge(ChargeKind::Work, 1)?;
        let Some((position, observation)) = observations.next() else {
            break;
        };
        let original = original_indices.map_or(position, |indices| indices[position]);
        let kind = observation.kind;
        let fields: &[&str] = match kind {
            ObservationKind::CompensationAttempt => &["definition"],
            ObservationKind::Activate => &["definition", "trigger", "checkpoint"],
            ObservationKind::Recovery => &["definition", "checkpoint"],
            _ if observation.evidence.is_none() => continue,
            _ => {
                let base = metadata_index("/observations", original, charge)?;
                return Err(ordinary_failure(
                    "invalid-value",
                    metadata_member(&base, "evidence", charge)?,
                    original,
                ));
            }
        };
        let mut candidates = 0usize;
        let mut unique = None;
        let mut templates = protocol.obligations.compensations.iter().enumerate();
        loop {
            charge(ChargeKind::Work, 1)?;
            let Some((index, template)) = templates.next() else {
                break;
            };
            if observation.checked_node == Some(template.effect()) {
                candidates += 1;
                unique = Some(index);
            }
        }
        let Some(raw) = observation.evidence.as_ref() else {
            if kind == ObservationKind::CompensationAttempt && candidates == 1 {
                observation.compensation_definition = unique;
                continue;
            }
            let base = metadata_index("/observations", original, charge)?;
            let member = if kind == ObservationKind::CompensationAttempt && candidates == 0 {
                "node"
            } else {
                "evidence"
            };
            let cause = if member == "node" {
                "invalid-value"
            } else {
                "missing-member"
            };
            return Err(ordinary_failure(
                cause,
                metadata_member(&base, member, charge)?,
                original,
            ));
        };
        let base = metadata_index("/observations", original, charge)?;
        let evidence_pointer = metadata_member(&base, "evidence", charge)?;
        let object =
            metadata_closed(raw, fields, &evidence_pointer, charge).map_err(|mut error| {
                if error.is_lifecycle_evidence() {
                    error.kind = super::RefusalKind::Recording;
                    if error.cause == "unknown-member" {
                        error.cause = "invalid-value";
                    }
                }
                error.position = Some(original);
                error
            })?;
        if kind != ObservationKind::CompensationAttempt {
            for member in if kind == ObservationKind::Activate {
                &["trigger", "checkpoint"][..]
            } else {
                &["checkpoint"][..]
            } {
                let pointer = metadata_member(&evidence_pointer, member, charge)?;
                metadata_selector(&object[*member], &pointer, charge).map_err(|mut error| {
                    if error.is_lifecycle_evidence() {
                        error.kind = super::RefusalKind::Recording;
                    }
                    error.position = Some(original);
                    error
                })?;
            }
        }
        let definition_pointer = metadata_member(&evidence_pointer, "definition", charge)?;
        let key = reader(raw).map_err(|mut error| {
            error.position = Some(original);
            error
        });
        let key = match key {
            Ok(key) => key,
            Err(mut error) => {
                use fsl_foundation::node_wire::NodeWireError as N;
                let category = match error.native_prefix() {
                    Some(NativeProtocolPrefixRefusal::NodeWire(N::Shape)) => Some(None),
                    Some(NativeProtocolPrefixRefusal::NodeWire(
                        N::Package | N::Key(filament_exact::InvalidNodeKey::EmptyPackage),
                    )) => Some(Some("package")),
                    Some(NativeProtocolPrefixRefusal::NodeWire(
                        N::Path | N::Key(filament_exact::InvalidNodeKey::EmptyPath),
                    )) => Some(Some("path")),
                    Some(NativeProtocolPrefixRefusal::NodeWire(
                        N::Ordinal | N::Key(filament_exact::InvalidNodeKey::OrdinalOutOfRange),
                    )) => Some(Some("ordinal")),
                    _ => None,
                };
                if let Some(category) = category {
                    error.kind = super::RefusalKind::Recording;
                    error.pointer = Some(match category {
                        Some(member) => metadata_member(&definition_pointer, member, charge)?,
                        None => definition_pointer,
                    });
                } else {
                    // This pointer was funded before the original codec could deny.
                    // Resource/cancel/poison/allocator classification and source stay intact.
                    error.pointer = Some(definition_pointer);
                }
                return Err(error);
            }
        };
        let mut resolved = None;
        let mut definitions = protocol.order_keys.compensation_subjects().iter();
        loop {
            charge(ChargeKind::Work, 1)?;
            let Some((index, declared)) = definitions.next() else {
                break;
            };
            if same_definition(declared, &key, charge)? {
                resolved = Some(*index);
                break;
            }
        }
        let Some(index) = resolved.filter(|index| {
            protocol
                .obligations
                .compensations
                .get(*index)
                .is_some_and(|template| observation.checked_node == Some(template.effect()))
        }) else {
            return Err(ordinary_failure(
                "invalid-value",
                definition_pointer,
                original,
            ));
        };
        observation.compensation_definition = Some(index);
    }
    Ok(())
}

fn ordinary_failure(cause: &'static str, pointer: String, original: usize) -> RecordingRefusal {
    RecordingRefusal::new(cause, String::new(), Some(original)).at_recording(pointer)
}

/// Whether `node` is a `recommend` step of another role than the step at
/// `position`, with no correlated message from that role to the step's role
/// in the step's instance. Such a step changes no state and sends no message
/// (FSpec FR-822), so no recording can order it against the step; it is no
/// enabledness predecessor. Lifecycle matching still requires its occurrence.
/// A message counts only under the causal-edge rule
/// ([`super::correlation_matches`]); a pair in another instance does not.
#[implements("FR-895-AC-70")]
pub(super) fn unordered_recommendation(
    protocol: &super::CheckedProtocol<'_>,
    document: &super::RecordingDocument<'_>,
    position: usize,
    node: filament_checked::model::protocol::ProtocolNodeId,
) -> bool {
    let Some(recommending) = protocol.recommendations.get(&node) else {
        return false;
    };
    let step = &document.observations[position];
    recommending != &step.role
        && !document.correlations.iter().any(|pair| {
            let (send, receive) = (
                &document.observations[pair.send],
                &document.observations[pair.receive],
            );
            send.role == *recommending
                && receive.role == step.role
                && receive.instance == step.instance
                && super::correlation_matches(protocol, send, receive)
        })
}

/// The members a `recommend` observation may supply.
const RECOMMEND_MEMBERS: [&str; 6] = [
    "kind",
    "node",
    "role",
    "record",
    "instance",
    "role_instance",
];

/// The members a `recommend` observation must supply.
const RECOMMEND_REQUIRED: [&str; 3] = ["node", "role", "record"];

/// The closed member set of every `recommend` observation in the supplied
/// recording `raw`, read from the supplied member names before the typed
/// reader's defaults and `Option`s erase presence: a member outside the set,
/// whatever its value (`keys: {}`, `outcome: null`), refuses `unknown-member`
/// and an absent required member `missing-member`, at the member under its
/// original observation index `original(i)`.
#[implements("FSpec-FR-737-AC-16")]
pub(super) fn recommend_shape(
    raw: &serde_json::Value,
    original: impl Fn(usize) -> usize,
) -> Result<(), RecordingRefusal> {
    let observations = raw
        .get("observations")
        .and_then(serde_json::Value::as_array);
    for (position, observation) in observations.into_iter().flatten().enumerate() {
        let Some(members) = observation.as_object() else {
            continue;
        };
        if members.get("kind").and_then(serde_json::Value::as_str) != Some("recommend") {
            continue;
        }
        let original = original(position);
        let refuse = |cause: &'static str, member: &str| {
            Err(ordinary_failure(
                cause,
                format!("/observations/{original}/{}", token(member)),
                original,
            ))
        };
        if let Some(member) = members
            .keys()
            .find(|member| !RECOMMEND_MEMBERS.contains(&member.as_str()))
        {
            return refuse("unknown-member", member);
        }
        if let Some(member) = RECOMMEND_REQUIRED
            .iter()
            .find(|member| !members.contains_key(**member))
        {
            return refuse("missing-member", member);
        }
    }
    Ok(())
}

/// A `recommend` observation whose `node` names no protocol node: refused
/// `invalid-value` at its `node`, like one that names a control other than a
/// `recommend`.
#[implements("FSpec-FR-737-AC-16")]
pub(super) fn unresolved_recommend_node(original: usize) -> RecordingRefusal {
    ordinary_failure(
        "invalid-value",
        format!("/observations/{original}/node"),
        original,
    )
}

/// A `recommend` observation's checked `recommend` control, refused at
/// ordinary admission. Its closed member set is [`recommend_shape`].
#[implements("FSpec-FR-737-AC-16")]
pub(super) fn admit_recommend(
    protocol: &super::CheckedProtocol<'_>,
    observation: &Observation,
    original: usize,
) -> Result<(), RecordingRefusal> {
    if !observation
        .checked_node
        .is_some_and(|node| protocol.recommendations.contains_key(&node))
    {
        return Err(unresolved_recommend_node(original));
    }
    Ok(())
}

/// The original Exact owner performs and funds its own structural traversal.
#[implements("FR-226-AC-13")]
pub(super) fn same_definition(
    left: &NodeKey,
    right: &NodeKey,
    charge: &mut MetadataCharge<'_>,
) -> Result<bool, RecordingRefusal> {
    left.compare_with_funding(right, &mut |request| match request {
        filament_exact::ValueFundingRequest::Work { units } => {
            charge(ChargeKind::Work, u128::from(units))
        }
        filament_exact::ValueFundingRequest::Reserve { bytes } => {
            charge(ChargeKind::Storage, bytes as u128)
        }
        filament_exact::ValueFundingRequest::InitializePayload {
            retention,
            initialized_bytes,
        } => match retention {
            filament_exact::ValueRetention::Temporary => {
                charge(ChargeKind::Work, initialized_bytes as u128)
            }
            filament_exact::ValueRetention::Kept => {
                charge(ChargeKind::Storage, initialized_bytes as u128)
            }
        },
        filament_exact::ValueFundingRequest::InitializeInteger {
            previous_limbs32,
            initialized_limbs32,
        } => {
            let before = (previous_limbs32 as u128).div_ceil(2) * 8;
            let after = (previous_limbs32 as u128 + initialized_limbs32 as u128).div_ceil(2) * 8;
            charge(ChargeKind::Storage, after - before)
        }
    })
    .map(|order| order.is_eq())
    .map_err(|error| match error {
        filament_exact::ValueFundingError::Policy(error) => error,
        filament_exact::ValueFundingError::Allocation { requested } => {
            RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                ),
            ))
        }
        filament_exact::ValueFundingError::Capacity { .. } => {
            RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            ))
        }
    })
}

fn evidence_with(
    observation: &Observation,
    original: usize,
    count: usize,
    charge: &mut MetadataCharge<'_>,
    definition: &mut dyn FnMut(
        &super::ObservationEvidence,
        String,
    ) -> Result<NodeKey, RecordingRefusal>,
) -> Result<Option<Evidence>, RecordingRefusal> {
    if observation.kind == ObservationKind::CompensationAttempt {
        return Ok(None);
    }
    let pointer = metadata_member(
        &metadata_index("/observations", original, charge)?,
        "evidence",
        charge,
    )?;
    let fields = match observation.kind {
        ObservationKind::Activate => &["definition", "trigger", "checkpoint"][..],
        ObservationKind::Recovery => &["definition", "checkpoint"][..],
        _ => {
            return if observation.evidence.is_some() {
                Err(RecordingRefusal::lifecycle_evidence(
                    "invalid-value",
                    pointer,
                ))
            } else {
                Ok(None)
            };
        }
    };
    let Some(raw) = observation.evidence.as_ref() else {
        return Err(RecordingRefusal::lifecycle_evidence(
            "missing-member",
            pointer,
        ));
    };
    let value = metadata_closed(raw, fields, &pointer, charge)?;
    let identity_pointer = metadata_member(&pointer, "definition", charge)?;
    let identity = definition(raw, identity_pointer)?;
    let checkpoint_pointer = metadata_member(&pointer, "checkpoint", charge)?;
    let checkpoint = metadata_selector(&value["checkpoint"], &checkpoint_pointer, charge)?;
    Ok(Some(if observation.kind == ObservationKind::Activate {
        let trigger_pointer = metadata_member(&pointer, "trigger", charge)?;
        let trigger = metadata_selector(&value["trigger"], &trigger_pointer, charge)?;
        if trigger >= count {
            return Err(RecordingRefusal::lifecycle_evidence(
                "invalid-value",
                trigger_pointer,
            ));
        }
        Evidence::Activation {
            definition: identity,
            definition_index: observation.compensation_definition,
            trigger,
            checkpoint,
        }
    } else {
        Evidence::Recovery {
            definition: identity,
            checkpoint,
        }
    }))
}

#[implements("FR-217-AC-12")]
fn prepare_with(
    document: &mut AdmittedRecording,
    original_indices: &[usize],
    original_count: usize,
    charge: &mut MetadataCharge<'_>,
    definition: &mut dyn FnMut(
        &super::ObservationEvidence,
        String,
    ) -> Result<NodeKey, RecordingRefusal>,
    step_reader: &mut dyn FnMut(Value, String) -> Result<ProtocolWireStep, RecordingRefusal>,
) -> Result<Option<PreparedLifecycle>, RecordingRefusal> {
    if original_indices.len() != document.observations.len() {
        return Err(RecordingRefusal::fault(
            "recording-original-indices",
            "prefix indices do not cover admitted observations",
        ));
    }
    for (position, index) in original_indices.iter().enumerate() {
        charge(ChargeKind::Work, position as u128 + 1)?;
        if *index >= original_count || original_indices[..position].contains(index) {
            return Err(RecordingRefusal::fault(
                "recording-original-indices",
                "prefix indices are not distinct original observations",
            ));
        }
    }
    let mut annotations = EvidenceIndex::default();
    for (observation, original) in document.observations.iter().zip(original_indices) {
        charge(ChargeKind::Work, 1)?;
        if let Some(value) =
            evidence_with(observation, *original, original_count, charge, definition)?
        {
            metadata_reserve(&mut annotations.0, 1, charge)?;
            annotations.0.push((*original, value));
        }
    }
    let Some(mut raw) = document.lifecycle.take() else {
        return Ok(None);
    };
    let value = metadata_closed(
        &raw,
        &["initial_state", "prefix", "bindings", "horizon"],
        "/lifecycle",
        charge,
    )?;
    let initial_state =
        metadata_selector(&value["initial_state"], "/lifecycle/initial_state", charge)?;
    let Some(prefix) = value["prefix"].as_array() else {
        return Err(metadata_failure(
            "invalid-value",
            "/lifecycle/prefix",
            charge,
        )?);
    };
    let prefix_len = prefix.len();
    let horizon = metadata_closed(
        &value["horizon"],
        &["observations", "checkpoint"],
        "/lifecycle/horizon",
        charge,
    )?;
    if metadata_selector(
        &horizon["observations"],
        "/lifecycle/horizon/observations",
        charge,
    )? != original_count
    {
        return Err(metadata_failure(
            "invalid-value",
            "/lifecycle/horizon/observations",
            charge,
        )?);
    }
    if metadata_selector(
        &horizon["checkpoint"],
        "/lifecycle/horizon/checkpoint",
        charge,
    )? != prefix_len
    {
        return Err(metadata_failure(
            "invalid-value",
            "/lifecycle/horizon/checkpoint",
            charge,
        )?);
    }
    let prefix = raw
        .as_object_mut()
        .and_then(|object| object.get_mut("prefix"))
        .and_then(Value::as_array_mut)
        .ok_or_else(|| {
            RecordingRefusal::fault("recording-lifecycle-prefix", "admitted prefix array")
        })?;
    let initial_pointer = metadata_text("/lifecycle/initial_state", charge)?;
    let mut step_fact_pointers = Vec::new();
    let mut post_state_pointers = Vec::new();
    metadata_reserve(&mut step_fact_pointers, prefix_len, charge)?;
    metadata_reserve(&mut post_state_pointers, prefix_len, charge)?;
    let mut steps = Vec::new();
    metadata_reserve(&mut steps, prefix_len, charge)?;
    for (index, value) in std::mem::take(prefix).into_iter().enumerate() {
        charge(ChargeKind::Work, 1)?;
        let pointer = metadata_index("/lifecycle/prefix", index, charge)?;
        let member = if value.get("recovery_summary").is_some() {
            "recovery_summary"
        } else {
            "send_record"
        };
        step_fact_pointers.push(metadata_member(&pointer, member, charge)?);
        post_state_pointers.push(metadata_member(&pointer, "post_state", charge)?);
        steps.push(step_reader(value, pointer)?);
    }
    let value = raw.as_object().ok_or_else(|| {
        RecordingRefusal::fault("recording-lifecycle", "admitted lifecycle object")
    })?;
    let Some(bindings) = value["bindings"].as_array() else {
        return Err(metadata_failure(
            "invalid-value",
            "/lifecycle/bindings",
            charge,
        )?);
    };
    let mut by_observation = Vec::new();
    let mut binding_positions = Vec::new();
    metadata_reserve(&mut by_observation, original_count, charge)?;
    metadata_reserve(&mut binding_positions, original_count, charge)?;
    by_observation.resize(original_count, None);
    binding_positions.resize(original_count, None);
    for (index, pair) in bindings.iter().enumerate() {
        charge(ChargeKind::Work, 1)?;
        let pointer = metadata_index("/lifecycle/bindings", index, charge)?;
        let pair = metadata_closed(pair, &["observation", "transition"], &pointer, charge)?;
        let observation_pointer = metadata_member(&pointer, "observation", charge)?;
        let observation = metadata_selector(&pair["observation"], &observation_pointer, charge)?;
        let transition_pointer = metadata_member(&pointer, "transition", charge)?;
        let transition = metadata_selector(&pair["transition"], &transition_pointer, charge)?;
        if observation >= original_count {
            return Err(RecordingRefusal::lifecycle_evidence(
                "invalid-value",
                observation_pointer,
            ));
        }
        if transition >= steps.len() || by_observation[observation].replace(transition).is_some() {
            return Err(RecordingRefusal::lifecycle_evidence(
                "invalid-value",
                transition_pointer,
            ));
        }
        binding_positions[observation] = Some(index);
    }
    for (original, annotation) in annotations.iter() {
        charge(ChargeKind::Work, 1)?;
        if let Some(transition) = by_observation[*original] {
            if annotation.checkpoint() != transition + 1 {
                let observation = metadata_index("/observations", *original, charge)?;
                let pointer = metadata_member(
                    &metadata_member(&observation, "evidence", charge)?,
                    "checkpoint",
                    charge,
                )?;
                return Err(RecordingRefusal::lifecycle_evidence(
                    "invalid-value",
                    pointer,
                ));
            }
            if let Evidence::Activation { trigger, .. } = annotation {
                if by_observation[*trigger].is_some_and(|causing| causing != transition) {
                    let observation = metadata_index("/observations", *original, charge)?;
                    let evidence = metadata_member(&observation, "evidence", charge)?;
                    return Err(RecordingRefusal::lifecycle_evidence(
                        "invalid-value",
                        metadata_member(&evidence, "trigger", charge)?,
                    ));
                }
            }
        }
    }
    Ok(Some(PreparedLifecycle {
        initial_state,
        steps,
        initial_pointer,
        step_fact_pointers,
        post_state_pointers,
        by_observation,
        binding_positions,
        evidence: annotations,
    }))
}

#[cfg(test)]
fn prepare_structural(
    document: &mut AdmittedRecording,
    indices: &[usize],
    count: usize,
) -> Result<Option<PreparedLifecycle>, RecordingRefusal> {
    prepare_with(
        document,
        indices,
        count,
        &mut |_, _| Ok(()),
        &mut |raw, pointer| {
            fsl_foundation::node_wire::node_key_from_json(&raw["definition"])
                .map_err(|_| fail("invalid-value", pointer))
        },
        &mut |value, pointer| {
            fsl_replay_base::outcome::counterexample::read_protocol_step_owned(value, pointer)
                .map_err(|source| {
                    RecordingRefusal::native_prefix_failure(NativeProtocolPrefixRefusal::StepWire(
                        source,
                    ))
                })
        },
    )
}

use crate::protocol_analysis::ProducerNativeProtocolPrefixView;
use fsl_eval::simulation::protocol::{
    MemoryModel, ProtocolSystem, RecordingRegistrationView, Status, StepKind,
};
use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal;

fn incomplete() -> NativeAuthority {
    NativeAuthority::Incomplete { source: None }
}

fn evidence_invalid_at<M: MemoryModel>(
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    base: &'static str,
    index: usize,
    member: &'static str,
) -> Result<NativeAuthority, NativeProtocolPrefixRefusal> {
    use std::fmt::Write;
    // This chosen capacity includes the maximum usize decimal representation.
    // Its exact allocation is admitted before either formatting or reserve.
    let capacity = base
        .len()
        .checked_add(22)
        .and_then(|n| n.checked_add(member.len()))
        .ok_or(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
        ))?;
    prefix.admit_work(capacity as u128)?;
    prefix.admit_owned_storage(capacity as u128)?;
    let mut pointer = String::new();
    pointer.try_reserve_exact(capacity).map_err(|_| {
        NativeProtocolPrefixRefusal::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: capacity,
            },
        ))
    })?;
    write!(&mut pointer, "{base}/{index}/{member}")
        .map_err(|_| NativeProtocolPrefixRefusal::Fault("admitted diagnostic String writer"))?;
    Ok(NativeAuthority::EvidenceRefused(fail(
        "invalid-value",
        pointer,
    )))
}

fn same_path<M: MemoryModel>(
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    a: &fsl_eval::simulation::protocol::ThreadPath,
    b: &fsl_eval::simulation::protocol::ThreadPath,
) -> Result<bool, NativeProtocolPrefixRefusal> {
    prefix.admit_work((a.steps.len() + b.steps.len()) as u128 + 1)?;
    let text = a
        .steps
        .iter()
        .chain(&b.steps)
        .map(|part| part.text_len() as u128)
        .sum::<u128>();
    prefix.admit_work(text)?;
    Ok(a == b)
}

/// These are coordinates inside one authentic checkpoint, not persistent occurrence IDs.
fn same_registration<M: MemoryModel>(
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    a: &RecordingRegistrationView<'_>,
    b: &RecordingRegistrationView<'_>,
) -> Result<bool, NativeProtocolPrefixRefusal> {
    prefix.admit_work(1)?;
    if a.template_index() != b.template_index() || a.ordinal() != b.ordinal() {
        return Ok(false);
    }
    same_path(prefix, a.thread(), b.thread())
}

fn snapshots<'p, M: MemoryModel>(
    system: &'p ProtocolSystem<'_, M>,
    prefix: &ProducerNativeProtocolPrefixView<'p, M>,
    checkpoint: usize,
    instance: u64,
) -> Result<Vec<RecordingRegistrationView<'p>>, NativeProtocolPrefixRefusal> {
    let mut result = Vec::new();
    let Some(state) = prefix.checkpoint(checkpoint) else {
        return Err(NativeProtocolPrefixRefusal::Fault(
            "admitted prefix checkpoint",
        ));
    };
    let Some(mut entries) = system.recording_registrations(state, instance) else {
        return Ok(result);
    };
    loop {
        prefix.admit_work(1)?;
        let Some(entry) = entries.next() else {
            break;
        };
        let entry = entry.map_err(|error| NativeProtocolPrefixRefusal::Expansion(error.into()))?;
        prefix.reserve_items(&mut result, 1)?;
        result.push(entry);
    }
    Ok(result)
}

fn active_threads<M: MemoryModel>(
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    registration: &RecordingRegistrationView<'_>,
) -> Result<usize, NativeProtocolPrefixRefusal> {
    let mut threads = registration.live_compensation_threads();
    // filter_map hides rejected entries. Its native Map upper bound is the
    // whole original compensating-table length, prepaid once before traversal.
    let Some(upper) = threads.size_hint().1 else {
        return Err(NativeProtocolPrefixRefusal::Fault(
            "native compensation traversal upper bound",
        ));
    };
    prefix.admit_work(upper as u128 + 1)?;
    let mut count = 0;
    for _ in threads.by_ref() {
        prefix.admit_work(1)?;
        count += 1;
    }
    Ok(count)
}

struct Generation<'p> {
    registration: RecordingRegistrationView<'p>,
    creation: usize,
    effect: usize,
    activation: Option<usize>,
    attempts: Vec<usize>,
    status: Status,
    registration_label: Option<usize>,
    captures: usize,
    live_threads: usize,
}

#[implements("FSpec-FR-737-AC-15")]
fn physical_kind(observation: ObservationKind, step: StepKind) -> bool {
    matches!(
        (observation, step),
        (ObservationKind::Attempt, StepKind::Attempt)
            | (
                ObservationKind::Event | ObservationKind::Effect | ObservationKind::Commit,
                StepKind::Event
            )
            | (ObservationKind::Send, StepKind::Send)
            | (ObservationKind::Receive, StepKind::Receive)
            | (
                ObservationKind::CompensationAttempt,
                StepKind::CAttempt | StepKind::CFail | StepKind::CTimeout
            )
            | (
                ObservationKind::Recovery,
                StepKind::CEnd | StepKind::CExpire
            )
            | (ObservationKind::Finish, StepKind::Finish)
            | (ObservationKind::Recommend, StepKind::Recommend)
    )
}

fn recovery_outcome(status: Status) -> Option<&'static str> {
    match status {
        Status::Recovered => Some("successful"),
        Status::Unrecovered => Some("failed"),
        Status::TimedOut => Some("timed-out"),
        _ => None,
    }
}

#[implements("FSpec-FR-737-AC-11")]
fn original_definition<'a, M: MemoryModel>(
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    protocol: &'a super::CheckedProtocol<'_>,
    index: usize,
) -> Result<&'a NodeKey, NativeProtocolPrefixRefusal> {
    let definitions = protocol.order_keys.compensation_subjects();
    prefix.admit_work(definitions.len() as u128 + 1)?;
    definitions
        .get(&index)
        .ok_or(NativeProtocolPrefixRefusal::Fault(
            "original checked template slot",
        ))
}

/// Private algorithm stage. The eventual private controller supplies only actual
/// original-node and sealed-record codec operations; no external facts enter.
#[implements(
    "FSpec-FR-737-AC-11",
    "FR-895-AC-54",
    "FR-895-AC-56",
    "FR-895-AC-5",
    "FR-990-AC-7",
    "FR-990-AC-8",
    "FSpec-FR-737-AC-15",
    "FSpec-FR-737-AC-17"
)]
fn inspect_origin<'p, M: MemoryModel>(
    system: &'p ProtocolSystem<'_, M>,
    prefix: &ProducerNativeProtocolPrefixView<'p, M>,
    protocol: &super::CheckedProtocol<'_>,
    document: &AdmittedRecording,
    closure: &super::RecordingClosure,
    (original_indices, original_count): (&[usize], usize),
    prepared: &PreparedLifecycle,
) -> Result<NativeAuthority, NativeProtocolPrefixRefusal> {
    if document.observations.len() != original_count || protocol.on_each {
        return Ok(incomplete());
    }
    let Some(external) = document.execution_instance.as_ref() else {
        return Err(NativeProtocolPrefixRefusal::Fault(
            "admitted origin workflow key",
        ));
    };
    let initial = prefix
        .checkpoint(0)
        .ok_or(NativeProtocolPrefixRefusal::Fault(
            "native initial checkpoint",
        ))?;
    let mut initial_instances = system.recording_instances(initial);
    prefix.admit_work(1)?;
    let Some(instance) = initial_instances.next() else {
        return Ok(incomplete());
    };
    prefix.admit_work(1)?;
    if initial_instances.next().is_some() {
        return Ok(incomplete());
    }

    if !snapshots(system, prefix, 0, instance)?.is_empty() {
        // This raw scope contains no earlier effect/capture authority.
        return Ok(incomplete());
    }

    // A structurally valid key from another declaration scope is an explicit
    // supplied identity contradiction, never a same-text template alias.
    for (original, evidence) in prepared.evidence.iter() {
        prefix.admit_work(1)?;
        let mut belongs = false;
        for index in 0..protocol.obligations.compensations.len() {
            prefix.admit_work(1)?;
            let definition = original_definition(prefix, protocol, index)?;
            let expected = prefix.node_key_json(definition)?;
            if prefix.wire_value_matches(evidence.definition(), &expected)? {
                belongs = true;
                break;
            }
        }
        if !belongs {
            return evidence_invalid_at(prefix, "/observations", *original, "evidence/definition");
        }
    }

    let mut admitted_records = Vec::new();
    prefix.reserve_items(&mut admitted_records, original_count)?;
    admitted_records.resize_with(original_count, || None);
    let mut covered = Vec::new();
    prefix.reserve_items(&mut covered, original_count)?;
    covered.resize(original_count, false);
    let mut by_step = Vec::<Vec<usize>>::new();
    prefix.reserve_items(&mut by_step, prefix.len())?;
    by_step.resize_with(prefix.len(), Vec::new);
    for (position, observation) in document.observations.iter().enumerate() {
        prefix.admit_work(1)?;
        if observation.kind == ObservationKind::Case {
            // A selected case is a checked control annotation, not a native
            // protocol transition. Raw assessment validates its node and guard;
            // the native prefix covers the concrete actions that follow it.
            covered[position] = true;
            continue;
        }
        let original = original_indices[position];
        let Some(step) = prepared.by_observation[original] else {
            if fanout_observation_reaches_join(
                prefix,
                protocol,
                document,
                closure,
                observation,
                Some(external),
            )? {
                covered[position] = true;
                continue;
            }
            return Ok(incomplete());
        };
        let transition = prefix
            .transition(step)
            .ok_or(NativeProtocolPrefixRefusal::Fault(
                "bound native transition",
            ))?;
        if observation.kind != ObservationKind::Activate
            && (!physical_kind(observation.kind, transition.kind())
                || !node_matches(system, prefix, protocol, step, instance, observation)?)
        {
            return evidence_invalid_at(
                prefix,
                "/lifecycle/bindings",
                prepared.binding_positions[original]
                    .ok_or(NativeProtocolPrefixRefusal::Fault("binding position"))?,
                "transition",
            );
        }
        if observation.kind == ObservationKind::Attempt
            && observation
                .outcome
                .as_deref()
                .is_some_and(|outcome| outcome != "successful")
        {
            return evidence_invalid_at(prefix, "/observations", original, "outcome");
        }
        if transition
            .thread()
            .is_none_or(|thread| thread.instance != instance)
        {
            return evidence_invalid_at(prefix, "/observations", original, "instance");
        }
        let (matches, admitted) = record_matches(system, prefix, protocol, step, observation)?;
        match matches {
            None => return Ok(incomplete()),
            Some(false) => return evidence_invalid_at(prefix, "/observations", original, "record"),
            Some(true) => admitted_records[position] = admitted,
        }
        if observation.kind == ObservationKind::Effect {
            let Some(effect) = transition.business_effect() else {
                return evidence_invalid_at(prefix, "/observations", original, "occurrence");
            };
            let occurrence =
                observation
                    .occurrence
                    .as_ref()
                    .ok_or(NativeProtocolPrefixRefusal::Fault(
                        "admitted effect occurrence",
                    ))?;
            if effect.ordinal() != occurrence.ordinal {
                return evidence_invalid_at(
                    prefix,
                    "/observations",
                    original,
                    "occurrence/ordinal",
                );
            }
            if prefix.business_effect_path_matches(step, &occurrence.path)? != Some(true) {
                return evidence_invalid_at(prefix, "/observations", original, "occurrence/path");
            }
        }
        if observation.kind == ObservationKind::CompensationAttempt
            && observation.outcome.as_deref() != transition.compensation_outcome()
        {
            return evidence_invalid_at(prefix, "/observations", original, "outcome");
        }
        if !matches!(
            observation.kind,
            ObservationKind::Activate | ObservationKind::Recovery
        ) {
            covered[position] = true;
        }
        prefix.reserve_items(&mut by_step[step], 1)?;
        by_step[step].push(position);
    }
    if let Some(authority) = inspect_communications(
        system,
        prefix,
        instance,
        document,
        original_indices,
        prepared,
    )? {
        return Ok(authority);
    }
    if let Some(authority) = inspect_effect_sources(
        system,
        prefix,
        protocol,
        document,
        original_indices,
        prepared,
    )? {
        return Ok(authority);
    }
    let mut generations = Vec::<Generation<'p>>::new();
    let mut finished = None;
    for (step, bound) in by_step.iter().enumerate() {
        prefix.admit_work(1)?;
        let transition = prefix
            .transition(step)
            .ok_or(NativeProtocolPrefixRefusal::Fault("native transition"))?;
        if matches!(
            transition.kind(),
            StepKind::Activate | StepKind::Memory | StepKind::Fence | StepKind::Lose
        ) {
            return Ok(incomplete());
        }
        let covered_internal = match transition.kind() {
            // These transitions only establish the original native control
            // structure around separately bound observations. The prefix
            // reader has already checked their identity and post-state.
            StepKind::Fork | StepKind::Join | StepKind::Spawn | StepKind::Retire => true,
            StepKind::Duplicate => {
                duplicate_covered(prefix, document, original_indices, prepared, step)?
            }
            StepKind::Timeout => timeout_covered(
                system,
                prefix,
                protocol,
                instance,
                (document, original_indices),
                prepared,
                step,
            )?,
            _ => false,
        };
        if matches!(transition.kind(), StepKind::Duplicate | StepKind::Timeout) && !covered_internal
        {
            return Ok(incomplete());
        }
        if !covered_internal
            && bound
                .iter()
                .all(|position| document.observations[*position].kind == ObservationKind::Activate)
        {
            return Ok(incomplete());
        }
        for (index, left) in bound.iter().enumerate() {
            for right in bound.iter().skip(index + 1) {
                prefix.admit_work(1)?;
                let a = &document.observations[*left];
                let b = &document.observations[*right];
                if !replay(a, b)
                    && !atomic_candidate(
                        original_indices[*left],
                        original_indices[*right],
                        a.kind,
                        b.kind,
                        prepared,
                    )
                {
                    // The later supplied binding entry is the duplicate,
                    // whatever the observations' order; for a `recommend`
                    // step, the first duplicate in supplied binding order.
                    let entry = |position: usize| {
                        prepared.binding_positions[original_indices[position]]
                            .ok_or(NativeProtocolPrefixRefusal::Fault("binding position"))
                    };
                    let duplicate = if a.kind == ObservationKind::Recommend {
                        first_duplicate_entry(prepared, step, |units| prefix.admit_work(units))?
                            .ok_or(NativeProtocolPrefixRefusal::Fault("binding position"))?
                    } else {
                        entry(*left)?.max(entry(*right)?)
                    };
                    return evidence_invalid_at(
                        prefix,
                        "/lifecycle/bindings",
                        duplicate,
                        "transition",
                    );
                }
            }
        }
        let checkpoint = prefix
            .checkpoint(step + 1)
            .ok_or(NativeProtocolPrefixRefusal::Fault("native post checkpoint"))?;
        let mut slots = system.recording_instances(checkpoint);
        loop {
            prefix.admit_work(1)?;
            let Some(slot) = slots.next() else {
                break;
            };
            if slot != instance {
                return Ok(incomplete());
            }
        }
        let before = snapshots(system, prefix, step, instance)?;
        let after = snapshots(system, prefix, step + 1, instance)?;
        let created_start = generations.len();
        for current in &after {
            prefix.admit_work(1)?;
            let mut previous = None;
            for entry in &before {
                if same_registration(prefix, current, entry)? {
                    previous = Some(entry);
                    break;
                }
            }
            let compensation = protocol
                .obligations
                .compensations
                .get(current.template_index())
                .ok_or(NativeProtocolPrefixRefusal::Fault(
                    "original checked template slot",
                ))?;
            let closes = match compensation.commit() {
                filament_checked::model::protocol::CheckedCommit::Never => false,
                filament_checked::model::protocol::CheckedCommit::Node(node) => {
                    native_control_node(system, prefix, protocol, step)? == Some(node)
                }
            };
            if closes
                && !bound.iter().any(|position| {
                    document.observations[*position].kind == ObservationKind::Commit
                })
            {
                return Ok(incomplete());
            }
            let new_generation = current.status() == Status::Registered
                && previous.is_none_or(|old| {
                    !matches!(old.status(), Status::Registered | Status::Activated)
                        || (closes && old.status() == Status::Registered)
                });
            if previous.is_some_and(|old| old.status() == Status::Registered)
                && current.status() == Status::Closed
                && !closes
            {
                return Ok(incomplete());
            }
            let live_threads = active_threads(prefix, current)?;
            if live_threads != usize::from(current.status() == Status::Activated) {
                return Ok(incomplete());
            }
            let mut captures = current.captures();
            let mut capture_count = 0;
            loop {
                prefix.admit_work(1)?;
                let Some(capture) = captures.next() else {
                    break;
                };
                prefix.admit_work(capture.name().len() as u128)?;
                capture_count += 1;
            }
            let definition = original_definition(prefix, protocol, current.template_index())?;
            if let Some(actual) = current.template_identity() {
                let expected = prefix.node_key_json(definition)?;
                if !prefix.wire_value_matches(actual, &expected)? {
                    return Err(NativeProtocolPrefixRefusal::Fault(
                        "native template belongs to original checked declaration",
                    ));
                }
            }
            if new_generation {
                let Some(effect) = transition.business_effect() else {
                    return Ok(incomplete());
                };
                prefix.admit_work((current.effect_node().len() + effect.node().len()) as u128)?;
                if current.effect_node() != effect.node()
                    || !same_path(prefix, current.thread(), effect.path())?
                {
                    return Ok(incomplete());
                }
                let Some(effect_observation) = bound
                    .iter()
                    .find(|position| {
                        document.observations[**position].kind == ObservationKind::Effect
                    })
                    .copied()
                else {
                    return Ok(incomplete());
                };
                prefix.reserve_items(&mut generations, 1)?;
                generations.push(Generation {
                    registration: *current,
                    creation: step,
                    effect: effect_observation,
                    activation: None,
                    attempts: Vec::new(),
                    status: current.status(),
                    registration_label: None,
                    captures: capture_count,
                    live_threads,
                });
            }
            let mut generation = None;
            for (index, entry) in generations.iter().enumerate().rev() {
                if same_registration(prefix, &entry.registration, current)? {
                    generation = Some(index);
                    break;
                }
            }
            let Some(index) = generation else {
                return Ok(incomplete());
            };
            let generation = &mut generations[index];
            if previous.is_some_and(|old| old.status() == Status::Registered)
                && current.status() == Status::Activated
            {
                let expected_definition = prefix.node_key_json(definition)?;
                let mut activation = None;
                for position in bound.iter().copied() {
                    prefix.admit_work(prepared.evidence.len() as u128 + 1)?;
                    let Some(Evidence::Activation {
                        definition: offered,
                        ..
                    }) = prepared.evidence.get(&original_indices[position])
                    else {
                        continue;
                    };
                    if !prefix.wire_value_matches(offered, &expected_definition)? {
                        continue;
                    }
                    if let Some(label) = generation.registration_label {
                        prefix.admit_work(key_units(document, label, position, "registration"))?;
                        if document.observations[label].keys.get("registration")
                            != document.observations[position].keys.get("registration")
                        {
                            continue;
                        }
                    }
                    if let Some(previous) = activation {
                        prefix.admit_work(super::pair_units(document, previous, position))?;
                        if !replay(
                            &document.observations[previous],
                            &document.observations[position],
                        ) {
                            return Ok(incomplete());
                        }
                    } else {
                        activation = Some(position);
                    }
                }
                let Some(activation) = activation else {
                    return Ok(incomplete());
                };
                let original = original_indices[activation];
                let Some(Evidence::Activation { trigger, .. }) = prepared.evidence.get(&original)
                else {
                    return Ok(incomplete());
                };
                let Some(trigger_position) =
                    original_indices.iter().position(|index| index == trigger)
                else {
                    return Ok(incomplete());
                };
                if prepared.by_observation[*trigger] != Some(step)
                    || document.observations[trigger_position].kind == ObservationKind::Activate
                {
                    return evidence_invalid_at(
                        prefix,
                        "/observations",
                        original,
                        "evidence/trigger",
                    );
                }
                let Some(offered) = document.observations[activation].keys.get("registration")
                else {
                    return Ok(incomplete());
                };
                if let Some(label) = generation.registration_label {
                    prefix.admit_work(super::offered_units(document, label, offered))?;
                    if document.observations[label].keys.get("registration") != Some(offered) {
                        return evidence_invalid_at(
                            prefix,
                            "/observations",
                            original,
                            "keys/registration",
                        );
                    }
                } else {
                    generation.registration_label = Some(activation);
                }
                if document.observations[activation].checked_node
                    != Some(protocol.obligations.compensations[current.template_index()].effect())
                {
                    return evidence_invalid_at(prefix, "/observations", original, "node");
                }
                if active_threads(prefix, current)? != 1 {
                    return Ok(incomplete());
                }
                generation.activation = Some(activation);
                covered[activation] = true;
            }
            if let Some(outcome) = recovery_outcome(current.status())
                .filter(|_| previous.is_some_and(|old| old.status() == Status::Activated))
            {
                let expected_definition = prefix.node_key_json(definition)?;
                let mut recovery = None;
                for position in bound.iter().copied() {
                    prefix.admit_work(prepared.evidence.len() as u128 + 1)?;
                    let Some(Evidence::Recovery {
                        definition: offered,
                        ..
                    }) = prepared.evidence.get(&original_indices[position])
                    else {
                        continue;
                    };
                    if !prefix.wire_value_matches(offered, &expected_definition)? {
                        continue;
                    }
                    if let Some(label) = generation.registration_label {
                        prefix.admit_work(key_units(document, label, position, "registration"))?;
                        if document.observations[label].keys.get("registration")
                            != document.observations[position].keys.get("registration")
                        {
                            continue;
                        }
                    }
                    if let Some(previous) = recovery {
                        prefix.admit_work(super::pair_units(document, previous, position))?;
                        if !replay(
                            &document.observations[previous],
                            &document.observations[position],
                        ) {
                            return Ok(incomplete());
                        }
                    } else {
                        recovery = Some(position);
                    }
                }
                let Some(recovery) = recovery else {
                    return Ok(incomplete());
                };
                let original = original_indices[recovery];
                if !matches!(transition.kind(), StepKind::CEnd | StepKind::CExpire)
                    || active_threads(prefix, current)? != 0
                {
                    return evidence_invalid_at(
                        prefix,
                        "/observations",
                        original,
                        "evidence/checkpoint",
                    );
                }
                if document.observations[recovery].outcome.as_deref() != Some(outcome) {
                    return evidence_invalid_at(prefix, "/observations", original, "outcome");
                }
                let Some(offered) = document.observations[recovery].keys.get("registration") else {
                    return Ok(incomplete());
                };
                covered[recovery] = true;
                let Some(label) = generation.registration_label else {
                    return Ok(incomplete());
                };
                prefix.admit_work(super::offered_units(document, label, offered))?;
                if document.observations[label].keys.get("registration") != Some(offered) {
                    return evidence_invalid_at(
                        prefix,
                        "/observations",
                        original,
                        "keys/registration",
                    );
                }
            }
            let mut native_attempts = current.attempts();
            let mut native_count = 0;
            let mut last_attempt = None;
            loop {
                prefix.admit_work(1)?;
                let Some(attempt) = native_attempts.next() else {
                    break;
                };
                native_count += 1;
                last_attempt = Some(attempt);
            }
            if native_count < generation.attempts.len()
                || native_count > generation.attempts.len() + 1
            {
                return Ok(incomplete());
            }
            if native_count > generation.attempts.len() {
                let Some(attempt) = last_attempt else {
                    return Ok(incomplete());
                };
                if !matches!(
                    transition.kind(),
                    StepKind::CAttempt | StepKind::CFail | StepKind::CTimeout
                ) {
                    return Ok(incomplete());
                }
                let Some(position) = bound.iter().copied().find(|position| {
                    document.observations[*position].kind == ObservationKind::CompensationAttempt
                        && document.observations[*position].compensation_definition
                            == Some(current.template_index())
                }) else {
                    return Ok(incomplete());
                };
                let original = original_indices[position];
                let observation = &document.observations[position];
                let Some(label) = generation.registration_label else {
                    return Ok(incomplete());
                };
                prefix.admit_work(super::compared_units(
                    &observation.keys.get("registration"),
                    &document.observations[label].keys.get("registration"),
                ))?;
                if observation.keys.get("registration")
                    != document.observations[label].keys.get("registration")
                {
                    return evidence_invalid_at(
                        prefix,
                        "/observations",
                        original,
                        "keys/registration",
                    );
                }
                let Some(record) = admitted_records[position].as_ref() else {
                    return Ok(incomplete());
                };
                if !prefix.supplied_value_matches(attempt.record(), record)?
                    || observation.outcome.as_deref() != Some(attempt.outcome())
                {
                    return evidence_invalid_at(prefix, "/observations", original, "record");
                }
                let retry = match attempt.retry_of() {
                    Some(index) => usize::try_from(index)
                        .ok()
                        .and_then(|index| index.checked_sub(1))
                        .and_then(|index| generation.attempts.get(index))
                        .and_then(|position| {
                            document.observations[*position]
                                .keys
                                .get("compensation_attempt")
                        }),
                    None => None,
                };
                if attempt.retry_of().is_some() && retry.is_none() {
                    return Ok(incomplete());
                }
                prefix.admit_work(super::compared_units(
                    &observation.keys.get("retry_of"),
                    &retry,
                ))?;
                if observation.keys.get("retry_of") != retry {
                    return evidence_invalid_at(prefix, "/observations", original, "keys/retry_of");
                }
                prefix.reserve_items(&mut generation.attempts, 1)?;
                generation.attempts.push(position);
            }
            // Native captures are created only by the original registration/
            // activation actions just covered above; this census owns their
            // actual cardinality without rebuilding values or evaluating slots.
            generation.captures = capture_count;
            generation.live_threads = live_threads;
            generation.status = current.status();
        }
        if generations.len() == created_start + 1 {
            let generation = &mut generations[created_start];
            if document.observations[generation.effect]
                .keys
                .contains_key("registration")
            {
                generation.registration_label = Some(generation.effect);
            }
        }
        if transition.kind() == StepKind::Finish {
            if !after.is_empty() {
                return Ok(incomplete());
            }
            let Some(outcome) = transition.finished_recovery_summary() else {
                return Ok(incomplete());
            };
            finished = Some((step, outcome));
        }
    }
    for position in 0..covered.len() {
        if covered[position] {
            continue;
        }
        let mut replayed = false;
        for previous in 0..covered.len() {
            prefix.admit_work(super::pair_units(document, previous, position))?;
            if covered[previous]
                && replay(
                    &document.observations[previous],
                    &document.observations[position],
                )
                && prepared.by_observation[original_indices[previous]]
                    == prepared.by_observation[original_indices[position]]
            {
                replayed = true;
                break;
            }
        }
        if !replayed {
            return Ok(incomplete());
        }
    }
    for (index, generation) in generations.iter().enumerate() {
        for other in generations.iter().skip(index + 1) {
            let (Some(a), Some(b)) = (generation.registration_label, other.registration_label)
            else {
                continue;
            };
            prefix.admit_work(key_units(document, a, b, "registration"))?;
            if generation.registration.template_index() == other.registration.template_index()
                && document.observations[a].keys.get("registration")
                    == document.observations[b].keys.get("registration")
            {
                return evidence_invalid_at(
                    prefix,
                    "/observations",
                    original_indices[b],
                    "keys/registration",
                );
            }
        }
        if generation.status == Status::Activated && generation.activation.is_none() {
            return Ok(incomplete());
        }
    }
    // A waiting registration in an open native lifetime is activation-unknown.
    // A raw closed assertion or an observed false guard cannot close its future
    // trigger scope. Covered native Finish, or its actual selected Closed status,
    // supplies that closure; the empty-origin case has no registration to infer.
    if finished.is_none()
        && generations
            .iter()
            .any(|generation| generation.status == Status::Registered)
    {
        return Ok(incomplete());
    }
    let final_state = prefix
        .checkpoint(prefix.len())
        .ok_or(NativeProtocolPrefixRefusal::Fault(
            "final native checkpoint",
        ))?;
    let mut instances = system.recording_instances(final_state);
    prefix.admit_work(1)?;
    let present = instances.next();
    prefix.admit_work(1)?;
    if instances.next().is_some() || present.is_some_and(|actual| actual != instance) {
        return Ok(incomplete());
    }
    let outcome = if present.is_some() {
        if finished.is_some() {
            return Ok(incomplete());
        }
        let Some(outcome) = system.recording_recovery_summary(final_state, instance) else {
            return Ok(incomplete());
        };
        outcome
    } else {
        let Some((step, outcome)) = finished else {
            return Ok(incomplete());
        };
        if step + 1 != prefix.len() {
            return Ok(incomplete());
        }
        outcome
    };
    let Some(outcome) = ConformanceRecoveryOutcome::from_summary(outcome) else {
        return Err(NativeProtocolPrefixRefusal::Fault("native summary label"));
    };
    let mut summaries = Vec::new();
    prefix.reserve_items(&mut summaries, 1)?;
    prefix.admit_owned_storage((external.authority().len() + external.identity().len()) as u128)?;
    summaries.push(ConformanceInstanceRecoveryOutput {
        instance: external.clone(),
        outcome,
    });
    let mut registrations = Vec::new();
    prefix.reserve_items(&mut registrations, generations.len())?;
    for mut generation in generations {
        prefix.admit_work(generation.attempts.len() as u128 + 1)?;
        for position in &mut generation.attempts {
            *position = original_indices[*position];
        }
        let definition = protocol
            .order_keys
            .compensation(generation.registration.template_index())
            .map_err(|_| NativeProtocolPrefixRefusal::Fault("original checked template slot"))?;
        registrations.push(CoveredRegistration {
            definition,
            creation: generation.creation,
            effect_observation: original_indices[generation.effect],
            activation_observation: generation
                .activation
                .map(|position| original_indices[position]),
            attempt_observations: generation.attempts,
            captures: generation.captures,
            live_threads: generation.live_threads,
            status: generation.status,
        });
    }
    prefix.admit_owned_storage(
        (std::mem::size_of::<Vec<ConformanceInstanceRecoveryOutput>>()
            + 2 * std::mem::size_of::<usize>()) as u128,
    )?;
    let summaries = std::sync::Arc::new(summaries);
    Ok(NativeAuthority::Complete {
        horizon: prefix.len(),
        summaries,
        registrations,
    })
}

#[implements("FSpec-FR-737-AC-15", "FSpec-FR-737-AC-16")]
fn record_matches<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    protocol: &super::CheckedProtocol<'_>,
    step: usize,
    observation: &Observation,
) -> Result<(Option<bool>, Option<filament_exact::Value>), NativeProtocolPrefixRefusal> {
    let transition = prefix
        .transition(step)
        .ok_or(NativeProtocolPrefixRefusal::Fault("record transition"))?;
    // A recommendation has no binder value: its record is the step's whole
    // canonical FR-822 recommendation, compared before any binder fallback.
    if transition.kind() == StepKind::Recommend {
        let matches = match observation.record.as_ref() {
            Some(record) => prefix.recommendation_matches(step, record)?,
            None => Some(false),
        };
        return Ok((matches, None));
    }
    let Some(record) = observation.record.as_ref() else {
        return Ok((
            match (observation.kind, transition.kind()) {
                (ObservationKind::Recovery, StepKind::CExpire) => Some(true),
                (ObservationKind::Recovery, _) => None,
                _ => Some(true),
            },
            None,
        ));
    };
    if (transition.kind() == StepKind::CEnd && transition.binder_record().is_none())
        || (transition.binder_record().is_none() && transition.record_encoding().is_none())
    {
        return Ok((None, None));
    }
    // The public metadata getter scans original controls/templates. Their held
    // checked-table counts and the actual sought text bound that scan, including
    // fixed-key binder lookup; no supplied label creates a declaration identity.
    let visits = protocol.controls.controls().len() as u128
        + protocol.obligations.compensations.len() as u128
        + 2;
    let text = transition.node().map_or(0, str::len) as u128
        + transition.template().map_or(0, str::len) as u128
        + 1;
    prefix.admit_work(visits * text)?;
    let Some(value_type) = system.recording_record_type(transition) else {
        return Ok((None, None));
    };
    let Some(admitted) = super::recording_value_funded(
        record,
        value_type,
        system.model().input().types,
        prefix,
        super::value_bytes(record),
    )?
    else {
        return Ok((Some(false), None));
    };
    let matches = if transition.binder_record().is_some() {
        prefix.bound_supplied_value_matches(step, &admitted)?
    } else if let Some(actual) = transition.record_encoding() {
        Some(prefix.supplied_value_matches(actual, &admitted)?)
    } else {
        None
    };
    Ok((matches, Some(admitted)))
}

/// Translate an original program control through its retained checked facade map.
/// The caller has already verified the same original selected clause.
fn native_control_node<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    protocol: &super::CheckedProtocol<'_>,
    step: usize,
) -> Result<Option<filament_checked::model::protocol::ProtocolNodeId>, NativeProtocolPrefixRefusal>
{
    let transition = prefix
        .transition(step)
        .ok_or(NativeProtocolPrefixRefusal::Fault(
            "original control transition",
        ))?;
    let Some(node) = system.recording_control_node(transition) else {
        return Ok(None);
    };
    let Some(nodes) = &protocol.package_control_nodes else {
        return Ok(Some(node));
    };
    // Native Finish holds the unique Finish member of this same checked clause;
    // its program slot includes native-only labels and is not a facade position.
    if transition.kind() == StepKind::Finish {
        return protocol.finish.as_ref().map(|(node, _)| Some(*node)).ok_or(
            NativeProtocolPrefixRefusal::Fault("original package Finish member"),
        );
    }
    // This upper bound covers every fixed-width key comparison in the lookup.
    prefix.admit_work(nodes.len() as u128 + 1)?;
    nodes
        .get(&node)
        .copied()
        .map(Some)
        .ok_or(NativeProtocolPrefixRefusal::Fault(
            "original package control facade member",
        ))
}

#[implements("FR-895-AC-63", "FSpec-FR-737-AC-16")]
fn node_matches<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    protocol: &super::CheckedProtocol<'_>,
    step: usize,
    instance: u64,
    observation: &Observation,
) -> Result<bool, NativeProtocolPrefixRefusal> {
    let Some(expected) = observation.checked_node else {
        return Err(NativeProtocolPrefixRefusal::Fault(
            "ordinary admission retained checked node",
        ));
    };
    let transition = prefix
        .transition(step)
        .ok_or(NativeProtocolPrefixRefusal::Fault("node transition"))?;
    let actual = if let Some(key) = transition.registration() {
        let mut actual = None;
        for registration in snapshots(system, prefix, step, instance)? {
            prefix.admit_work(
                (registration.template().len()
                    + key.template.len()
                    + registration.thread().steps.len()
                    + key.thread.steps.len()) as u128
                    + 1,
            )?;
            let text = registration
                .thread()
                .steps
                .iter()
                .chain(&key.thread.steps)
                .map(|part| part.text_len() as u128)
                .sum::<u128>();
            prefix.admit_work(text)?;
            if registration.ordinal() == key.ordinal
                && registration.template() == key.template
                && registration.thread() == &key.thread
            {
                if observation
                    .compensation_definition
                    .is_some_and(|index| index != registration.template_index())
                {
                    return Ok(false);
                }
                actual = protocol
                    .obligations
                    .compensations
                    .get(registration.template_index())
                    .map(|template| template.effect());
                break;
            }
        }
        actual
    } else {
        native_control_node(system, prefix, protocol, step)?
    };
    if actual != Some(expected) {
        return Ok(false);
    }
    // A checked recommendation names the role that recommends it.
    prefix.admit_work(protocol.recommendations.len() as u128 + 1)?;
    if let Some(role) = protocol.recommendations.get(&expected) {
        prefix.admit_work((role.len() + observation.role.len()) as u128)?;
        if *role != observation.role {
            return Ok(false);
        }
    }
    // The original checked by-role table is retained on both facades.
    prefix.admit_work(protocol.owners.len() as u128)?;
    if let Some(owner) = protocol
        .owners
        .iter()
        .find(|owner| owner.node() == expected)
    {
        let role = protocol
            .roles
            .get(owner.role())
            .ok_or(NativeProtocolPrefixRefusal::Fault(
                "original checked role slot",
            ))?;
        prefix.admit_work((role.name.len() + observation.role.len()) as u128)?;
        if role.name != observation.role {
            return Ok(false);
        }
    }
    Ok(true)
}

fn selected_invalid<M: MemoryModel>(
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    entry: usize,
    member: &'static str,
) -> Result<NativeAuthority, NativeProtocolPrefixRefusal> {
    let mut authority = evidence_invalid_at(prefix, "/workflow_bindings/entries", entry, member)?;
    if let NativeAuthority::EvidenceRefused(error) = &mut authority {
        error.kind = super::RefusalKind::LifecycleSelection;
    }
    Ok(authority)
}

/// Whether a raw member action is covered by the same fan-out branch premise
/// that records the member reaching its join.
#[implements("FR-990-AC-7", "FR-990-AC-8")]
fn fanout_observation_reaches_join<M: MemoryModel>(
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    protocol: &super::CheckedProtocol<'_>,
    _document: &AdmittedRecording,
    closure: &super::RecordingClosure,
    observation: &Observation,
    instance: Option<&fsl_foundation::WorkflowInstanceKey>,
) -> Result<bool, NativeProtocolPrefixRefusal> {
    let Some(member) = observation.role_instance.as_ref() else {
        return Ok(false);
    };
    if observation.instance.as_ref() != instance {
        return Ok(false);
    }
    prefix.admit_work(
        (protocol.controls.controls().len() + protocol.owners.len() + closure.premises.len())
            as u128
            + 1,
    )?;
    prefix.admit_work(
        (observation.node.len()
            + observation.role.len()
            + instance.map_or(0, |instance| {
                instance.authority().len() + instance.identity().len()
            })
            + member.authority.len()
            + member.identity.len()) as u128
            + 1,
    )?;
    let mut matched = false;
    for control in protocol.controls.controls() {
        prefix.admit_work(1)?;
        if !matches!(
            control.kind(),
            filament_semantic_value::protocol::ProtocolNodeKind::Case
                | filament_semantic_value::protocol::ProtocolNodeKind::Branch
        ) {
            continue;
        }
        let node = super::protocol_node_name(protocol, control.node().index());
        if !observation.node.starts_with(&format!("{node}::"))
            || !super::fanout_roles_under(protocol, &node).contains(observation.role.as_str())
        {
            continue;
        }
        matched = true;
        if !closure.premises.iter().any(|premise| {
            premise.kind == super::RecordingPremiseKind::Branch
                && premise.instance.as_ref() == protocol.on_each.then_some(instance).flatten()
                && premise.node == node
                && premise.role_instance.as_ref() == Some(member)
        }) {
            return Ok(false);
        }
    }
    Ok(matched)
}

#[implements(
    "FR-896-AC-6",
    "FR-990-AC-7",
    "FR-990-AC-8",
    "FR-990-AC-12",
    "FSpec-FR-520-AC-23",
    "FSpec-FR-737-AC-16"
)]
fn inspect_on_each<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    protocol: &super::CheckedProtocol<'_>,
    (document, original_indices): (&AdmittedRecording, &[usize]),
    closure: &super::RecordingClosure,
    prepared: &PreparedLifecycle,
    selected: Option<&super::RecordingWorkflowBindings>,
) -> Result<NativeAuthority, NativeProtocolPrefixRefusal> {
    let Some(selected) = selected else {
        return Ok(incomplete());
    };

    // Each selection binds one workflow key to its actual native Activate
    // transition. Keep those associations while checking the observations and
    // terminal lifecycle for that same instance.
    let mut lifetimes: Vec<(
        usize,
        u64,
        &fsl_foundation::WorkflowInstanceKey,
        Option<usize>,
    )> = Vec::new();
    prefix.reserve_items(&mut lifetimes, selected.entries().len())?;
    let mut missing_relationship = false;
    for (position, observation) in document.observations.iter().enumerate() {
        prefix.admit_work(selected.entries().len() as u128)?;
        let original = original_indices[position];
        let Some((entry, binding)) = selected
            .entries()
            .iter()
            .enumerate()
            .find(|(_, binding)| binding.observation() == original)
        else {
            missing_relationship = true;
            continue;
        };
        let Some(activation) = prefix.transition(binding.activation()) else {
            return selected_invalid(prefix, entry, "activation");
        };
        if activation.kind() != StepKind::Activate {
            return selected_invalid(prefix, entry, "activation");
        }
        let Some(instance) = activation.started_instance() else {
            return selected_invalid(prefix, entry, "activation");
        };
        for other in selected.entries().iter().take(entry) {
            prefix.admit_work(original_indices.len() as u128 + 1)?;
            if !original_indices.contains(&other.observation()) {
                continue;
            }
            prefix.admit_work(
                (binding.instance().authority().len()
                    + binding.instance().identity().len()
                    + other.instance().authority().len()
                    + other.instance().identity().len()) as u128
                    + 1,
            )?;
            if binding.instance() == other.instance() && binding.activation() != other.activation()
            {
                return selected_invalid(prefix, entry, "activation");
            }
            if binding.activation() == other.activation() && binding.instance() != other.instance()
            {
                return selected_invalid(prefix, entry, "instance");
            }
        }
        let Some(step) = prepared.by_observation[original] else {
            if observation.instance.is_none()
                || !fanout_observation_reaches_join(
                    prefix,
                    protocol,
                    document,
                    closure,
                    observation,
                    Some(binding.instance()),
                )?
            {
                missing_relationship = true;
            }
            continue;
        };
        if step <= binding.activation() {
            return selected_invalid(prefix, entry, "activation");
        }
        let Some(action) = prefix.transition(step) else {
            return Ok(incomplete());
        };
        if action
            .thread()
            .is_none_or(|thread| thread.instance != instance)
        {
            return selected_invalid(prefix, entry, "activation");
        }
        for index in binding.activation() + 1..=step {
            prefix.admit_work(1)?;
            let transition = prefix
                .transition(index)
                .ok_or(NativeProtocolPrefixRefusal::Fault(
                    "native lifetime transition",
                ))?;
            if transition.kind() == StepKind::Activate
                && transition.started_instance() == Some(instance)
            {
                return selected_invalid(prefix, entry, "activation");
            }
            if index < step
                && transition.kind() == StepKind::Finish
                && transition
                    .thread()
                    .is_some_and(|thread| thread.instance == instance)
            {
                return selected_invalid(prefix, entry, "activation");
            }
        }
        // A missing key cannot bind an observation to a workflow by default.
        // Still check independent activation and lifetime claims for every entry.
        if observation.instance.is_none()
            || !matches!(
                observation.kind,
                ObservationKind::Event | ObservationKind::Finish
            )
        {
            missing_relationship = true;
            continue;
        }
        if !physical_kind(observation.kind, action.kind())
            || !node_matches(system, prefix, protocol, step, instance, observation)?
        {
            return evidence_invalid_at(prefix, "/lifecycle/bindings", entry, "transition");
        }
        match record_matches(system, prefix, protocol, step, observation)?.0 {
            None => {
                missing_relationship = true;
                continue;
            }
            Some(false) => {
                return evidence_invalid_at(prefix, "/observations", original, "record");
            }
            Some(true) => {}
        }
        let lifetime = if let Some(lifetime) =
            lifetimes
                .iter_mut()
                .find(|(activation_step, _, _instance, _finish)| {
                    *activation_step == binding.activation()
                }) {
            if lifetime.1 != instance || lifetime.2 != binding.instance() {
                return selected_invalid(prefix, entry, "instance");
            }
            lifetime
        } else {
            prefix.admit_work(1)?;
            lifetimes.push((binding.activation(), instance, binding.instance(), None));
            lifetimes
                .last_mut()
                .ok_or(NativeProtocolPrefixRefusal::Fault(
                    "admitted on-each lifecycle slot",
                ))?
        };
        if observation.kind == ObservationKind::Finish {
            if lifetime.3.replace(step).is_some() {
                return selected_invalid(prefix, entry, "activation");
            }
        } else if lifetime.3.is_some() {
            return selected_invalid(prefix, entry, "activation");
        }
    }

    if missing_relationship || lifetimes.is_empty() {
        return Ok(incomplete());
    }
    let mut selected_for_prefix = 0usize;
    for binding in selected.entries() {
        prefix.admit_work(original_indices.len() as u128 + 1)?;
        if original_indices.contains(&binding.observation()) {
            selected_for_prefix += 1;
        }
    }
    if selected_for_prefix != document.observations.len() {
        return Ok(incomplete());
    }
    for (activation, instance, _, finish) in &lifetimes {
        let Some(finish) = finish else {
            return Ok(incomplete());
        };
        // A covered workflow ends at its selected Finish. No later native
        // transition may continue under that workflow identity.
        for step in finish + 1..prefix.len() {
            prefix.admit_work(1)?;
            let transition = prefix
                .transition(step)
                .ok_or(NativeProtocolPrefixRefusal::Fault(
                    "native on-each terminal transition",
                ))?;
            if transition
                .thread()
                .is_some_and(|thread| thread.instance == *instance)
            {
                return selected_invalid(prefix, 0, "activation");
            }
        }
        let _ = activation;
    }

    // Every native Activate/observable action in the retained prefix must be
    // accounted for by one selected workflow and one original observation.
    for step in 0..prefix.len() {
        prefix.admit_work(1)?;
        let transition = prefix
            .transition(step)
            .ok_or(NativeProtocolPrefixRefusal::Fault(
                "native on-each coverage transition",
            ))?;
        let Some(thread) = transition.thread() else {
            if transition.kind() == StepKind::Activate
                && lifetimes.iter().any(|(activation, instance, _, _)| {
                    *activation == step && transition.started_instance() == Some(*instance)
                })
            {
                continue;
            }
            if matches!(transition.kind(), StepKind::Spawn | StepKind::Retire) {
                let Some((role, object, protocol_instance)) = transition.role_instance() else {
                    return Ok(incomplete());
                };
                let Some((_, _, selected_key, _)) = lifetimes
                    .iter()
                    .find(|(_, instance, _, _)| *instance == protocol_instance)
                else {
                    return Ok(incomplete());
                };
                let actor_is_selected = document.observations.iter().zip(original_indices).any(
                    |(observation, original)| {
                        observation.instance.as_ref() == Some(*selected_key)
                            && prepared.by_observation[*original]
                                .and_then(|candidate| prefix.transition(candidate))
                                .is_some_and(|candidate| {
                                    candidate
                                        .thread()
                                        .is_some_and(|thread| thread.instance == protocol_instance)
                                        && candidate.actor().is_some_and(|actor| {
                                            actor.role == role && actor.object == *object
                                        })
                                })
                    },
                );
                if actor_is_selected {
                    continue;
                }
                return Ok(incomplete());
            }
            return Ok(incomplete());
        };
        let Some((_, _, _, _)) = lifetimes
            .iter()
            .find(|(_, instance, _, _)| *instance == thread.instance)
        else {
            return Ok(incomplete());
        };
        match transition.kind() {
            StepKind::Activate => {
                if !lifetimes.iter().any(|(activation, instance, _, _)| {
                    *activation == step && *instance == thread.instance
                }) {
                    return Ok(incomplete());
                }
            }
            StepKind::Fork | StepKind::Join => {}
            StepKind::Spawn | StepKind::Retire => {
                let Some((role, object, protocol_instance)) = transition.role_instance() else {
                    return Ok(incomplete());
                };
                if protocol_instance != thread.instance {
                    return Ok(incomplete());
                }
                let actor_is_selected = document.observations.iter().zip(original_indices).any(
                    |(observation, original)| {
                        observation.instance.as_ref().is_some_and(|key| {
                            lifetimes.iter().any(|(_, instance, selected_key, _)| {
                                *instance == protocol_instance && *selected_key == key
                            })
                        }) && prepared.by_observation[*original]
                            .and_then(|candidate| prefix.transition(candidate))
                            .is_some_and(|candidate| {
                                candidate
                                    .thread()
                                    .is_some_and(|thread| thread.instance == protocol_instance)
                                    && candidate.actor().is_some_and(|actor| {
                                        actor.role == role && actor.object == *object
                                    })
                            })
                    },
                );
                if !actor_is_selected {
                    return Ok(incomplete());
                }
            }
            StepKind::Event | StepKind::Finish => {
                let bound = document.observations.iter().zip(original_indices).any(
                    |(observation, original)| {
                        prepared.by_observation[*original] == Some(step)
                            && observation.instance.as_ref().is_some_and(|key| {
                                lifetimes.iter().any(|(_, candidate, selected_key, _)| {
                                    *candidate == thread.instance && *selected_key == key
                                })
                            })
                    },
                );
                if !bound {
                    return Ok(incomplete());
                }
            }
            _ => return Ok(incomplete()),
        }
    }

    let mut summaries = Vec::new();
    prefix.reserve_items(&mut summaries, lifetimes.len())?;
    for (_, _instance, key, finish) in &lifetimes {
        let finish = finish.ok_or(NativeProtocolPrefixRefusal::Fault(
            "selected on-each finish",
        ))?;
        let transition = prefix
            .transition(finish)
            .ok_or(NativeProtocolPrefixRefusal::Fault(
                "native on-each finish transition",
            ))?;
        let Some(outcome) = transition.finished_recovery_summary() else {
            return Ok(incomplete());
        };
        let Some(outcome) = ConformanceRecoveryOutcome::from_summary(outcome) else {
            return Err(NativeProtocolPrefixRefusal::Fault(
                "native on-each recovery summary",
            ));
        };
        prefix.admit_owned_storage((key.authority().len() + key.identity().len()) as u128 + 1)?;
        summaries.push(ConformanceInstanceRecoveryOutput {
            instance: (*key).clone(),
            outcome,
        });
    }
    prefix.admit_owned_storage(
        (std::mem::size_of::<Vec<ConformanceInstanceRecoveryOutput>>()
            + 2 * std::mem::size_of::<usize>()) as u128,
    )?;
    Ok(NativeAuthority::Complete {
        horizon: prefix.len(),
        summaries: std::sync::Arc::new(summaries),
        registrations: Vec::new(),
    })
}

fn same_message<M: MemoryModel>(
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    a: &fsl_eval::simulation::protocol::MessageOccurrence,
    b: &fsl_eval::simulation::protocol::MessageOccurrence,
) -> Result<bool, NativeProtocolPrefixRefusal> {
    prefix.admit_work((a.node().len() + b.node().len()) as u128 + 1)?;
    Ok(a.instance() == b.instance()
        && a.ordinal() == b.ordinal()
        && a.node() == b.node()
        && same_path(prefix, a.path(), b.path())?)
}
/// Bind opaque supplied message/delivery labels to actual occurrences without
/// requiring distinct copies of one message to reuse the original delivery.
#[implements("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-11")]
fn inspect_communications<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    instance: u64,
    document: &AdmittedRecording,
    indices: &[usize],
    prepared: &PreparedLifecycle,
) -> Result<Option<NativeAuthority>, NativeProtocolPrefixRefusal> {
    let mut observations = document.observations.iter().enumerate();
    loop {
        prefix.admit_work(1)?;
        let Some((position, observation)) = observations.next() else {
            break;
        };
        if !matches!(
            observation.kind,
            ObservationKind::Send | ObservationKind::Receive
        ) {
            continue;
        }
        let Some(step) = prepared.by_observation[indices[position]] else {
            return Ok(Some(incomplete()));
        };
        let Some((message, delivery)) = native_delivery(system, prefix, step, instance)? else {
            return Ok(Some(incomplete()));
        };
        let mut previous = document.observations[..position].iter().enumerate();
        loop {
            prefix.admit_work(1)?;
            let Some((previous_position, previous)) = previous.next() else {
                break;
            };
            if !matches!(
                previous.kind,
                ObservationKind::Send | ObservationKind::Receive
            ) {
                continue;
            }
            let Some(previous_step) = prepared.by_observation[indices[previous_position]] else {
                return Ok(Some(incomplete()));
            };
            let Some((previous_message, previous_delivery)) =
                native_delivery(system, prefix, previous_step, instance)?
            else {
                return Ok(Some(incomplete()));
            };
            let same_message = same_message(prefix, message, previous_message)?;
            prefix.admit_work(super::compared_units(
                &observation.keys.get("message"),
                &previous.keys.get("message"),
            ))?;
            if (observation.keys.get("message") == previous.keys.get("message")) != same_message {
                return Ok(Some(evidence_invalid_at(
                    prefix,
                    "/observations",
                    indices[position],
                    "keys/message",
                )?));
            }
            if (observation.keys.get("delivery") == previous.keys.get("delivery"))
                != (same_message && delivery == previous_delivery)
            {
                return Ok(Some(evidence_invalid_at(
                    prefix,
                    "/observations",
                    indices[position],
                    "keys/delivery",
                )?));
            }
        }
    }
    let mut correlations = document.correlations.iter();
    loop {
        prefix.admit_work(1)?;
        let Some(correlation) = correlations.next() else {
            break;
        };
        let (Some(send_step), Some(receive_step)) = (
            prepared.by_observation[indices[correlation.send]],
            prepared.by_observation[indices[correlation.receive]],
        ) else {
            return Ok(Some(incomplete()));
        };
        let (Some((send_message, _)), Some((receive_message, _))) = (
            native_delivery(system, prefix, send_step, instance)?,
            native_delivery(system, prefix, receive_step, instance)?,
        ) else {
            return Ok(Some(incomplete()));
        };
        if !same_message(prefix, send_message, receive_message)? {
            return Ok(Some(evidence_invalid_at(
                prefix,
                "/observations",
                indices[correlation.receive],
                "keys/message",
            )?));
        }
    }
    Ok(None)
}
fn inspect_effect_sources<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    protocol: &super::CheckedProtocol<'_>,
    document: &AdmittedRecording,
    indices: &[usize],
    prepared: &PreparedLifecycle,
) -> Result<Option<NativeAuthority>, NativeProtocolPrefixRefusal> {
    for (position, observation) in document.observations.iter().enumerate() {
        prefix.admit_work(1)?;
        if observation.kind != ObservationKind::Effect {
            continue;
        }
        prefix.admit_work(protocol.edges.len() as u128 + 1)?;
        let Some(source) = protocol
            .edges
            .iter()
            .find(|edge| {
                edge.kind() == filament_checked::model::protocol::EdgeKind::Effect
                    && Some(edge.to().node()) == observation.checked_node
            })
            .map(|edge| edge.from().node())
        else {
            return Ok(Some(incomplete()));
        };
        let Some(step) = prepared.by_observation[indices[position]] else {
            return Ok(Some(incomplete()));
        };
        let Some(effect) = prefix
            .transition(step)
            .and_then(|step| step.business_effect())
        else {
            return Ok(Some(incomplete()));
        };
        let mut original_attempt = None;
        for index in (0..step).rev() {
            prefix.admit_work(1)?;
            let transition = prefix
                .transition(index)
                .ok_or(NativeProtocolPrefixRefusal::Fault(
                    "effect original predecessor",
                ))?;
            if transition.kind() == StepKind::Attempt
                && native_control_node(system, prefix, protocol, index)? == Some(source)
            {
                if let Some(path) = transition.thread() {
                    if same_path(prefix, path, effect.path())? {
                        original_attempt = Some(index);
                        break;
                    }
                }
            }
        }
        let Some(original_attempt) = original_attempt else {
            return Ok(Some(incomplete()));
        };
        let mut covered = false;
        for (candidate, attempt) in document.observations.iter().enumerate() {
            prefix.admit_work(super::observation_units(attempt, Some(observation)))?;
            if attempt.kind == ObservationKind::Attempt
                && prepared.by_observation[indices[candidate]] == Some(original_attempt)
                && attempt.checked_node == Some(source)
            {
                if attempt.keys.get("attempt") != observation.keys.get("attempt") {
                    return Ok(Some(evidence_invalid_at(
                        prefix,
                        "/observations",
                        indices[position],
                        "keys/attempt",
                    )?));
                }
                covered = true;
            }
        }
        if !covered {
            return Ok(Some(incomplete()));
        }
    }
    Ok(None)
}

use filament_contract_model::NativeJoinChargeKind;
use std::sync::Arc;

pub(super) fn original_definition_text<'a>(
    evidence: &super::ObservationEvidence,
    bytes: &'a [u8],
) -> Result<&'a str, RecordingRefusal> {
    if !evidence.relative {
        return Err(RecordingRefusal::fault(
            "recording-original-evidence",
            "unbound evidence token",
        ));
    }
    let raw = bytes.get(evidence.source.clone()).ok_or_else(|| {
        RecordingRefusal::fault(
            "recording-original-evidence",
            "evidence is outside its original bytes",
        )
    })?;
    let raw = std::str::from_utf8(raw).map_err(|_| {
        RecordingRefusal::fault(
            "recording-original-evidence",
            "admitted JSON evidence UTF-8",
        )
    })?;
    #[derive(serde::Deserialize)]
    struct DefinitionToken<'a> {
        #[serde(borrow)]
        definition: &'a serde_json::value::RawValue,
    }
    let token: DefinitionToken<'_> = serde_json::from_str(raw).map_err(|_| {
        RecordingRefusal::fault(
            "recording-original-evidence",
            "closed evidence preserves its original definition token",
        )
    })?;
    Ok(token.definition.get())
}

#[implements("FR-895-AC-57", "FR-895-AC-58")]
fn prepare_native<M: MemoryModel>(
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
    bytes: &[u8],
    document: &mut AdmittedRecording,
    indices: &[usize],
    count: usize,
) -> Result<Option<PreparedLifecycle>, RecordingRefusal> {
    let super::NativeSubject {
        system,
        original,
        cancel,
        locus,
    } = native;
    let mut charge = |kind, amount| {
        (operations.charge)(native, kind, amount).map_err(RecordingRefusal::native_prefix_failure)
    };
    prepare_with(
        document,
        indices,
        count,
        &mut charge,
        &mut |raw, pointer| {
            // Borrow original RawValue text; no parsed-Value rendering/copy.
            (operations.charge)(native, NativeJoinChargeKind::Work, raw.source.len() as u128)
                .map_err(RecordingRefusal::native_prefix_failure)?;
            let text = original_definition_text(raw, bytes)?;
            read_native_protocol_node_key(system, original, cancel, text, locus).map_err(
                |failure| RecordingRefusal::native_prefix_failure(failure).at_recording(pointer),
            )
        },
        &mut |value, pointer| {
            read_native_protocol_step_owned(system, original, cancel, value, pointer, locus)
                .map_err(RecordingRefusal::native_prefix_failure)
        },
    )
}

#[implements("FR-217-AC-12")]
fn classify_prefix(
    failure: NativeProtocolPrefixRefusal,
    prepared: &mut PreparedLifecycle,
) -> NativeAuthority {
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_foundation::diagnostic::EncodingRefusal;
    let pointer = match &failure {
        NativeProtocolPrefixRefusal::Initial { .. } => {
            Some(std::mem::take(&mut prepared.initial_pointer))
        }
        NativeProtocolPrefixRefusal::Mismatch { step, member } => {
            let pointers = match member {
                NativeProtocolPrefixMember::SendRecord | NativeProtocolPrefixMember::RecoverySummary => {
                    Some(&mut prepared.step_fact_pointers)
                }
                NativeProtocolPrefixMember::PostState => Some(&mut prepared.post_state_pointers),
                NativeProtocolPrefixMember::Transition => None,
            };
            pointers
                .and_then(|pointers| pointers.get_mut(*step))
                .map(std::mem::take)
        }
        _ => None,
    };
    match failure {
        failure @ (NativeProtocolPrefixRefusal::Mismatch {
            member: NativeProtocolPrefixMember::Transition,
            ..
        }
        | NativeProtocolPrefixRefusal::Key(ModelKeyError::Unsupported(_))
        | NativeProtocolPrefixRefusal::Key(ModelKeyError::Encoding(
            EncodingRefusal::NoEncoding(_),
        ))) => NativeAuthority::Incomplete {
            source: Some(failure),
        },
        failure @ (NativeProtocolPrefixRefusal::Initial { .. }
        | NativeProtocolPrefixRefusal::Mismatch { .. }
        | NativeProtocolPrefixRefusal::StepWire(_)
        | NativeProtocolPrefixRefusal::NodeWire(_)) => {
            let mut refusal = RecordingRefusal::native_prefix_failure(failure);
            if let Some(pointer) = pointer {
                refusal.pointer = Some(pointer);
            }
            if refusal.is_lifecycle_evidence() {
                NativeAuthority::EvidenceRefused(refusal)
            } else {
                NativeAuthority::OwnerRefused(refusal)
            }
        }
        failure => NativeAuthority::OriginalStopped(failure),
    }
}

#[implements("FR-895-AC-58")]
fn own_text<M: MemoryModel>(
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
    text: &str,
) -> Result<(), RecordingRefusal> {
    // Existing shallow owner tariff: one directly owned buffer plus its initialized bytes.
    (operations.charge)(native, NativeJoinChargeKind::Work, 1)
        .map_err(RecordingRefusal::native_prefix_failure)?;
    (operations.charge)(
        native,
        NativeJoinChargeKind::Storage,
        text.len() as u128 + 1,
    )
    .map_err(RecordingRefusal::native_prefix_failure)
}
#[implements("FR-895-AC-58")]
fn own_recording<M: MemoryModel>(
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
    document: &AdmittedRecording,
) -> Result<(), RecordingRefusal> {
    let charge = |kind, amount| {
        (operations.charge)(native, kind, amount).map_err(RecordingRefusal::native_prefix_failure)
    };
    if let Some(tables) = document.join_tables.as_ref() {
        charge(NativeJoinChargeKind::Work, tables.len() as u128 + 1)?;
        for (name, values) in tables {
            own_text(operations, native, name)?;
            charge(NativeJoinChargeKind::Storage, values.len() as u128)?;
        }
    }
    own_text(operations, native, &document.protocol)?;
    charge(
        NativeJoinChargeKind::Storage,
        document.observations.len() as u128 + 1,
    )?;
    for observation in &document.observations {
        charge(NativeJoinChargeKind::Work, 1)?;
        own_text(operations, native, &observation.node)?;
        own_text(operations, native, &observation.role)?;
        if let Some(instance) = observation.instance.as_ref() {
            own_text(operations, native, instance.authority())?;
            charge(
                NativeJoinChargeKind::Storage,
                instance.identity().len() as u128 + 1,
            )?;
        }
        if let Some(instance) = observation.role_instance.as_ref() {
            own_text(operations, native, &instance.authority)?;
            own_text(operations, native, &instance.identity)?;
        }
        if let Some(outcome) = observation.outcome.as_ref() {
            own_text(operations, native, outcome)?;
        }
        for map in [&observation.keys, &observation.clocks] {
            charge(NativeJoinChargeKind::Storage, map.len() as u128 + 1)?;
            for (name, value) in map {
                charge(NativeJoinChargeKind::Work, 1)?;
                own_text(operations, native, name)?;
                (operations.json_ownership)(native, value)
                    .map_err(RecordingRefusal::native_prefix_failure)?;
            }
        }
        if let Some(value) = observation.record.as_ref() {
            (operations.json_ownership)(native, value)
                .map_err(RecordingRefusal::native_prefix_failure)?;
        }
        if let Some(value) = observation.evidence.as_ref() {
            (operations.json_ownership)(native, &value.value)
                .map_err(RecordingRefusal::native_prefix_failure)?;
        }
        if let Some(value) = observation.occurrence.as_ref() {
            (operations.json_ownership)(native, &value.path)
                .map_err(RecordingRefusal::native_prefix_failure)?;
        }
    }
    charge(
        NativeJoinChargeKind::Storage,
        document.local_order.len() as u128 + 1,
    )?;
    for (role, indices) in &document.local_order {
        charge(NativeJoinChargeKind::Work, 1)?;
        own_text(operations, native, role)?;
        charge(NativeJoinChargeKind::Storage, indices.len() as u128 + 1)?;
    }
    charge(
        NativeJoinChargeKind::Storage,
        document.correlations.len() as u128 + 1,
    )?;
    if let Some(raw) = document.lifecycle.as_ref() {
        (operations.json_ownership)(native, raw)
            .map_err(RecordingRefusal::native_prefix_failure)?;
    }
    Ok(())
}

#[implements("FR-895-AC-58")]
fn own_workflow_key<M: MemoryModel>(
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
    key: &fsl_foundation::WorkflowInstanceKey,
) -> Result<(), RecordingRefusal> {
    own_text(operations, native, key.authority())?;
    (operations.charge)(
        native,
        NativeJoinChargeKind::Work,
        key.identity().len() as u128 + 1,
    )
    .map_err(RecordingRefusal::native_prefix_failure)?;
    (operations.charge)(
        native,
        NativeJoinChargeKind::Storage,
        key.identity().len() as u128 + 1,
    )
    .map_err(RecordingRefusal::native_prefix_failure)
}

#[implements("FR-895-AC-58")]
fn retain_selected<M: MemoryModel>(
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
    origin: Option<&fsl_foundation::WorkflowInstanceKey>,
    carrier: Option<&super::RecordingWorkflowBindings>,
    on_each: bool,
) -> Result<SelectedWorkflow, RecordingRefusal> {
    if !on_each {
        let key = origin.ok_or_else(|| {
            RecordingRefusal::fault(
                "recording-selected-origin",
                "ordinary admission kept selected origin",
            )
        })?;
        own_workflow_key(operations, native, key)?;
        return Ok(SelectedWorkflow::Origin(key.clone()));
    }
    if let Some(carrier) = carrier {
        own_text(operations, native, carrier.authority().as_str())?;
        (operations.charge)(
            native,
            NativeJoinChargeKind::Storage,
            std::mem::size_of_val(carrier.entries()) as u128,
        )
        .map_err(RecordingRefusal::native_prefix_failure)?;
        for entry in carrier.entries() {
            own_workflow_key(operations, native, entry.instance())?;
        }
    }
    Ok(SelectedWorkflow::OnEach(carrier.cloned()))
}

/// Borrow the original decisive checked subject while its actual facade is live.
/// Absence of an aggregate binding grants no substitute witness identity.
pub(super) fn deciding_key<'a>(
    assessment: &'a super::RecordingAssessment,
    protocol: &'a super::CheckedProtocol<'_>,
    charge: &mut MetadataCharge<'_>,
) -> Result<Option<&'a NodeKey>, RecordingRefusal> {
    let Some(decisive) = assessment.decisive_obligation() else {
        return Ok(None);
    };
    charge(NativeJoinChargeKind::Work, 1)?;
    if matches!(decisive.publication_key.subject, super::Subject::Closure) {
        charge(
            NativeJoinChargeKind::Work,
            protocol.order_keys.control_subjects().len() as u128 + 1,
        )?;
    }
    Ok(deciding_key_legacy(assessment, protocol))
}

/// The allocation-free borrowed lookup used by legacy raw source evaluation.
/// This does not claim native funding or native recording authority.
#[implements("FR-991-AC-4")]
#[implements("FR-990-AC-21")]
pub(super) fn deciding_key_legacy<'a>(
    assessment: &'a super::RecordingAssessment,
    protocol: &'a super::CheckedProtocol<'_>,
) -> Option<&'a NodeKey> {
    use super::Subject;
    let decisive = assessment.decisive_obligation()?;
    let key = match &decisive.publication_key.subject {
        Subject::Communication { target, .. } | Subject::CompiledEdge { target, .. } => {
            &target.anchor
        }
        Subject::Enabledness(node)
        | Subject::DuplicateEffect(node)
        | Subject::Constraint(node)
        | Subject::Control(node)
        | Subject::Window { node, .. }
        | Subject::Compensation { effect: node, .. } => &node.anchor,
        Subject::Channel(key) | Subject::ClosureFact(key) => key,
        Subject::Requirement(claim) => claim.node(),
        Subject::Closure => {
            let (finish, _) = protocol.finish.as_ref()?;
            let controls = protocol.order_keys.control_subjects();
            let subject = controls.get(finish)?;
            &subject.anchor
        }
    };
    Some(key)
}

/// Remap original assessment references in place once, before its funded safe view.
/// The admitted document's relations remain local to its compact input owner.
#[implements("FR-895-AC-61", "FR-895-AC-58")]
#[implements("FR-895-AC-71", "FSpec-FR-059-AC-16")]
pub(super) fn remap_assessment_to_original(
    assessment: &mut super::RecordingAssessment,
    indices: &[usize],
    charge: &mut MetadataCharge<'_>,
) -> Result<(), RecordingRefusal> {
    let index = |value: &mut usize, charge: &mut MetadataCharge<'_>| {
        charge(ChargeKind::Work, 1)?;
        *value = *indices.get(*value).ok_or_else(|| {
            RecordingRefusal::fault(
                "recording-original-indices",
                "an assessment reference has its admitted observation",
            )
        })?;
        Ok::<(), RecordingRefusal>(())
    };
    let mut rows = assessment.obligations.iter_mut();
    loop {
        charge(ChargeKind::Work, 1)?;
        let Some(row) = rows.next() else {
            break;
        };
        let mut witness = row.witness.iter_mut();
        loop {
            charge(ChargeKind::Work, 1)?;
            let Some(value) = witness.next() else {
                break;
            };
            index(value, charge)?;
        }
        if let Some(attempts) = row.attempt_outcomes.as_mut() {
            let mut attempts = attempts.iter_mut();
            loop {
                charge(ChargeKind::Work, 1)?;
                let Some(attempt) = attempts.next() else {
                    break;
                };
                index(&mut attempt.observation, charge)?;
            }
        }
        row.publication_key
            .occurrence
            .remap(|position| index(position, charge))?;
    }
    if let Some(position) = assessment.trace_position.as_mut() {
        index(position, charge)?;
    }
    let mut facts = assessment.facts.iter_mut();
    loop {
        charge(ChargeKind::Work, 1)?;
        let Some(fact) = facts.next() else {
            break;
        };
        match fact {
            super::RecordingFact::AttemptOutcome { observation, .. }
            | super::RecordingFact::Recovery { observation, .. } => index(observation, charge)?,
            super::RecordingFact::DuplicateBusinessEffect { observations, .. } => {
                for observation in observations {
                    index(observation, charge)?;
                }
            }
            super::RecordingFact::ReplayedObservation { .. }
            | super::RecordingFact::DuplicateDelivery { .. } => {}
        }
    }
    // The kept map is strictly increasing; publication ordering and the retained
    // decisive-row index therefore keep the same stable permutation.
    Ok(())
}

pub(super) struct NativeRetention<'s> {
    pub assessment: super::RecordingAssessment,
    pub document: AdmittedRecording,
    pub original_indices: Option<(Vec<usize>, usize)>,
    pub selection: super::RecordingSelection<'s>,
}

/// Prepare the settled safe owner before any native/evidence phase can refuse.
/// Admission fields remain absent until their actual retained storage is paid.
#[implements("FR-895-AC-58", "FR-895-AC-61", "FR-895-AC-5")]
pub(super) fn retain_native<'a, M: MemoryModel + 'static>(
    operations: &super::NativeRecordingOperations<M>,
    (input, protocol): (&super::CheckedPackage<'a, '_>, &super::CheckedProtocol<'a>),
    NativeRetention {
        mut assessment,
        mut document,
        original_indices,
        selection,
    }: NativeRetention<'_>,
    native: super::NativeSubject<'_, 'a, M>,
    before_prefix: impl FnOnce(
        &super::RecordingAssessment,
        &AdmittedRecording,
        Option<&NodeKey>,
    ) -> Result<Arc<RecordingConformanceOutput>, RecordingRefusal>,
) -> Result<Arc<super::RecordingAssessment>, RecordingRefusal> {
    let super::NativeSubject { system, .. } = native;
    if !same_original_scope(input, &document.protocol, system) {
        return Err(RecordingRefusal::fault(
            "recording-original-native-scope",
            "recording and native subject do not share their original checked owner",
        ));
    }
    let mut charge = |kind, amount| {
        (operations.charge)(native, kind, amount).map_err(RecordingRefusal::native_prefix_failure)
    };
    // Both handles must exist to preserve the prepared safe rows if later
    // ownership admission fails. No payload is retained by these empty slots.
    charge(NativeJoinChargeKind::Storage, PREPARED_HANDLES_STORAGE)?;
    let count = original_indices
        .as_ref()
        .map_or(document.observations.len(), |(_, count)| *count);
    document.original_count = count;
    if let Some((indices, _)) = original_indices {
        charge(ChargeKind::Work, indices.len() as u128 * 2 + 1)?;
        if indices.len() != document.observations.len()
            || indices.iter().any(|index| *index >= count)
            || indices.windows(2).any(|pair| pair[0] >= pair[1])
        {
            return Err(RecordingRefusal::fault(
                "recording-original-indices",
                "the original owner supplies sorted unique in-range indices",
            ));
        }
        remap_assessment_to_original(&mut assessment, &indices, &mut charge)?;
        document.original_indices = Some(indices);
    }
    let deciding_key = deciding_key(&assessment, protocol, &mut charge)?;
    let prepared = before_prefix(&assessment, &document, deciding_key);
    let mut preparation_refusal = None;
    assessment.safe_output = Some(match prepared {
        Ok(output) => output,
        Err(mut error) => match error.take_safe_output() {
            Some(output) => {
                preparation_refusal = Some(error);
                output
            }
            None => return Err(error),
        },
    });
    assessment.native = Some(Arc::new(RecordingNativeFacts {
        admitted: None,
        original_count: count,
        selected: None,
        authority: match preparation_refusal {
            Some(error) => NativeAuthority::OwnerRefused(error),
            None => incomplete(),
        },
        lifecycle: None,
    }));
    let mut owner = Arc::new(assessment);
    let facts = unique_facts(&mut owner)?;
    if matches!(facts.authority, NativeAuthority::OwnerRefused(_)) {
        // Original row projection succeeded, but later preparation stopped.
        // Keep that same output and error before retaining inputs or invoking
        // the original native prefix factory.
        return Ok(owner);
    }
    let retained = (|| {
        own_recording(operations, native, &document)?;
        if let Some(key) = document.execution_instance.as_ref() {
            own_workflow_key(operations, native, key)?;
        }
        if let Some(identity) = document.recording_identity.as_ref() {
            own_text(operations, native, &identity.authority)?;
            own_text(operations, native, &identity.identity)?;
        }
        let selected = retain_selected(
            operations,
            native,
            selection.execution_instance,
            selection.workflow_bindings,
            protocol.on_each,
        )?;
        if document.original_indices.is_none() {
            let length = document.observations.len();
            let mut indices = Vec::new();
            metadata_reserve(&mut indices, length, &mut charge)?;
            charge(ChargeKind::Work, length as u128)?;
            indices.extend(0..length);
            document.original_indices = Some(indices);
        }
        Ok(selected)
    })();
    match retained {
        Ok(selected) => {
            facts.admitted = Some(document);
            facts.selected = Some(selected);
        }
        Err(error) => facts.authority = NativeAuthority::OwnerRefused(error),
    }
    Ok(owner)
}

fn unique_facts(
    owner: &mut Arc<super::RecordingAssessment>,
) -> Result<&mut RecordingNativeFacts, RecordingRefusal> {
    Arc::get_mut(owner)
        .and_then(|assessment| assessment.native.as_mut())
        .and_then(Arc::get_mut)
        .ok_or_else(|| {
            RecordingRefusal::fault(
                "recording-native-facts-owner",
                "private native facts have one owner",
            )
        })
}

/// Keep the already prepared settled owner if another required artifact refuses.
pub(super) fn retain_owner_refusal(
    owner: &mut Arc<super::RecordingAssessment>,
    error: RecordingRefusal,
) -> Result<(), RecordingRefusal> {
    unique_facts(owner)?.authority = NativeAuthority::OwnerRefused(error);
    Ok(())
}

/// Transfer a failed partial owner into the already prepared settled owner.
pub(super) fn take_owner_refusal(
    owner: &mut Arc<super::RecordingAssessment>,
) -> Result<Option<RecordingRefusal>, RecordingRefusal> {
    let facts = unique_facts(owner)?;
    match std::mem::replace(&mut facts.authority, incomplete()) {
        NativeAuthority::OwnerRefused(error) => Ok(Some(error)),
        authority => {
            facts.authority = authority;
            Ok(None)
        }
    }
}

/// Qualify once, after the settled and all requested raw prefix owners exist.
#[implements("FR-895-AC-5")]
pub(super) fn qualify_native<'a, M: MemoryModel + 'static>(
    operations: &super::NativeRecordingOperations<M>,
    owner: &mut Arc<super::RecordingAssessment>,
    protocol: &super::CheckedProtocol<'a>,
    bytes: &[u8],
    native: super::NativeSubject<'_, 'a, M>,
) -> Result<(), RecordingRefusal> {
    let assessment = Arc::get_mut(owner).ok_or_else(|| {
        RecordingRefusal::fault(
            "recording-native-facts-owner",
            "private native facts have one owner",
        )
    })?;
    let closure = &assessment.closure;
    let facts = assessment
        .native
        .as_mut()
        .and_then(Arc::get_mut)
        .ok_or_else(|| {
            RecordingRefusal::fault(
                "recording-native-facts-owner",
                "private native facts have one owner",
            )
        })?;
    if !matches!(facts.authority, NativeAuthority::Incomplete { .. }) {
        return Ok(());
    }
    let Some(mut document) = facts.admitted.take() else {
        return Err(RecordingRefusal::fault(
            "recording-admitted-native-owner",
            "retained original fields",
        ));
    };
    let Some(indices) = document.original_indices.take() else {
        facts.admitted = Some(document);
        return Err(RecordingRefusal::fault(
            "recording-admitted-native-owner",
            "retained actual original indices",
        ));
    };
    let result = qualify_native_document(
        operations,
        facts,
        closure,
        protocol,
        bytes,
        native,
        AdmittedOriginal {
            document: &mut document,
            indices: &indices,
        },
    );
    document.original_indices = Some(indices);
    facts.admitted = Some(document);
    result
}

struct AdmittedOriginal<'s> {
    document: &'s mut AdmittedRecording,
    indices: &'s [usize],
}

#[implements("FR-895-AC-5")]
fn qualify_native_document<'a, M: MemoryModel + 'static>(
    operations: &super::NativeRecordingOperations<M>,
    facts: &mut RecordingNativeFacts,
    closure: &super::RecordingClosure,
    protocol: &super::CheckedProtocol<'a>,
    bytes: &[u8],
    native: super::NativeSubject<'_, 'a, M>,
    admitted: AdmittedOriginal<'_>,
) -> Result<(), RecordingRefusal> {
    let AdmittedOriginal { document, indices } = admitted;
    let super::NativeSubject {
        system,
        original,
        cancel,
        ..
    } = native;
    // Full N/final L is the only authority scope. A cut folded step does not
    // become a new native step, nor expose a future observation relationship.
    if document.observations.len() != facts.original_count {
        return Ok(());
    }
    let prepared = match prepare_native(
        operations,
        native,
        bytes,
        document,
        indices,
        facts.original_count,
    ) {
        Ok(prepared) => prepared,
        Err(error) => {
            facts.authority = if error.is_lifecycle_evidence() {
                NativeAuthority::EvidenceRefused(error)
            } else {
                NativeAuthority::OwnerRefused(error)
            };
            return Ok(());
        }
    };
    facts.lifecycle = prepared;
    let Some(prepared) = facts.lifecycle.as_mut() else {
        return Ok(());
    };
    let mut charge = |kind, amount| {
        (operations.charge)(native, kind, amount).map_err(RecordingRefusal::native_prefix_failure)
    };
    if let Err(error) = preserve_causality(document, indices, prepared, &mut charge) {
        facts.authority = if error.is_lifecycle_evidence() {
            NativeAuthority::EvidenceRefused(error)
        } else {
            NativeAuthority::OwnerRefused(error)
        };
        return Ok(());
    }
    let carrier = match facts.selected.as_ref() {
        Some(SelectedWorkflow::OnEach(carrier)) => carrier.as_ref(),
        Some(SelectedWorkflow::Origin(_)) => None,
        None => {
            return Err(RecordingRefusal::fault(
                "recording-selected-native-owner",
                "retained original selection",
            ));
        }
    };
    if let Err(error) = admit_carrier_with(
        document,
        indices,
        facts.original_count,
        carrier,
        Some(prepared),
        &mut charge,
    ) {
        facts.authority = if error.is_lifecycle_evidence() {
            NativeAuthority::EvidenceRefused(error)
        } else {
            NativeAuthority::OwnerRefused(error)
        };
        return Ok(());
    }
    let observed = crate::protocol_analysis::with_producer_native_protocol_prefix(
        system,
        original,
        prepared.initial_state,
        &prepared.steps,
        cancel,
        |prefix| {
            if protocol.on_each {
                inspect_on_each(
                    system,
                    &prefix,
                    protocol,
                    (document, indices),
                    closure,
                    prepared,
                    carrier,
                )
            } else {
                inspect_origin(
                    system,
                    &prefix,
                    protocol,
                    document,
                    closure,
                    (indices, facts.original_count),
                    prepared,
                )
            }
        },
    );
    facts.authority = match observed {
        Ok(Ok(authority)) => authority,
        Ok(Err(error)) | Err(error) => classify_prefix(error, prepared),
    };
    Ok(())
}
/// Borrow the actual delivery occurrence. A Send obtains its appended entry
/// from the original post-state; its supplied opaque label never names a slot.
#[implements("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-11")]
fn native_delivery<'p, M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    prefix: &ProducerNativeProtocolPrefixView<'p, M>,
    step: usize,
    instance: u64,
) -> Result<
    Option<(&'p fsl_eval::simulation::protocol::MessageOccurrence, u64)>,
    NativeProtocolPrefixRefusal,
> {
    prefix.admit_work(1)?;
    let transition = prefix
        .transition(step)
        .ok_or(NativeProtocolPrefixRefusal::Fault(
            "original delivery transition",
        ))?;
    if let Some(delivery) = transition.delivery() {
        return Ok(Some((delivery.message(), delivery.index())));
    }
    if transition.kind() != StepKind::Send {
        return Ok(None);
    }
    let (Some(message), Some(flow)) = (transition.message(), transition.queue_flow()) else {
        return Ok(None);
    };
    let Some(after) = prefix.checkpoint(step + 1) else {
        return Err(NativeProtocolPrefixRefusal::Fault(
            "original delivery post-state",
        ));
    };
    let Some(instance_upper) = system.recording_instances(after).size_hint().1 else {
        return Err(NativeProtocolPrefixRefusal::Fault(
            "original instance lookup bound",
        ));
    };
    // Fund each actual fixed-width instance lookup before the count/view call.
    prefix.admit_work(instance_upper as u128 + 1)?;
    let Some(queue_count) = system.recording_queue_count(after, instance) else {
        return Ok(None);
    };
    prefix.admit_work(instance_upper as u128 + 1)?;
    let Some(queues) = system.recording_queued_entries(after, instance) else {
        return Ok(None);
    };
    // The exact upper includes empty queue containers. Each inner iterator's
    // original length then covers its own entries before any next operation.
    prefix.admit_work(queue_count as u128 + 1)?;
    let mut found = None;
    for mut entries in queues {
        prefix.admit_work(entries.len() as u128 + 1)?;
        for (actual_message, delivery, bytes) in entries.by_ref() {
            prefix.admit_work(bytes.len() as u128 + flow.entry.len() as u128 + 1)?;
            if bytes == flow.entry && same_message(prefix, actual_message, message)? {
                if found.is_some() {
                    // Ambiguous retained entry ownership cannot authenticate a
                    // supplied delivery label, even when its bytes are equal.
                    return Ok(None);
                }
                found = Some((actual_message, delivery));
            }
        }
    }
    Ok(found)
}
/// Internal copies are covered through a genuine later correlated receive of
/// the actual new delivery, rather than a new offered recording fact arm.
#[implements("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-11")]
fn duplicate_covered<M: MemoryModel>(
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    document: &AdmittedRecording,
    indices: &[usize],
    prepared: &PreparedLifecycle,
    step: usize,
) -> Result<bool, NativeProtocolPrefixRefusal> {
    prefix.admit_work(1)?;
    let transition = prefix
        .transition(step)
        .ok_or(NativeProtocolPrefixRefusal::Fault(
            "original duplicate transition",
        ))?;
    if transition.kind() != StepKind::Duplicate {
        return Ok(false);
    }
    let Some(copy) = transition.delivery() else {
        return Ok(false);
    };
    let mut correlations = document.correlations.iter();
    loop {
        prefix.admit_work(1)?;
        let Some(correlation) = correlations.next() else {
            break;
        };
        let (Some(send), Some(receive)) = (
            document.observations.get(correlation.send),
            document.observations.get(correlation.receive),
        ) else {
            return Err(NativeProtocolPrefixRefusal::Fault(
                "original correlated observations",
            ));
        };
        if send.kind != ObservationKind::Send || receive.kind != ObservationKind::Receive {
            continue;
        }
        let (Some(send_step), Some(receive_step)) = (
            prepared.by_observation[indices[correlation.send]],
            prepared.by_observation[indices[correlation.receive]],
        ) else {
            continue;
        };
        if send_step >= step || receive_step <= step {
            continue;
        }
        let Some(send_message) = prefix.transition(send_step).and_then(|send| send.message())
        else {
            continue;
        };
        let Some(received) = prefix
            .transition(receive_step)
            .and_then(|receive| receive.delivery())
        else {
            continue;
        };
        if copy.index() == received.index()
            && same_message(prefix, copy.message(), received.message())?
            && same_message(prefix, copy.message(), send_message)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}
/// An original await's structural timeout is covered by a later actually bound
/// forward action of that same native thread. This initial form has no retained
/// registration or queue state whose independent changes could go unobserved.
#[implements("FSpec-FR-737-AC-10", "FSpec-FR-737-AC-11", "FR-895-AC-60")]
fn timeout_covered<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    prefix: &ProducerNativeProtocolPrefixView<'_, M>,
    protocol: &super::CheckedProtocol<'_>,
    instance: u64,
    (document, indices): (&AdmittedRecording, &[usize]),
    prepared: &PreparedLifecycle,
    step: usize,
) -> Result<bool, NativeProtocolPrefixRefusal> {
    prefix.admit_work(1)?;
    let transition = prefix
        .transition(step)
        .ok_or(NativeProtocolPrefixRefusal::Fault(
            "original await timeout transition",
        ))?;
    if transition.kind() != StepKind::Timeout {
        return Ok(false);
    }
    let Some(thread) = transition
        .thread()
        .filter(|thread| thread.instance == instance)
    else {
        return Ok(false);
    };
    let Some(text) = transition.node() else {
        return Ok(false);
    };
    // recording_control_node borrows the original program's node-text table.
    // Each comparison reads at most the offered text's length; the facade map
    // has one entry for every original reachable control on either route.
    prefix.admit_work(2)?;
    let controls = protocol
        .package_control_nodes
        .as_ref()
        .map_or(protocol.controls.controls().len(), BTreeMap::len);
    let lookup = (controls as u128 + 1)
        .checked_mul(text.len() as u128 + 1)
        .ok_or(NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
        ))?;
    prefix.admit_work(lookup)?;
    let Some(node) = native_control_node(system, prefix, protocol, step)? else {
        return Ok(false);
    };
    let mut declared = false;
    let mut awaits = protocol.awaits.iter();
    loop {
        prefix.admit_work(1)?;
        let Some(awaited) = awaits.next() else {
            break;
        };
        if awaited.node() == node {
            declared = true;
            break;
        }
    }
    if !declared {
        return Ok(false);
    }
    let mut queue_count = None;
    for checkpoint in [step, step + 1] {
        prefix.admit_work(1)?;
        let state = prefix
            .checkpoint(checkpoint)
            .ok_or(NativeProtocolPrefixRefusal::Fault(
                "original timeout checkpoint",
            ))?;
        prefix.admit_work(1)?;
        let Some(count) = system.recording_queue_count(state, instance) else {
            return Ok(false);
        };
        if queue_count.is_some_and(|before| before != count) {
            return Ok(false);
        }
        queue_count = Some(count);
        let Some(mut queues) = system.recording_queued_entries(state, instance) else {
            return Ok(false);
        };
        loop {
            prefix.admit_work(1)?;
            let Some(mut entries) = queues.next() else {
                break;
            };
            prefix.admit_work(1)?;
            if entries.next().is_some() {
                return Ok(false);
            }
        }
        let registrations = snapshots(system, prefix, checkpoint, instance)?;
        prefix.admit_work(1)?;
        if !registrations.is_empty() {
            return Ok(false);
        }
    }
    // The caller has already matched each offered forward class's record,
    // node, instance and exact original transition. This scan adds no causal
    // edge to the recording and supplies no time/clock observation.
    let mut observations = document.observations.iter().enumerate();
    loop {
        prefix.admit_work(1)?;
        let Some((position, observation)) = observations.next() else {
            break;
        };
        if !matches!(
            observation.kind,
            ObservationKind::Attempt
                | ObservationKind::Event
                | ObservationKind::Effect
                | ObservationKind::Commit
                | ObservationKind::Send
                | ObservationKind::Receive
                | ObservationKind::Finish
        ) {
            continue;
        }
        let original = *indices
            .get(position)
            .ok_or(NativeProtocolPrefixRefusal::Fault(
                "original timeout observation index",
            ))?;
        let Some(later) = prepared.by_observation.get(original).copied().flatten() else {
            continue;
        };
        if later <= step {
            continue;
        }
        let action = prefix
            .transition(later)
            .ok_or(NativeProtocolPrefixRefusal::Fault(
                "bound timeout continuation",
            ))?;
        if !physical_kind(observation.kind, action.kind()) {
            continue;
        }
        if let Some(path) = action.thread() {
            if same_path(prefix, thread, path)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[trace("FR-895-AC-58")]
    #[test]
    fn prepared_handles_storage_charge_is_unchanged() {
        assert_eq!(PREPARED_HANDLES_STORAGE, 1128);
    }

    #[test]
    #[trace("FR-895-AC-56", "FSpec-FR-737-AC-17")]
    fn duplicate_binding_scan_requires_work_before_selecting_the_second_entry() {
        let mut value = empty();
        value["lifecycle"] = zero_lifecycle();
        let mut prepared = prepare_structural(&mut admitted(value), &[], 0)
            .unwrap()
            .unwrap();
        prepared.by_observation = vec![Some(0), Some(0), Some(0), Some(1)];
        prepared.binding_positions = vec![Some(2), Some(0), Some(1), Some(3)];
        let denied = first_duplicate_entry(&prepared, 0, Err);
        assert_eq!(denied, Err(5));
        let admitted = first_duplicate_entry(&prepared, 0, |units| {
            assert_eq!(units, 5);
            Ok::<_, ()>(())
        });
        assert_eq!(admitted, Ok(Some(1)));
    }

    fn admitted(value: Value) -> AdmittedRecording {
        let input_bytes = serde_json::to_vec(&value).unwrap().len();
        let bytes = serde_json::to_vec(&value).unwrap();
        let mut document: super::super::RecordingDocument = serde_json::from_slice(&bytes).unwrap();
        super::super::bind_evidence_ranges(&mut document, &bytes).unwrap();
        AdmittedRecording {
            original_indices: None,
            original_count: document.observations.len(),
            join_tables: match document.join_tables {
                std::borrow::Cow::Owned(tables) => Some(tables),
                std::borrow::Cow::Borrowed(_) => None,
            },
            recording_identity: document._identity,
            input_bytes,
            protocol: document.protocol,
            execution_instance: document.execution_instance,
            observations: document.observations,
            local_order: document.local_order,
            correlations: document.correlations,
            lifecycle: document.lifecycle,
        }
    }

    fn empty() -> Value {
        json!({"format":"filament.protocol-recording/1","protocol":"P",
            "observations":[],"local_order":{},"correlations":[],
            "closure":{"state":"closed","premises":[]}})
    }

    fn zero_lifecycle() -> Value {
        json!({"initial_state":0,"prefix":[],"bindings":[],
            "horizon":{"observations":0,"checkpoint":0}})
    }

    #[test]
    #[trace("FSpec-FR-737-AC-9", "FSpec-FR-737-AC-10")]
    fn omitted_lifecycle_is_unavailable_and_present_null_is_invalid() {
        assert!(prepare_structural(&mut admitted(empty()), &[], 0)
            .unwrap()
            .is_none());
        let mut value = empty();
        value["lifecycle"] = Value::Null;
        let refused = prepare_structural(&mut admitted(value), &[], 0).unwrap_err();
        assert!(refused.is_lifecycle_evidence());
        assert_eq!(refused.cause(), "invalid-value");
        assert_eq!(refused.pointer(), Some("/lifecycle"));
    }

    #[test]
    #[trace("FSpec-FR-737-AC-9")]
    fn lifecycle_selectors_and_horizon_have_exact_original_loci() {
        for (field, invalid, pointer) in [
            ("initial_state", json!(-1), "/lifecycle/initial_state"),
            ("initial_state", json!("0"), "/lifecycle/initial_state"),
            (
                "initial_state",
                json!(9007199254740992_u64),
                "/lifecycle/initial_state",
            ),
            (
                "horizon",
                json!({"observations":1,"checkpoint":0}),
                "/lifecycle/horizon/observations",
            ),
            (
                "horizon",
                json!({"observations":0,"checkpoint":1}),
                "/lifecycle/horizon/checkpoint",
            ),
        ] {
            let mut value = empty();
            value["lifecycle"] = zero_lifecycle();
            value["lifecycle"][field] = invalid;
            let refused = prepare_structural(&mut admitted(value), &[], 0).unwrap_err();
            assert_eq!(refused.pointer(), Some(pointer));
            assert_eq!(refused.cause(), "invalid-value");
        }
    }

    #[test]
    #[trace("FSpec-FR-737-AC-7", "FSpec-FR-737-AC-8")]
    fn required_recovery_evidence_names_the_original_prefix_observation() {
        let mut value = empty();
        value["observations"] = json!([{"kind":"recovery","node":"Refund","role":"R"}]);
        let refused = prepare_structural(&mut admitted(value), &[7], 9).unwrap_err();
        assert_eq!(refused.pointer(), Some("/observations/7/evidence"));
        assert_eq!(refused.cause(), "missing-member");
    }

    #[test]
    #[trace("FSpec-FR-737-AC-9")]
    fn evidence_on_other_observation_kinds_is_invalid_even_if_null() {
        let mut value = empty();
        value["observations"] = json!([{"kind":"event","node":"Paid","role":"R","evidence":null}]);
        let refused = prepare_structural(&mut admitted(value), &[0], 1).unwrap_err();
        assert_eq!(refused.pointer(), Some("/observations/0/evidence"));
        assert_eq!(refused.cause(), "invalid-value");
    }

    #[test]
    #[trace("FSpec-FR-737-AC-4", "FSpec-FR-737-AC-5")]
    fn identity_difference_uses_declared_member_order_and_escapes_tokens() {
        let left: Observation =
            serde_json::from_value(json!({"kind":"effect","node":"Paid","role":"R",
            "keys":{"business_effect":{"id":1},"a~/b":0},"record":1,
            "occurrence":{"path":[],"ordinal":0}}))
            .unwrap();
        let mut right = left.clone();
        right.record = Some(json!(2));
        right.occurrence.as_mut().unwrap().ordinal = 1;
        assert_eq!(first_difference(&left, &right).as_deref(), Some("record"));
        right.keys.insert("a~/b".to_owned(), json!(1));
        assert_eq!(
            first_difference(&left, &right).as_deref(),
            Some("keys/a~0~1b")
        );
        right = left.clone();
        right.occurrence.as_mut().unwrap().ordinal = 1;
        assert_eq!(
            first_difference(&left, &right).as_deref(),
            Some("occurrence/ordinal")
        );
        right = left.clone();
        right.role_instance = Some(super::super::RecordingRoleInstance {
            authority: "A".to_owned(),
            identity: "B".to_owned(),
        });
        right.record = Some(json!(2));
        assert_eq!(
            first_difference(&left, &right).as_deref(),
            Some("role_instance")
        );
    }
    #[test]
    #[trace("FSpec-FR-737-AC-11")]
    fn missing_workflow_relationship_stays_incomplete_not_missing_member() {
        let mut value = empty();
        value["observations"] = json!([{"kind":"event","node":"Paid","role":"R",
            "instance":{"authority":"A","kind":"workflow-instance","identity":[1]}}]);
        let document = admitted(value);
        assert!(!admit_carrier(&document, &[7], 9, None, None).unwrap());
        let carrier = serde_json::from_value(json!({"authority":"A","entries":[]})).unwrap();
        assert!(!admit_carrier(&document, &[7], 9, Some(&carrier), None).unwrap());
    }

    /// An on-each observation without its own typed key, even with a
    /// selected entry, leaves relationship authority unavailable rather than
    /// refusing (FSpec FR-737 "Execution binding", AC-16).
    #[test]
    #[trace("FSpec-FR-737-AC-11", "FSpec-FR-737-AC-16")]
    fn an_observation_without_its_typed_key_leaves_the_relationship_unavailable() {
        let mut value = empty();
        value["observations"] = json!([{"kind":"recommend","node":"Advise","role":"R",
            "record":{}}]);
        let document = admitted(value);
        let carrier = serde_json::from_value(json!({"authority":"A","entries":[
            {"observation":0,"instance":{"authority":"A","kind":"workflow-instance","identity":[1]},"activation":0}
        ]}))
        .unwrap();
        assert!(!admit_carrier(&document, &[0], 1, Some(&carrier), None).unwrap());
    }

    #[test]
    #[trace("FSpec-FR-737-AC-11", "FSpec-FR-520-AC-23")]
    fn incremental_carrier_relationships_wait_for_original_observation_scope() {
        let mut value = empty();
        value["observations"] = json!([{"kind":"event","node":"Paid","role":"R",
            "instance":{"authority":"A","kind":"workflow-instance","identity":[1]}}]);
        let carrier = serde_json::from_value(json!({"authority":"A","entries":[
            {"observation":7,"instance":{"authority":"A","kind":"workflow-instance","identity":[1]},"activation":2},
            {"observation":8,"instance":{"authority":"B","kind":"workflow-instance","identity":[2]},"activation":2}
        ]})).unwrap();
        assert!(!admit_carrier(&admitted(value.clone()), &[7], 9, Some(&carrier), None).unwrap());
        value["observations"]
            .as_array_mut()
            .unwrap()
            .push(json!({"kind":"event","node":"Paid","role":"R",
            "instance":{"authority":"B","kind":"workflow-instance","identity":[2]}}));
        let refused =
            admit_carrier(&admitted(value), &[7, 8], 9, Some(&carrier), None).unwrap_err();
        assert!(refused.is_lifecycle_evidence());
        assert!(refused.is_selection());
        assert_eq!(
            refused.pointer(),
            Some("/workflow_bindings/entries/1/instance/authority")
        );
    }
}
