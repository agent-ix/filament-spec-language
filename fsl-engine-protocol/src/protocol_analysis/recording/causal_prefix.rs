// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed causal subsets of the original admitted recording.

use super::{
    AdmittedRecording, Observation, RecordingAssessment, RecordingClosure, RecordingRefusal,
};
use ix_trace_rs::implements;

// This sibling consumes the existing retained admission. It neither reparses a
// document nor chooses a separating-witness root or claims semantic replay.
#[implements("FR-895-AC-58", "FR-895-AC-61")]
pub(crate) fn recording_counterexample_indices_funded<
    M: fsl_eval::simulation::protocol::MemoryModel,
>(
    operations: &super::NativeRecordingOperations<M>,
    assessment: &RecordingAssessment,
    admitted: &AdmittedRecording,
    deciding_key: Option<&filament_exact::NodeKey>,
    native: super::NativeSubject<'_, '_, M>,
    at_least: usize,
) -> Result<(Vec<usize>, Option<usize>), RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind::Work;
    let mut charge = |kind, amount| {
        (operations.charge)(native, kind, amount).map_err(RecordingRefusal::native_prefix_failure)
    };
    charge(Work, 1)?;
    let decisive = assessment.decisive_obligation().ok_or_else(|| {
        RecordingRefusal::fault(
            "recording-counterexample-owner",
            "original decisive obligation absent",
        )
    })?;
    if deciding_key.is_none() {
        let detail = "the original decisive checked node is unavailable";
        charge(Work, detail.len() as u128)?;
        charge(
            filament_contract_model::NativeJoinChargeKind::Storage,
            detail.len() as u128,
        )?;
        return Err(RecordingRefusal::unavailable(detail));
    }
    let local_position = causal_local_position(assessment.trace_position, admitted, &mut charge)?;
    let order = causal_prefix_order_admitted(admitted, &mut charge)?;
    let through = if let Some(position) = local_position {
        // The cut holds the deciding observation and every witness of the
        // decisive row, and is at least as long as the caller asks.
        let mut through = causal_cut(&order, position, &mut charge)?;
        for witness in &decisive.witness {
            let witness = causal_local_position(Some(*witness), admitted, &mut charge)?;
            if let Some(witness) = witness {
                through = through.max(causal_cut(&order, witness, &mut charge)?);
            }
        }
        through.max(at_least).min(order.len())
    } else {
        // This exact ORIGINAL decision was selected before publication sorting.
        // The closed rule that produced its Violation/Missing/[] owns absence;
        // lack of a position alone is never the eligibility test.
        if !assessment.absence_is_eligible() {
            return Err(RecordingRefusal::fault(
                "recording-counterexample-owner",
                "decision has no observation or closed absence",
            ));
        }
        order.len()
    };
    let mut kept = causal_storage::<usize>(through, &mut charge)?;
    for index in &order[..through] {
        charge(Work, 1)?;
        kept.push(*index);
    }
    for at in 1..kept.len() {
        let mut cursor = at;
        while cursor > 0 {
            charge(Work, 1)?;
            if kept[cursor - 1] <= kept[cursor] {
                break;
            }
            charge(Work, 1)?;
            kept.swap(cursor - 1, cursor);
            cursor -= 1;
        }
    }
    // FR895AC61: the assessment remains untouched in original-array scope;
    // only the counterexample's actual compact array receives this position.
    let compact_position = local_position.map(|position| {
        kept.binary_search(&position)
            .expect("the actual deciding observation belongs to its prepared prefix")
    });
    Ok((kept, compact_position))
}

/// The shortest causal-order prefix length that contains `position`.
#[implements("FR-895-AC-61")]
fn causal_cut(
    order: &[usize],
    position: usize,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<usize, RecordingRefusal> {
    for (rank, index) in order.iter().copied().enumerate() {
        charge(filament_contract_model::NativeJoinChargeKind::Work, 1)?;
        if index == position {
            return Ok(rank + 1);
        }
    }
    Err(RecordingRefusal::fault(
        "recording-counterexample-owner",
        "deciding observation absent",
    ))
}

#[implements("FR-895-AC-58", "FR-895-AC-61")]
fn causal_local_position(
    original_position: Option<usize>,
    admitted: &AdmittedRecording,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<Option<usize>, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind::Work;
    // Rows have already been remapped exactly once by their original owner;
    // retained document relations remain in LOCAL observation-array scope.
    original_position
        .map(|original_position| {
            if let Some(indices) = &admitted.original_indices {
                for (local, original) in indices.iter().copied().enumerate() {
                    charge(Work, 1)?;
                    if original == original_position {
                        return Ok(local);
                    }
                }
            } else {
                charge(Work, 1)?;
                if original_position < admitted.observations.len() {
                    return Ok(original_position);
                }
            }
            Err(RecordingRefusal::fault(
                "recording-counterexample-owner",
                "deciding original observation absent from retained subset",
            ))
        })
        .transpose()
}

#[implements("FR-895-AC-58", "FR-895-AC-61")]
fn causal_original_indices(
    kept: &mut [usize],
    admitted: &AdmittedRecording,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<(), RecordingRefusal> {
    for index in kept {
        charge(filament_contract_model::NativeJoinChargeKind::Work, 1)?;
        if let Some(original_indices) = &admitted.original_indices {
            *index = *original_indices.get(*index).ok_or_else(|| {
                RecordingRefusal::fault(
                    "recording-counterexample-owner",
                    "local subset index has no original owner",
                )
            })?;
        }
    }
    Ok(())
}

fn causal_size_overflow() -> RecordingRefusal {
    RecordingRefusal::native_prefix_failure(
        fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
        ),
    )
}

#[implements("FR-895-AC-58")]
pub(super) fn causal_storage<T>(
    count: usize,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<Vec<T>, RecordingRefusal> {
    let bytes = count
        .checked_mul(std::mem::size_of::<T>())
        .ok_or_else(causal_size_overflow)?;
    charge(
        filament_contract_model::NativeJoinChargeKind::Storage,
        bytes as u128,
    )?;
    let mut result = Vec::new();
    result.try_reserve_exact(count).map_err(|_| {
        RecordingRefusal::native_prefix_failure(
            fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: bytes },
                ),
            ),
        )
    })?;
    Ok(result)
}

#[implements("FR-895-AC-58", "FR-895-AC-61")]
pub(super) fn causal_prefix_order_admitted(
    admitted: &AdmittedRecording,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<Vec<usize>, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind::Work;
    // Two sequential callbacks borrow the same admission function; this stack
    // cell owns no budget, token, policy or allocation.
    let meter = std::cell::RefCell::new(charge);
    meter.borrow_mut()(Work, 1)?;
    let count = admitted.observations.len();
    causal_prefix_order_core(
        count,
        |visit| {
            let mut orders = admitted.local_order.values();
            loop {
                meter.borrow_mut()(Work, 1)?;
                let Some(order) = orders.next() else {
                    break;
                };
                meter.borrow_mut()(Work, 1)?;
                let length = order.len();
                for position in 1..length {
                    meter.borrow_mut()(Work, 1)?;
                    let from = order[position - 1];
                    meter.borrow_mut()(Work, 1)?;
                    let to = order[position];
                    visit(from, to)?;
                }
            }
            let mut correlations = admitted.correlations.iter();
            loop {
                meter.borrow_mut()(Work, 1)?;
                let Some(pair) = correlations.next() else {
                    break;
                };
                meter.borrow_mut()(Work, 1)?;
                let from = pair.send;
                meter.borrow_mut()(Work, 1)?;
                let to = pair.receive;
                visit(from, to)?;
            }
            Ok(())
        },
        &mut |kind, amount| meter.borrow_mut()(kind, amount),
    )
}

// Both raw-value and retained-admission projections use this same causal order:
// local-order windows plus correlations, minimum array position on every ready
// tie, and cyclic remainder in original array order. Reservation uses actual Vec
// element sizes; it does not guess the private allocation layout of BTreeSet.
#[implements("FR-895-AC-58", "FR-895-AC-61")]
pub(super) fn causal_prefix_order_core(
    count: usize,
    edges: impl FnMut(
        &mut dyn FnMut(usize, usize) -> Result<(), RecordingRefusal>,
    ) -> Result<(), RecordingRefusal>,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<Vec<usize>, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind::Work;
    let (mut ordered, placed) = causal_extension(count, edges, |a, b| a < b, charge)?;
    for (position, placed) in placed.into_iter().enumerate() {
        charge(Work, 1)?;
        if !placed {
            ordered.push(position);
        }
    }
    Ok(ordered)
}

/// Successors, incoming counts and a fresh traversal mask.
type CausalGraph = (Vec<Vec<usize>>, Vec<usize>, Vec<bool>);

#[implements("FR-895-AC-58", "FR-895-AC-71")]
pub(super) fn causal_graph(
    count: usize,
    mut edges: impl FnMut(
        &mut dyn FnMut(usize, usize) -> Result<(), RecordingRefusal>,
    ) -> Result<(), RecordingRefusal>,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<CausalGraph, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind::Work;
    let mut capacities = causal_storage::<usize>(count, charge)?;
    for _ in 0..count {
        charge(Work, 1)?;
        capacities.push(0);
    }
    edges(&mut |from, to| {
        charge(Work, 1)?;
        if from < count && to < count {
            capacities[from] = capacities[from]
                .checked_add(1)
                .ok_or_else(causal_size_overflow)?;
        }
        Ok(())
    })?;
    let mut outgoing = causal_storage::<Vec<usize>>(count, charge)?;
    let mut indegree = causal_storage::<usize>(count, charge)?;
    let mut placed = causal_storage::<bool>(count, charge)?;
    for capacity in capacities {
        charge(Work, 1)?;
        outgoing.push(causal_storage::<usize>(capacity, charge)?);
        indegree.push(0);
        placed.push(false);
    }
    edges(&mut |from, to| {
        charge(Work, 1)?;
        if from >= count || to >= count {
            return Ok(());
        }
        for previous in &outgoing[from] {
            charge(Work, 1)?;
            if *previous == to {
                return Ok(());
            }
        }
        charge(Work, 1)?;
        outgoing[from].push(to);
        indegree[to] = indegree[to]
            .checked_add(1)
            .ok_or_else(causal_size_overflow)?;
        Ok(())
    })?;
    Ok((outgoing, indegree, placed))
}

/// Return the acyclic prefix and its membership. Only prefix replay appends
/// the blocked remainder. Each caller owns its own order on ready nodes.
#[implements("FR-895-AC-58", "FR-895-AC-61", "FR-895-AC-71")]
pub(super) fn causal_extension(
    count: usize,
    edges: impl FnMut(
        &mut dyn FnMut(usize, usize) -> Result<(), RecordingRefusal>,
    ) -> Result<(), RecordingRefusal>,
    precedes: impl Fn(usize, usize) -> bool,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<(Vec<usize>, Vec<bool>), RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind::Work;
    let (outgoing, mut indegree, mut placed) = causal_graph(count, edges, charge)?;
    let mut ready = causal_storage::<usize>(count, charge)?;
    let mut ordered = causal_storage::<usize>(count, charge)?;
    for (position, degree) in indegree.iter().copied().enumerate() {
        charge(Work, 1)?;
        if degree == 0 {
            ready.push(position);
        }
    }
    while !ready.is_empty() {
        let mut minimum = 0;
        for position in 1..ready.len() {
            charge(Work, 1)?;
            if precedes(ready[position], ready[minimum]) {
                minimum = position;
            }
        }
        charge(Work, 1)?;
        let position = ready.swap_remove(minimum);
        ordered.push(position);
        placed[position] = true;
        for target in outgoing[position].iter().copied() {
            charge(Work, 1)?;
            indegree[target] -= 1;
            if indegree[target] == 0 {
                ready.push(target);
            }
        }
    }
    Ok((ordered, placed))
}

/// Serialize a genuine selected causal subset for the original incremental owner.
/// Its caller retains the same kept vector as the existing original-index argument.
#[implements("FR-895-AC-58", "FR-895-AC-61")]
pub(crate) fn recording_prefix_bytes_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    operations: &super::NativeRecordingOperations<M>,
    assessment: &RecordingAssessment,
    admitted: &AdmittedRecording,
    kept: &[usize],
    native: super::NativeSubject<'_, '_, M>,
) -> Result<Vec<u8>, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let mut charge = |kind, amount| {
        (operations.charge)(native, kind, amount).map_err(RecordingRefusal::native_prefix_failure)
    };
    prefix_check_kept(admitted, kept, &mut charge)?;
    // The first existing serializer pass scans the actual admitted input's
    // dynamic strings. Its sink only counts; no encoded buffer exists yet.
    charge(K::Work, admitted.input_bytes as u128)?;
    let value = BorrowedRecordingPrefix {
        closure: &assessment.closure,
        admitted,
        kept,
    };
    let mut count = RecordingPrefixCount {
        bytes: 0,
        poll: &mut || charge(K::Work, 0),
        failure: None,
    };
    if serde_json::to_writer(&mut count, &value).is_err() {
        return Err(count.failure.take().unwrap_or_else(causal_size_overflow));
    }
    let bytes = count.bytes;
    charge(K::Work, bytes as u128)?;
    charge(K::Storage, bytes as u128)?;
    let mut output = Vec::new();
    output.try_reserve_exact(bytes).map_err(|_| {
        RecordingRefusal::native_prefix_failure(
            fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: bytes },
                ),
            ),
        )
    })?;
    let mut sink = RecordingPrefixBytes {
        output: &mut output,
        bound: bytes,
        poll: &mut || charge(K::Work, 0),
        failure: None,
    };
    if serde_json::to_writer(&mut sink, &value).is_err() {
        return Err(sink.failure.take().unwrap_or_else(|| {
            RecordingRefusal::fault(
                "recording-counterexample-encoding",
                "the admitted recording changed between its borrowed encoding passes",
            )
        }));
    }
    charge(K::Work, 0)?;
    Ok(output)
}

struct RecordingPrefixCount<'a> {
    bytes: usize,
    poll: &'a mut dyn FnMut() -> Result<(), RecordingRefusal>,
    failure: Option<RecordingRefusal>,
}
impl std::io::Write for RecordingPrefixCount<'_> {
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        if let Err(error) = (self.poll)() {
            self.failure = Some(error);
            return Err(std::io::Error::from(std::io::ErrorKind::Other));
        }
        self.bytes = self
            .bytes
            .checked_add(bytes.len())
            .ok_or_else(|| std::io::Error::from(std::io::ErrorKind::OutOfMemory))?;
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}
struct RecordingPrefixBytes<'a> {
    output: &'a mut Vec<u8>,
    bound: usize,
    poll: &'a mut dyn FnMut() -> Result<(), RecordingRefusal>,
    failure: Option<RecordingRefusal>,
}
impl std::io::Write for RecordingPrefixBytes<'_> {
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        if let Err(error) = (self.poll)() {
            self.failure = Some(error);
            return Err(std::io::Error::from(std::io::ErrorKind::Other));
        }
        if bytes.len() > self.bound.saturating_sub(self.output.len()) {
            return Err(std::io::Error::from(std::io::ErrorKind::OutOfMemory));
        }
        self.output.extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

// These borrowed views are serializers of the existing admitted fields. They
// own no input, identity, context, JSON mirror or independently asserted fact.
macro_rules! recording_fields {
    ($prefix:expr, $emit:ident) => {{
        let prefix = $prefix;
        $emit!(text, "format", "filament.protocol-recording/1");
        $emit!(text, "protocol", prefix.admitted.protocol.as_str());
        if let Some(identity) = &prefix.admitted.recording_identity {
            $emit!(identity, "identity", identity);
        }
        if let Some(instance) = &prefix.admitted.execution_instance {
            $emit!(workflow_instance, "execution_instance", instance);
        }
        $emit!(observations, "observations", prefix);
        $emit!(orders, "local_order", prefix);
        $emit!(correlations, "correlations", prefix);
        $emit!(closure, "closure", prefix);
        if let Some(lifecycle) = &prefix.admitted.lifecycle {
            $emit!(lifecycle, "lifecycle", (prefix, lifecycle));
        }
    }};
}

macro_rules! observation_fields {
    ($observation:expr, $kept:expr, $count:expr, $emit:ident) => {{
        let observation = $observation;
        $emit!(text, "kind", observation.kind.label());
        $emit!(text, "node", observation.node.as_str());
        $emit!(text, "role", observation.role.as_str());
        if let Some(instance) = &observation.instance {
            $emit!(workflow_instance, "instance", instance);
        }
        if let Some(instance) = &observation.role_instance {
            $emit!(role_instance, "role_instance", instance);
        }
        if !observation.keys.is_empty() {
            $emit!(json_map, "keys", &observation.keys);
        }
        if let Some(value) = &observation.record {
            $emit!(json, "record", value);
        }
        if let Some(value) = &observation.outcome {
            $emit!(text, "outcome", value.as_str());
        }
        if !observation.clocks.is_empty() {
            $emit!(json_map, "clocks", &observation.clocks);
        }
        if let Some(value) = &observation.occurrence {
            $emit!(occurrence, "occurrence", value);
        }
        if let Some(value) = &observation.evidence {
            $emit!(evidence, "evidence", (&value.value, $kept, $count));
        }
    }};
}

macro_rules! identity_fields {
    ($identity:expr, $emit:ident) => {{
        let identity = $identity;
        $emit!(text, "authority", identity.authority.as_str());
        $emit!(text, "identity", identity.identity.as_str());
    }};
}

macro_rules! occurrence_fields {
    ($occurrence:expr, $emit:ident) => {{
        let occurrence = $occurrence;
        $emit!(json, "path", &occurrence.path);
        $emit!(occurrence_ordinal, "ordinal", &occurrence.ordinal);
    }};
}

macro_rules! closure_fields {
    ($prefix:expr, $emit:ident) => {{
        let prefix = $prefix;
        let whole = prefix.kept.len() == prefix.admitted.observations.len();
        $emit!(
            text,
            "state",
            if whole {
                prefix.closure.state.as_str()
            } else {
                "open"
            }
        );
        $emit!(
            closure_premises,
            "premises",
            if whole {
                prefix.closure.premises.as_slice()
            } else {
                &[]
            }
        );
    }};
}

macro_rules! correlation_fields {
    ($pair:expr, $emit:ident) => {{
        let pair = $pair;
        $emit!(compact_index, "send", &pair.0);
        $emit!(compact_index, "receive", &pair.1);
    }};
}

struct BorrowedRecordingPrefix<'a> {
    closure: &'a RecordingClosure,
    admitted: &'a AdmittedRecording,
    kept: &'a [usize],
}
impl serde::Serialize for BorrowedRecordingPrefix<'_> {
    #[implements("FR-895-AC-57", "FR-895-AC-61")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(None)?;
        macro_rules! emit {
            (text, $name:literal, $value:expr) => {
                map.serialize_entry($name, $value)?
            };
            (workflow_instance, $name:literal, $value:expr) => {
                map.serialize_entry($name, $value)?
            };
            (role_instance, $name:literal, $value:expr) => {
                map.serialize_entry($name, $value)?
            };
            (occurrence_ordinal, $name:literal, $value:expr) => {
                map.serialize_entry($name, $value)?
            };
            (closure_premises, $name:literal, $value:expr) => {
                map.serialize_entry($name, $value)?
            };
            (compact_index, $name:literal, $value:expr) => {
                map.serialize_entry($name, $value)?
            };
            (identity, $name:literal, $value:expr) => {
                map.serialize_entry($name, &BorrowedRecordingIdentity($value))?
            };
            (observations, $name:literal, $value:expr) => {
                map.serialize_entry($name, &BorrowedPrefixObservations($value))?
            };
            (orders, $name:literal, $value:expr) => {
                map.serialize_entry($name, &BorrowedPrefixOrders($value))?
            };
            (correlations, $name:literal, $value:expr) => {
                map.serialize_entry($name, &BorrowedPrefixCorrelations($value))?
            };
            (closure, $name:literal, $value:expr) => {
                map.serialize_entry($name, &BorrowedPrefixClosure($value))?
            };
            (lifecycle, $name:literal, $value:expr) => {
                map.serialize_entry($name, &BorrowedPrefixLifecycle(($value).0, ($value).1))?
            };
        }
        recording_fields!(self, emit);
        map.end()
    }
}
struct BorrowedRecordingIdentity<'a>(&'a fsl_semantics::model::observation::DocumentRef);
impl serde::Serialize for BorrowedRecordingIdentity<'_> {
    #[implements("FR-895-AC-57")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(2))?;
        macro_rules! emit {
            ($kind:ident, $name:literal, $value:expr) => {
                map.serialize_entry($name, $value)?
            };
        }
        identity_fields!(self.0, emit);
        map.end()
    }
}

struct BorrowedPrefixObservations<'a>(&'a BorrowedRecordingPrefix<'a>);
impl serde::Serialize for BorrowedPrefixObservations<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.0.kept.len()))?;
        for index in self.0.kept {
            seq.serialize_element(&BorrowedPrefixObservation(
                &self.0.admitted.observations[*index],
                self.0.kept,
                self.0.admitted.observations.len(),
            ))?;
        }
        seq.end()
    }
}
struct BorrowedPrefixObservation<'a>(&'a Observation, &'a [usize], usize);
impl serde::Serialize for BorrowedPrefixObservation<'_> {
    #[implements("FR-895-AC-57", "FR-895-AC-61")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(None)?;
        macro_rules! emit {
            (evidence, $name:literal, $value:expr) => {
                map.serialize_entry(
                    $name,
                    &BorrowedPrefixEvidence(($value).0, ($value).1, ($value).2),
                )?
            };
            (occurrence, $name:literal, $value:expr) => {
                map.serialize_entry($name, &BorrowedPrefixOccurrence($value))?
            };
            ($kind:ident, $name:literal, $value:expr) => {
                map.serialize_entry($name, $value)?
            };
        }
        observation_fields!(self.0, self.1, self.2, emit);
        map.end()
    }
}
struct BorrowedPrefixOccurrence<'a>(&'a super::EffectOccurrenceDocument);
impl serde::Serialize for BorrowedPrefixOccurrence<'_> {
    #[implements("FR-895-AC-57")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(2))?;
        macro_rules! emit {
            ($kind:ident,$name:literal,$value:expr) => {
                map.serialize_entry($name, $value)?
            };
        }
        occurrence_fields!(self.0, emit);
        map.end()
    }
}
struct BorrowedPrefixOrders<'a>(&'a BorrowedRecordingPrefix<'a>);
struct BorrowedPrefixOrder<'a>(&'a [usize], &'a [usize]);
impl serde::Serialize for BorrowedPrefixOrders<'_> {
    #[implements("FR-895-AC-61")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(self.0.admitted.local_order.len()))?;
        for (role, order) in &self.0.admitted.local_order {
            map.serialize_entry(role, &BorrowedPrefixOrder(order, self.0.kept))?;
        }
        map.end()
    }
}
impl serde::Serialize for BorrowedPrefixOrder<'_> {
    #[implements("FR-895-AC-61")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(None)?;
        for index in self.0 {
            if let Ok(compact) = self.1.binary_search(index) {
                seq.serialize_element(&compact)?;
            }
        }
        seq.end()
    }
}
struct BorrowedPrefixCorrelations<'a>(&'a BorrowedRecordingPrefix<'a>);
struct BorrowedPrefixCorrelation(usize, usize);
impl serde::Serialize for BorrowedPrefixCorrelations<'_> {
    #[implements("FR-895-AC-61")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(None)?;
        for pair in &self.0.admitted.correlations {
            if let (Ok(send), Ok(receive)) = (
                self.0.kept.binary_search(&pair.send),
                self.0.kept.binary_search(&pair.receive),
            ) {
                seq.serialize_element(&BorrowedPrefixCorrelation(send, receive))?;
            }
        }
        seq.end()
    }
}
impl serde::Serialize for BorrowedPrefixCorrelation {
    #[implements("FR-895-AC-61")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(2))?;
        macro_rules! emit {
            ($kind:ident, $name:literal, $value:expr) => {
                map.serialize_entry($name, $value)?
            };
        }
        correlation_fields!(self, emit);
        map.end()
    }
}
struct BorrowedPrefixClosure<'a>(&'a BorrowedRecordingPrefix<'a>);
impl serde::Serialize for BorrowedPrefixClosure<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(2))?;
        macro_rules! emit {
            ($kind:ident, $name:literal, $value:expr) => {
                map.serialize_entry($name, $value)?
            };
        }
        closure_fields!(self.0, emit);
        map.end()
    }
}
struct BorrowedPrefixLifecycle<'a>(&'a BorrowedRecordingPrefix<'a>, &'a serde_json::Value);
struct BorrowedPrefixBindings<'a>(&'a [usize], &'a serde_json::Value, usize);
struct BorrowedPrefixBinding<'a>(usize, &'a serde_json::Value);
struct BorrowedPrefixHorizon<'a>(usize, &'a serde_json::Value, usize);
impl serde::Serialize for BorrowedPrefixLifecycle<'_> {
    #[implements("FR-895-AC-61")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let Some(fields) = self.1.as_object() else {
            return self.1.serialize(serializer);
        };
        let mut map = serializer.serialize_map(Some(fields.len()))?;
        for (field, value) in fields {
            match prefix_lifecycle_member(field) {
                PrefixLifecycleMember::Bindings => map.serialize_entry(
                    field,
                    &BorrowedPrefixBindings(self.0.kept, value, self.0.admitted.observations.len()),
                )?,
                PrefixLifecycleMember::Horizon => map.serialize_entry(
                    field,
                    &BorrowedPrefixHorizon(
                        self.0.kept.len(),
                        value,
                        self.0.admitted.observations.len(),
                    ),
                )?,
                PrefixLifecycleMember::Other => map.serialize_entry(field, value)?,
            }
        }
        map.end()
    }
}
impl serde::Serialize for BorrowedPrefixBindings<'_> {
    #[implements("FR-895-AC-61")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let Some(values) = self.1.as_array() else {
            return self.1.serialize(serializer);
        };
        let mut seq = serializer.serialize_seq(None)?;
        for value in values {
            match prefix_binding(value, self.0, self.2) {
                PrefixBinding::Keep => seq.serialize_element(value)?,
                PrefixBinding::Compact(index) => {
                    seq.serialize_element(&BorrowedPrefixBinding(index, value))?
                }
                PrefixBinding::Omit => {}
            }
        }
        seq.end()
    }
}
impl serde::Serialize for BorrowedPrefixBinding<'_> {
    #[implements("FR-895-AC-61")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let Some(fields) = self.1.as_object() else {
            return self.1.serialize(serializer);
        };
        let mut map = serializer.serialize_map(Some(fields.len()))?;
        for (field, value) in fields {
            if prefix_binding_observation(field) {
                map.serialize_entry(field, &self.0)?;
            } else {
                map.serialize_entry(field, value)?;
            }
        }
        map.end()
    }
}
impl serde::Serialize for BorrowedPrefixHorizon<'_> {
    #[implements("FR-895-AC-61")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let Some(fields) = self.1.as_object() else {
            return self.1.serialize(serializer);
        };
        let mut map = serializer.serialize_map(Some(fields.len()))?;
        for (field, value) in fields {
            if prefix_horizon_replaced(field, value, self.2) {
                map.serialize_entry(field, &self.0)?;
            } else {
                map.serialize_entry(field, value)?;
            }
        }
        map.end()
    }
}

#[cfg(test)]
mod funded_causal_prefix_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-895-AC-58")]
    fn funded_causal_scratch_retains_array_ties_duplicate_edges_and_cyclic_remainder() {
        use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
        use std::sync::{Arc, Mutex};
        let original = (
            Arc::new(Mutex::new(NativeJoinBudget::new(1_000, 10_000))),
            filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: 10_000,
            },
        );
        let cancel = filament_exact::Cancel::new();
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(3),
            form: "recording_causal_prefix",
        };
        let order = causal_prefix_order_core(
            6,
            |visit| {
                for (from, to) in [(2, 0), (3, 1), (4, 5), (5, 4), (2, 0), (3, 0)] {
                    visit(from, to)?;
                }
                Ok(())
            },
            &mut |kind, amount| {
                fsl_replay_base::proof_result::native_prefix_refusal::admit_recording_read_charge(
                    &original, &cancel, kind, amount, locus,
                )
                .map_err(RecordingRefusal::native_prefix_failure)
            },
        )
        .unwrap();
        assert_eq!(order, vec![2, 3, 0, 1, 4, 5]);
        let budget = original.0.lock().unwrap();
        assert!(budget.consumed().work > 0);
        assert!(budget.consumed().storage > 0);
    }

    #[test]
    #[trace("FR-895-AC-57", "FR-895-AC-58")]
    fn original_first_denial_stops_causal_scratch_before_reserve_even_after_cancel() {
        use filament_contract_model::{
            NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
        };
        use std::sync::{Arc, Mutex};
        let original = (
            Arc::new(Mutex::new(NativeJoinBudget::new(2, 10_000))),
            filament_semantic_value::identity_limits::IdentityLimits {
                input_bytes: 10_000,
            },
        );
        let cancel = filament_exact::Cancel::new();
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(3),
            form: "recording_causal_prefix",
        };
        fsl_replay_base::proof_result::native_prefix_refusal::admit_recording_read_charge(
            &original,
            &cancel,
            NativeJoinChargeKind::Work,
            2,
            locus,
        )
        .unwrap();
        let denied =
            fsl_replay_base::proof_result::native_prefix_refusal::admit_recording_read_charge(
                &original,
                &cancel,
                NativeJoinChargeKind::Work,
                1,
                locus,
            )
            .unwrap_err();
        cancel.cancel(filament_exact::CancelCause::Deadline);
        let stopped = causal_prefix_order_core(6, |_| Ok(()), &mut |kind, amount| {
            fsl_replay_base::proof_result::native_prefix_refusal::admit_recording_read_charge(
                &original, &cancel, kind, amount, locus,
            )
            .map_err(RecordingRefusal::native_prefix_failure)
        })
        .unwrap_err();
        assert_eq!(stopped.native_prefix(), Some(&denied));
        assert_eq!(original.0.lock().unwrap().consumed().storage, 0);
    }
}

#[cfg(test)]
mod retained_prefix_encoding_tests {
    use super::super::RecordingDocument;
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FR-895-AC-61")]
    fn compact_recording_scope_maps_each_reference_and_keeps_owned_number_tokens() {
        let bytes = br#"{"format":"filament.protocol-recording/1","protocol":"P","observations":[
            {"kind":"event","node":"P::a","role":"A","record":1.50},
            {"kind":"event","node":"P::b","role":"B"},
            {"kind":"event","node":"P::c","role":"A"},
            {"kind":"activate","node":"P::d","role":"B","evidence":{"trigger":1,"definition":{"retained":1.50}}}],
            "local_order":{"A":[0,2],"B":[1,3]},"correlations":[{"send":2,"receive":0},{"send":1,"receive":3}],
            "closure":{"state":"closed","premises":[]},
            "lifecycle":{"initial_state":0,"prefix":[],"bindings":[{"observation":0,"checkpoint":0},{"observation":1,"checkpoint":0},{"observation":2,"checkpoint":0},{"observation":3,"checkpoint":0}],"horizon":{"observations":4,"checkpoint":0}}}"#;
        let raw: RecordingDocument = serde_json::from_slice(bytes).unwrap();
        let original_count = raw.observations.len();
        let closure = RecordingClosure {
            state: raw.closure.state,
            premises: raw.closure.premises,
            producer: "recorder",
        };
        let admitted = AdmittedRecording {
            input_bytes: bytes.len(),
            recording_identity: raw._identity,
            protocol: raw.protocol,
            execution_instance: raw.execution_instance,
            observations: raw.observations,
            local_order: raw.local_order,
            correlations: raw.correlations,
            lifecycle: raw.lifecycle,
            join_tables: None,
            original_indices: None,
            original_count,
        };
        // These are both original-array permutations of a causal deciding prefix;
        // the compact wire must not retain the original full-array numbers.
        for (kept, order, correlations) in [
            (
                &[0_usize, 2][..],
                json!({"A":[0,1],"B":[]}),
                json!([{"send":1,"receive":0}]),
            ),
            (
                &[1_usize, 3][..],
                json!({"A":[],"B":[0,1]}),
                json!([{"send":0,"receive":1}]),
            ),
        ] {
            let view = BorrowedRecordingPrefix {
                closure: &closure,
                admitted: &admitted,
                kept,
            };
            let encoded = serde_json::to_vec(&view).unwrap();
            let projected: serde_json::Value = serde_json::from_slice(&encoded).unwrap();
            assert_eq!(projected["local_order"], order);
            assert_eq!(projected["correlations"], correlations);
            assert_eq!(
                projected["lifecycle"]["bindings"],
                json!([{"observation":0,"checkpoint":0},{"observation":1,"checkpoint":0}])
            );
            assert_eq!(projected["lifecycle"]["horizon"]["observations"], 2);
            assert_eq!(projected["closure"], json!({"state":"open","premises":[]}));
            if kept[0] == 1 {
                assert_eq!(projected["observations"][1]["evidence"]["trigger"], 0);
                assert_eq!(
                    admitted.observations[3].evidence.as_ref().unwrap().value["trigger"],
                    1
                );
            }
            if kept[0] == 0 {
                assert!(std::str::from_utf8(&encoded)
                    .unwrap()
                    .contains("\"record\":1.50"));
            }
        }
        assert_eq!(admitted.local_order["A"], vec![0, 2]);
        assert_eq!(admitted.correlations[0].send, 2);
        assert_eq!(
            admitted.lifecycle.as_ref().unwrap()["horizon"]["observations"],
            4
        );
        let whole = [0, 1, 2, 3];
        let encoded = serde_json::to_value(BorrowedRecordingPrefix {
            closure: &closure,
            admitted: &admitted,
            kept: &whole,
        })
        .unwrap();
        assert_eq!(encoded["closure"]["state"], "closed");
        assert_eq!(encoded["lifecycle"]["horizon"]["observations"], 4);
    }
    #[test]
    #[trace("FR-895-AC-58", "FR-895-AC-61")]
    fn sparse_original_scope_uses_local_causal_prefix_and_compact_witness_position() {
        use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
        use std::sync::{Arc, Mutex};
        let bytes = br#"{"format":"filament.protocol-recording/1","protocol":"P","observations":[
            {"kind":"event","node":"P::a","role":"A"},
            {"kind":"event","node":"P::b","role":"A"},
            {"kind":"event","node":"P::c","role":"A"},
            {"kind":"activate","node":"P::d","role":"A","evidence":{"trigger":1}},
            {"kind":"event","node":"P::e","role":"A"}],
            "local_order":{"A":[0,1,2,3,4]},"correlations":[{"send":0,"receive":3}],
            "closure":{"state":"open","premises":[]}}"#;
        let raw: RecordingDocument = serde_json::from_slice(bytes).unwrap();
        let admitted = AdmittedRecording {
            input_bytes: bytes.len(),
            recording_identity: raw._identity,
            protocol: raw.protocol,
            execution_instance: raw.execution_instance,
            observations: raw.observations,
            local_order: raw.local_order,
            correlations: raw.correlations,
            lifecycle: raw.lifecycle,
            join_tables: None,
            original_indices: Some(vec![1, 2, 4, 5, 6]),
            original_count: 7,
        };
        let original = (
            Arc::new(Mutex::new(NativeJoinBudget::new(100_000, 100_000))),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        let cancel = filament_exact::Cancel::new();
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(0),
            form: "sparse_causal_scope",
        };
        let mut charge = |kind, amount| {
            fsl_replay_base::proof_result::native_prefix_refusal::admit_recording_read_charge(
                &original, &cancel, kind, amount, locus,
            )
            .map_err(RecordingRefusal::native_prefix_failure)
        };
        let local = causal_local_position(Some(5), &admitted, &mut charge)
            .unwrap()
            .unwrap();
        assert_eq!(local, 3);
        let order = causal_prefix_order_admitted(&admitted, &mut charge).unwrap();
        let through = order.iter().position(|index| *index == local).unwrap() + 1;
        let mut kept = causal_storage::<usize>(through, &mut charge).unwrap();
        kept.extend_from_slice(&order[..through]);
        let compact = kept.binary_search(&local).unwrap();
        assert_eq!(compact, 3);
        assert_eq!(admitted.original_indices.as_ref().unwrap()[1], 2);
        let closure = RecordingClosure {
            state: "open".to_owned(),
            premises: vec![],
            producer: "recorder",
        };
        let encoded = serde_json::to_value(BorrowedRecordingPrefix {
            closure: &closure,
            admitted: &admitted,
            kept: &kept,
        })
        .unwrap();
        // Original observation 2 owns local trigger 1; this causal prefix keeps
        // local 1 at compact 1. No original index is applied to raw local fields.
        assert_eq!(encoded["observations"][3]["evidence"]["trigger"], 1);
        assert_eq!(encoded["observations"].as_array().unwrap().len(), 4);
        assert_eq!(encoded["local_order"], json!({"A":[0,1,2,3]}));
        assert_eq!(encoded["correlations"], json!([{"send":0,"receive":3}]));
        causal_original_indices(&mut kept, &admitted, &mut charge).unwrap();
        assert_eq!(kept, vec![1, 2, 4, 5]);
        assert_eq!(
            admitted.original_indices.as_deref(),
            Some(&[1, 2, 4, 5, 6][..])
        );
        assert!(causal_local_position(Some(0), &admitted, &mut charge).is_err());
    }
}

macro_rules! owned_prefix_value {
    (workflow_instance, $value:expr, $system:expr, $original:expr, $cancel:expr, $locus:expr, $charge:expr, $operations:expr, $native:expr) => {
        ($operations.project_workflow_instance)($native, $value)
            .map_err(RecordingRefusal::native_prefix_failure)
    };
    (role_instance, $value:expr, $system:expr, $original:expr, $cancel:expr, $locus:expr, $charge:expr, $operations:expr, $native:expr) => {
        ($operations.project_role_instance)($native, $value)
            .map_err(RecordingRefusal::native_prefix_failure)
    };
    (occurrence_ordinal, $value:expr, $system:expr, $original:expr, $cancel:expr, $locus:expr, $charge:expr, $operations:expr, $native:expr) => {
        ($operations.project_occurrence_ordinal)($native, $value)
            .map_err(RecordingRefusal::native_prefix_failure)
    };
    (closure_premises, $value:expr, $system:expr, $original:expr, $cancel:expr, $locus:expr, $charge:expr, $operations:expr, $native:expr) => {
        ($operations.project_premises)($native, $value)
            .map_err(RecordingRefusal::native_prefix_failure)
    };
    (compact_index, $value:expr, $system:expr, $original:expr, $cancel:expr, $locus:expr, $charge:expr, $operations:expr, $native:expr) => {
        ($operations.project_compact_index)($native, $value)
            .map_err(RecordingRefusal::native_prefix_failure)
    };
    (json, $value:expr, $system:expr, $original:expr, $cancel:expr, $locus:expr, $charge:expr, $operations:expr, $native:expr) => {
        crate::protocol_analysis::native_prefix::clone_recording_read_json(
            $original, $cancel, $value, $locus,
        )
        .map_err(RecordingRefusal::native_prefix_failure)
    };
    ($kind:ident, $value:expr, $system:expr, $original:expr, $cancel:expr, $locus:expr, $charge:expr, $operations:expr, $native:expr) => {
        owned_prefix_dispatch!(
            $kind,
            $value,
            $system,
            $original,
            $cancel,
            $locus,
            $charge,
            $operations,
            $native
        )
    };
}
macro_rules! owned_prefix_dispatch {
    (text, $v:expr, $s:expr, $o:expr, $c:expr, $l:expr, $charge:expr, $operations:expr, $native:expr) => {
        prefix_owned_text($v, $charge)
    };
    (json_map, $v:expr, $s:expr, $o:expr, $c:expr, $l:expr, $charge:expr, $operations:expr, $native:expr) => {
        prefix_owned_json_map($v, $s, $o, $c, $l, $charge)
    };
    (identity, $v:expr, $s:expr, $o:expr, $c:expr, $l:expr, $charge:expr, $operations:expr, $native:expr) => {
        prefix_owned_identity($v, $s, $o, $c, $l, $charge)
    };
    (occurrence, $v:expr, $s:expr, $o:expr, $c:expr, $l:expr, $charge:expr, $operations:expr, $native:expr) => {
        prefix_owned_occurrence($v, $s, $o, $c, $l, $charge, $operations, $native)
    };
    (observations, $v:expr, $s:expr, $o:expr, $c:expr, $l:expr, $charge:expr, $operations:expr, $native:expr) => {
        prefix_owned_observations($v, $s, $o, $c, $l, $charge, $operations, $native)
    };
    (orders, $v:expr, $s:expr, $o:expr, $c:expr, $l:expr, $charge:expr, $operations:expr, $native:expr) => {
        prefix_owned_orders($v, $s, $o, $c, $l, $charge, $operations, $native)
    };
    (correlations, $v:expr, $s:expr, $o:expr, $c:expr, $l:expr, $charge:expr, $operations:expr, $native:expr) => {
        prefix_owned_correlations($v, $s, $o, $c, $l, $charge, $operations, $native)
    };
    (closure, $v:expr, $s:expr, $o:expr, $c:expr, $l:expr, $charge:expr, $operations:expr, $native:expr) => {
        prefix_owned_closure($v, $s, $o, $c, $l, $charge, $operations, $native)
    };
    (lifecycle, $v:expr, $s:expr, $o:expr, $c:expr, $l:expr, $charge:expr, $operations:expr, $native:expr) => {
        prefix_owned_lifecycle(
            ($v).0,
            ($v).1,
            $s,
            $o,
            $c,
            $l,
            $charge,
            $operations,
            $native,
        )
    };
    (evidence, $v:expr, $s:expr, $o:expr, $c:expr, $l:expr, $charge:expr, $operations:expr, $native:expr) => {
        prefix_owned_evidence(
            ($v).0,
            ($v).1,
            ($v).2,
            $s,
            $o,
            $c,
            $l,
            $charge,
            $operations,
            $native,
        )
    };
}

/// Materialize the same semantic prefix as the borrowed byte writer, before
/// native work can stop. This owned value supplies no lifecycle authority.
#[implements("FR-895-AC-57", "FR-895-AC-58", "FR-895-AC-61")]
pub(crate) fn recording_counterexample_payload_funded<
    M: fsl_eval::simulation::protocol::MemoryModel,
>(
    operations: &super::NativeRecordingOperations<M>,
    assessment: &RecordingAssessment,
    admitted: &AdmittedRecording,
    kept_local: &[usize],
    native: super::NativeSubject<'_, '_, M>,
) -> Result<serde_json::Value, RecordingRefusal> {
    let super::NativeSubject {
        system,
        original,
        cancel,
        locus,
    } = native;
    let mut charge = |kind, amount| {
        (operations.charge)(native, kind, amount).map_err(RecordingRefusal::native_prefix_failure)
    };
    prefix_check_kept(admitted, kept_local, &mut charge)?;
    let view = BorrowedRecordingPrefix {
        closure: &assessment.closure,
        admitted,
        kept: kept_local,
    };
    let mut object = serde_json::Map::new();
    macro_rules! emit {
        ($kind:ident, $name:literal, $value:expr) => {{
            let value = owned_prefix_value!(
                $kind,
                $value,
                system,
                original,
                cancel,
                locus,
                &mut charge,
                operations,
                native
            )?;
            prefix_owned_member(&mut object, $name, value, &mut charge)?;
        }};
    }
    recording_fields!(&view, emit);
    Ok(serde_json::Value::Object(object))
}

#[implements("FR-895-AC-57", "FR-895-AC-58")]
fn prefix_owned_text(
    text: &str,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<serde_json::Value, RecordingRefusal> {
    prefix_owned_string(text, charge).map(serde_json::Value::String)
}

#[implements("FR-895-AC-58")]
fn prefix_owned_string(
    text: &str,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<String, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    charge(K::Work, text.len() as u128 + 1)?;
    charge(K::Storage, text.len() as u128)?;
    let mut output = String::new();
    output
        .try_reserve_exact(text.len())
        .map_err(|_| prefix_allocation(text.len()))?;
    output.push_str(text);
    Ok(output)
}
#[implements("FR-895-AC-58")]
fn prefix_allocation(requested: usize) -> RecordingRefusal {
    RecordingRefusal::native_prefix_failure(
        fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
            ),
        ),
    )
}
#[implements("FR-895-AC-58")]
fn prefix_owned_member(
    object: &mut serde_json::Map<String, serde_json::Value>,
    name: &str,
    value: serde_json::Value,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<(), RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    charge(
        K::Storage,
        (4 * std::mem::size_of::<(String, serde_json::Value)>()) as u128,
    )?;
    let key = prefix_owned_string(name, charge)?;
    charge(
        K::Work,
        (name.len() as u128 + 1) * (object.len() as u128 + 1),
    )?;
    object.insert(key, value);
    Ok(())
}
#[implements("FR-895-AC-58", "FR-895-AC-61")]
fn prefix_check_kept(
    admitted: &AdmittedRecording,
    kept: &[usize],
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<(), RecordingRefusal> {
    charge(
        filament_contract_model::NativeJoinChargeKind::Work,
        kept.len() as u128 * 2 + 1,
    )?;
    if kept
        .iter()
        .any(|index| *index >= admitted.observations.len())
        || kept.windows(2).any(|pair| pair[0] >= pair[1])
    {
        return Err(RecordingRefusal::fault(
            "recording-prefix-owner",
            "causal subset is not in original array order",
        ));
    }
    Ok(())
}

#[implements("FR-895-AC-57", "FR-895-AC-58")]
fn prefix_owned_identity<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: &fsl_semantics::model::observation::DocumentRef,
    _system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    _original: &fsl_eval::simulation::model::ReferenceBudget,
    _cancel: &filament_exact::Cancel,
    _locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<serde_json::Value, RecordingRefusal> {
    let mut object = serde_json::Map::new();
    macro_rules! emit {
        (text,$name:literal,$value:expr) => {{
            let value = prefix_owned_text($value, charge)?;
            prefix_owned_member(&mut object, $name, value, charge)?;
        }};
    }
    identity_fields!(value, emit);
    Ok(serde_json::Value::Object(object))
}
#[implements("FR-895-AC-57", "FR-895-AC-58")]
fn prefix_owned_occurrence<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: &super::EffectOccurrenceDocument,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
) -> Result<serde_json::Value, RecordingRefusal> {
    let mut object = serde_json::Map::new();
    macro_rules! emit {
        ($kind:ident,$name:literal,$value:expr) => {{
            let value = owned_prefix_value!(
                $kind, $value, system, original, cancel, locus, charge, operations, native
            )?;
            prefix_owned_member(&mut object, $name, value, charge)?;
        }};
    }
    occurrence_fields!(value, emit);
    Ok(serde_json::Value::Object(object))
}
#[implements("FR-895-AC-57", "FR-895-AC-58", "FR-895-AC-61")]
fn prefix_owned_closure<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: &BorrowedRecordingPrefix<'_>,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
) -> Result<serde_json::Value, RecordingRefusal> {
    let mut object = serde_json::Map::new();
    macro_rules! emit {
        ($kind:ident,$name:literal,$value:expr) => {{
            let value = owned_prefix_value!(
                $kind, $value, system, original, cancel, locus, charge, operations, native
            )?;
            prefix_owned_member(&mut object, $name, value, charge)?;
        }};
    }
    closure_fields!(value, emit);
    Ok(serde_json::Value::Object(object))
}
#[implements("FR-895-AC-57", "FR-895-AC-58", "FR-895-AC-61")]
fn prefix_owned_observations<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: &BorrowedRecordingPrefix<'_>,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
) -> Result<serde_json::Value, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let mut output = causal_storage(value.kept.len(), charge)?;
    let mut entries = value.kept.iter();
    loop {
        charge(K::Work, 1)?;
        let Some(index) = entries.next() else {
            break;
        };
        let mut object = serde_json::Map::new();
        macro_rules! emit {
            ($kind:ident,$name:literal,$value:expr) => {{
                let value = owned_prefix_value!(
                    $kind, $value, system, original, cancel, locus, charge, operations, native
                )?;
                prefix_owned_member(&mut object, $name, value, charge)?;
            }};
        }
        observation_fields!(
            &value.admitted.observations[*index],
            value.kept,
            value.admitted.observations.len(),
            emit
        );
        output.push(serde_json::Value::Object(object));
    }
    Ok(serde_json::Value::Array(output))
}
#[implements("FR-895-AC-57", "FR-895-AC-58")]
fn prefix_owned_json_map<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: &std::collections::BTreeMap<String, serde_json::Value>,
    _system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<serde_json::Value, RecordingRefusal> {
    let mut output = serde_json::Map::new();
    let mut entries = value.iter();
    loop {
        charge(filament_contract_model::NativeJoinChargeKind::Work, 1)?;
        let Some((name, value)) = entries.next() else {
            break;
        };
        let cloned = crate::protocol_analysis::native_prefix::clone_recording_read_json(
            original, cancel, value, locus,
        )
        .map_err(RecordingRefusal::native_prefix_failure)?;
        prefix_owned_member(&mut output, name, cloned, charge)?;
    }
    Ok(serde_json::Value::Object(output))
}
#[implements("FR-895-AC-58", "FR-895-AC-61")]
fn prefix_owned_orders<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: &BorrowedRecordingPrefix<'_>,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
) -> Result<serde_json::Value, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let mut output = serde_json::Map::new();
    let mut roles = value.admitted.local_order.iter();
    loop {
        charge(K::Work, 1)?;
        let Some((role, order)) = roles.next() else {
            break;
        };
        let mut owned = causal_storage(order.len(), charge)?;
        let mut entries = order.iter();
        loop {
            charge(K::Work, value.kept.len() as u128 + 1)?;
            let Some(index) = entries.next() else {
                break;
            };
            if let Ok(compact) = value.kept.binary_search(index) {
                owned.push(
                    (operations.project_compact_index)(native, &compact)
                        .map_err(RecordingRefusal::native_prefix_failure)?,
                );
            }
        }
        prefix_owned_member(&mut output, role, serde_json::Value::Array(owned), charge)?;
    }
    Ok(serde_json::Value::Object(output))
}
#[implements("FR-895-AC-58", "FR-895-AC-61")]
fn prefix_owned_correlations<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: &BorrowedRecordingPrefix<'_>,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
) -> Result<serde_json::Value, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let mut output = causal_storage(value.admitted.correlations.len(), charge)?;
    let mut entries = value.admitted.correlations.iter();
    loop {
        charge(K::Work, value.kept.len() as u128 * 2 + 1)?;
        let Some(pair) = entries.next() else {
            break;
        };
        if let (Ok(send), Ok(receive)) = (
            value.kept.binary_search(&pair.send),
            value.kept.binary_search(&pair.receive),
        ) {
            let mut object = serde_json::Map::new();
            macro_rules! emit {
                ($kind:ident,$name:literal,$value:expr) => {{
                    let value = owned_prefix_value!(
                        $kind, $value, system, original, cancel, locus, charge, operations, native
                    )?;
                    prefix_owned_member(&mut object, $name, value, charge)?;
                }};
            }
            correlation_fields!((send, receive), emit);
            output.push(serde_json::Value::Object(object));
        }
    }
    Ok(serde_json::Value::Array(output))
}

#[derive(Clone, Copy)]
enum PrefixLifecycleMember {
    Bindings,
    Horizon,
    Other,
}
#[implements("FR-895-AC-61")]
fn prefix_lifecycle_member(name: &str) -> PrefixLifecycleMember {
    match name {
        "bindings" => PrefixLifecycleMember::Bindings,
        "horizon" => PrefixLifecycleMember::Horizon,
        _ => PrefixLifecycleMember::Other,
    }
}
#[derive(Clone, Copy)]
enum PrefixBinding {
    Keep,
    Compact(usize),
    Omit,
}
#[implements("FR-895-AC-61")]
fn prefix_binding(value: &serde_json::Value, kept: &[usize], count: usize) -> PrefixBinding {
    match value
        .get("observation")
        .and_then(serde_json::Value::as_u64)
        .and_then(|value| usize::try_from(value).ok())
    {
        Some(original) if original < count => match kept.binary_search(&original) {
            Ok(compact) => PrefixBinding::Compact(compact),
            Err(_) => PrefixBinding::Omit,
        },
        _ => PrefixBinding::Keep,
    }
}
#[implements("FR-895-AC-61")]
fn prefix_horizon_replaced(field: &str, value: &serde_json::Value, count: usize) -> bool {
    field == "observations" && value.as_u64() == u64::try_from(count).ok()
}
#[implements("FR-895-AC-58", "FR-895-AC-61")]
fn prefix_owned_lifecycle<M: fsl_eval::simulation::protocol::MemoryModel>(
    prefix: &BorrowedRecordingPrefix<'_>,
    value: &serde_json::Value,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
) -> Result<serde_json::Value, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let Some(fields) = value.as_object() else {
        return crate::protocol_analysis::native_prefix::clone_recording_read_json(
            original, cancel, value, locus,
        )
        .map_err(RecordingRefusal::native_prefix_failure);
    };
    let mut output = serde_json::Map::new();
    let mut fields = fields.iter();
    loop {
        charge(K::Work, 1)?;
        let Some((name, value)) = fields.next() else {
            break;
        };
        charge(K::Work, name.len() as u128 + 1)?;
        let projected = match prefix_lifecycle_member(name) {
            PrefixLifecycleMember::Bindings => prefix_owned_bindings(
                prefix, value, system, original, cancel, locus, charge, operations, native,
            )?,
            PrefixLifecycleMember::Horizon => prefix_owned_horizon(
                prefix, value, system, original, cancel, locus, charge, operations, native,
            )?,
            PrefixLifecycleMember::Other => {
                crate::protocol_analysis::native_prefix::clone_recording_read_json(
                    original, cancel, value, locus,
                )
                .map_err(RecordingRefusal::native_prefix_failure)?
            }
        };
        prefix_owned_member(&mut output, name, projected, charge)?;
    }
    Ok(serde_json::Value::Object(output))
}
#[implements("FR-895-AC-58", "FR-895-AC-61")]
fn prefix_owned_bindings<M: fsl_eval::simulation::protocol::MemoryModel>(
    prefix: &BorrowedRecordingPrefix<'_>,
    value: &serde_json::Value,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
) -> Result<serde_json::Value, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let Some(values) = value.as_array() else {
        return crate::protocol_analysis::native_prefix::clone_recording_read_json(
            original, cancel, value, locus,
        )
        .map_err(RecordingRefusal::native_prefix_failure);
    };
    let mut output = causal_storage(values.len(), charge)?;
    let mut entries = values.iter();
    loop {
        charge(K::Work, 1)?;
        let Some(value) = entries.next() else {
            break;
        };
        charge(
            K::Work,
            prefix.kept.len() as u128
                + value.as_object().map_or(0, |fields| fields.len()) as u128 * 12
                + 1,
        )?;
        let value = match prefix_binding(value, prefix.kept, prefix.admitted.observations.len()) {
            PrefixBinding::Keep => {
                crate::protocol_analysis::native_prefix::clone_recording_read_json(
                    original, cancel, value, locus,
                )
                .map_err(RecordingRefusal::native_prefix_failure)?
            }
            PrefixBinding::Omit => continue,
            PrefixBinding::Compact(compact) => prefix_owned_binding(
                value, compact, system, original, cancel, locus, charge, operations, native,
            )?,
        };
        output.push(value);
    }
    Ok(serde_json::Value::Array(output))
}
#[implements("FR-895-AC-58", "FR-895-AC-61")]
fn prefix_owned_binding<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: &serde_json::Value,
    compact: usize,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
) -> Result<serde_json::Value, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let Some(fields) = value.as_object() else {
        return crate::protocol_analysis::native_prefix::clone_recording_read_json(
            original, cancel, value, locus,
        )
        .map_err(RecordingRefusal::native_prefix_failure);
    };
    let mut output = serde_json::Map::new();
    let mut fields = fields.iter();
    loop {
        charge(K::Work, 1)?;
        let Some((name, value)) = fields.next() else {
            break;
        };
        charge(K::Work, name.len() as u128 + 1)?;
        let projected = if prefix_binding_observation(name) {
            (operations.project_compact_index)(native, &compact)
                .map_err(RecordingRefusal::native_prefix_failure)?
        } else {
            crate::protocol_analysis::native_prefix::clone_recording_read_json(
                original, cancel, value, locus,
            )
            .map_err(RecordingRefusal::native_prefix_failure)?
        };
        prefix_owned_member(&mut output, name, projected, charge)?;
    }
    Ok(serde_json::Value::Object(output))
}
#[implements("FR-895-AC-58", "FR-895-AC-61")]
fn prefix_owned_horizon<M: fsl_eval::simulation::protocol::MemoryModel>(
    prefix: &BorrowedRecordingPrefix<'_>,
    value: &serde_json::Value,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
) -> Result<serde_json::Value, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let Some(fields) = value.as_object() else {
        return crate::protocol_analysis::native_prefix::clone_recording_read_json(
            original, cancel, value, locus,
        )
        .map_err(RecordingRefusal::native_prefix_failure);
    };
    let mut output = serde_json::Map::new();
    let mut fields = fields.iter();
    loop {
        charge(K::Work, 1)?;
        let Some((name, value)) = fields.next() else {
            break;
        };
        charge(K::Work, name.len() as u128 + 1)?;
        let projected = if prefix_horizon_replaced(name, value, prefix.admitted.observations.len())
        {
            (operations.project_compact_index)(native, &prefix.kept.len())
                .map_err(RecordingRefusal::native_prefix_failure)?
        } else {
            crate::protocol_analysis::native_prefix::clone_recording_read_json(
                original, cancel, value, locus,
            )
            .map_err(RecordingRefusal::native_prefix_failure)?
        };
        prefix_owned_member(&mut output, name, projected, charge)?;
    }
    Ok(serde_json::Value::Object(output))
}

/// The prefix bytes, semantic payload, original indices and deciding position
/// of one retained recording counterexample.
type RetainedCounterexample = (Vec<u8>, serde_json::Value, Vec<usize>, Option<usize>);

/// Select one actual causal subset and prepare its byte and owned-value forms
/// while the original admission is live. Move the same map to original scope last.
#[implements("FR-895-AC-57", "FR-895-AC-58", "FR-895-AC-61")]
pub fn recording_counterexample_retained_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    operations: &super::NativeRecordingOperations<M>,
    assessment: &RecordingAssessment,
    admitted: &AdmittedRecording,
    deciding_key: Option<&filament_exact::NodeKey>,
    native: super::NativeSubject<'_, '_, M>,
    at_least: usize,
) -> Result<RetainedCounterexample, RecordingRefusal> {
    let (mut kept, position) = recording_counterexample_indices_funded(
        operations,
        assessment,
        admitted,
        deciding_key,
        native,
        at_least,
    )?;
    let bytes = recording_prefix_bytes_funded(operations, assessment, admitted, &kept, native)?;
    let payload =
        recording_counterexample_payload_funded(operations, assessment, admitted, &kept, native)?;
    causal_original_indices(&mut kept, admitted, &mut |kind, amount| {
        (operations.charge)(native, kind, amount).map_err(RecordingRefusal::native_prefix_failure)
    })?;
    Ok((bytes, payload, kept, position))
}

#[implements("FR-895-AC-61")]
fn prefix_trigger_compact(
    field: &str,
    value: &serde_json::Value,
    kept: &[usize],
    count: usize,
) -> Option<usize> {
    if field != "trigger" {
        return None;
    }
    let original = usize::try_from(value.as_u64()?).ok()?;
    (original < count)
        .then(|| kept.binary_search(&original).ok())
        .flatten()
}
struct BorrowedPrefixEvidence<'a>(&'a serde_json::Value, &'a [usize], usize);
impl serde::Serialize for BorrowedPrefixEvidence<'_> {
    #[implements("FR-895-AC-61")]
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let Some(fields) = self.0.as_object() else {
            return self.0.serialize(serializer);
        };
        let mut map = serializer.serialize_map(Some(fields.len()))?;
        for (field, value) in fields {
            if let Some(compact) = prefix_trigger_compact(field, value, self.1, self.2) {
                map.serialize_entry(field, &compact)?;
            } else {
                map.serialize_entry(field, value)?;
            }
        }
        map.end()
    }
}
#[implements("FR-895-AC-58", "FR-895-AC-61")]
#[allow(
    clippy::too_many_arguments,
    reason = "Original scope and admitted reference map stay explicit; no replacement context owner."
)]
fn prefix_owned_evidence<M: fsl_eval::simulation::protocol::MemoryModel>(
    value: &serde_json::Value,
    kept: &[usize],
    count: usize,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
    operations: &super::NativeRecordingOperations<M>,
    native: super::NativeSubject<'_, '_, M>,
) -> Result<serde_json::Value, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let Some(fields) = value.as_object() else {
        return crate::protocol_analysis::native_prefix::clone_recording_read_json(
            original, cancel, value, locus,
        )
        .map_err(RecordingRefusal::native_prefix_failure);
    };
    let mut output = serde_json::Map::new();
    let mut fields = fields.iter();
    loop {
        charge(K::Work, 1)?;
        let Some((field, value)) = fields.next() else {
            break;
        };
        charge(K::Work, field.len() as u128 + kept.len() as u128 + 1)?;
        let projected = if let Some(compact) = prefix_trigger_compact(field, value, kept, count) {
            (operations.project_compact_index)(native, &compact)
                .map_err(RecordingRefusal::native_prefix_failure)?
        } else {
            crate::protocol_analysis::native_prefix::clone_recording_read_json(
                original, cancel, value, locus,
            )
            .map_err(RecordingRefusal::native_prefix_failure)?
        };
        prefix_owned_member(&mut output, field, projected, charge)?;
    }
    Ok(serde_json::Value::Object(output))
}

#[implements("FR-895-AC-61")]
fn prefix_binding_observation(field: &str) -> bool {
    field == "observation"
}

struct OperandBytes(u128);
impl std::io::Write for OperandBytes {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0 = self.0.saturating_add(bytes.len() as u128);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// The encoded bytes of one observation's compared members, counted without
/// allocating. An uncountable operand costs more than any allowance.
fn operand_bytes(observation: &Observation) -> u128 {
    let members = (
        &observation.node,
        &observation.role,
        &observation.instance,
        &observation.role_instance,
        &observation.keys,
        &observation.record,
        &observation.outcome,
        &observation.clocks,
        &observation.occurrence,
        observation
            .evidence
            .as_ref()
            .map(|evidence| &evidence.value),
    );
    let mut count = OperandBytes(0);
    match serde_json::to_writer(&mut count, &members) {
        Ok(()) => count.0,
        Err(_) => u128::MAX,
    }
}

/// The units of comparing two retained members: their encoded bytes plus one.
#[implements("FR-895-AC-56")]
pub(super) fn compared_units<T: serde::Serialize + ?Sized>(left: &T, right: &T) -> u128 {
    let mut count = OperandBytes(0);
    match serde_json::to_writer(&mut count, &(left, right)) {
        Ok(()) => count.0.saturating_add(1),
        Err(_) => u128::MAX,
    }
}

/// The units of comparing two observations.
#[implements("FR-895-AC-56")]
pub(super) fn observation_units(left: &Observation, right: Option<&Observation>) -> u128 {
    operand_bytes(left)
        .saturating_add(right.map_or(0, operand_bytes))
        .saturating_add(1)
}

/// FR-255 Behavior 12: an observation comparison pays the bytes of its
/// operands plus one immediately before it runs, with no refund.
#[implements("FR-895-AC-56")]
pub(super) fn charge_comparison(
    left: &Observation,
    right: Option<&Observation>,
    charge: &mut dyn FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<(), RecordingRefusal> {
    let operands = operand_bytes(left).saturating_add(right.map_or(0, operand_bytes));
    charge(
        filament_contract_model::NativeJoinChargeKind::Work,
        operands.saturating_add(1),
    )
}

/// The units of comparing the `key` member of two admitted observations.
#[implements("FR-895-AC-56")]
pub(super) fn key_units(
    document: &AdmittedRecording,
    left: usize,
    right: usize,
    key: &str,
) -> u128 {
    let (Some(left), Some(right)) = (
        document.observations.get(left),
        document.observations.get(right),
    ) else {
        return u128::MAX;
    };
    compared_units(&left.keys.get(key), &right.keys.get(key))
}

/// The units of comparing the registration of an admitted observation with an
/// offered registration value.
#[implements("FR-895-AC-56")]
pub(super) fn offered_units(
    document: &AdmittedRecording,
    label: usize,
    offered: &serde_json::Value,
) -> u128 {
    let Some(label) = document.observations.get(label) else {
        return u128::MAX;
    };
    compared_units(&label.keys.get("registration"), &Some(offered))
}

/// The units of comparing two admitted observations.
#[implements("FR-895-AC-56")]
pub(super) fn pair_units(document: &AdmittedRecording, left: usize, right: usize) -> u128 {
    let (Some(left), Some(right)) = (
        document.observations.get(left),
        document.observations.get(right),
    ) else {
        return u128::MAX;
    };
    observation_units(left, Some(right))
}

/// The encoded bytes of one retained value, counted without allocating: the
/// extent a number inside it can have (FR-255 Behavior 12).
#[implements("FR-895-AC-56")]
pub(super) fn value_bytes(value: &serde_json::Value) -> usize {
    let mut count = OperandBytes(0);
    match serde_json::to_writer(&mut count, value) {
        Ok(()) => usize::try_from(count.0).unwrap_or(usize::MAX),
        Err(_) => usize::MAX,
    }
}
