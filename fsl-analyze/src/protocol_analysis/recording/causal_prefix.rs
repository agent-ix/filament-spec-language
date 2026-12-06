// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed causal subsets of the original admitted recording.

use super::{
    AdmittedRecording, Observation, RecordingAssessment, RecordingCause, RecordingClosure,
    RecordingRefusal, RecordingVerdict,
};
use ix_trace_rs::implements;
use serde::Serialize;

// This sibling consumes the existing retained admission. It neither reparses a
// document nor chooses a separating-witness root or claims semantic replay.
#[implements("FR-895-AC-58", "FR-895-AC-61")]
pub(crate) fn recording_counterexample_indices_funded<
    M: fsl_eval::simulation::protocol::MemoryModel,
>(
    assessment: &RecordingAssessment,
    admitted: &AdmittedRecording,
    deciding_key: Option<&filament_exact::NodeKey>,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(Vec<usize>, Option<usize>), RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind::Work;
    let mut charge = |kind, amount| {
        fsl_replay::admit_native_protocol_charge(system, original, cancel, kind, amount, locus)
            .map_err(RecordingRefusal::native_prefix_failure)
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
        let mut found = None;
        for (rank, index) in order.iter().copied().enumerate() {
            charge(Work, 1)?;
            if index == position {
                found = Some(rank + 1);
                break;
            }
        }
        found.ok_or_else(|| {
            RecordingRefusal::fault(
                "recording-counterexample-owner",
                "deciding observation absent",
            )
        })?
    } else {
        // This exact ORIGINAL decision was selected before publication sorting.
        // The closed rule that produced its Violation/Missing/[] owns absence;
        // lack of a position alone is never the eligibility test.
        if assessment.closure.state != "closed"
            || decisive.verdict != RecordingVerdict::Violated
            || decisive.cause != Some(RecordingCause::Missing)
            || !decisive.witness.is_empty()
        {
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
    RecordingRefusal::native_prefix_failure(fsl_replay::NativeProtocolPrefixRefusal::Key(
        fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
    ))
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
        RecordingRefusal::native_prefix_failure(fsl_replay::NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_eval::simulation::EncodingRefusal::Allocation { requested: bytes },
            ),
        ))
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
    mut edges: impl FnMut(
        &mut dyn FnMut(usize, usize) -> Result<(), RecordingRefusal>,
    ) -> Result<(), RecordingRefusal>,
    charge: &mut impl FnMut(
        filament_contract_model::NativeJoinChargeKind,
        u128,
    ) -> Result<(), RecordingRefusal>,
) -> Result<Vec<usize>, RecordingRefusal> {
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
            if ready[position] < ready[minimum] {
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
    for (position, placed) in placed.into_iter().enumerate() {
        charge(Work, 1)?;
        if !placed {
            ordered.push(position);
        }
    }
    Ok(ordered)
}

/// Semantic FR-737 encoding from the actual admitted owner. The kept-index
/// vector remains private original-to-compact correspondence, never a wire field.
#[implements("FR-895-AC-58", "FR-895-AC-60", "FR-895-AC-61")]
pub(crate) fn recording_counterexample_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    assessment: &RecordingAssessment,
    admitted: &AdmittedRecording,
    deciding_key: Option<&filament_exact::NodeKey>,
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(Vec<u8>, Vec<usize>, Option<usize>), RecordingRefusal> {
    let (mut kept, position) = recording_counterexample_indices_funded(
        assessment,
        admitted,
        deciding_key,
        system,
        original,
        cancel,
        locus,
    )?;
    let output = recording_prefix_bytes_funded(
        assessment, admitted, &kept, system, original, cancel, locus,
    )?;
    // Serialize LOCAL -> compact above, then MOVE the same funded vector into
    // original ownership scope. Never expose or use this map as public authority.
    causal_original_indices(&mut kept, admitted, &mut |kind, amount| {
        fsl_replay::admit_native_protocol_charge(system, original, cancel, kind, amount, locus)
            .map_err(RecordingRefusal::native_prefix_failure)
    })?;
    Ok((output, kept, position))
}

/// Serialize a genuine selected causal subset for the original incremental owner.
/// Its caller retains the same kept vector as the existing original-index argument.
#[implements("FR-895-AC-58", "FR-895-AC-61")]
pub(crate) fn recording_prefix_bytes_funded<M: fsl_eval::simulation::protocol::MemoryModel>(
    assessment: &RecordingAssessment,
    admitted: &AdmittedRecording,
    kept: &[usize],
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<Vec<u8>, RecordingRefusal> {
    use filament_contract_model::NativeJoinChargeKind as K;
    let mut charge = |kind, amount| {
        fsl_replay::admit_native_protocol_charge(system, original, cancel, kind, amount, locus)
            .map_err(RecordingRefusal::native_prefix_failure)
    };
    charge(K::Work, kept.len() as u128)?;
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
        RecordingRefusal::native_prefix_failure(fsl_replay::NativeProtocolPrefixRefusal::Key(
            fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_eval::simulation::EncodingRefusal::Allocation { requested: bytes },
            ),
        ))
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
struct BorrowedRecordingPrefix<'a> {
    closure: &'a RecordingClosure,
    admitted: &'a AdmittedRecording,
    kept: &'a [usize],
}
impl serde::Serialize for BorrowedRecordingPrefix<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(None)?;
        map.serialize_entry("format", "filament.protocol-recording/1")?;
        map.serialize_entry("protocol", &self.admitted.protocol)?;
        if let Some(identity) = &self.admitted.recording_identity {
            map.serialize_entry("identity", &BorrowedRecordingIdentity(identity))?;
        }
        if let Some(instance) = &self.admitted.execution_instance {
            map.serialize_entry("execution_instance", instance)?;
        }
        map.serialize_entry("observations", &BorrowedPrefixObservations(self))?;
        map.serialize_entry("local_order", &BorrowedPrefixOrders(self))?;
        map.serialize_entry("correlations", &BorrowedPrefixCorrelations(self))?;
        map.serialize_entry("closure", &BorrowedPrefixClosure(self))?;
        if let Some(lifecycle) = &self.admitted.lifecycle {
            map.serialize_entry("lifecycle", &BorrowedPrefixLifecycle(self, lifecycle))?;
        }
        map.end()
    }
}
struct BorrowedRecordingIdentity<'a>(&'a fsl_semantics::model::observation::DocumentRef);
impl serde::Serialize for BorrowedRecordingIdentity<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(2))?;
        map.serialize_entry("authority", &self.0.authority)?;
        map.serialize_entry("identity", &self.0.identity)?;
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
            ))?;
        }
        seq.end()
    }
}
struct BorrowedPrefixObservation<'a>(&'a Observation);
impl serde::Serialize for BorrowedPrefixObservation<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let observation = self.0;
        let mut map = serializer.serialize_map(None)?;
        map.serialize_entry("kind", observation.kind.label())?;
        map.serialize_entry("node", &observation.node)?;
        map.serialize_entry("role", &observation.role)?;
        if let Some(instance) = &observation.instance {
            map.serialize_entry("instance", instance)?;
        }
        if let Some(instance) = &observation.role_instance {
            map.serialize_entry("role_instance", instance)?;
        }
        if !observation.keys.is_empty() {
            map.serialize_entry("keys", &observation.keys)?;
        }
        if let Some(value) = &observation.record {
            map.serialize_entry("record", value)?;
        }
        if let Some(value) = &observation.outcome {
            map.serialize_entry("outcome", value)?;
        }
        if !observation.clocks.is_empty() {
            map.serialize_entry("clocks", &observation.clocks)?;
        }
        if let Some(value) = &observation.occurrence {
            map.serialize_entry("occurrence", value)?;
        }
        if let Some(value) = &observation.evidence {
            map.serialize_entry("evidence", &value.value)?;
        }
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
        map.serialize_entry("send", &self.0)?;
        map.serialize_entry("receive", &self.1)?;
        map.end()
    }
}
struct BorrowedPrefixClosure<'a>(&'a BorrowedRecordingPrefix<'a>);
impl serde::Serialize for BorrowedPrefixClosure<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let whole = self.0.kept.len() == self.0.admitted.observations.len();
        let mut map = serializer.serialize_map(Some(2))?;
        map.serialize_entry(
            "state",
            if whole {
                self.0.closure.state.as_str()
            } else {
                "open"
            },
        )?;
        map.serialize_entry(
            "premises",
            if whole {
                self.0.closure.premises.as_slice()
            } else {
                &[]
            },
        )?;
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
            match field.as_str() {
                "bindings" => map.serialize_entry(
                    field,
                    &BorrowedPrefixBindings(self.0.kept, value, self.0.admitted.observations.len()),
                )?,
                "horizon" => map.serialize_entry(
                    field,
                    &BorrowedPrefixHorizon(
                        self.0.kept.len(),
                        value,
                        self.0.admitted.observations.len(),
                    ),
                )?,
                _ => map.serialize_entry(field, value)?,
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
            let original = value
                .get("observation")
                .and_then(serde_json::Value::as_u64)
                .and_then(|value| usize::try_from(value).ok());
            if let Some(original) = original {
                if original >= self.2 {
                    seq.serialize_element(value)?;
                } else if let Ok(index) = self.0.binary_search(&original) {
                    seq.serialize_element(&BorrowedPrefixBinding(index, value))?;
                }
            } else {
                // Raw admission precedes lifecycle validation. Preserve an
                // invalid owned value; this view never repairs its evidence.
                seq.serialize_element(value)?;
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
            if field == "observation" {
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
            if field == "observations" && value.as_u64() == u64::try_from(self.2).ok() {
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
                fsl_replay::admit_recording_read_charge(&original, &cancel, kind, amount, locus)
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
        fsl_replay::admit_recording_read_charge(
            &original,
            &cancel,
            NativeJoinChargeKind::Work,
            2,
            locus,
        )
        .unwrap();
        let denied = fsl_replay::admit_recording_read_charge(
            &original,
            &cancel,
            NativeJoinChargeKind::Work,
            1,
            locus,
        )
        .unwrap_err();
        cancel.cancel(filament_exact::CancelCause::Deadline);
        let stopped = causal_prefix_order_core(6, |_| Ok(()), &mut |kind, amount| {
            fsl_replay::admit_recording_read_charge(&original, &cancel, kind, amount, locus)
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
            {"kind":"event","node":"P::d","role":"B"}],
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
            {"kind":"event","node":"P::d","role":"A"},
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
            fsl_replay::admit_recording_read_charge(&original, &cancel, kind, amount, locus)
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
