// SPDX-License-Identifier: AGPL-3.0-or-later
//! Projection of an original recording result into attachment identities.

use std::{cell::RefCell, fmt::Write as _, io};

use filament_canonical::{
    Encode, Error, Limits, Reservation, ReservationDenied, ReservationRequest, Sink, Writer,
};
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, LimitKind, Needed, PhysicalStop, Stop, StorageBudget, StorageLease};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::ModelKeyError;
use fsl_foundation::RequestIndex;
use fsl_replay_base::{
    reference_budget::ReferenceResources,
    reference_codec::{
        materialize_recording_document_with_ordinary_items, RecordingJsonBuildError,
    },
};
use ix_trace_rs::implements;
use serde_json::Value;
use sha2::{Digest, Sha256};

use super::{
    recording_read_detail_capacity, AnalyzeReadContext, AnalyzeReadError, AnalyzeReadLimits,
    Package, RunResult,
};
use crate::evidence_attachment::{RecordingAttachment, RecordingAttachmentError, RecordingNames};

type Prefix = fsl_replay::NativeProtocolPrefixRefusal;

impl AnalyzeReadContext<'_> {
    /// Bind an item of the original source-backed native recording.
    ///
    /// An invocation and item index name one logical run. The artifact names
    /// the original outcome's canonical content. The proof of custody borrows
    /// the original result and the private session cannot be replaced.
    ///
    /// # Errors
    /// Refuses a foreign session, unavailable recording context, or a stop
    /// from the original reader. No partial attachment escapes.
    #[implements("FR-621-AC-44", "FR-621-AC-45")]
    pub fn recording_attachment<'result>(
        &self,
        result: &'result RunResult,
        item: RequestIndex,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<RecordingAttachment<'result>, RecordingAttachmentError> {
        let completion = self
            .session
            .completion
            .get()
            .and_then(|owner| owner.document.as_ref().map(|document| (owner, document)))
            .ok_or(RecordingAttachmentError::WrongSession { item })?;
        let (owner, document) = completion;
        if !result
            .value
            .is_original_analyze_result(&self.session.identity)
            || !std::ptr::eq(result.value.as_value(), document.value())
        {
            return Err(RecordingAttachmentError::WrongSession { item });
        }

        let ceiling = self
            .selection
            .recording_read_byte_ceiling()
            .ok_or(AnalyzeReadError::NativePrefix(Prefix::MissingBudget))?;
        let mut funding = ProjectionFunding::new(
            bounds,
            storage,
            item,
            ceiling,
            "evidence-attachment-outcome-encode",
        );
        funding.poll()?;
        if !matches!(self.inputs.package, Package::Source(_)) {
            return Err(AnalyzeReadError::Unsupported("/package").into());
        }
        let request = self
            .selection
            .requests()
            .get(item.get())
            .filter(|request| request.get("recording").is_some())
            .ok_or(AnalyzeReadError::Context("/items/request_index"))?;
        for slot in &owner.recording_settlements {
            funding.poll()?;
            if slot.request_index() == item && slot.assessment().native_facts().is_some() {
                return self
                    .project_recording_attachment(
                        result,
                        request,
                        document.value(),
                        item,
                        &mut funding,
                    )
                    .map_err(Into::into);
            }
        }
        Err(AnalyzeReadError::Context("/items/native-owner").into())
    }

    fn project_recording_attachment<'result>(
        &self,
        result: &'result RunResult,
        request: &Value,
        document: &Value,
        item: RequestIndex,
        funding: &mut ProjectionFunding<'_>,
    ) -> Result<RecordingAttachment<'result>, AnalyzeReadError> {
        funding.preflight(document)?;
        let bytes = funding.encode(|writer| document.encode_into(writer))?;
        funding.locus.form = "evidence-attachment-outcome-read";
        let limits = AnalyzeReadLimits {
            bytes: funding.ceiling,
            items: self.selection.requests().len(),
            replay_cases: 0,
        };
        {
            let ordinary_item = |position| {
                self.selection
                    .is_ordinary_recording_item(document, position)
            };
            let (admitted, _read_storage) = funding.read_back(&bytes, document, &ordinary_item)?;
            self.validate_bound_recording_document(&admitted, limits, || funding.poll())?;
        }
        funding.locus.form = "evidence-attachment-artifact-hash";
        let artifact = funding.digest(&bytes)?;
        drop(bytes);
        funding.locus.form = "evidence-attachment-identity-project";

        let emission = self
            .selection
            .source_emission()
            .ok_or(AnalyzeReadError::Context("/package"))?;
        let reference = emission.artifact_identity();
        let mut found_source = false;
        for source in self.sources.as_slice() {
            funding.compare_text(source.reference().authority(), reference.authority())?;
            funding.compare_text(source.reference().identity(), reference.identity())?;
            if source.reference() == reference {
                found_source = true;
                break;
            }
        }
        if !found_source {
            return Err(AnalyzeReadError::Context("/source"));
        }
        funding.poll()?;
        let source = funding.name(|writer| {
            writer.begin_object()?;
            writer.name("authority")?;
            writer.string(reference.authority())?;
            writer.name("identity")?;
            writer.string(reference.identity())?;
            writer.end_object()
        })?;
        funding.poll()?;
        let package = funding.name(|writer| writer.serialize(emission.package().identity()))?;
        let claim = request
            .get("claim")
            .ok_or(AnalyzeReadError::Context("/items/request/claim"))?;
        let root = request
            .get("assessed_root")
            .ok_or(AnalyzeReadError::Context("/items/request/assessed_root"))?;
        funding.preflight(claim)?;
        let claim_name = funding.name(|writer| claim.encode_into(writer))?;
        funding.preflight(claim)?;
        funding.preflight(root)?;
        let subject = funding.name(|writer| {
            writer.begin_object()?;
            writer.name("assessed_root")?;
            root.encode_into(writer)?;
            writer.name("claim")?;
            claim.encode_into(writer)?;
            writer.end_object()
        })?;

        let provider = self
            .selection
            .indexed_providers()
            .find_map(|(index, provider)| (index == item).then_some(provider))
            .ok_or(AnalyzeReadError::Context("/items/backend"))?;
        let backend = provider.id().as_str();
        let kind = request
            .get("kind")
            .and_then(Value::as_str)
            .ok_or(AnalyzeReadError::Context("/items/request/kind"))?;
        funding.poll()?;
        let method_provider = funding.name(|writer| {
            writer.begin_object()?;
            writer.name("backend")?;
            writer.string(backend)?;
            writer.name("kind")?;
            writer.string(kind)?;
            writer.end_object()
        })?;
        let invocation = self
            .inputs
            .invocation
            .ok_or(AnalyzeReadError::Context("/invocation"))?;
        funding.poll()?;
        let mut index_bytes = [0; usize::BITS as usize];
        let mut cursor = io::Cursor::new(&mut index_bytes[..]);
        io::Write::write_fmt(&mut cursor, format_args!("{}", item.get()))
            .map_err(|_| AnalyzeReadError::Context("/items/request_index"))?;
        let index_end = usize::try_from(cursor.position())
            .map_err(|_| AnalyzeReadError::Context("/items/request_index"))?;
        let index = std::str::from_utf8(&index_bytes[..index_end])
            .map_err(|_| AnalyzeReadError::Context("/items/request_index"))?;
        let run = funding.name(|writer| {
            writer.begin_object()?;
            writer.name("invocation")?;
            writer.begin_array()?;
            writer.string(&invocation.authority)?;
            writer.string(&invocation.identity)?;
            writer.string(&invocation.revision_namespace)?;
            writer.string(&invocation.revision)?;
            writer.end_array()?;
            writer.name("request_index")?;
            writer.string(index)?;
            writer.end_object()
        })?;
        funding.poll()?;
        let names = RecordingNames {
            source,
            package,
            subject,
            method_provider,
            run,
            artifact,
            claim: claim_name,
        };
        let storage = funding.retain_names(&names)?;
        Ok(RecordingAttachment::from_projection(result, names, storage))
    }
}

/// The writer polls the requested bounds and takes live storage from the
/// attachment request's owner.
struct ProjectionFunding<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    locus: NativeJoinLocus,
    ceiling: u64,
    held: RefCell<Option<StorageLease>>,
    stop: RefCell<Option<Prefix>>,
}

impl<'a> ProjectionFunding<'a> {
    fn new(
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
        item: RequestIndex,
        ceiling: u64,
        form: &'static str,
    ) -> Self {
        Self {
            bounds,
            storage,
            locus: NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(item.get()),
                form,
            },
            ceiling,
            held: RefCell::new(None),
            stop: RefCell::new(None),
        }
    }

    fn stopped(&self, stop: Stop) -> Prefix {
        Prefix::Stopped {
            stop,
            locus: Some(self.locus),
        }
    }

    /// Observe the writer request's cancellation and deadline.
    fn admit(&self) -> Result<(), Prefix> {
        self.bounds.poll().map_err(|stop| self.stopped(stop))
    }

    /// Keep `bytes` more of the owner's storage live for the projection.
    fn hold(&self, bytes: usize) -> Result<(), Prefix> {
        self.admit()?;
        let capacity = || self.capacity();
        let bytes = u64::try_from(bytes).map_err(|_| capacity())?;
        let mut held = self.held.borrow_mut();
        let Some(lease) = held.as_mut() else {
            *held = Some(
                self.storage
                    .reserve(bytes)
                    .map_err(|stop| self.stopped(stop))?,
            );
            return Ok(());
        };
        let total = lease.bytes().checked_add(bytes).ok_or_else(capacity)?;
        lease.resize(total).map_err(|stop| self.stopped(stop))
    }

    fn poll(&self) -> Result<(), AnalyzeReadError> {
        self.admit().map_err(AnalyzeReadError::NativePrefix)
    }

    fn reserve(&self, bytes: usize) -> Result<(), AnalyzeReadError> {
        self.hold(bytes).map_err(AnalyzeReadError::NativePrefix)
    }

    /// Admit the writer's candidate with its own value bounds and live storage.
    fn read_back(
        &self,
        bytes: &[u8],
        original: &Value,
        ordinary_item: &dyn Fn(usize) -> bool,
    ) -> Result<(fsl_replay::OutcomeDocumentRead, Option<StorageLease>), AnalyzeReadError> {
        self.poll()?;
        if filament_exact::length_amount(bytes.len()) <= self.ceiling {
            // Pointer, outer locus and retained member value use the same
            // capacity before the candidate exposes any typed failure.
            let detail = recording_read_detail_capacity(bytes.len())
                .and_then(|capacity| capacity.checked_mul(3))
                .ok_or_else(|| self.capacity())?;
            self.reserve(detail)?;
        }
        let mut reserve = ProjectionReservation(self);
        let document = filament_canonical::read_with_reservation(bytes, self.ceiling, &mut reserve);
        if let Some(stop) = self.stop.borrow_mut().take() {
            return Err(stop.into());
        }
        let document = document.map_err(|error| match error {
            filament_canonical::ReadError::Allocation { requested } => self.allocation(requested),
            error => Prefix::JsonRead(error),
        })?;
        let resources = ReferenceResources::new(self.bounds, self.storage);
        let identity = IdentityLimits {
            input_bytes: self.ceiling,
        };
        let (value, storage) = materialize_recording_document_with_ordinary_items(
            &document,
            original,
            resources,
            identity,
            ordinary_item,
        )
        .map_err(|error| match error {
            RecordingJsonBuildError::Key(ModelKeyError::Stopped(stop)) => {
                Prefix::RecordedStop(Box::new(stop))
            }
            RecordingJsonBuildError::Key(error) => Prefix::Key(error),
            RecordingJsonBuildError::NumberHintMismatch { pointer } => {
                Prefix::NumberHintMismatch { pointer }
            }
        })?;
        self.poll()?;
        let admitted = fsl_replay::outcome::read_outcome_document_owned(value)?;
        self.poll()?;
        Ok((admitted, storage))
    }

    /// Keep the first stop for the canonical writer's caller.
    fn canonical(&self, admitted: Result<(), Prefix>) -> Result<(), ReservationDenied> {
        admitted.map_err(|stop| {
            self.stop.borrow_mut().get_or_insert(stop);
            ReservationDenied
        })
    }

    fn check_limit(
        &self,
        limit: LimitKind,
        bound: u64,
        amount: u128,
    ) -> Result<(), AnalyzeReadError> {
        if amount > u128::from(bound) {
            return Err(self
                .stopped(Stop::ValueLimit {
                    limit,
                    bound,
                    needed: Needed::from_size(amount),
                })
                .into());
        }
        Ok(())
    }

    fn check_text(&self, text: &str) -> Result<(), AnalyzeReadError> {
        self.poll()?;
        self.check_limit(
            LimitKind::TextInputBytes,
            self.bounds.limits().text_input_bytes,
            text.len() as u128,
        )
    }

    fn compare_text(&self, left: &str, right: &str) -> Result<(), AnalyzeReadError> {
        self.check_text(left)?;
        self.check_text(right)
    }

    fn capacity(&self) -> Prefix {
        self.stopped(Stop::Physical(PhysicalStop::Capacity {
            requested: Needed::Unrepresentable,
        }))
    }

    fn allocation(&self, requested_bytes: usize) -> Prefix {
        self.stopped(Stop::Physical(PhysicalStop::Allocation { requested_bytes }))
    }

    fn preflight(&self, root: &Value) -> Result<(), AnalyzeReadError> {
        let mut pending = Vec::new();
        let mut occurrences = 0;
        self.push(&mut pending, root)?;
        while let Some(value) = pending.pop() {
            self.poll()?;
            occurrences += 1;
            self.check_limit(
                LimitKind::ValueOccurrences,
                self.bounds.limits().value_occurrences,
                occurrences,
            )?;
            match value {
                Value::Array(items) => {
                    for value in items {
                        self.push(&mut pending, value)?;
                    }
                }
                Value::Object(members) => {
                    for (name, value) in members {
                        self.check_text(name)?;
                        self.push(&mut pending, value)?;
                    }
                }
                Value::String(text) => self.check_text(text)?,
                Value::Number(value) => {
                    let integer = value
                        .as_i64()
                        .map(i128::from)
                        .or_else(|| value.as_u64().map(i128::from));
                    if let Some(integer) = integer {
                        if integer.unsigned_abs() > 9_007_199_254_740_991 {
                            return Err(AnalyzeReadError::Canonical(
                                Error::IntegerMagnitudeAboveMaximum(integer),
                            ));
                        }
                    } else if !value.is_f64() || !value.as_f64().is_some_and(f64::is_finite) {
                        return Err(AnalyzeReadError::Context("/outcome/number"));
                    }
                }
                Value::Null | Value::Bool(_) => {}
            }
        }
        Ok(())
    }

    fn push<'v>(
        &self,
        pending: &mut Vec<&'v Value>,
        value: &'v Value,
    ) -> Result<(), AnalyzeReadError> {
        self.poll()?;
        if pending.len() == pending.capacity() {
            let capacity = pending
                .capacity()
                .max(4)
                .checked_mul(2)
                .ok_or_else(|| self.capacity())?;
            let bytes = capacity
                .checked_mul(std::mem::size_of::<&Value>())
                .ok_or_else(|| self.capacity())?;
            self.reserve(bytes)?;
            pending
                .try_reserve_exact(capacity - pending.len())
                .map_err(|_| self.allocation(bytes))?;
        }
        pending.push(value);
        Ok(())
    }

    fn encode(
        &self,
        write: impl FnOnce(&mut Writer<'_, ProjectionSink<'_, 'a>>) -> Result<(), Error>,
    ) -> Result<Vec<u8>, AnalyzeReadError> {
        let mut sink = ProjectionSink {
            owner: self,
            bytes: Vec::new(),
        };
        let mut reserve = ProjectionReservation(self);
        let mut writer =
            Writer::with_reservation(&mut sink, Limits::new(self.ceiling), &mut reserve);
        let encoded = write(&mut writer).and_then(|()| writer.finish());
        if let Some(stop) = self.stop.borrow_mut().take() {
            return Err(AnalyzeReadError::NativePrefix(stop));
        }
        encoded.map_err(|error| match error {
            Error::Allocation { requested } => self.allocation(requested).into(),
            error => AnalyzeReadError::Canonical(error),
        })?;
        Ok(sink.bytes)
    }

    fn name(
        &self,
        write: impl FnOnce(&mut Writer<'_, ProjectionSink<'_, 'a>>) -> Result<(), Error>,
    ) -> Result<String, AnalyzeReadError> {
        let bytes = self.encode(write)?;
        self.poll()?;
        String::from_utf8(bytes).map_err(|_| AnalyzeReadError::Context("/attachment/name"))
    }

    fn digest(&self, bytes: &[u8]) -> Result<String, AnalyzeReadError> {
        let mut digest = Sha256::new();
        for chunk in bytes.chunks(8192) {
            self.poll()?;
            digest.update(chunk);
        }
        const DIGEST_TEXT_BYTES: usize = 71;
        self.reserve(DIGEST_TEXT_BYTES)?;
        let mut text = String::new();
        text.try_reserve_exact(DIGEST_TEXT_BYTES)
            .map_err(|_| self.allocation(DIGEST_TEXT_BYTES))?;
        write!(&mut text, "sha256:{:x}", digest.finalize())
            .map_err(|_| AnalyzeReadError::Context("/artifact"))?;
        Ok(text)
    }

    fn retain_names(&self, names: &RecordingNames) -> Result<StorageLease, AnalyzeReadError> {
        let bytes = [
            &names.source,
            &names.package,
            &names.subject,
            &names.method_provider,
            &names.run,
            &names.artifact,
            &names.claim,
        ]
        .into_iter()
        .try_fold(0_u64, |total, name| {
            total.checked_add(filament_exact::length_amount(name.capacity()))
        })
        .ok_or_else(|| {
            self.stopped(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }))
        })?;
        let mut lease = self
            .held
            .borrow_mut()
            .take()
            .ok_or(AnalyzeReadError::Context("/attachment/storage"))?;
        lease.resize(bytes).map_err(|stop| self.stopped(stop))?;
        Ok(lease)
    }
}

struct ProjectionReservation<'p, 'a>(&'p ProjectionFunding<'a>);

impl Reservation for ProjectionReservation<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0.canonical(self.0.hold(bytes))
    }

    fn request(&mut self, request: ReservationRequest) -> Result<(), ReservationDenied> {
        match request {
            ReservationRequest::Work { .. } | ReservationRequest::Initialized { .. } => {
                self.0.canonical(self.0.admit())
            }
            ReservationRequest::Capacity { bytes } => self.reserve(bytes),
            _ => Err(ReservationDenied),
        }
    }
}

struct ProjectionSink<'p, 'a> {
    owner: &'p ProjectionFunding<'a>,
    bytes: Vec<u8>,
}

impl Sink for ProjectionSink<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let denied = |requested| move |_| Error::ReservationDenied { requested };
        let Some(required) = self.bytes.len().checked_add(bytes.len()) else {
            return self
                .owner
                .canonical(Err(self.owner.capacity()))
                .map_err(denied(usize::MAX));
        };
        self.owner
            .canonical(self.owner.admit())
            .map_err(denied(bytes.len()))?;
        if required > self.bytes.capacity() {
            let ceiling = usize::try_from(self.owner.ceiling).unwrap_or(usize::MAX);
            let capacity = self
                .bytes
                .capacity()
                .saturating_mul(2)
                .max(required)
                .min(ceiling);
            // The growth keeps the buffer's added bytes live.
            self.owner
                .canonical(
                    self.owner
                        .hold(capacity.saturating_sub(self.bytes.capacity())),
                )
                .map_err(denied(capacity))?;
            let allocation = self
                .bytes
                .try_reserve_exact(capacity - self.bytes.len())
                .map_err(|_| self.owner.allocation(capacity));
            self.owner.canonical(allocation).map_err(denied(capacity))?;
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::recording_failure_tests::{caller_limits, fixture, NativeOnly};
    use super::*;
    use crate::command::{with_analyze_execution, RunLimits};
    use filament_exact::{Cancel, StorageClass};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-621-AC-45")]
    fn evidence_attachment_original_capacity_denial() {
        let directory = fixture("source");
        let caller = caller_limits();
        let cancel = Cancel::new();
        let bounds = Bounds::new(
            fsl_replay_base::limits::default_value_limits(),
            cancel.clone(),
        );
        with_analyze_execution(
            &directory.path().join("analyze.json"),
            RunLimits::default(),
            &caller,
            &mut NativeOnly,
            Vec::new(),
            &Default::default(),
            &cancel,
            |execution| {
                let (context, operation) = execution.into_parts();
                let result = operation
                    .execute()
                    .expect("the original recording completes");
                assert_eq!(
                    result.value.as_value()["items"][0]["instance_recovery"][0]["outcome"],
                    "recovered",
                );
                let item = RequestIndex::new(0);
                let encode_locus = "evidence-attachment-outcome-encode";
                let ceiling = context.selection().recording_read_byte_ceiling().unwrap();
                let minimum_capacity = |admitted: &dyn Fn(u64) -> bool| {
                    let mut low = 0_u64;
                    let mut high = 1 << 20;
                    assert!(admitted(high));
                    while high - low > 1 {
                        let middle = low + (high - low) / 2;
                        if admitted(middle) {
                            high = middle;
                        } else {
                            low = middle;
                        }
                    }
                    high
                };
                let can_preflight = |capacity| {
                    let storage = StorageBudget::new(StorageClass::Builder, capacity);
                    let funding =
                        ProjectionFunding::new(&bounds, &storage, item, ceiling, encode_locus);
                    funding.preflight(result.value.as_value()).is_ok()
                };
                // Leave just enough attachment storage for preflight so that
                // the public binding reaches the canonical writer's reserve.
                let high = minimum_capacity(&can_preflight);
                let storage = StorageBudget::new(StorageClass::Builder, high);
                let failure = context
                    .recording_attachment(&result, item, &bounds, &storage)
                    .unwrap_err();
                let RecordingAttachmentError::Admission(AnalyzeReadError::NativePrefix(first)) =
                    failure
                else {
                    panic!("the attachment writer's storage stop should survive: {failure:?}");
                };
                let expected_locus = NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(item.get()),
                    form: encode_locus,
                };
                assert!(
                    matches!(&first, Prefix::Stopped {
                        stop: Stop::Physical(PhysicalStop::WorkspaceLimit {
                            class: StorageClass::Builder, bound, requested,
                        }),
                        locus,
                    }
                    if *bound == high
                        && matches!(requested, Needed::Exact(needed) if *needed > high)
                        && *locus == Some(expected_locus)),
                    "{first:?}"
                );
                assert_eq!(storage.live(), 0);

                let can_encode = |capacity| {
                    let storage = StorageBudget::new(StorageClass::Builder, capacity);
                    let funding =
                        ProjectionFunding::new(&bounds, &storage, item, ceiling, encode_locus);
                    let document = result.value.as_value();
                    funding
                        .preflight(document)
                        .and_then(|()| funding.encode(|writer| document.encode_into(writer)))
                        .is_ok()
                };
                let readback_bound = minimum_capacity(&can_encode);
                let storage = StorageBudget::new(StorageClass::Builder, readback_bound);
                assert!(matches!(
                    context.recording_attachment(&result, item, &bounds, &storage),
                    Err(RecordingAttachmentError::Admission(AnalyzeReadError::NativePrefix(
                        Prefix::Stopped {
                            stop: Stop::Physical(PhysicalStop::WorkspaceLimit {
                                class: StorageClass::Builder,
                                bound,
                                ..
                            }),
                            locus: Some(NativeJoinLocus {
                                source: NativeJoinLocusSource::AdapterRow(index),
                                form: "evidence-attachment-outcome-read",
                            }),
                        }
                    ))) if bound == readback_bound && index == item.get()
                ));
                assert_eq!(storage.live(), 0);

                let limits = filament_exact::ValueLimits {
                    text_input_bytes: 0,
                    ..*bounds.limits()
                };
                let limited = Bounds::new(limits, cancel.clone());
                let storage = StorageBudget::new(StorageClass::Builder, 1 << 20);
                assert!(matches!(
                    context.recording_attachment(&result, item, &limited, &storage),
                    Err(RecordingAttachmentError::Admission(AnalyzeReadError::NativePrefix(
                        Prefix::Stopped {
                            stop: Stop::ValueLimit {
                                limit: LimitKind::TextInputBytes,
                                bound: 0,
                                ..
                            },
                            locus: Some(locus),
                        }
                    ))) if locus == expected_locus
                ));
                let attachment = context
                    .recording_attachment(&result, item, &bounds, &storage)
                    .expect("ample attachment storage admits the same original result");
                assert!(storage.live() > 0);
                drop(attachment);
                assert_eq!(storage.live(), 0);
            },
        )
        .expect("original recording admitted");
    }
}
