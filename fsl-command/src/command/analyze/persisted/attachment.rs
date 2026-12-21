// SPDX-License-Identifier: AGPL-3.0-or-later
//! Projection of an original recording result into attachment identities.

use std::{cell::RefCell, fmt::Write as _, io};

use filament_canonical::{
    Encode, Error, Limits, Reservation, ReservationDenied, ReservationRequest, Sink, Writer,
};
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Needed, PhysicalStop, Stop, StorageLease};
use fsl_analyze::analyze::document::AnalyzeSelection;
use fsl_eval::context::EvalContext;
use fsl_foundation::RequestIndex;
use ix_trace_rs::implements;
use serde_json::Value;
use sha2::{Digest, Sha256};

use super::{AnalyzeReadContext, AnalyzeReadError, AnalyzeReadLimits, Package, RunResult};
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
        let bounds = self.bounds();
        let ctx = super::read_ctx(&bounds);
        let mut funding = ProjectionFunding::new(
            &self.selection,
            &ctx,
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
        funding: &mut ProjectionFunding<'_, '_, '_>,
    ) -> Result<RecordingAttachment<'result>, AnalyzeReadError> {
        funding.preflight(document)?;
        let bytes = funding.encode(|writer| document.encode_into(writer))?;
        funding.locus.form = "evidence-attachment-outcome-read";
        let limits = AnalyzeReadLimits {
            bytes: funding.ceiling,
            items: self.selection.requests().len(),
            replay_cases: 0,
        };
        let admitted = self.read_bound_recording_shape(&bytes, limits, funding.locus)?;
        self.validate_bound_recording_document(&admitted, limits, funding.locus)?;
        funding.locus.form = "evidence-attachment-artifact-hash";
        let artifact = funding.digest(&bytes)?;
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
        Ok(RecordingAttachment::from_projection(
            result,
            RecordingNames {
                source,
                package,
                subject,
                method_provider,
                run,
                artifact,
                claim: claim_name,
            },
        ))
    }
}

/// The projection's admission on the original recording owner: each step
/// polls the route, and the storage it reserves stays live, in one lease,
/// until the projection ends.
struct ProjectionFunding<'a, 'owner, 'c> {
    owner: &'a AnalyzeSelection<'owner>,
    ctx: &'a EvalContext<'c>,
    locus: NativeJoinLocus,
    ceiling: u64,
    held: RefCell<Option<StorageLease>>,
    stop: RefCell<Option<Prefix>>,
}

impl<'a, 'owner, 'c> ProjectionFunding<'a, 'owner, 'c> {
    fn new(
        owner: &'a AnalyzeSelection<'owner>,
        ctx: &'a EvalContext<'c>,
        item: RequestIndex,
        ceiling: u64,
        form: &'static str,
    ) -> Self {
        Self {
            owner,
            ctx,
            locus: NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(item.get()),
                form,
            },
            ceiling,
            held: RefCell::new(None),
            stop: RefCell::new(None),
        }
    }

    /// Observe the route's cancellation and the owner's first stop.
    fn admit(&self) -> Result<(), Prefix> {
        self.owner.admit_recording_read_work(self.ctx, self.locus)
    }

    /// Keep `bytes` more of the owner's storage live for the projection.
    fn hold(&self, bytes: usize) -> Result<(), Prefix> {
        let mut held = self.held.borrow_mut();
        let Some(lease) = held.as_mut() else {
            *held = Some(
                self.owner
                    .reserve_recording_read(self.ctx, bytes, self.locus)?,
            );
            return Ok(());
        };
        self.admit()?;
        let stopped = |stop| Prefix::Stopped {
            stop,
            locus: Some(self.locus),
        };
        let total = u64::try_from(bytes)
            .ok()
            .and_then(|bytes| lease.bytes().checked_add(bytes))
            .ok_or_else(|| {
                stopped(Stop::Physical(PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                }))
            })?;
        lease.resize(total).map_err(stopped)
    }

    fn poll(&self) -> Result<(), AnalyzeReadError> {
        self.admit().map_err(AnalyzeReadError::NativePrefix)
    }

    fn reserve(&self, bytes: usize) -> Result<(), AnalyzeReadError> {
        self.hold(bytes).map_err(AnalyzeReadError::NativePrefix)
    }

    /// Keep the first stop for the canonical writer's caller.
    fn canonical(&self, admitted: Result<(), Prefix>) -> Result<(), ReservationDenied> {
        admitted.map_err(|stop| {
            self.stop.borrow_mut().get_or_insert(stop);
            ReservationDenied
        })
    }

    fn compare_text(&self, _left: &str, _right: &str) -> Result<(), AnalyzeReadError> {
        self.poll()
    }

    fn allocation(requested: usize) -> AnalyzeReadError {
        AnalyzeReadError::Canonical(Error::Allocation { requested })
    }

    fn preflight(&self, root: &Value) -> Result<(), AnalyzeReadError> {
        let mut pending = Vec::new();
        self.push(&mut pending, root)?;
        while let Some(value) = pending.pop() {
            self.poll()?;
            match value {
                Value::Array(items) => {
                    for value in items {
                        self.push(&mut pending, value)?;
                    }
                }
                Value::Object(members) => {
                    for (_, value) in members {
                        self.push(&mut pending, value)?;
                    }
                }
                Value::String(_) => {}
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
                .ok_or_else(|| Self::allocation(usize::MAX))?;
            let bytes = capacity
                .checked_mul(std::mem::size_of::<&Value>())
                .ok_or_else(|| Self::allocation(usize::MAX))?;
            self.reserve(bytes)?;
            pending
                .try_reserve_exact(capacity - pending.len())
                .map_err(|_| Self::allocation(bytes))?;
        }
        pending.push(value);
        Ok(())
    }

    fn encode(
        &self,
        write: impl FnOnce(&mut Writer<'_, ProjectionSink<'_, 'a, 'owner, 'c>>) -> Result<(), Error>,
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
        encoded?;
        Ok(sink.bytes)
    }

    fn name(
        &self,
        write: impl FnOnce(&mut Writer<'_, ProjectionSink<'_, 'a, 'owner, 'c>>) -> Result<(), Error>,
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
            .map_err(|_| Self::allocation(DIGEST_TEXT_BYTES))?;
        write!(&mut text, "sha256:{:x}", digest.finalize())
            .map_err(|_| AnalyzeReadError::Context("/artifact"))?;
        Ok(text)
    }
}

struct ProjectionReservation<'p, 'a, 'owner, 'c>(&'p ProjectionFunding<'a, 'owner, 'c>);

impl Reservation for ProjectionReservation<'_, '_, '_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0.canonical(self.0.hold(bytes))
    }

    fn request(&mut self, request: ReservationRequest) -> Result<(), ReservationDenied> {
        match request {
            ReservationRequest::Work { .. } => self.0.canonical(self.0.admit()),
            ReservationRequest::Initialized { bytes, .. }
            | ReservationRequest::Capacity { bytes } => self.reserve(bytes),
            _ => Err(ReservationDenied),
        }
    }
}

struct ProjectionSink<'p, 'a, 'owner, 'c> {
    owner: &'p ProjectionFunding<'a, 'owner, 'c>,
    bytes: Vec<u8>,
}

impl Sink for ProjectionSink<'_, '_, '_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let required = self
            .bytes
            .len()
            .checked_add(bytes.len())
            .ok_or(Error::Allocation {
                requested: usize::MAX,
            })?;
        let denied = |requested| move |_| Error::ReservationDenied { requested };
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
            self.bytes
                .try_reserve_exact(capacity - self.bytes.len())
                .map_err(|_| Error::Allocation {
                    requested: capacity,
                })?;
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
    use filament_exact::Cancel;
    use fsl_foundation::{Setting, SettingLimits};
    use ix_trace_rs::trace;

    fn completed_with_storage<R>(
        directory: &std::path::Path,
        storage: u64,
        visit: impl FnOnce(&AnalyzeReadContext<'_>, &RunResult) -> R,
    ) -> Option<R> {
        let mut caller = caller_limits();
        assert!(caller.set_bound(Setting::I2NativeJoinStorage, storage));
        with_analyze_execution(
            &directory.join("analyze.json"),
            RunLimits::default(),
            &caller,
            &NativeOnly,
            Vec::new(),
            &Default::default(),
            &Cancel::new(),
            |execution| {
                let (context, operation) = execution.into_parts();
                let result = operation.execute().ok()?;
                (result.value.as_value()["items"][0]["instance_recovery"][0]["outcome"]
                    == "recovered")
                    .then(|| visit(&context, &result))
            },
        )
        .ok()
        .flatten()
    }

    #[test]
    #[trace("FR-621-AC-45")]
    fn evidence_attachment_original_capacity_denial() {
        let directory = fixture("source");
        let item = RequestIndex::new(0);
        let encode_locus = "evidence-attachment-outcome-encode";
        let can_preflight = |storage| {
            completed_with_storage(directory.path(), storage, |context, result| {
                let bounds = context.bounds();
                let ctx = super::super::read_ctx(&bounds);
                let funding = ProjectionFunding::new(
                    context.selection(),
                    &ctx,
                    item,
                    context.selection().recording_read_byte_ceiling().unwrap(),
                    encode_locus,
                );
                funding.preflight(result.value.as_value()).is_ok()
            })
            .unwrap_or(false)
        };
        let mut low = 0_u64;
        let mut high = Setting::I2NativeJoinStorage
            .default_bound()
            .expect("the native storage setting has a finite bound");
        assert!(can_preflight(high));
        // Calibrate enough storage for original recovery and the borrowed
        // preflight, then let the public binder reach its actual writer.
        while high - low > 1 {
            let middle = low + (high - low) / 2;
            if can_preflight(middle) {
                high = middle;
            } else {
                low = middle;
            }
        }
        completed_with_storage(directory.path(), high, |context, result| {
            let failure = context.recording_attachment(result, item).unwrap_err();
            let RecordingAttachmentError::Admission(AnalyzeReadError::NativePrefix(first)) =
                failure
            else {
                panic!("the original projection denial should survive: {failure:?}");
            };
            let expected_locus = NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(item.get()),
                form: encode_locus,
            };
            // The owner's own storage stop, at its configured bound and the
            // writer's locus: never a relabelled refusal.
            assert!(
                matches!(&first, Prefix::Stopped {
                    stop: Stop::Physical(PhysicalStop::WorkspaceLimit { bound, requested, .. }),
                    locus,
                }
                if *bound == high
                    && matches!(requested, Needed::Exact(needed) if *needed > high)
                    && *locus == Some(expected_locus)),
                "{first:?}"
            );
            println!("public attachment projection denial: {first:?}");
        })
        .expect("original recording recovered at its measured storage bound");
    }
}
