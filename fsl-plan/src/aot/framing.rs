// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded PL-3 framing and request correlation for generated AOT children.

use std::io::{self, Read, Write};

use filament_exact::{CancelCause, DecodedStopRecord, StopRecord};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::canonical_json;
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::runtime_value_path_wire::OccurrenceWire;
use fsl_foundation::stop_record::{engine_position, portable_setting};
use fsl_foundation::value_wire::ValueWireError;
use ix_trace_rs::implements;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize, Serializer};

use super::ContentDigest;

const PROTOCOL: &str = "filament.aot-call/v1";
const HEADER_BYTES: u64 = 8;

/// The operation performed by one AOT frame.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Kind {
    /// Evaluate a checked function call.
    Call,
    /// Evaluate a checked clause over admitted observations.
    Evaluate,
    /// Return the typed evaluation and state change.
    Result,
    /// Cancel the correlated evaluation.
    Cancel,
}

/// Exact prepared identity echoed by the child.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    package_digest: String,
    plan_digest: String,
    occurrence: OccurrenceWire,
}

impl Binding {
    /// Bind the current plan to the exact admitted package and selected occurrence.
    pub fn new(
        package: ContentDigest,
        plan: ContentDigest,
        occurrence: &OccurrenceKey,
        limits: &WireLimits<'_>,
    ) -> Result<Self, ValueWireError> {
        Ok(Self {
            package_digest: package.to_string(),
            plan_digest: plan.to_string(),
            occurrence: OccurrenceWire::of(occurrence, limits)?,
        })
    }
}

/// Typed leaf payload for a call or clause evaluation.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request<Inputs, Limits, State> {
    package_digest: String,
    plan_digest: String,
    occurrence: OccurrenceWire,
    /// The admitted argument data or admitted observations.
    pub inputs: Inputs,
    /// Per-call evaluator bounds.
    pub limits: Limits,
    /// Request-local state associated with the admitted execution limits.
    pub state: State,
}

impl<Inputs, Limits, State> Request<Inputs, Limits, State> {
    /// Build a request bound to this invocation's prepared identity.
    pub fn new(binding: Binding, inputs: Inputs, limits: Limits, state: State) -> Self {
        Self {
            package_digest: binding.package_digest,
            plan_digest: binding.plan_digest,
            occurrence: binding.occurrence,
            inputs,
            limits,
            state,
        }
    }

    fn matches(&self, expected: &Binding) -> bool {
        self.package_digest == expected.package_digest
            && self.plan_digest == expected.plan_digest
            && self.occurrence == expected.occurrence
    }
}

/// Typed response for one request.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Response<Outcome, Diagnostics> {
    package_digest: String,
    plan_digest: String,
    occurrence: OccurrenceWire,
    /// The shared evaluation outcome or typed failure.
    pub outcome: Outcome,
    /// Child-local usage diagnostics that do not change the parent's owner.
    pub state_delta: Diagnostics,
}

impl<Outcome, Diagnostics> Response<Outcome, Diagnostics> {
    fn new(binding: Binding, outcome: Outcome, state_delta: Diagnostics) -> Self {
        Self {
            package_digest: binding.package_digest,
            plan_digest: binding.plan_digest,
            occurrence: binding.occurrence,
            outcome,
            state_delta,
        }
    }

    fn matches(&self, expected: &Binding) -> bool {
        self.package_digest == expected.package_digest
            && self.plan_digest == expected.plan_digest
            && self.occurrence == expected.occurrence
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Cancellation {
    cause: Cause,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum Cause {
    Requested,
    Deadline,
}

/// A canonical, correlated message and its typed payload.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Frame<Body> {
    protocol: String,
    #[serde(with = "fsl_foundation::scalar_wire::runtime_index")]
    request_id: u64,
    kind: Kind,
    body: Body,
}

/// Why an AOT frame cannot be used.
#[derive(Debug, thiserror::Error)]
pub enum FrameError {
    /// The frame or cumulative byte bound was exhausted.
    #[error("AOT frame or exchange exceeds its byte bound")]
    Limit,
    /// The frame encoding differs from its canonical bytes.
    #[error("noncanonical AOT frame")]
    Canonical,
    /// The protocol, message kind or correlated identity is wrong.
    #[error("wrong AOT frame identity or message kind")]
    Identity,
    /// The child wrote more bytes after its one terminal response.
    #[error("trailing data after the AOT result")]
    Trailing,
    /// The requested outcome needs a semantic leaf codec the caller did not supply.
    #[error("AOT frame has no approved codec for {0}")]
    UnsupportedLeaf(&'static str),
    /// A transport read or write failed or ended early.
    #[error("AOT transport failed: {0}")]
    Transport(#[from] io::Error),
    /// The closed typed JSON frame failed to parse.
    #[error("malformed AOT frame: {0}")]
    Decode(#[from] serde_json::Error),
    /// RFC 8785 rejected the frame.
    #[error("AOT frame encoding failed: {0}")]
    Encode(#[from] canonical_json::CanonicalJsonError),
}

/// One exchange's framing allowance, shared by request and response.
pub struct FrameBudget {
    maximum_frame: u64,
    remaining: u64,
}

impl FrameBudget {
    /// Set both the payload and total byte bounds, including frame headers in the total.
    pub const fn new(maximum_frame: u64, total: u64) -> Self {
        Self {
            maximum_frame,
            remaining: total,
        }
    }

    fn reserve(&mut self, payload: u64) -> Result<usize, FrameError> {
        if payload > self.maximum_frame {
            return Err(FrameError::Limit);
        }
        let frame = payload.checked_add(HEADER_BYTES).ok_or(FrameError::Limit)?;
        let size = usize::try_from(payload).map_err(|_| FrameError::Limit)?;
        self.remaining = self.remaining.checked_sub(frame).ok_or(FrameError::Limit)?;
        Ok(size)
    }
}

/// Write a canonical request to the generated child.
pub fn write_request<I: Serialize, L: Serialize, S: Serialize>(
    writer: &mut impl Write,
    budget: &mut FrameBudget,
    request_id: u64,
    kind: Kind,
    body: &Request<I, L, S>,
) -> Result<(), FrameError> {
    if !matches!(kind, Kind::Call | Kind::Evaluate) {
        return Err(FrameError::Identity);
    }
    write(writer, budget, request_id, kind, body)
}

/// Read one request, run its generated body, and write its correlated result.
///
/// The caller supplies the admitted leaf decoder, executor, and typed outcome
/// projection through `execute`. This transport only accepts the exact
/// prepared binding. It does not interpret JSON as an evaluation result.
#[implements("FR-1059-AC-3", "FR-1059-AC-6")]
pub fn serve<I, L, S, O, D>(
    reader: &mut impl Read,
    writer: &mut impl Write,
    budget: &mut FrameBudget,
    expected: &Binding,
    execute: impl FnOnce(Kind, Request<I, L, S>) -> Result<(O, D), FrameError>,
) -> Result<(), FrameError>
where
    I: DeserializeOwned + Serialize,
    L: DeserializeOwned + Serialize,
    S: DeserializeOwned + Serialize,
    O: Serialize,
    D: Serialize,
{
    let frame: Frame<Request<I, L, S>> = read(reader, budget)?;
    if !frame.body.matches(expected) || !matches!(frame.kind, Kind::Call | Kind::Evaluate) {
        return Err(FrameError::Identity);
    }
    let (outcome, state_delta) = execute(frame.kind, frame.body)?;
    write(
        writer,
        budget,
        frame.request_id,
        Kind::Result,
        Response::new(expected.clone(), outcome, state_delta),
    )
}

/// Read the child's only result, followed by EOF, when its identity agrees.
#[implements("FR-1059-AC-4", "FR-1059-AC-6")]
pub fn read_response<O, D>(
    reader: &mut impl Read,
    budget: &mut FrameBudget,
    request_id: u64,
    expected: &Binding,
) -> Result<Response<O, D>, FrameError>
where
    O: DeserializeOwned + Serialize,
    D: DeserializeOwned + Serialize,
{
    let frame: Frame<Response<O, D>> = read(reader, budget)?;
    if frame.request_id != request_id || frame.kind != Kind::Result || !frame.body.matches(expected)
    {
        return Err(FrameError::Identity);
    }
    match reader.read_exact(&mut [0]) {
        Ok(()) => return Err(FrameError::Trailing),
        Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => {}
        Err(error) => return Err(FrameError::Transport(error)),
    }
    Ok(frame.body)
}

/// Ask the correlated child evaluation to observe the caller's cancellation.
pub fn write_cancel(
    writer: &mut impl Write,
    budget: &mut FrameBudget,
    request_id: u64,
    cause: CancelCause,
) -> Result<(), FrameError> {
    let cause = match cause {
        CancelCause::Requested => Cause::Requested,
        CancelCause::Deadline => Cause::Deadline,
    };
    write(
        writer,
        budget,
        request_id,
        Kind::Cancel,
        Cancellation { cause },
    )
}

/// Decode a cancellation only for the active request.
pub fn read_cancel(
    reader: &mut impl Read,
    budget: &mut FrameBudget,
    request_id: u64,
) -> Result<CancelCause, FrameError> {
    let frame: Frame<Cancellation> = read(reader, budget)?;
    if frame.request_id != request_id || frame.kind != Kind::Cancel {
        return Err(FrameError::Identity);
    }
    Ok(match frame.body.cause {
        Cause::Requested => CancelCause::Requested,
        Cause::Deadline => CancelCause::Deadline,
    })
}

/// Encode the common stop record, keeping its checked occurrence locations.
#[implements("FR-1059-AC-3")]
pub fn encode_stop(record: &StopRecord, limits: &WireLimits<'_>) -> Result<Vec<u8>, FrameError> {
    struct Projected(Result<OccurrenceWire, ValueWireError>);

    impl Serialize for Projected {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            match &self.0 {
                Ok(occurrence) => occurrence.serialize(serializer),
                Err(error) => Err(serde::ser::Error::custom(error)),
            }
        }
    }

    let encoded = canonical_json::encode(&record.wire(|location| {
        let key = OccurrenceKey::new(location.node().clone(), location.occurrence().clone());
        Projected(OccurrenceWire::of(&key, limits))
    }))?;
    Ok(encoded)
}

/// Validate the common stop fields and the original occurrence encoding.
#[implements("FR-1059-AC-4")]
pub fn read_stop(bytes: &[u8]) -> Result<DecodedStopRecord<OccurrenceWire>, FrameError> {
    let json: serde_json::Value = serde_json::from_slice(bytes)?;
    if canonical_json::encode_value(&json)? != bytes {
        return Err(FrameError::Canonical);
    }
    let record = DecodedStopRecord::decode(json, portable_setting, engine_position)?;
    Ok(record)
}

fn read<B: DeserializeOwned + Serialize>(
    reader: &mut impl Read,
    budget: &mut FrameBudget,
) -> Result<Frame<B>, FrameError> {
    let mut header = [0; HEADER_BYTES as usize];
    if budget.remaining < HEADER_BYTES {
        return Err(FrameError::Limit);
    }
    reader.read_exact(&mut header)?;
    let payload = budget.reserve(u64::from_be_bytes(header))?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(payload)
        .map_err(|_| FrameError::Limit)?;
    bytes.resize(payload, 0);
    reader.read_exact(&mut bytes)?;
    let frame: Frame<B> = serde_json::from_slice(&bytes)?;
    if frame.protocol != PROTOCOL {
        return Err(FrameError::Identity);
    }
    if canonical_json::encode(&frame)? != bytes {
        return Err(FrameError::Canonical);
    }
    Ok(frame)
}

fn write<B: Serialize>(
    writer: &mut impl Write,
    budget: &mut FrameBudget,
    request_id: u64,
    kind: Kind,
    body: B,
) -> Result<(), FrameError> {
    let bytes = canonical_json::encode(&Frame {
        protocol: PROTOCOL.to_owned(),
        request_id,
        kind,
        body,
    })?;
    let payload = u64::try_from(bytes.len()).map_err(|_| FrameError::Limit)?;
    budget.reserve(payload)?;
    writer.write_all(&payload.to_be_bytes())?;
    writer.write_all(&bytes)?;
    writer.flush()?;
    Ok(())
}
