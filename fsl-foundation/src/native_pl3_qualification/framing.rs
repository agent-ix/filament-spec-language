// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded PL-3 framing and request correlation for generated AOT children.

use std::io::{self, Read, Write};

use filament_canonical::{
    Limits, Node, NodeRef, Reservation, ReservationDenied, ReservationRequest, Sink, Writer,
};
use filament_exact::{
    length_amount, CancelCause, DecodedStopRecord, Needed, PhysicalStop, Stop, StopRecord,
    StorageLease,
};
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
const MAX_SAFE_INDEX: u64 = 9_007_199_254_740_991;

// The same closed occurrence spelling as OccurrenceWire. The framing reader
// compares these already-prepared fields directly against borrowed nodes.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct FrameOccurrence {
    node_id: String,
    role: String,
    #[serde(with = "fsl_foundation::scalar_wire::runtime_index")]
    ordinal: u64,
}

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
    occurrence: FrameOccurrence,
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
            occurrence: FrameOccurrence {
                node_id: fsl_foundation::identity_text::node_text(occurrence.node(), limits)?,
                role: occurrence.origin().role().as_str().to_owned(),
                ordinal: occurrence.origin().ordinal(),
            },
        })
    }
}

/// Typed leaf payload for a call or clause evaluation.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request<Inputs, Limits, State> {
    package_digest: String,
    plan_digest: String,
    occurrence: FrameOccurrence,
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
    occurrence: FrameOccurrence,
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
    /// The native canonical reader refused the frame.
    #[error("malformed native AOT frame: {0}")]
    NativeRead(#[from] filament_canonical::ReadError),
    /// The native canonical writer refused the frame.
    #[error("native AOT frame encoding failed: {0}")]
    NativeWrite(#[from] filament_canonical::Error),
    /// The supplied Exact owner refused storage or observed cancellation.
    #[error("native AOT frame stopped: {0:?}")]
    Stopped(Stop),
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

/// Read one canonical call or evaluation request for the prepared child binding.
#[implements("FR-1059-AC-3", "FR-1059-AC-6")]
pub fn read_request<I, L, S>(
    reader: &mut impl Read,
    budget: &mut FrameBudget,
    expected: &Binding,
) -> Result<(u64, Kind, Request<I, L, S>), FrameError>
where
    I: DeserializeOwned + Serialize,
    L: DeserializeOwned + Serialize,
    S: DeserializeOwned + Serialize,
{
    let frame: Frame<Request<I, L, S>> = read(reader, budget)?;
    if !frame.body.matches(expected) || !matches!(frame.kind, Kind::Call | Kind::Evaluate) {
        return Err(FrameError::Identity);
    }
    Ok((frame.request_id, frame.kind, frame.body))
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
    let (request_id, kind, request) = read_request(reader, budget, expected)?;
    let (outcome, state_delta) = execute(kind, request)?;
    write(
        writer,
        budget,
        request_id,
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
    require_eof(reader)?;
    Ok(frame.body)
}

/// Admit the child's native result and pass only its `outcome` member to the
/// caller's guard after canonical validation, correlation and EOF.
/// The callback result is returned unchanged. The child state delta is not
/// applied to the caller's owner.
#[implements("FR-1059-AC-4", "FR-1059-AC-6")]
pub fn read_native_response<T>(
    reader: &mut impl Read,
    budget: &mut FrameBudget,
    request_id: u64,
    expected: &Binding,
    wire: &WireLimits<'_>,
    guard: impl for<'d> FnOnce(NodeRef<'d>) -> T,
) -> Result<T, FrameError> {
    let admitted = admit_native_frame(reader, budget, wire)?;
    let (id, kind, body) = native_header(admitted.document.root())?;
    if id != request_id
        || kind != Kind::Result
        || !bound_body(body, 5, expected)
        || body.get("state_delta").is_none()
    {
        return Err(FrameError::Identity);
    }
    let outcome = body.get("outcome").ok_or(FrameError::Identity)?;
    require_eof(reader)?;
    wire.bounds.poll().map_err(FrameError::Stopped)?;
    Ok(guard(outcome))
}

/// Admit one canonical call or evaluation request for the prepared binding.
/// `admit` receives the kind, inputs, limits and state in that order. The
/// returned request ID can be used to write the correlated result. The
/// callback's value is returned unchanged alongside it.
#[implements("FR-1059-AC-3", "FR-1059-AC-6")]
pub fn read_native_request<T>(
    reader: &mut impl Read,
    budget: &mut FrameBudget,
    expected: &Binding,
    wire: &WireLimits<'_>,
    admit: impl for<'d> FnOnce(Kind, NodeRef<'d>, NodeRef<'d>, NodeRef<'d>) -> T,
) -> Result<(u64, T), FrameError> {
    let admitted = admit_native_frame(reader, budget, wire)?;
    let (request_id, kind, body) = native_header(admitted.document.root())?;
    if !matches!(kind, Kind::Call | Kind::Evaluate) || !bound_body(body, 6, expected) {
        return Err(FrameError::Identity);
    }
    let inputs = body.get("inputs").ok_or(FrameError::Identity)?;
    let limits = body.get("limits").ok_or(FrameError::Identity)?;
    let state = body.get("state").ok_or(FrameError::Identity)?;
    wire.bounds.poll().map_err(FrameError::Stopped)?;
    Ok((request_id, admit(kind, inputs, limits, state)))
}

struct NativeDocument {
    document: filament_canonical::Document,
    _held: StorageLease,
}

fn admit_native_frame(
    reader: &mut impl Read,
    budget: &mut FrameBudget,
    wire: &WireLimits<'_>,
) -> Result<NativeDocument, FrameError> {
    wire.bounds.poll().map_err(FrameError::Stopped)?;
    let (size, payload) = read_size(reader, budget)?;
    let bytes_lease = wire.storage.reserve(payload).map_err(FrameError::Stopped)?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(size)
        .map_err(|_| allocation(size))?;
    bytes.resize(size, 0);
    reader.read_exact(&mut bytes)?;

    let mut admitted = NativeAdmission::new(wire)?;
    let document = filament_canonical::read_exact_with_reservation(&bytes, payload, &mut admitted);
    admitted.stopped()?;
    let document = document?;
    admitted
        .held
        .resize(length_amount(document.retained_bytes()))
        .map_err(FrameError::Stopped)?;
    compare_canonical(&bytes, payload, &document, wire)?;
    drop(bytes);
    drop(bytes_lease);
    Ok(NativeDocument {
        document,
        _held: admitted.held,
    })
}

fn native_header(frame: NodeRef<'_>) -> Result<(u64, Kind, NodeRef<'_>), FrameError> {
    if !object_len(frame, 4) || text(frame, "protocol") != Some(PROTOCOL) {
        return Err(FrameError::Identity);
    }
    let kind = match text(frame, "kind") {
        Some("call") => Kind::Call,
        Some("evaluate") => Kind::Evaluate,
        Some("result") => Kind::Result,
        Some("cancel") => Kind::Cancel,
        _ => return Err(FrameError::Identity),
    };
    let request_id = index(frame.get("request_id")).ok_or(FrameError::Identity)?;
    let body = frame.get("body").ok_or(FrameError::Identity)?;
    Ok((request_id, kind, body))
}

fn bound_body(body: NodeRef<'_>, len: usize, expected: &Binding) -> bool {
    let Some(occurrence) = body.get("occurrence") else {
        return false;
    };
    object_len(body, len)
        && text(body, "package_digest") == Some(expected.package_digest.as_str())
        && text(body, "plan_digest") == Some(expected.plan_digest.as_str())
        && object_len(occurrence, 3)
        && text(occurrence, "node_id") == Some(expected.occurrence.node_id.as_str())
        && text(occurrence, "role") == Some(expected.occurrence.role.as_str())
        && index(occurrence.get("ordinal")) == Some(expected.occurrence.ordinal)
}

fn object_len(node: NodeRef<'_>, expected: usize) -> bool {
    matches!(node.node(), Node::Object(members) if members.len() == expected)
}

fn text<'d>(node: NodeRef<'d>, name: &str) -> Option<&'d str> {
    match node.get(name)?.node() {
        Node::String(value) => Some(value),
        _ => None,
    }
}

fn index(node: Option<NodeRef<'_>>) -> Option<u64> {
    match node?.node() {
        Node::Number(number) => number
            .text()
            .parse::<u64>()
            .ok()
            .filter(|n| *n <= MAX_SAFE_INDEX),
        Node::String(value)
            if !value.starts_with('0') && value.bytes().all(|byte| byte.is_ascii_digit()) =>
        {
            value.parse::<u64>().ok().filter(|n| *n > MAX_SAFE_INDEX)
        }
        _ => None,
    }
}

fn require_eof(reader: &mut impl Read) -> Result<(), FrameError> {
    match reader.read_exact(&mut [0]) {
        Ok(()) => Err(FrameError::Trailing),
        Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => Ok(()),
        Err(error) => Err(FrameError::Transport(error)),
    }
}

fn read_size(reader: &mut impl Read, budget: &mut FrameBudget) -> Result<(usize, u64), FrameError> {
    let mut header = [0; HEADER_BYTES as usize];
    if budget.remaining < HEADER_BYTES {
        return Err(FrameError::Limit);
    }
    reader.read_exact(&mut header)?;
    let payload = u64::from_be_bytes(header);
    Ok((budget.reserve(payload)?, payload))
}

fn allocation(requested_bytes: usize) -> FrameError {
    FrameError::Stopped(Stop::Physical(PhysicalStop::Allocation { requested_bytes }))
}

struct NativeAdmission<'a> {
    wire: WireLimits<'a>,
    held: StorageLease,
    first: Option<Stop>,
}

impl<'a> NativeAdmission<'a> {
    fn new(wire: &WireLimits<'a>) -> Result<Self, FrameError> {
        Ok(Self {
            wire: *wire,
            held: wire.storage.reserve(0).map_err(FrameError::Stopped)?,
            first: None,
        })
    }

    fn stopped(&mut self) -> Result<(), FrameError> {
        self.first
            .take()
            .map_or(Ok(()), |stop| Err(FrameError::Stopped(stop)))
    }
}

impl Reservation for NativeAdmission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.request(ReservationRequest::Capacity { bytes })
    }

    fn request(&mut self, event: ReservationRequest) -> Result<(), ReservationDenied> {
        let result =
            self.wire.bounds.poll().and_then(|()| {
                if let ReservationRequest::Capacity { bytes } = event {
                    let amount = self.held.bytes().checked_add(length_amount(bytes)).ok_or(
                        Stop::Physical(PhysicalStop::Capacity {
                            requested: Needed::Unrepresentable,
                        }),
                    )?;
                    self.held.resize(amount)?;
                }
                Ok(())
            });
        result.map_err(|stop| {
            self.first.get_or_insert(stop);
            ReservationDenied
        })
    }
}

fn compare_canonical(
    input: &[u8],
    payload: u64,
    document: &filament_canonical::Document,
    wire: &WireLimits<'_>,
) -> Result<(), FrameError> {
    struct Compare<'a>(Option<&'a [u8]>);
    impl Sink for Compare<'_> {
        fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
            self.0 = self.0.and_then(|input| input.strip_prefix(bytes));
            Ok(())
        }
    }

    let mut comparison = Compare(Some(input));
    let mut admission = NativeAdmission::new(wire)?;
    let result = filament_canonical::encode_in_order_with_reservation(
        &mut comparison,
        document,
        Limits::new(payload),
        &mut admission,
    );
    admission.stopped()?;
    match result {
        Ok(_) if comparison.0 == Some(&[]) => Ok(()),
        Ok(_)
        | Err(
            filament_canonical::Error::MemberOrder { .. } | filament_canonical::Error::Limit(_),
        ) => Err(FrameError::Canonical),
        Err(error) => Err(error.into()),
    }
}

/// The leased destination type for a native frame emission callback.
/// The framing layer owns the buffer and publishes it only after validation.
pub struct NativeResultBuffer<'a> {
    wire: WireLimits<'a>,
    bytes: Vec<u8>,
    held: StorageLease,
    first: Option<Stop>,
}

impl Sink for NativeResultBuffer<'_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        self.append(bytes).map_err(|stop| {
            self.first.get_or_insert(stop);
            filament_canonical::Error::ReservationDenied {
                requested: bytes.len(),
            }
        })
    }
}

impl NativeResultBuffer<'_> {
    fn append(&mut self, bytes: &[u8]) -> Result<(), Stop> {
        self.wire.bounds.poll()?;
        let capacity_error = || {
            Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            })
        };
        let required = self
            .bytes
            .len()
            .checked_add(bytes.len())
            .ok_or_else(capacity_error)?;
        if required > self.bytes.capacity() {
            let capacity = required.max(self.bytes.capacity().saturating_mul(2));
            // Fund the full new block while the previous block is still live.
            let held = self.wire.storage.reserve(length_amount(capacity))?;
            self.bytes
                .try_reserve_exact(capacity - self.bytes.len())
                .map_err(|_| {
                    Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: capacity,
                    })
                })?;
            self.held = held;
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
}

/// Write a native outcome and child-local delta directly into the correlated
/// result envelope. Each emitter writes one complete canonical value. An
/// emitter refusal is returned as the inner error without writing a frame.
#[implements("FR-1059-AC-3", "FR-1059-AC-6")]
pub fn write_native_response<'a, E>(
    writer: &mut impl Write,
    budget: &mut FrameBudget,
    request_id: u64,
    binding: &Binding,
    wire: &WireLimits<'a>,
    outcome: impl FnOnce(&mut Writer<'_, NativeResultBuffer<'a>>) -> Result<(), E>,
    state_delta: impl FnOnce(&mut Writer<'_, NativeResultBuffer<'a>>) -> Result<(), E>,
) -> Result<Result<(), E>, FrameError> {
    write_native_frame(
        writer,
        budget,
        request_id,
        Kind::Result,
        binding,
        wire,
        |body| {
            body.name("outcome")?;
            if let Err(error) = outcome(body) {
                return Ok(Err(error));
            }
            body.name("state_delta")?;
            Ok(state_delta(body))
        },
    )
}

/// Write a native call or evaluation request. Each emitter writes one value
/// directly into its request body member. An emitter refusal is returned as
/// the inner error. A refusal before transport publishes no bytes and leaves
/// the frame budget available.
#[allow(
    clippy::too_many_arguments,
    reason = "three separate request member emitters"
)]
#[implements("FR-1059-AC-3", "FR-1059-AC-6")]
pub fn write_native_request<'a, E>(
    writer: &mut impl Write,
    budget: &mut FrameBudget,
    request_id: u64,
    kind: Kind,
    binding: &Binding,
    wire: &WireLimits<'a>,
    inputs: impl FnOnce(&mut Writer<'_, NativeResultBuffer<'a>>) -> Result<(), E>,
    limits: impl FnOnce(&mut Writer<'_, NativeResultBuffer<'a>>) -> Result<(), E>,
    state: impl FnOnce(&mut Writer<'_, NativeResultBuffer<'a>>) -> Result<(), E>,
) -> Result<Result<(), E>, FrameError> {
    if !matches!(kind, Kind::Call | Kind::Evaluate) {
        return Err(FrameError::Identity);
    }
    write_native_frame(writer, budget, request_id, kind, binding, wire, |body| {
        body.name("inputs")?;
        if let Err(error) = inputs(body) {
            return Ok(Err(error));
        }
        body.name("limits")?;
        if let Err(error) = limits(body) {
            return Ok(Err(error));
        }
        body.name("state")?;
        Ok(state(body))
    })
}

fn write_native_frame<'a, E>(
    writer: &mut impl Write,
    budget: &mut FrameBudget,
    request_id: u64,
    kind: Kind,
    binding: &Binding,
    wire: &WireLimits<'a>,
    body: impl FnOnce(
        &mut Writer<'_, NativeResultBuffer<'a>>,
    ) -> Result<Result<(), E>, filament_canonical::Error>,
) -> Result<Result<(), E>, FrameError> {
    let limit = budget.maximum_frame.min(
        budget
            .remaining
            .checked_sub(HEADER_BYTES)
            .ok_or(FrameError::Limit)?,
    );
    let mut output = NativeResultBuffer {
        wire: *wire,
        bytes: Vec::new(),
        held: wire.storage.reserve(0).map_err(FrameError::Stopped)?,
        first: None,
    };
    let mut reservation = NativeAdmission::new(wire)?;
    let encoded = {
        let mut canonical =
            Writer::with_reservation(&mut output, Limits::new(limit), &mut reservation);
        match write_native_envelope(&mut canonical, request_id, kind, binding, body) {
            Ok(Ok(())) => canonical.finish().map(|_| Ok(())),
            other => other,
        }
    };
    reservation.stopped()?;
    if let Some(stop) = output.first.take() {
        return Err(FrameError::Stopped(stop));
    }
    match encoded {
        Ok(Ok(())) => {}
        Ok(Err(error)) => return Ok(Err(error)),
        Err(filament_canonical::Error::Limit(_)) => return Err(FrameError::Limit),
        Err(error) => return Err(error.into()),
    }
    wire.bounds.poll().map_err(FrameError::Stopped)?;
    write_payload(writer, budget, &output.bytes)?;
    Ok(Ok(()))
}

fn write_native_envelope<'a, E>(
    writer: &mut Writer<'_, NativeResultBuffer<'a>>,
    request_id: u64,
    kind: Kind,
    binding: &Binding,
    body: impl FnOnce(
        &mut Writer<'_, NativeResultBuffer<'a>>,
    ) -> Result<Result<(), E>, filament_canonical::Error>,
) -> Result<Result<(), E>, filament_canonical::Error> {
    writer.begin_object()?;
    writer.name("body")?;
    writer.begin_object()?;
    write_native_binding(writer, binding)?;
    if let Err(error) = body(writer)? {
        return Ok(Err(error));
    }
    writer.end_object()?;
    writer.name("kind")?;
    writer.string(match kind {
        Kind::Call => "call",
        Kind::Evaluate => "evaluate",
        Kind::Result => "result",
        Kind::Cancel => "cancel",
    })?;
    writer.name("protocol")?;
    writer.string(PROTOCOL)?;
    writer.name("request_id")?;
    write_index(writer, request_id)?;
    writer.end_object()?;
    Ok(Ok(()))
}

fn write_native_binding(
    writer: &mut Writer<'_, NativeResultBuffer<'_>>,
    binding: &Binding,
) -> Result<(), filament_canonical::Error> {
    writer.name("occurrence")?;
    writer.begin_object()?;
    writer.name("node_id")?;
    writer.string(&binding.occurrence.node_id)?;
    writer.name("ordinal")?;
    write_index(writer, binding.occurrence.ordinal)?;
    writer.name("role")?;
    writer.string(&binding.occurrence.role)?;
    writer.end_object()?;
    writer.name("package_digest")?;
    writer.string(&binding.package_digest)?;
    writer.name("plan_digest")?;
    writer.string(&binding.plan_digest)
}

fn write_index(
    writer: &mut Writer<'_, NativeResultBuffer<'_>>,
    value: u64,
) -> Result<(), filament_canonical::Error> {
    if value <= MAX_SAFE_INDEX {
        return writer.integer(i128::from(value));
    }
    let mut digits = [0; 20];
    let mut remaining = &mut digits[..];
    let invalid = || filament_canonical::Error::Internal {
        invariant: "u64 fits 20 decimal bytes",
    };
    write!(&mut remaining, "{value}").map_err(|_| invalid())?;
    let written = 20 - remaining.len();
    writer.string(std::str::from_utf8(&digits[..written]).map_err(|_| invalid())?)
}

/// Ask the correlated child evaluation to observe the caller's cancellation.
pub fn write_cancel(
    writer: &mut impl Write,
    budget: &mut FrameBudget,
    request_id: u64,
    cause: CancelCause,
) -> Result<(), FrameError> {
    let cause = match cause {
        CancelCause::Requested => "requested",
        CancelCause::Deadline => "deadline",
    };
    // Cancellation still needs a frame when the caller's storage owner and
    // cancellation handle can no longer admit encoder work.
    let mut bytes = [0; 256];
    let mut body = io::Cursor::new(&mut bytes[..]);
    write!(
        body,
        "{{\"body\":{{\"cause\":\"{cause}\"}},\"kind\":\"cancel\",\"protocol\":\"{PROTOCOL}\",\"request_id\":"
    )?;
    if request_id <= MAX_SAFE_INDEX {
        write!(body, "{request_id}}}")?;
    } else {
        write!(body, "\"{request_id}\"}}")?;
    }
    let payload = body.position();
    let size = budget.reserve(payload)?;
    writer.write_all(&payload.to_be_bytes())?;
    writer.write_all(&bytes[..size])?;
    Ok(())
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
    let (payload, _) = read_size(reader, budget)?;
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
    write_payload(writer, budget, &bytes)
}

fn write_payload(
    writer: &mut impl Write,
    budget: &mut FrameBudget,
    bytes: &[u8],
) -> Result<(), FrameError> {
    let payload = u64::try_from(bytes.len()).map_err(|_| FrameError::Limit)?;
    budget.reserve(payload)?;
    writer.write_all(&payload.to_be_bytes())?;
    writer.write_all(bytes)?;
    writer.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};

    fn bounds() -> Bounds {
        Bounds::new(
            ValueLimits {
                integer_bits: 64,
                decimal_digits: 16,
                scale_expansion: 16,
                text_input_bytes: 1024,
                text_scalars: 1024,
                normalized_scalars: 1024,
                unit_edges: 16,
                value_occurrences: 32,
            },
            Cancel::new(),
        )
    }

    fn binding() -> Binding {
        Binding {
            package_digest: "package".into(),
            plan_digest: "plan".into(),
            occurrence: FrameOccurrence {
                node_id: "node".into(),
                role: "result".into(),
                ordinal: u64::MAX,
            },
        }
    }

    #[test]
    fn native_request_writes_the_existing_canonical_bytes() {
        let bounds = bounds();
        let storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
        let wire = WireLimits::new(&bounds, &storage);
        let binding = binding();
        for (kind, id) in [(Kind::Call, 7), (Kind::Evaluate, u64::MAX)] {
            let mut legacy = Vec::new();
            write_request(
                &mut legacy,
                &mut FrameBudget::new(8192, 8192),
                id,
                kind,
                &Request::new(binding.clone(), [true, false], 12_u64, "state"),
            )
            .unwrap();
            let mut native = Vec::new();
            let size = length_amount(legacy.len());
            let mut budget = FrameBudget::new(size - HEADER_BYTES, size);
            write_native_request(
                &mut native,
                &mut budget,
                id,
                kind,
                &binding,
                &wire,
                |writer| {
                    writer.begin_array()?;
                    writer.bool(true)?;
                    writer.bool(false)?;
                    writer.end_array()
                },
                |writer| writer.integer(12),
                |writer| writer.string("state"),
            )
            .unwrap()
            .unwrap();
            assert_eq!(native, legacy);
            assert_eq!(budget.remaining, 0);
        }
    }

    #[test]
    fn refused_native_request_keeps_destination_and_budget() {
        let bounds = bounds();
        let storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
        let wire = WireLimits::new(&bounds, &storage);
        let binding = binding();
        let mut sent = vec![42];
        let mut available = FrameBudget::new(8192, 8192);
        let result = write_native_request(
            &mut sent,
            &mut available,
            7,
            Kind::Call,
            &binding,
            &wire,
            |writer| {
                writer.null().unwrap();
                Ok(())
            },
            |writer| {
                writer.null().unwrap();
                Ok(())
            },
            |writer| {
                writer.null().unwrap();
                Err("native state refused")
            },
        )
        .unwrap();
        assert_eq!(result, Err("native state refused"));
        assert_eq!(sent, [42]);
        assert_eq!(available.remaining, 8192);

        let mut header_only = FrameBudget::new(8192, HEADER_BYTES);
        for (kind, budget, expected) in [
            (Kind::Evaluate, &mut header_only, FrameError::Limit),
            (Kind::Result, &mut available, FrameError::Identity),
        ] {
            let before = budget.remaining;
            let refused = write_native_request::<()>(
                &mut sent,
                budget,
                7,
                kind,
                &binding,
                &wire,
                |_| panic!("refused frame reached inputs"),
                |_| panic!("refused frame reached limits"),
                |_| panic!("refused frame reached state"),
            );
            assert!(matches!(
                (refused, expected),
                (Err(FrameError::Limit), FrameError::Limit)
                    | (Err(FrameError::Identity), FrameError::Identity)
            ));
            assert_eq!(sent, [42]);
            assert_eq!(budget.remaining, before);
        }
    }

    #[test]
    fn native_request_correlates_and_funds_before_admitting_leaves() {
        let bounds = bounds();
        let storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
        let wire = WireLimits::new(&bounds, &storage);
        let expected = binding();
        let mut framed = Vec::new();
        write_request(
            &mut framed,
            &mut FrameBudget::new(8192, 8192),
            u64::MAX,
            Kind::Evaluate,
            &Request::new(expected.clone(), true, "limits", ()),
        )
        .unwrap();

        let mut wrong = expected.clone();
        wrong.occurrence.ordinal -= 1;
        let read_refusal = |binding, wire| {
            read_native_request::<()>(
                &mut framed.as_slice(),
                &mut FrameBudget::new(8192, 8192),
                binding,
                wire,
                |_, _, _, _| panic!("inadmissible request reached native admission"),
            )
        };
        assert!(matches!(
            read_refusal(&wrong, &wire),
            Err(FrameError::Identity)
        ));
        let payload = length_amount(framed.len() - HEADER_BYTES as usize);
        let bytes_only = StorageBudget::new(StorageClass::Workspace, payload);
        let bytes_only_wire = WireLimits::new(&bounds, &bytes_only);
        assert!(matches!(
            read_refusal(&expected, &bytes_only_wire),
            Err(FrameError::Stopped(_))
        ));

        let admitted = read_native_request(
            &mut framed.as_slice(),
            &mut FrameBudget::new(8192, 8192),
            &expected,
            &wire,
            |kind, inputs, limits, state| {
                assert_eq!(kind, Kind::Evaluate);
                assert!(matches!(inputs.node(), Node::Bool(true)));
                assert!(matches!(limits.node(), Node::String("limits")));
                assert!(matches!(state.node(), Node::Null));
                Err::<(), _>("original admission refusal")
            },
        )
        .unwrap();
        assert_eq!(admitted, (u64::MAX, Err("original admission refusal")));
    }

    #[test]
    fn native_result_matches_the_existing_frame_and_preserves_guard_refusal() {
        let bounds = bounds();
        let storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
        let wire = WireLimits::new(&bounds, &storage);
        let binding = binding();
        let mut framed = Vec::new();
        write_native_response(
            &mut framed,
            &mut FrameBudget::new(8192, 8192),
            u64::MAX,
            &binding,
            &wire,
            |writer| writer.bool(true),
            |writer| writer.null(),
        )
        .unwrap()
        .unwrap();
        let mut old = Vec::new();
        write(
            &mut old,
            &mut FrameBudget::new(8192, 8192),
            u64::MAX,
            Kind::Result,
            Response::new(binding.clone(), true, ()),
        )
        .unwrap();
        assert_eq!(framed, old);
        let guard = read_native_response(
            &mut framed.as_slice(),
            &mut FrameBudget::new(8192, 8192),
            u64::MAX,
            &binding,
            &wire,
            |outcome| {
                assert!(matches!(outcome.node(), Node::Bool(true)));
                Err::<(), _>("original guard refusal")
            },
        )
        .unwrap();
        assert_eq!(guard, Err("original guard refusal"));
    }

    #[test]
    fn native_guard_is_not_called_for_an_inadmissible_frame() {
        let bounds = bounds();
        let storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
        let wire = WireLimits::new(&bounds, &storage);
        let binding = binding();
        let mut framed = Vec::new();
        write(
            &mut framed,
            &mut FrameBudget::new(8192, 8192),
            7,
            Kind::Result,
            Response::new(binding.clone(), true, ()),
        )
        .unwrap();
        let read = |bytes: &[u8], id, wire: &WireLimits<'_>| {
            let mut reader = bytes;
            read_native_response(
                &mut reader,
                &mut FrameBudget::new(8192, 8192),
                id,
                &binding,
                wire,
                |_| panic!("uncorrelated outcome reaches guard"),
            )
        };
        assert!(matches!(read(&framed, 8, &wire), Err(FrameError::Identity)));
        let insufficient = StorageBudget::new(StorageClass::Workspace, 0);
        assert!(matches!(
            read(&framed, 7, &WireLimits::new(&bounds, &insufficient)),
            Err(FrameError::Stopped(_))
        ));
        let mut spaced = vec![b' '];
        spaced.extend_from_slice(&framed[HEADER_BYTES as usize..]);
        let mut noncanonical = Vec::new();
        write_payload(
            &mut noncanonical,
            &mut FrameBudget::new(8192, 8192),
            &spaced,
        )
        .unwrap();
        assert!(matches!(
            read(&noncanonical, 7, &wire),
            Err(FrameError::Canonical)
        ));
        framed.push(b' ');
        assert!(matches!(read(&framed, 7, &wire), Err(FrameError::Trailing)));
    }

    #[test]
    fn refused_native_emitter_publishes_no_frame() {
        let bounds = bounds();
        let storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
        let wire = WireLimits::new(&bounds, &storage);
        let mut framed = Vec::new();
        let mut budget = FrameBudget::new(8192, 8192);
        let result = write_native_response(
            &mut framed,
            &mut budget,
            7,
            &binding(),
            &wire,
            |writer| {
                writer.bool(true).unwrap();
                Err("emitter refusal")
            },
            |_| panic!("no state delta is written after the refusal"),
        )
        .unwrap();
        assert_eq!(result, Err("emitter refusal"));
        assert!(framed.is_empty());
        assert_eq!(budget.remaining, 8192);
    }
}
