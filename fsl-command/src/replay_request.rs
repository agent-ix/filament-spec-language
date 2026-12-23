// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-862, FSpec FR-336 "Replay request file": the one reader of the replay
//! request mapping. `command::run` reads a `native-replay/1` request's
//! `request` member with it, and the FR-350 corpus adapter reads a corpus
//! `replay-request` file with it, so a corpus vector's request and a user's
//! request are decoded by the same code into the same `ReplayRequestWire`.
//!
//! The mapping is closed: a `clocks` member (FSpec FR-715: replay reads its
//! clock configurations from the proving package), any other member outside
//! [`MEMBERS`], and a missing member are refused before the package is read.
//! Package, target and semantic admission stay with the replay request
//! reader (FR-071) and the replay (FR-098).

use std::collections::BTreeMap;

use fsl_replay::{
    DeclaredDomain, DomainKey, DomainKind, FiniteBound, Integer, ProofBound, ReplayRequestWire,
    ReplaySource, RequestTargetWire, WitnessValue,
};
use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::{json, Value};

use fsl_foundation::unique_json::Deep;

#[cfg(test)]
#[path = "replay_leaf_tests.rs"]
mod bounded_tests;
use filament_exact::{Cancel, Stop};
use fsl_replay::{BoundExceeded, ReplayLimits};

/// A corpus leaf refusal retaining its caller's exact outer pointer.
#[derive(Debug, thiserror::Error)]
pub enum ReplayLeafReadError {
    /// The original mapping or duplicate-free reader defect.
    #[error("{defect}")]
    Request {
        /// The exact caller-supplied outer pointer.
        pointer: String,
        /// The original defect, retaining its nested pointer.
        defect: RequestDefect,
    },
    /// The original replay encoded-byte bound.
    #[error("{bound} at {pointer}")]
    Bound {
        /// The exact caller-supplied outer pointer.
        pointer: String,
        /// The original replay byte-bound payload.
        bound: BoundExceeded,
    },
    /// A bounded structural or exact-number operation stopped.
    #[error("bounded request read stopped at {pointer}: {stop:?}")]
    Stopped {
        /// The exact caller-supplied outer pointer.
        pointer: String,
        /// The original kernel stop.
        stop: filament_exact::Stop,
    },
}

impl ReplayLeafReadError {
    /// The exact pointer passed to the leaf reader.
    #[implements("FR-862-AC-10", "FR-862-AC-13")]
    pub fn pointer(&self) -> &str {
        match self {
            Self::Request { pointer, .. }
            | Self::Bound { pointer, .. }
            | Self::Stopped { pointer, .. } => pointer,
        }
    }
}

#[derive(Debug)]
enum LeafFailure {
    Request(RequestDefect),
    Bound(BoundExceeded),
    Stopped(filament_exact::Stop),
}
impl From<RequestDefect> for LeafFailure {
    fn from(defect: RequestDefect) -> Self {
        Self::Request(defect)
    }
}
impl LeafFailure {
    fn request(self, pointer: &str) -> RequestDefect {
        match self {
            Self::Request(defect) => defect,
            Self::Bound(bound) => RequestDefect::new(pointer, bound.to_string()),
            Self::Stopped(stop) => RequestDefect::stopped(pointer, stop),
        }
    }
    fn located(self, pointer: &str) -> ReplayLeafReadError {
        let pointer = pointer.to_owned();
        match self {
            Self::Request(defect) => ReplayLeafReadError::Request { pointer, defect },
            Self::Bound(bound) => ReplayLeafReadError::Bound { pointer, bound },
            Self::Stopped(stop) => ReplayLeafReadError::Stopped { pointer, stop },
        }
    }
}

struct LeafRead<'a> {
    limits: ReplayLimits,
    bounds: &'a filament_exact::Bounds,
    storage: &'a filament_exact::StorageBudget,
}
impl<'a> LeafRead<'a> {
    fn in_route(
        limits: ReplayLimits,
        bounds: &'a filament_exact::Bounds,
        storage: &'a filament_exact::StorageBudget,
    ) -> Self {
        Self {
            limits,
            bounds,
            storage,
        }
    }

    #[implements("FR-862-AC-12")]
    fn poll(&self) -> Result<(), LeafFailure> {
        self.bounds.poll().map_err(LeafFailure::Stopped)
    }
}

/// Read one lexical corpus witness against the original request's proved graph.
///
/// # Errors
/// Original mapping defect, replay input-byte bound or supplied cancellation.
#[implements(
    "FR-862-AC-10",
    "FR-862-AC-11",
    "FR-862-AC-12",
    "FR-862-AC-13",
    "FR-862-AC-14"
)]
pub fn read_corpus_witness_value(
    raw: &[u8],
    pointer: &str,
    proved_graph: &fsl_replay::WireGraph,
    limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<WitnessValue, ReplayLeafReadError> {
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        cancel,
    );
    let context = fsl_replay_spine::route::route_exec(&bounds);
    let read = LeafRead {
        limits,
        bounds: context.bounds(),
        storage: context.storage().budget(),
    };
    let result = (|| {
        BoundExceeded::check(raw.len(), limits).map_err(LeafFailure::Bound)?;
        read.poll()?;
        let value = fsl_foundation::unique_json::read(raw)
            .map_err(|error| RequestDefect::new(pointer, error.to_string()))?;
        let value = witness_with(&value, pointer, proved_graph, &read)?;
        read.poll()?;
        Ok(value)
    })();
    result.map_err(|error: LeafFailure| error.located(pointer))
}

/// Read one lexical ordered corpus domain against the original proved graph.
///
/// # Errors
/// Original mapping defect, replay input-byte bound or supplied cancellation.
#[implements("FR-862-AC-10", "FR-862-AC-12", "FR-862-AC-15")]
pub fn read_corpus_declared_domain(
    raw: &[u8],
    pointer: &str,
    proved_graph: &fsl_replay::WireGraph,
    limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<DeclaredDomain, ReplayLeafReadError> {
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        cancel,
    );
    let context = fsl_replay_spine::route::route_exec(&bounds);
    let read = LeafRead {
        limits,
        bounds: context.bounds(),
        storage: context.storage().budget(),
    };
    let result = (|| {
        BoundExceeded::check(raw.len(), limits).map_err(LeafFailure::Bound)?;
        read.poll()?;
        let value = fsl_foundation::unique_json::read(raw)
            .map_err(|error| RequestDefect::new(pointer, error.to_string()))?;
        let domain = declared_domain_with(&value, pointer, proved_graph, &read)?;
        read.poll()?;
        Ok(domain)
    })();
    result.map_err(|error: LeafFailure| error.located(pointer))
}

/// Settings the compile requests take but a replay request's `stage_limits`
/// refuses: the replay wire names exactly the settings it executes (FSpec
/// FR-323-AC-8), never the owner storage or projected-node admission.
pub(crate) const REFUSED_STAGE_LIMITS: [&str; 5] = [
    "output.projected_nodes",
    "storage.checker_bytes",
    "storage.cache_bytes",
    "storage.session_bytes",
    "storage.builder_bytes",
];

/// Admit one `stage_limits` entry by the names the replay executes.
#[implements("FSpec-FR-323-AC-8")]
fn admit_stage_limit(setting: &str, bound: u64, pointer: &str) -> Result<(), RequestDefect> {
    if REFUSED_STAGE_LIMITS.contains(&setting) {
        return Err(RequestDefect::new(pointer, "not a replay stage limit"));
    }
    fsl_replay::StageLimits::default()
        .with_named(setting, bound)
        .map(drop)
        .map_err(|error| RequestDefect::new(pointer, error.to_string()))
}

/// FSpec FR-336's common top-level replay request members, in the order a
/// missing member is reported. `invocation` and `observation` are conditional
/// on a function target and are checked after the target is decoded.
pub const MEMBERS: [&str; 14] = [
    "profile_selections",
    "package",
    "dependencies",
    "replay_target",
    "source",
    "obligation_identity",
    "backend",
    "state_environment",
    "evaluation_bounds",
    "stage_limits",
    "supplied_limits",
    "object_environment",
    "declared_domains",
    "byte_provision",
];

/// A replay request member that does not decode by FSpec FR-336's mapping,
/// located by its JSON pointer into the request object.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
#[error("{message} at {pointer:?}")]
pub struct RequestDefect {
    pointer: String,
    message: String,
    stop: Option<Stop>,
}

/// A replay request reader failure that preserves kernel stops separately
/// from request defects and byte-provision failures.
#[derive(Debug)]
pub enum ReplayRequestReadError<E> {
    /// The request mapping is malformed.
    Request(RequestDefect),
    /// Bounded request projection stopped in the caller's route context.
    Stopped(Stop),
    /// The caller could not provide a byte-provision file.
    Provider(E),
}

impl<E> From<RequestDefect> for ReplayRequestReadError<E> {
    fn from(mut defect: RequestDefect) -> Self {
        match defect.stop.take() {
            Some(stop) => Self::Stopped(stop),
            None => Self::Request(defect),
        }
    }
}

fn leaf_request_error<E>(failure: LeafFailure, pointer: &str) -> ReplayRequestReadError<E> {
    match failure {
        LeafFailure::Stopped(stop) => ReplayRequestReadError::Stopped(stop),
        LeafFailure::Request(defect) => ReplayRequestReadError::Request(defect),
        LeafFailure::Bound(bound) => {
            ReplayRequestReadError::Request(RequestDefect::new(pointer, bound.to_string()))
        }
    }
}

impl RequestDefect {
    pub(crate) fn new(pointer: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            pointer: pointer.into(),
            message: message.into(),
            stop: None,
        }
    }

    fn stopped(pointer: impl Into<String>, stop: Stop) -> Self {
        Self {
            pointer: pointer.into(),
            message: "bounded request projection stopped".to_owned(),
            stop: Some(stop),
        }
    }

    /// The JSON pointer of the member at fault; empty for the whole request.
    pub fn pointer(&self) -> &str {
        &self.pointer
    }

    /// Why the member is refused.
    pub fn message(&self) -> &str {
        &self.message
    }

    /// The kernel stop that ended a bounded request projection, when present.
    pub fn stop(&self) -> Option<&Stop> {
        self.stop.as_ref()
    }
}

/// Read one replay request object `request` (the bytes of FSpec FR-336's
/// mapping) into the typed request FR-071 constructs from.
///
/// `provide` returns the bytes of one `byte_provision` row's `bytes_path`
/// (the second argument is that member's pointer); the caller owns where
/// the path resolves and the ceilings it is read under. `documents` are the
/// definition documents the caller supplies beside the request.
/// `input_bytes` bounds the package document's read.
///
/// # Errors
///
/// A [`RequestDefect`] (converted into `E`) for a member outside the
/// mapping, a missing member or a member value that does not decode, and
/// `provide`'s own error for a byte file it cannot supply.
#[implements("FR-862-AC-4", "FSpec-FR-336-AC-7")]
pub fn read<E>(
    request: &[u8],
    input_bytes: u64,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    mut provide: impl FnMut(&str, &str) -> Result<Vec<u8>, E>,
    documents: Vec<Vec<u8>>,
) -> Result<ReplayRequestWire, ReplayRequestReadError<E>> {
    let members: BTreeMap<String, &serde_json::value::RawValue> =
        serde_json::from_slice(request)
            .map_err(|error| RequestDefect::new("", format!("expected a JSON object: {error}")))?;
    closed_members(members.keys().map(String::as_str))?;
    let raw_package = members
        .get("package")
        .ok_or_else(|| RequestDefect::new("/package", "missing member"))?;
    let package = fsl_replay::ReplayPackage::read(raw_package.get().as_bytes(), input_bytes)
        .map_err(|error| RequestDefect::new("/package", error.to_string()))?;
    let value = fsl_foundation::unique_json::read(request)
        .map_err(|error| RequestDefect::new("", error.to_string()))?;
    if let Some(deadline) = value.get("deadline_ms") {
        if !deadline
            .as_u64()
            .is_some_and(|milliseconds| milliseconds <= 9_007_199_254_740_991)
        {
            return Err(RequestDefect::new(
                "/deadline_ms",
                "expected an unsigned JSON integer no greater than 2^53 - 1",
            )
            .into());
        }
    }
    decode(
        &value,
        |path, pointer| provide(path, pointer),
        package,
        documents,
        input_bytes,
        &LeafRead::in_route(ReplayLimits { input_bytes }, bounds, storage),
    )
}

/// Refuse a `clocks` member, any other member outside [`MEMBERS`] and the
/// function-only `invocation` and `observation`, and then every missing common member, in
/// [`MEMBERS`] order.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-336-AC-7", "FR-071-AC-33", "FR-862-AC-1")]
fn closed_members<'a>(names: impl Iterator<Item = &'a str> + Clone) -> Result<(), RequestDefect> {
    if names.clone().any(|name| name == "clocks") {
        return Err(RequestDefect::new(
            "/clocks",
            "a replay request carries no clock configuration; replay reads the clocks the proving package records",
        ));
    }
    if let Some(unknown) = names.clone().find(|name| {
        !MEMBERS.contains(name) && !matches!(*name, "invocation" | "observation" | "deadline_ms")
    }) {
        return Err(RequestDefect::new(
            format!("/{unknown}"),
            "unknown replay request member",
        ));
    }
    let missing: Vec<String> = MEMBERS
        .iter()
        .filter(|member| !names.clone().any(|name| name == **member))
        .map(|member| format!("/{member}"))
        .collect();
    if let Some(first) = missing.first() {
        return Err(RequestDefect::new(
            first.clone(),
            format!("missing members {}", missing.join(", ")),
        ));
    }
    Ok(())
}

fn unsigned(value: &Value, pointer: &str) -> Result<u64, RequestDefect> {
    let text = value
        .as_str()
        .ok_or_else(|| RequestDefect::new(pointer, "expected an unsigned decimal string"))?;
    let number = text
        .parse::<u64>()
        .map_err(|_| RequestDefect::new(pointer, "unsigned decimal is outside u64"))?;
    if number.to_string() != text {
        return Err(RequestDefect::new(pointer, "noncanonical unsigned decimal"));
    }
    Ok(number)
}

fn text<'a>(value: &'a Value, pointer: &str) -> Result<&'a str, RequestDefect> {
    value
        .as_str()
        .ok_or_else(|| RequestDefect::new(pointer, "expected a string"))
}

fn array<'a>(value: &'a Value, pointer: &str) -> Result<&'a [Value], RequestDefect> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| RequestDefect::new(pointer, "expected an array"))
}

fn object<'a>(
    value: &'a Value,
    pointer: &str,
) -> Result<&'a serde_json::Map<String, Value>, RequestDefect> {
    value
        .as_object()
        .ok_or_else(|| RequestDefect::new(pointer, "expected an object"))
}

fn closed_object_members(
    value: &Value,
    pointer: &str,
    allowed: &[&str],
) -> Result<(), RequestDefect> {
    for key in object(value, pointer)?.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(RequestDefect::new(
                format!("{pointer}/{key}"),
                "unknown member",
            ));
        }
    }
    Ok(())
}

fn wire_graph_failure<E>(
    pointer: &str,
    error: fsl_package_base::wire_id::WireGraphError,
) -> ReplayRequestReadError<E> {
    use fsl_package_base::wire_id::{
        StructuralKeyMaterializationError, WireGraphError, WireGraphPreparationError, WireIdError,
    };
    match error {
        WireGraphError::Materialization(StructuralKeyMaterializationError::Stopped {
            stop,
            ..
        })
        | WireGraphError::Materialization(StructuralKeyMaterializationError::Wire(
            WireIdError::Stopped(stop),
        ))
        | WireGraphError::Preparation(WireGraphPreparationError::Stopped(stop))
        | WireGraphError::Id(WireIdError::Stopped(stop)) => ReplayRequestReadError::Stopped(stop),
        WireGraphError::Cancelled(cause) => {
            ReplayRequestReadError::Stopped(filament_exact::Stop::Cancelled { cause })
        }
        error => RequestDefect::new(pointer, error.to_string()).into(),
    }
}

fn node(
    value: &Value,
    pointer: &str,
    graph: &fsl_replay::WireGraph,
    read: &LeafRead,
) -> Result<fsl_replay::NodeKey, RequestDefect> {
    graph
        .key_of_value(value, &read.bounds, &read.storage)
        .map_err(|error| wire_graph_defect(pointer, error))
}

fn wire_graph_defect(
    pointer: &str,
    error: fsl_package_base::wire_id::WireGraphError,
) -> RequestDefect {
    use fsl_package_base::wire_id::{
        StructuralKeyMaterializationError, WireGraphError, WireGraphPreparationError, WireIdError,
    };
    let stop = match error {
        WireGraphError::Cancelled(cause) => Stop::Cancelled { cause },
        WireGraphError::Preparation(WireGraphPreparationError::Stopped(stop))
        | WireGraphError::Materialization(StructuralKeyMaterializationError::Stopped {
            stop,
            ..
        })
        | WireGraphError::Materialization(StructuralKeyMaterializationError::Wire(
            WireIdError::Stopped(stop),
        ))
        | WireGraphError::Id(WireIdError::Stopped(stop)) => stop,
        other => return RequestDefect::new(pointer, other.to_string()),
    };
    RequestDefect::stopped(pointer, stop)
}

fn source(value: &Value, pointer: &str) -> Result<(String, String), RequestDefect> {
    Ok((
        text(&value["authority"], &format!("{pointer}/authority"))?.to_owned(),
        text(&value["identity"], &format!("{pointer}/identity"))?.to_owned(),
    ))
}

#[implements("FR-071-AC-33")]
fn invocation_ref(
    value: &Value,
    pointer: &str,
) -> Result<filament_semantic_value::value_path::InvocationDocumentRef, RequestDefect> {
    let fields = object(value, pointer)?;
    const LABELS: [&str; 4] = ["authority", "identity", "revision_namespace", "revision"];
    if fields.len() != LABELS.len() || fields.keys().any(|key| !LABELS.contains(&key.as_str())) {
        return Err(RequestDefect::new(
            pointer,
            "expected exactly the four invocation document labels",
        ));
    }
    let read = |label: &str| -> Result<String, RequestDefect> {
        let value = text(&value[label], &format!("{pointer}/{label}"))?;
        if value.is_empty() {
            return Err(RequestDefect::new(
                format!("{pointer}/{label}"),
                "expected a non-empty label",
            ));
        }
        Ok(value.to_owned())
    };
    Ok(filament_semantic_value::value_path::InvocationDocumentRef {
        authority: read("authority")?,
        identity: read("identity")?,
        revision_namespace: read("revision_namespace")?,
        revision: read("revision")?,
    })
}

#[implements("FR-071-AC-33")]
fn observation_identity(
    value: &Value,
    pointer: &str,
) -> Result<filament_semantic_value::value_path::ObservationIdentity, RequestDefect> {
    let fields = object(value, pointer)?;
    const LABELS: [&str; 2] = ["authority", "identity"];
    if fields.len() != LABELS.len() || fields.keys().any(|key| !LABELS.contains(&key.as_str())) {
        return Err(RequestDefect::new(
            pointer,
            "expected exactly the authority and identity labels",
        ));
    }
    let read = |label: &str| -> Result<String, RequestDefect> {
        let value = text(&value[label], &format!("{pointer}/{label}"))?;
        if value.is_empty() {
            return Err(RequestDefect::new(
                format!("{pointer}/{label}"),
                "expected a non-empty label",
            ));
        }
        Ok(value.to_owned())
    };
    Ok(filament_semantic_value::value_path::ObservationIdentity {
        authority: read("authority")?,
        identity: read("identity")?,
    })
}

fn sources(value: &Value, pointer: &str) -> Result<Vec<(String, String)>, RequestDefect> {
    array(value, pointer)?
        .iter()
        .enumerate()
        .map(|(index, value)| source(value, &format!("{pointer}/{index}")))
        .collect()
}

fn name(
    value: &Value,
    pointer: &str,
    read: &LeafRead,
) -> Result<fsl_replay::QualifiedName, RequestDefect> {
    let segments = text(value, pointer)?
        .split('.')
        .map(|segment| {
            crate::bounded::identifier(segment.to_owned(), &read.bounds, &read.storage)
                .map_err(|stop| RequestDefect::stopped(pointer, stop))
        })
        .collect::<Result<Vec<_>, _>>()?;
    fsl_replay::QualifiedName::new(segments)
        .map_err(|_| RequestDefect::new(pointer, "empty qualified name"))
}

fn optional<T, E>(
    value: &Value,
    read: impl FnOnce(&Value) -> Result<T, E>,
) -> Result<Option<T>, E> {
    if value.is_null() {
        Ok(None)
    } else {
        read(value).map(Some)
    }
}

/// Read the closed corpus request encoding into the public request carrier;
/// package, target and semantic admission remain with the native request reader.
#[ix_trace_rs::string_edge]
#[implements(
    "FR-071-AC-33",
    "FSpec-FR-336-AC-7",
    "FR-862-AC-2",
    "FR-862-AC-9"
)]
fn decode<E>(
    value: &Value,
    mut provide: impl FnMut(&str, &str) -> Result<Vec<u8>, E>,
    raw_package: fsl_replay::ReplayPackage,
    mut documents: Vec<Vec<u8>>,
    input_bytes: u64,
    read: &LeafRead<'_>,
) -> Result<ReplayRequestWire, ReplayRequestReadError<E>> {
    let package = &value["package"];
    let graph = fsl_replay::WireGraph::of_package_value(package, &read.bounds, &read.storage)
        .map_err(|error| wire_graph_defect("/package", error))?;
    let (mut target_wire, function_target) = decode_target_wire(value, &graph, read)?;
    // The public request reader, rather than this adapter, decides missing or
    // conflicting target members and whether an occurrence is applicable.
    let source_value = &value["source"];
    let source_kind = text(&source_value["kind"], "/source/kind")?;
    let source_members: &[&str] = match source_kind {
        "witness" => &["kind", "transcript", "invocation"],
        "input" => &["kind", "assignments", "invocation"],
        "claim_free" => &["kind"],
        _ => return Err(RequestDefect::new("/source/kind", "unknown replay source").into()),
    };
    closed_object_members(source_value, "/source", source_members)?;
    let source_invocation = if matches!(source_kind, "witness" | "input") {
        source_value
            .get("invocation")
            .map(|value| invocation_ref(value, "/source/invocation"))
            .transpose()?
    } else {
        None
    };
    let invocation = value
        .get("invocation")
        .map(|value| invocation_ref(value, "/invocation"))
        .transpose()?;
    let observation = value
        .get("observation")
        .map(|value| observation_identity(value, "/observation"))
        .transpose()?;
    if function_target && observation.is_none() {
        return Err(RequestDefect::new("/observation", "missing member").into());
    }
    if !function_target && observation.is_some() {
        return Err(RequestDefect::new("/observation", "unknown member").into());
    }
    let replay_source = match source_kind {
        "witness" => ReplaySource::Witness(
            fsl_replay::Witness::parse(text(&source_value["transcript"], "/source/transcript")?)
                .map_err(|error| RequestDefect::new("/source/transcript", error.to_string()))?,
        ),
        "input" => ReplaySource::Input(
            array(&source_value["assignments"], "/source/assignments")?
                .iter()
                .enumerate()
                .map(|(index, assignment)| {
                    Ok(fsl_replay::CanonicalAssignment {
                        parameter: node(
                            &assignment["parameter"],
                            &format!("/source/assignments/{index}/parameter"),
                            &graph,
                            read,
                        )?,
                        value: witness_with(
                            &assignment["value"],
                            &format!("/source/assignments/{index}/value"),
                            &graph,
                            read,
                        )
                        .map_err(|error| {
                            leaf_request_error(error, &format!("/source/assignments/{index}/value"))
                        })?,
                    })
                })
                .collect::<Result<Vec<_>, ReplayRequestReadError<E>>>()?,
        ),
        "claim_free" => ReplaySource::ClaimFree,
        _ => return Err(RequestDefect::new("/source/kind", "unknown replay source").into()),
    };
    let mut stage_limits = BTreeMap::new();
    for (setting, bound) in object(&value["stage_limits"], "/stage_limits")? {
        let pointer = format!("/stage_limits/{setting}");
        let bound = unsigned(bound, &pointer)?;
        admit_stage_limit(setting, bound, &pointer)?;
        stage_limits.insert(setting.clone(), bound);
    }
    let value_limits = evaluation_bounds(&value["evaluation_bounds"])?;
    let supplied_limits = optional(&value["supplied_limits"], |value| {
        let parsed = object(value, "/supplied_limits")?
            .iter()
            .map(|(name, value)| {
                Ok((
                    name.clone(),
                    json!(unsigned(value, &format!("/supplied_limits/{name}"))?),
                ))
            })
            .collect::<Result<serde_json::Map<_, _>, RequestDefect>>()?;
        fsl_replay::read_supplied_limits(&Value::Object(parsed))
            .map_err(|error| RequestDefect::new("/supplied_limits", error.to_string()))
    })?;
    let obligation = &value["obligation_identity"];
    let ordinal = obligation["ordinal"]
        .as_u64()
        .and_then(|ordinal| u32::try_from(ordinal).ok())
        .ok_or_else(|| RequestDefect::new("/obligation_identity/ordinal", "ordinal outside u32"))?;
    let mut byte_provision = Vec::new();
    for (index, provision) in array(&value["byte_provision"], "/byte_provision")?
        .iter()
        .enumerate()
    {
        let pointer = format!("/byte_provision/{index}/bytes_path");
        let path = text(&provision["bytes_path"], &pointer)?;
        let bytes = provide(path, &pointer).map_err(ReplayRequestReadError::Provider)?;
        byte_provision.push((
            text(
                &provision["authority"],
                &format!("/byte_provision/{index}/authority"),
            )?
            .to_owned(),
            text(
                &provision["identity"],
                &format!("/byte_provision/{index}/identity"),
            )?
            .to_owned(),
            bytes,
        ));
    }
    if function_target
        && matches!(
            &replay_source,
            ReplaySource::Witness(_) | ReplaySource::Input(_)
        )
    {
        for (authority, identity, bytes) in &byte_provision {
            let selected_invocation = source_invocation.as_ref().is_some_and(|reference| {
                reference.authority == *authority && reference.identity == *identity
            });
            let selected_observation = observation.as_ref().is_some_and(|reference| {
                reference.authority == *authority && reference.identity == *identity
            });
            if selected_invocation || selected_observation {
                documents.push(bytes.clone());
            }
        }
    }
    let dependencies = array(&value["dependencies"], "/dependencies")?
        .iter()
        .enumerate()
        .map(|(index, dependency)| {
            Ok(fsl_replay::DependencyEntryWire {
                identity: text(
                    &dependency["identity"],
                    &format!("/dependencies/{index}/identity"),
                )?
                .to_owned(),
                sources: sources(
                    &dependency["sources"],
                    &format!("/dependencies/{index}/sources"),
                )?,
                refinement_internals: dependency
                    .get("refinement_internals")
                    .map(|rows| {
                        // Read from the borrowed tree: a copy of it would
                        // recurse once per level (ADR-030 D-1).
                        Deserialize::deserialize(rows).map_err(|error: serde_json::Error| {
                            RequestDefect::new(
                                format!("/dependencies/{index}/refinement_internals"),
                                error.to_string(),
                            )
                        })
                    })
                    .transpose()?,
            })
        })
        .collect::<Result<_, RequestDefect>>()?;
    let state_environment = array(&value["state_environment"], "/state_environment")?
        .iter()
        .enumerate()
        .map(|(index, pair)| {
            let pair = array(pair, &format!("/state_environment/{index}"))?;
            let [name, value] = pair else {
                return Err(RequestDefect::new(
                    format!("/state_environment/{index}"),
                    "expected a string pair",
                ));
            };
            Ok((
                text(name, "/state_environment")?.to_owned(),
                text(value, "/state_environment")?.to_owned(),
            ))
        })
        .collect::<Result<_, RequestDefect>>()?;
    Ok(ReplayRequestWire {
        certificate: None,
        package: raw_package,
        profile_selections: array(&value["profile_selections"], "/profile_selections")?
            .iter()
            .map(|selection| {
                Ok(fsl_replay::ProfileSelection::new(
                    text(&selection["profile"], "/profile_selections/profile")?.to_owned(),
                    text(&selection["value"], "/profile_selections/value")?.to_owned(),
                ))
            })
            .collect::<Result<_, RequestDefect>>()?,
        dependencies,
        replay_target: std::mem::take(&mut target_wire),
        source: std::sync::Arc::new(replay_source),
        invocation,
        observation,
        source_invocation,
        obligation_identity: fsl_package_base::ObligationIdentity::new(
            node(
                &obligation["node_id"],
                "/obligation_identity/node_id",
                &graph,
                read,
            )?,
            optional(&obligation["model"], |value| {
                text(value, "/obligation_identity/model")
                    .map(fsl_package_base::obligation_identity::ModelIdentity::new)
            })?,
            ordinal,
        ),
        backend: text(&value["backend"], "/backend")?.to_owned(),
        state_environment: fsl_replay::StateEnvironment::new(state_environment),
        value_limits,
        stage_limits,
        supplied_limits,
        object_environment: optional(&value["object_environment"], |value| {
            fsl_replay::read_object_environment(value)
                .map_err(|error| RequestDefect::new("/object_environment", error.to_string()))
        })?,
        declared_domains: array(&value["declared_domains"], "/declared_domains")?
            .iter()
            .enumerate()
            .map(|(index, domain)| {
                let pointer = format!("/declared_domains/{index}");
                declared_domain_with(domain, &pointer, &graph, &read)
                    .map_err(|error| leaf_request_error(error, &pointer))
            })
            .collect::<Result<_, ReplayRequestReadError<E>>>()?,
        byte_provision,
        documents,
    })
}

#[implements("FR-862-AC-1")]
fn evaluation_bounds(value: &Value) -> Result<filament_exact::ValueLimits, RequestDefect> {
    let mut limits = fsl_replay_base::limits::default_value_limits();
    for (setting_name, bound) in object(value, "/evaluation_bounds")? {
        let pointer = format!("/evaluation_bounds/{setting_name}");
        let setting = fsl_foundation::Setting::from_name(setting_name)
            .filter(|setting| fsl_foundation::VALUE_SETTINGS.contains(setting))
            .ok_or_else(|| RequestDefect::new(&pointer, "unknown evaluation bound"))?;
        let bound = unsigned(bound, &pointer)?;
        *fsl_foundation::value_limit_field(&mut limits, setting)
            .expect("the setting is a value bound") = bound;
    }
    Ok(limits)
}

#[ix_trace_rs::string_edge]
#[implements("FR-071-AC-33", "FSpec-FR-336-AC-7", "FR-862-AC-9")]
fn decode_target_wire<E>(
    value: &Value,
    graph: &fsl_replay::WireGraph,
    read: &LeafRead<'_>,
) -> Result<(RequestTargetWire, bool), ReplayRequestReadError<E>> {
    let target = &value["replay_target"];
    let members = &target["members"];
    let target_wire = RequestTargetWire {
        members: fsl_replay::ReplayTargetMembers {
            function: members
                .get("function")
                .map(|value| name(value, "/replay_target/members/function", read))
                .transpose()?,
            function_owner: members
                .get("function_owner")
                .map(|value| -> Result<_, ReplayRequestReadError<E>> {
                    fsl_replay::LibraryName::new(text(
                        value,
                        "/replay_target/members/function_owner",
                    )?)
                    .map_err(|_| {
                        ReplayRequestReadError::Request(RequestDefect::new(
                            "/replay_target/members/function_owner",
                            "invalid library identity",
                        ))
                    })
                })
                .transpose()?,
            frame_operation: members
                .get("frame_operation")
                .map(|value| -> Result<_, ReplayRequestReadError<E>> {
                    Ok(fsl_replay::FrameOperation {
                        object: name(
                            &value["object"],
                            "/replay_target/members/frame_operation/object",
                            read,
                        )?,
                        operation: crate::bounded::identifier(
                            text(
                                &value["operation"],
                                "/replay_target/members/frame_operation/operation",
                            )?
                            .to_owned(),
                            &read.bounds,
                            &read.storage,
                        )
                        .map_err(|stop| {
                            RequestDefect::stopped(
                                "/replay_target/members/frame_operation/operation",
                                stop,
                            )
                        })?,
                    })
                })
                .transpose()?,
            state_clause: members
                .get("state_clause")
                .map(|value| name(value, "/replay_target/members/state_clause", read))
                .transpose()?,
        },
        arguments: target["arguments"]
            .as_bool()
            .ok_or_else(|| RequestDefect::new("/replay_target/arguments", "expected a Boolean"))?,
        occurrence_key: optional(&target["occurrence_key"], |value| -> Result<_, ReplayRequestReadError<E>> {
            let role = fsl_replay::Role::construct(
                text(&value["role"], "/replay_target/occurrence_key/role")?.to_owned(),
                read.bounds,
                read.storage,
            )
            .map_err(ReplayRequestReadError::Stopped)?;
            let origin = fsl_replay::Origin::construct(
                role,
                unsigned(&value["ordinal"], "/replay_target/occurrence_key/ordinal")?,
                read.bounds,
                read.storage,
            )
            .map_err(ReplayRequestReadError::Stopped)?;
            Ok(fsl_replay::OccurrenceKey::new(
                node(
                    &value["node_id"],
                    "/replay_target/occurrence_key/node_id",
                    graph,
                    read,
                )?,
                origin,
            ))
        })?,
        over: optional(&target["over"], |value| -> Result<_, ReplayRequestReadError<E>> {
            Ok(fsl_replay::ReplayOverBinding {
                population: fsl_semantics::model::key::PopulationKey::decode(
                    text(&value["population"], "/replay_target/over/population")?.to_owned(),
                ),
                key: text(&value["key"], "/replay_target/over/key")?.to_owned(),
            })
        })?,
    };
    let function_target = target_wire.members.function.is_some();
    Ok((target_wire, function_target))
}

/// Decode corpus domain/bound tags directly into native DomainKey, DomainKind
/// and FiniteBound; their owner constructors decide validity.
#[ix_trace_rs::string_edge]
fn declared_domain(
    value: &Value,
    pointer: &str,
    graph: &fsl_replay::WireGraph,
) -> Result<DeclaredDomain, RequestDefect> {
    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        &cancel,
    );
    let context = fsl_replay_spine::route::route_exec(&bounds);
    declared_domain_with(
        value,
        pointer,
        graph,
        &LeafRead {
            limits: ReplayLimits::default(),
            bounds: context.bounds(),
            storage: context.storage().budget(),
        },
    )
    .map_err(|error| error.request(pointer))
}

#[implements("FR-862-AC-12", "FR-862-AC-15")]
fn declared_domain_with(
    value: &Value,
    pointer: &str,
    graph: &fsl_replay::WireGraph,
    read: &LeafRead,
) -> Result<DeclaredDomain, LeafFailure> {
    read.poll()?;
    let key = &value["domain"];
    let integer32 = |value, pointer: &str| {
        u32::try_from(unsigned(value, pointer)?)
            .map_err(|_| RequestDefect::new(pointer, "value outside u32"))
    };
    let domain = match text(&key["kind"], pointer)? {
        "node" => DomainKey::Node {
            node: node(&key["node"], pointer, graph, read)?,
            path: array(&key["path"], pointer)?
                .iter()
                .enumerate()
                .map(|(index, value)| {
                    read.poll()?;
                    Ok(integer32(value, &format!("{pointer}/domain/path/{index}"))?)
                })
                .collect::<Result<_, LeafFailure>>()?,
        },
        "population" => DomainKey::Population {
            member_type: node(&key["member_type"], pointer, graph, read)?,
            ordinal: integer32(&key["ordinal"], pointer)?,
        },
        _ => return Err(RequestDefect::new(pointer, "unknown domain key").into()),
    };
    let kind = optional(&value["kind"], |kind| {
        DomainKind::from_wire(&text(&kind["kind"], pointer)?.replace('_', "-"))
            .ok_or_else(|| RequestDefect::new(pointer, "unknown domain kind"))
    })?;
    let bound = &value["bound"];
    let bound = match text(&bound["kind"], pointer)? {
        "cardinality" => FiniteBound::cardinality(unsigned(&bound["maximum"], pointer)?),
        "depth" => FiniteBound::depth(unsigned(&bound["maximum"], pointer)?)
            .map_err(|error| RequestDefect::new(pointer, error.to_string()))?,
        "integer_range" => FiniteBound::integer_range(
            integer(&bound["lower"], pointer, read)?,
            integer(&bound["upper"], pointer, read)?,
            &read.bounds,
            &read.storage,
        )
        .map_err(|error| RequestDefect::new(pointer, error.to_string()))?,
        "variants" => FiniteBound::variants(
            array(&bound["members"], pointer)?
                .iter()
                .enumerate()
                .map(|(index, member)| {
                    read.poll()?;
                    Ok(text(member, &format!("{pointer}/bound/members/{index}"))?.to_owned())
                })
                .collect::<Result<Vec<_>, LeafFailure>>()?,
        )
        .map_err(|error| RequestDefect::new(pointer, error.to_string()))?,
        _ => return Err(RequestDefect::new(pointer, "unknown finite bound").into()),
    };
    ProofBound::new(domain, kind, bound)
        .map(DeclaredDomain::new)
        .map_err(|error| RequestDefect::new(pointer, error.to_string()).into())
}

fn integer(value: &Value, pointer: &str, read: &LeafRead) -> Result<Integer, RequestDefect> {
    crate::bounded::integer(text(value, pointer)?, &read.bounds, &read.storage)
        .map_err(|stop| RequestDefect::stopped(pointer, stop))?
        .ok_or_else(|| RequestDefect::new(pointer, "expected a canonical integer"))
}

fn leaf_integer(value: &Value, pointer: &str, read: &LeafRead<'_>) -> Result<Integer, LeafFailure> {
    crate::bounded::integer(text(value, pointer)?, read.bounds, read.storage)
        .map_err(LeafFailure::Stopped)?
        .ok_or_else(|| RequestDefect::new(pointer, "expected a canonical integer").into())
}

/// Transient corpus grammar tag. It carries no semantic value or identity;
/// the owner codec admits the completed native wire after iterative assembly.
#[derive(Clone, Copy, Eq, PartialEq)]
enum WitnessForm {
    Boolean,
    Integer,
    ExactInteger,
    Enum,
    Text,
    String,
    Uuid,
    Timestamp,
    Rational,
    Decimal,
    Float32,
    Float64,
    Reference,
    Quantity,
    Option,
    Record,
    Tuple,
    Union,
    Collection(filament_exact::CollectionKind),
}

/// Read the corpus witness discriminator once. Subsequent traversal and
/// encoding use this typed parser state, then the native owner codec.
#[ix_trace_rs::string_edge]
fn witness_form(value: &Value, pointer: &str) -> Result<WitnessForm, RequestDefect> {
    use filament_exact::CollectionKind;
    Ok(match text(&value["kind"], pointer)? {
        "boolean" => WitnessForm::Boolean,
        "integer" => WitnessForm::Integer,
        "exact_integer" => WitnessForm::ExactInteger,
        "enum" => WitnessForm::Enum,
        "text" => WitnessForm::Text,
        "string" => WitnessForm::String,
        "uuid" => WitnessForm::Uuid,
        "timestamp" => WitnessForm::Timestamp,
        "rational" => WitnessForm::Rational,
        "decimal" => WitnessForm::Decimal,
        "float32" => WitnessForm::Float32,
        "float64" => WitnessForm::Float64,
        "reference" => WitnessForm::Reference,
        "quantity" => WitnessForm::Quantity,
        "option" => WitnessForm::Option,
        "record" => WitnessForm::Record,
        "tuple" => WitnessForm::Tuple,
        "union" => WitnessForm::Union,
        "sequence" => WitnessForm::Collection(CollectionKind::Sequence),
        "ordered_set" => WitnessForm::Collection(CollectionKind::OrderedSet),
        "set" => WitnessForm::Collection(CollectionKind::Set),
        "bag" => WitnessForm::Collection(CollectionKind::Bag),
        _ => return Err(RequestDefect::new(pointer, "unknown witness value").into()),
    })
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum SlotForm {
    Present,
    Absent,
    Null,
}

/// Read a record slot's corpus tag once, retaining it until its child has
/// converted; semantic presence still belongs to the native witness reader.
#[ix_trace_rs::string_edge]
fn slot_form(value: &Value, pointer: &str) -> Result<SlotForm, RequestDefect> {
    Ok(match text(&value["kind"], pointer)? {
        "present" => SlotForm::Present,
        "absent" => SlotForm::Absent,
        "null" => SlotForm::Null,
        _ => return Err(RequestDefect::new(pointer, "unknown slot")),
    })
}

#[cfg(test)]
fn witness(
    value: &Value,
    pointer: &str,
    graph: &fsl_replay::WireGraph,
) -> Result<WitnessValue, RequestDefect> {
    let raw =
        Deep::text_of(value).map_err(|error| RequestDefect::new(pointer, error.to_string()))?;
    read_corpus_witness_value(
        &raw,
        pointer,
        graph,
        ReplayLimits::default(),
        &Cancel::new(),
    )
    .map_err(|error| match error {
        ReplayLeafReadError::Request { defect, .. } => defect,
        ReplayLeafReadError::Bound { bound, .. } => RequestDefect::new(pointer, bound.to_string()),
        ReplayLeafReadError::Stopped { stop, .. } => RequestDefect::stopped(pointer, stop),
    })
}

#[implements("FR-862-AC-11", "FR-862-AC-12", "FR-862-AC-14")]
fn witness_with(
    value: &Value,
    pointer: &str,
    graph: &fsl_replay::WireGraph,
    read: &LeafRead,
) -> Result<WitnessValue, LeafFailure> {
    read.poll()?;
    let form = witness_form(value, pointer)?;
    match form {
        WitnessForm::Boolean => {
            Ok(WitnessValue::Boolean(value["value"].as_bool().ok_or_else(
                || RequestDefect::new(pointer, "expected a Boolean"),
            )?))
        }
        WitnessForm::Integer => Ok(WitnessValue::Integer(
            text(&value["decimal"], pointer)?
                .parse()
                .map_err(|_| RequestDefect::new(pointer, "integer outside i128"))?,
        )),
        WitnessForm::ExactInteger => Ok(WitnessValue::ExactInteger(leaf_integer(
            &value["decimal"],
            pointer,
            read,
        )?)),
        _ => {
            let (typed, locations) = witness_json(value, pointer, graph, form, read)?;
            let bytes = filament_canonical::to_vec(
                &*typed,
                filament_canonical::Limits::new(read.limits.input_bytes),
            )
            .map_err(|error| match error {
                filament_canonical::Error::Limit(limit) => LeafFailure::Bound(BoundExceeded {
                    bound: read.limits.input_bytes,
                    actual: u128::from(limit.required),
                }),
                other => LeafFailure::Request(RequestDefect::new(pointer, other.to_string())),
            })?;
            read.poll()?;
            WitnessValue::from_wire_bytes_bounded(
                &bytes,
                read.limits,
                &read.bounds,
                &read.storage,
            )
            .map_err(
                |error| match error {
                    fsl_replay::BoundedWitnessReadError::Bound(bound) => LeafFailure::Bound(bound),
                    fsl_replay::BoundedWitnessReadError::Stopped(stop) => {
                        LeafFailure::Stopped(stop)
                    }
                    fsl_replay::BoundedWitnessReadError::Value(error) => {
                        LeafFailure::Request(RequestDefect::new(pointer, format!("{error:?}")))
                    }
                    fsl_replay::BoundedWitnessReadError::LocatedValue {
                        fault,
                        visit,
                        record_field_name,
                    } => {
                        let mut location = locations.pointer(pointer, visit);
                        if let Some(index) = record_field_name {
                            location.push_str(&format!("/fields/{index}/name"));
                        }
                        LeafFailure::Request(RequestDefect::new(location, format!("{fault:?}")))
                    }
                    fsl_replay::BoundedWitnessReadError::Stopped(stop) => {
                        LeafFailure::Stopped(stop)
                    }
                },
            )
        }
    }
}

fn node_text(
    value: &Value,
    pointer: &str,
    graph: &fsl_replay::WireGraph,
    read: &LeafRead<'_>,
) -> Result<String, LeafFailure> {
    let key = node(value, pointer, graph, read)?;
    fsl_foundation::node_wire::node_key_to_text(&key, &read.bounds, &read.storage)
        .map(|text| text.as_str().to_owned())
        .map_err(LeafFailure::Stopped)
}

/// An object of `members`. Each is owned until it is inside, so a refusal
/// while building the others releases it without recursing.
fn wire_object<const N: usize>(members: [(&str, Deep); N]) -> Deep {
    Deep::new(Value::Object(
        members
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value.into_inner()))
            .collect(),
    ))
}

fn wire_array(items: impl IntoIterator<Item = Deep>) -> Deep {
    Deep::new(Value::Array(
        items.into_iter().map(Deep::into_inner).collect(),
    ))
}

fn wire_string(text: impl Into<String>) -> Deep {
    Deep::new(Value::String(text.into()))
}

struct WitnessLocations {
    paths: Vec<(usize, String)>,
    visits: Vec<usize>,
}

impl WitnessLocations {
    #[implements("FR-862-AC-13")]
    fn pointer(&self, root: &str, visit: usize) -> String {
        let mut node = self.visits[visit];
        let mut suffixes = Vec::new();
        while node != 0 {
            let (parent, suffix) = &self.paths[node];
            suffixes.push(suffix.as_str());
            node = *parent;
        }
        let mut pointer = root.to_owned();
        for suffix in suffixes.into_iter().rev() {
            pointer.push('/');
            pointer.push_str(suffix);
        }
        pointer
    }
}

#[implements("FR-862-AC-12", "FR-862-AC-13", "FR-862-AC-14")]
fn witness_json(
    value: &Value,
    pointer: &str,
    graph: &fsl_replay::WireGraph,
    form: WitnessForm,
    read: &LeafRead,
) -> Result<(Deep, WitnessLocations), LeafFailure> {
    enum Task<'a> {
        Restore(usize, usize),
        Read(&'a Value, String),
        Parsed(&'a Value, WitnessForm),
        Finish(&'a Value, usize, Option<String>, WitnessForm, Vec<SlotForm>),
    }
    let mut path = pointer.to_owned();
    let mut locations = WitnessLocations {
        paths: vec![(0, String::new())],
        visits: Vec::new(),
    };
    let mut current_path = 0;
    let mut tasks = vec![Task::Parsed(value, form)];
    let mut values = Vec::<Deep>::new();
    while let Some(task) = tasks.pop() {
        read.poll()?;
        match task {
            Task::Restore(length, parent) => {
                path.truncate(length);
                current_path = parent;
            }
            Task::Read(value, suffix) => {
                let length = path.len();
                path.push('/');
                path.push_str(&suffix);
                let form = witness_form(value, &path)?;
                tasks.push(Task::Restore(length, current_path));
                locations.paths.push((current_path, suffix));
                current_path = locations.paths.len() - 1;
                tasks.push(Task::Parsed(value, form));
                continue;
            }
            Task::Parsed(value, form) => {
                // Quantity is flattened into its magnitude by the original
                // native wire adapter; it adds no native visit of its own.
                if !matches!(form, WitnessForm::Quantity) {
                    locations.visits.push(current_path);
                }
                let pointer = path.as_str();
                let mut slots = Vec::new();
                // Tuple/union identity was read before their components by
                // the owner adapter. Preserve that refusal order while
                // moving the recursive walk onto the explicit stack.
                let declaration = if matches!(form, WitnessForm::Tuple | WitnessForm::Union) {
                    Some(node_text(
                        &value["declaration"],
                        &format!("{pointer}/declaration"),
                        graph,
                        read,
                    )?)
                } else {
                    None
                };
                let children = match form {
                    WitnessForm::Quantity => {
                        vec![(&value["magnitude"], "magnitude".to_owned())]
                    }
                    WitnessForm::Option => {
                        if value["value"].is_null() {
                            Vec::new()
                        } else {
                            vec![(&value["value"], "value".to_owned())]
                        }
                    }
                    WitnessForm::Record => {
                        let mut children = Vec::new();
                        for (index, field) in array(&value["fields"], pointer)?.iter().enumerate() {
                            read.poll()?;
                            let slot = &field["slot"];
                            let form = slot_form(slot, &format!("{pointer}/fields/{index}/slot"))?;
                            if form == SlotForm::Present {
                                children
                                    .push((&slot["value"], format!("fields/{index}/slot/value")));
                            }
                            slots.push(form);
                        }
                        children
                    }
                    WitnessForm::Tuple | WitnessForm::Union => {
                        array(&value["components"], pointer)?
                            .iter()
                            .enumerate()
                            .map(|(index, value)| (value, format!("components/{index}")))
                            .collect()
                    }
                    WitnessForm::Collection(_) => array(&value["elements"], pointer)?
                        .iter()
                        .enumerate()
                        .map(|(index, value)| (value, format!("elements/{index}")))
                        .collect(),
                    _ => {
                        values.push(witness_leaf(value, pointer, graph, form, read)?);
                        continue;
                    }
                };
                tasks.push(Task::Finish(
                    value,
                    children.len(),
                    declaration,
                    form,
                    slots,
                ));
                tasks.extend(
                    children
                        .into_iter()
                        .rev()
                        .map(|(value, path)| Task::Read(value, path)),
                );
            }
            Task::Finish(value, count, declaration, form, slots) => {
                let pointer = path.as_str();
                let start = values
                    .len()
                    .checked_sub(count)
                    .ok_or_else(|| RequestDefect::new(pointer, "missing witness children"))?;
                let mut children = values.split_off(start).into_iter();
                let next = |children: &mut std::vec::IntoIter<Deep>| {
                    children
                        .next()
                        .ok_or_else(|| RequestDefect::new(pointer, "missing witness child"))
                };
                let converted = match form {
                    WitnessForm::Quantity => {
                        let mut magnitude = next(&mut children)?;
                        let unit = format!(
                            "{{\"declared\":{}}}",
                            node_text(&value["unit"], &format!("{pointer}/unit"), graph, read)?
                        );
                        magnitude
                            .as_object_mut()
                            .ok_or_else(|| RequestDefect::new(pointer, "invalid magnitude"))?
                            .insert("unit".to_owned(), Value::String(unit));
                        magnitude
                    }
                    WitnessForm::Option => wire_object([
                        ("type", wire_string("option")),
                        (
                            "value",
                            if count == 0 {
                                Deep::new(Value::Null)
                            } else {
                                next(&mut children)?
                            },
                        ),
                    ]),
                    WitnessForm::Record => {
                        let name = node_text(
                            &value["declaration"],
                            &format!("{pointer}/declaration"),
                            graph,
                            read,
                        )?;
                        let mut fields = Vec::new();
                        for (field, slot) in array(&value["fields"], pointer)?.iter().zip(slots) {
                            let converted = match slot {
                                SlotForm::Present => next(&mut children)?,
                                SlotForm::Absent => Deep::new(Value::Null),
                                SlotForm::Null => Deep::new(json!({"type":"null"})),
                            };
                            fields.push(wire_object([
                                ("name", Deep::copy(&field["name"])),
                                ("value", converted),
                            ]));
                        }
                        wire_object([
                            ("type", wire_string("record")),
                            ("name", wire_string(name)),
                            ("fields", wire_array(fields)),
                        ])
                    }
                    WitnessForm::Tuple => wire_object([
                        ("type", wire_string("tuple")),
                        (
                            "name",
                            wire_string(declaration.ok_or_else(|| {
                                RequestDefect::new(pointer, "missing witness declaration")
                            })?),
                        ),
                        ("components", wire_array(children)),
                    ]),
                    WitnessForm::Union => wire_object([
                        ("type", wire_string("union")),
                        (
                            "name",
                            wire_string(declaration.ok_or_else(|| {
                                RequestDefect::new(pointer, "missing witness declaration")
                            })?),
                        ),
                        ("member", Deep::copy(&value["member"])),
                        ("components", wire_array(children)),
                    ]),
                    WitnessForm::Collection(kind) => wire_object([
                        (
                            "type",
                            wire_string(match kind {
                                filament_exact::CollectionKind::Sequence => "sequence",
                                filament_exact::CollectionKind::OrderedSet => "ordered-set",
                                filament_exact::CollectionKind::Set => "set",
                                filament_exact::CollectionKind::Bag => "bag",
                            }),
                        ),
                        ("elements", wire_array(children)),
                    ]),
                    _ => {
                        return Err(
                            RequestDefect::new(pointer, "unknown composite witness value").into(),
                        )
                    }
                };
                values.push(converted);
            }
        }
    }
    values
        .pop()
        .map(|value| (value, locations))
        .ok_or_else(|| RequestDefect::new(pointer, "missing witness value").into())
}

#[implements("FR-862-AC-14")]
fn witness_leaf(
    value: &Value,
    pointer: &str,
    graph: &fsl_replay::WireGraph,
    form: WitnessForm,
    read: &LeafRead<'_>,
) -> Result<Deep, LeafFailure> {
    // A request member is copied as it stands for the owner codec to judge,
    // whatever tree it holds, so the copy does not recurse (ADR-030 D-1).
    let copy = |name: &str| Deep::copy(&value[name]);
    let tag = |name: &'static str| ("type", wire_string(name));
    Ok(match form {
        WitnessForm::Boolean => wire_object([tag("boolean"), ("value", copy("value"))]),
        WitnessForm::Integer | WitnessForm::ExactInteger => {
            wire_object([tag("integer"), ("value", copy("decimal"))])
        }
        WitnessForm::Enum => wire_object([
            tag("enum"),
            (
                "name",
                wire_string(node_text(&value["declaration"], pointer, graph, read)?),
            ),
            ("member", copy("member")),
        ]),
        WitnessForm::Text => wire_object([tag("text"), ("value", copy("value"))]),
        WitnessForm::String => {
            wire_object([("kind", wire_string("string")), ("text", copy("value"))])
        }
        WitnessForm::Uuid => wire_object([("kind", wire_string("uuid")), ("text", copy("value"))]),
        WitnessForm::Timestamp => wire_object([
            ("kind", wire_string("timestamp")),
            ("nanoseconds", copy("decimal")),
        ]),
        WitnessForm::Rational => wire_object([
            tag("rational"),
            ("numerator", copy("numerator")),
            ("denominator", copy("denominator")),
        ]),
        WitnessForm::Decimal => wire_object([
            tag("decimal"),
            ("coefficient", copy("coefficient")),
            ("scale", copy("scale")),
        ]),
        WitnessForm::Float32 => {
            let bits = u32::try_from(unsigned(&value["bits"], pointer)?)
                .map_err(|_| RequestDefect::new(pointer, "float bits outside u32"))?;
            wire_object([tag("float32"), ("bits", wire_string(format!("{bits:08x}")))])
        }
        WitnessForm::Float64 => {
            let bits = unsigned(&value["bits"], pointer)?;
            wire_object([
                tag("float64"),
                ("bits", wire_string(format!("{bits:016x}"))),
            ])
        }
        WitnessForm::Reference => {
            let type_node = node(&value["object_type"], pointer, graph, read)?;
            let path = Deep::new(
                fsl_foundation::node_wire::node_key_to_json(&type_node, read.bounds, read.storage)
                    .map_err(LeafFailure::Stopped)?,
            );
            let original = path["path"]
                .as_array()
                .and_then(|path| path.last())
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    RequestDefect::new(pointer, "reference type is not a declared type")
                })?;
            let universe = node_text(&value["universe"], pointer, graph, read)?;
            let object_type =
                serde_json::to_string(&json!([{"package":type_node.package(),"node":original}]))
                    .map_err(|error| RequestDefect::new(pointer, error.to_string()))?;
            wire_object([
                tag("reference"),
                ("universe", wire_string(universe)),
                ("object_type", wire_string(object_type)),
                ("identity", copy("identity")),
            ])
        }
        _ => return Err(RequestDefect::new(pointer, "unknown witness value").into()),
    })
}

#[cfg(test)]
mod tests {
    use super::{admit_stage_limit, closed_members, evaluation_bounds, invocation_ref, MEMBERS};
    use ix_trace_rs::trace;

    fn exact_integer_text(value: &filament_exact::Integer) -> String {
        let cancel = filament_exact::Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let exec = fsl_replay_spine::route::route_exec(&bounds);
        crate::bounded::integer_text(value, exec.bounds(), exec.storage().budget())
            .expect("fixture integer fits the route defaults")
            .as_str()
            .to_owned()
    }

    /// FR-862-AC-1: every missing member is named at once, the pointer
    /// naming the first.
    #[test]
    fn every_missing_member_is_named_at_once() {
        let present = MEMBERS[1..MEMBERS.len() - 1].iter().copied();
        let defect = closed_members(present).unwrap_err();
        assert_eq!(
            defect.to_string(),
            "missing members /profile_selections, /byte_provision at \"/profile_selections\""
        );
        assert!(closed_members(MEMBERS.iter().copied()).is_ok());
    }

    #[trace("FR-862-AC-1")]
    #[test]
    fn evaluation_bounds_are_captured_from_the_request() {
        use fsl_foundation::{value_limit_field, Setting};
        use serde_json::json;

        let mut limits = evaluation_bounds(&json!({
            "value.integer_bits": "37",
            "value.text_scalars": "41"
        }))
        .expect("the authored evaluation bounds are valid");
        assert_eq!(
            *value_limit_field(&mut limits, Setting::ValueIntegerBits)
                .expect("integer bits are a value setting"),
            37
        );
        assert_eq!(
            *value_limit_field(&mut limits, Setting::ValueTextScalars)
                .expect("text scalars are a value setting"),
            41
        );
        assert!(evaluation_bounds(&json!({"search.max_states": 2})).is_err());
    }

    /// FSpec FR-323-AC-8 (negative): the owner storage settings and the
    /// projected-node admission are no replay `stage_limits` entry.
    #[trace("FSpec-FR-323-AC-8", "FR-255-AC-24")]
    #[test]
    fn storage_and_projection_settings_are_no_replay_stage_limit() {
        for name in super::REFUSED_STAGE_LIMITS {
            let pointer = format!("/stage_limits/{name}");
            let defect = admit_stage_limit(name, 1, &pointer).unwrap_err();
            assert_eq!(defect.pointer(), pointer);
        }
        assert!(admit_stage_limit("s1.tokens", 1, "/stage_limits/s1.tokens").is_ok());
    }

    #[trace("FR-071-AC-33")]
    #[test]
    fn invocation_reference_requires_exact_nonempty_labels() {
        use serde_json::json;

        let reference = json!({
            "authority": "source",
            "identity": "ix://source/invocation",
            "revision_namespace": "commits",
            "revision": "abc123",
        });
        assert!(invocation_ref(&reference, "/replay/invocation").is_ok());

        let missing = json!({
            "authority": "source",
            "identity": "ix://source/invocation",
            "revision_namespace": "commits",
        });
        let defect = invocation_ref(&missing, "/replay/invocation").unwrap_err();
        assert_eq!(defect.pointer(), "/replay/invocation");

        let empty = json!({
            "authority": "source",
            "identity": "ix://source/invocation",
            "revision_namespace": "commits",
            "revision": "",
        });
        let defect = invocation_ref(&empty, "/replay/invocation").unwrap_err();
        assert_eq!(defect.pointer(), "/replay/invocation/revision");

        let extra = json!({
            "authority": "source",
            "identity": "ix://source/invocation",
            "revision_namespace": "commits",
            "revision": "abc123",
            "snapshot": "latest",
        });
        let defect = invocation_ref(&extra, "/replay/invocation").unwrap_err();
        assert_eq!(defect.pointer(), "/replay/invocation");
    }

    #[trace("TC-1325", "FR-350-AC-11")]
    #[trace("FR-862-AC-13", "FR-862-AC-14")]
    #[test]
    fn typed_wire_states_retain_slots_collections_and_declaration_refusal_order() {
        use fsl_replay::{WitnessSlot, WitnessValue};
        use serde_json::json;
        // A structural codec fixture, not a claim about a checked declaration.
        // The executor still owns declaration-kind and value-type admission.
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let key = filament_exact::NodeKey::construct(
            "fixture".to_owned(),
            vec![filament_exact::PathSegment::Text("shape".into())],
            0,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("a bounded fixture node key");
        let id = fsl_package_base::wire_id::structural_id(&key);
        let graph = fsl_replay::WireGraph::new([&id], fixture.bounds(), fixture.storage()).unwrap();
        let declaration = graph.wire_value(&key).unwrap();
        let record = json!({"kind":"record", "declaration":declaration, "fields":[
            {"name":"held", "slot":{"kind":"present", "value":{"kind":"boolean", "value":true}}},
            {"name":"omitted", "slot":{"kind":"absent"}},
            {"name":"nullish", "slot":{"kind":"null"}}
        ]});
        let native = super::witness(&record, "/value", &graph)
            .unwrap_or_else(|failure| panic!("{}", failure.message));
        let WitnessValue::Record {
            declaration: actual,
            fields,
        } = &native
        else {
            panic!("record form is retained")
        };
        assert_eq!(actual, &key);
        assert_eq!(
            fields
                .iter()
                .map(|field| field.name.as_str())
                .collect::<Vec<_>>(),
            ["held", "omitted", "nullish"]
        );
        assert!(matches!(
            fields[0].slot,
            WitnessSlot::Present(WitnessValue::Boolean(true))
        ));
        assert!(matches!(fields[1].slot, WitnessSlot::Absent));
        assert!(matches!(fields[2].slot, WitnessSlot::Null));
        for (tag, expected) in [
            (
                "sequence",
                WitnessValue::Sequence(vec![
                    WitnessValue::Boolean(false),
                    WitnessValue::Boolean(true),
                ]),
            ),
            (
                "ordered_set",
                WitnessValue::OrderedSet(vec![
                    WitnessValue::Boolean(false),
                    WitnessValue::Boolean(true),
                ]),
            ),
            (
                "set",
                WitnessValue::Set(vec![
                    WitnessValue::Boolean(false),
                    WitnessValue::Boolean(true),
                ]),
            ),
            (
                "bag",
                WitnessValue::Bag(vec![
                    WitnessValue::Boolean(false),
                    WitnessValue::Boolean(true),
                ]),
            ),
        ] {
            let value = json!({"kind":tag,"elements":[{"kind":"boolean","value":false},{"kind":"boolean","value":true}]});
            let actual = super::witness(&value, "/value", &graph)
                .unwrap_or_else(|failure| panic!("{}", failure.message));
            assert!(
                actual == expected,
                "the native collection form and order survive"
            );
        }
        let unknown_declaration = serde_json::Value::Null;
        for value in [
            json!({"kind":"tuple", "declaration":unknown_declaration, "components":[{"kind":"unknown"}]}),
            json!({"kind":"union", "declaration":unknown_declaration, "member":"Arm", "components":[{"kind":"unknown"}]}),
        ] {
            let refused = super::witness(&value, "/value", &graph).err().unwrap();
            assert_eq!(
                refused.message,
                "invalid type: null, expected a flat node ID object",
                "tuple and union declarations still refuse before child intake"
            );
        }
        let mut record = record;
        record["declaration"] = unknown_declaration;
        record["fields"][0]["slot"]["value"] = json!({"kind":"unknown"});
        let refused = super::witness(&record, "/value", &graph).err().unwrap();
        assert_eq!(
            refused.message, "unknown witness value",
            "record declaration remains after its children"
        );
    }

    #[trace("TC-1325", "FR-350-AC-11")]
    #[trace("FR-862-AC-14")]
    #[test]
    fn a_deep_corpus_witness_converts_and_releases_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let depth = 1_000;
                let mut bytes = br#"{"kind":"sequence","elements":["#.repeat(depth);
                bytes
                    .extend_from_slice(br#"{"kind":"exact_integer","decimal":"9007199254740993"}"#);
                bytes.extend_from_slice(&b"]}".repeat(depth));
                let value = fsl_foundation::unique_json::read(&bytes)
                    .expect("the byte-bounded witness reads past 128 levels");
                let fixture = fsl_replay_base::test_support::FixtureContext::new();
                let graph = fsl_replay::WireGraph::new([], fixture.bounds(), fixture.storage())
                    .expect("an unused, empty key lookup");
                let witness = super::witness(&value, "/source/assignments/0/value", &graph)
                    .unwrap_or_else(|_| panic!("the owner admits the complete typed witness"));
                let mut current = &witness;
                for _ in 0..depth {
                    let fsl_replay::WitnessValue::Sequence(elements) = current else {
                        panic!("every sequence layer is retained");
                    };
                    assert_eq!(elements.len(), 1);
                    current = &elements[0];
                }
                let fsl_replay::WitnessValue::ExactInteger(value) = current else {
                    panic!("the leaf remains an exact integer");
                };
                assert_eq!(exact_integer_text(value), "9007199254740993");
                // Both the corpus JSON guard and the native witness release
                // their complete deep trees on this same small stack.
                drop(witness);
            })
            .expect("spawn the bounded-stack qualification control")
            .join()
            .expect("deep witness conversion and release do not overflow");
    }
}
