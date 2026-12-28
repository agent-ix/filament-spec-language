// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-331 diagnostics: original native data, canonical endpoints and strict reading.

use ix_trace_rs::implements;

use filament_exact::{NodeKey, Origin};
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::{
    BudgetStop, DiagnosticBudget, DiagnosticCause, DiagnosticGrant, DiagnosticMeasurement,
    DiagnosticProjectionError as FoundationProjectionError, DiagnosticUsage,
    DiagnosticWarningStream, DiagnosticWireError,
};
use fsl_foundation::diagnostic::LoadBufferingWarning;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::sync::Arc;

use super::TransitionIdentity;
use crate::shared_wire::WireLocus;
use fsl_foundation::{Code, RequestIndex};

/// The kernel's FR-100 kebab-case spelling of an undefined reason.
#[doc(hidden)]
pub fn kernel_undefined_reason(reason: filament_exact::Undefined) -> &'static str {
    use filament_exact::Undefined;
    match reason {
        Undefined::DivisionByZero => "division-by-zero",
        Undefined::IeeeNotFinite => "ieee-not-finite",
        Undefined::EmptyReduction => "empty-reduction",
        Undefined::NoneValue => "none-value",
        Undefined::NoElement => "no-element",
        Undefined::SumOutOfDomain => "sum-out-of-domain",
        Undefined::MalformedNumber { .. } => "malformed-number",
    }
}

/// The canonical reason spelling for an undefined value.
pub fn undefined_reason(cause: &fsl_eval::temporal::UndefinedCause) -> &'static str {
    use fsl_eval::temporal::UndefinedCause;
    match cause {
        UndefinedCause::Kernel(reason) => kernel_undefined_reason(reason.clone()),
        UndefinedCause::Family(record) => record.reason.as_str(),
        UndefinedCause::InsufficientData(_) => "insufficient-data",
    }
}

/// The required native diagnostic detail of `malformed-number`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct MalformedNumberDetail {
    /// Zero-based scalar index in the spelling the scanner reached.
    pub scalar_index: fsl_foundation::scalar_wire::U64String,
}

impl<'de> Deserialize<'de> for MalformedNumberDetail {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Detail {
            scalar_index: fsl_foundation::scalar_wire::U64String,
        }
        let detail: Detail = fsl_foundation::serde_object::from_object(decoder)?;
        Ok(Self {
            scalar_index: detail.scalar_index,
        })
    }
}

impl MalformedNumberDetail {
    /// Project the exact kernel payload if this reason requires one.
    pub const fn from_kernel(reason: &filament_exact::Undefined) -> Option<Self> {
        match reason {
            filament_exact::Undefined::MalformedNumber { scalar_index } => Some(Self {
                scalar_index: fsl_foundation::scalar_wire::U64String(*scalar_index),
            }),
            _ => None,
        }
    }

    /// Project a native evaluation cause without replacing its reason.
    pub const fn from_cause(cause: &fsl_eval::temporal::UndefinedCause) -> Option<Self> {
        match cause {
            fsl_eval::temporal::UndefinedCause::Kernel(reason) => Self::from_kernel(reason),
            _ => None,
        }
    }
}

/// Read an undefined reason together with its typed native diagnostic detail.
pub fn read_undefined_with_detail(
    reason: &str,
    detail: Option<MalformedNumberDetail>,
) -> Option<fsl_eval::temporal::UndefinedCause> {
    match (reason, detail) {
        ("malformed-number", Some(detail)) => Some(fsl_eval::temporal::UndefinedCause::Kernel(
            filament_exact::Undefined::MalformedNumber {
                scalar_index: detail.scalar_index.0,
            },
        )),
        (_, None) => read_undefined_reason(reason),
        (_, Some(_)) => None,
    }
}

/// Compare the cause information kept by a native undefined envelope.
pub fn same_undefined_diagnostic(
    left: &fsl_eval::temporal::UndefinedCause,
    right: &fsl_eval::temporal::UndefinedCause,
) -> bool {
    undefined_reason(left) == undefined_reason(right)
        && MalformedNumberDetail::from_cause(left) == MalformedNumberDetail::from_cause(right)
}

/// Decode the reason-only kernel or family representation. Temporal window
/// failures carry additional counts and are read by the temporal codec.
#[doc(hidden)]
#[implements("FR-072-AC-8")]
pub fn read_undefined_reason(reason: &str) -> Option<fsl_eval::temporal::UndefinedCause> {
    use filament_exact::Undefined;
    use filament_semantic_value::catalog::{UndefinedReason, UndefinedRecord};
    use fsl_eval::temporal::UndefinedCause;
    let kernel = [
        Undefined::DivisionByZero,
        Undefined::IeeeNotFinite,
        Undefined::EmptyReduction,
        Undefined::NoneValue,
        Undefined::NoElement,
        Undefined::SumOutOfDomain,
    ];
    if let Some(found) = kernel
        .into_iter()
        .find(|item| kernel_undefined_reason(item.clone()) == reason)
    {
        return Some(UndefinedCause::Kernel(found));
    }
    [
        UndefinedReason::PreconditionFalse,
        UndefinedReason::AbsentKey,
        UndefinedReason::IncompleteClosure,
        UndefinedReason::OnlyNotOne,
    ]
    .into_iter()
    .find(|item| item.as_str() == reason)
    .map(|reason| {
        UndefinedCause::Family(UndefinedRecord {
            reason,
            fields: Default::default(),
        })
    })
}

pub use fsl_foundation::budget::{DiagnosticItemContext, DiagnosticReadContext};

/// Why a stream cannot be accepted against the caller's actual request context.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DiagnosticReadError {
    /// New streams need caller grant and route facts.
    #[error("diagnostic reading requires the caller's grant and route context")]
    ContextRequired,
    /// The exact pair is absent from the actual native owners' registries.
    #[error("native diagnostic pair {code}/{cause} is not registered")]
    UnknownNativeDiagnostic {
        /// The original code family.
        code: String,
        /// The original closed cause.
        cause: String,
    },
    /// A declared kernel diagnostic omitted one of its required string fields.
    #[error("native diagnostic payload {code}/{cause} is incomplete")]
    NativeDiagnosticPayload {
        /// The original code family.
        code: String,
        /// The original closed cause.
        cause: String,
    },
    /// A required route has no explicit diagnostic grant.
    #[error("applicable diagnostic route has no caller grant")]
    GrantRequired,
    /// A result-settled applicable item omitted its required stream.
    #[error("applicable item {0:?} omitted its diagnostic stream")]
    MissingStream(RequestIndex),
    /// A stream appears without a grant, on another route or beside a disposition.
    #[error("diagnostic stream is inapplicable to item {0:?}")]
    InapplicableStream(RequestIndex),
    /// The caller supplied no actual route fact for this item, or supplied two.
    #[error("diagnostic route context is absent or repeated for item {0:?}")]
    ItemContext(RequestIndex),
    /// A cumulative snapshot exceeds its actual grant.
    #[error("diagnostic usage exceeds the caller grant on item {0:?}")]
    UsageExceeded(RequestIndex),
    /// A snapshot goes backwards in the actual supplied settlement order.
    #[error("diagnostic usage decreased in settlement order on item {0:?}")]
    UsageDecreased(RequestIndex),
    /// Legacy pairs duplicate the pair producer's new stream.
    #[error("load-buffering pairs are duplicated outside the stream on item {0:?}")]
    DuplicatedPairs(RequestIndex),
}

#[implements("FSpec-FR-331-AC-81")]
#[doc(hidden)]
pub fn validate_diagnostic_context<'a>(
    context: &DiagnosticReadContext<'_>,
    mut record: impl FnMut(RequestIndex) -> Option<(Option<&'a RecordedDiagnosticStream>, bool)>,
) -> Result<(), DiagnosticReadError> {
    let mut previous: Option<DiagnosticUsage> = None;
    for (position, item) in context.items.iter().enumerate() {
        if context.items[..position]
            .iter()
            .any(|prior| prior.request_index == item.request_index)
        {
            return Err(DiagnosticReadError::ItemContext(item.request_index));
        }
        let (stream, legacy_pairs) = record(item.request_index)
            .ok_or(DiagnosticReadError::ItemContext(item.request_index))?;
        let required = item.applicable && !item.disposition_settled;
        if required && context.grant.is_none() {
            return Err(DiagnosticReadError::GrantRequired);
        }
        match (stream, required, context.grant) {
            (None, true, _) => return Err(DiagnosticReadError::MissingStream(item.request_index)),
            (Some(_), false, _) | (Some(_), _, None) => {
                return Err(DiagnosticReadError::InapplicableStream(item.request_index))
            }
            (Some(stream), true, Some(grant)) => {
                if legacy_pairs {
                    return Err(DiagnosticReadError::DuplicatedPairs(item.request_index));
                }
                if !stream.usage_within(grant) {
                    return Err(DiagnosticReadError::UsageExceeded(item.request_index));
                }
                let usage = stream.usage();
                if previous.is_some_and(|previous| usage.retained_bytes < previous.retained_bytes) {
                    return Err(DiagnosticReadError::UsageDecreased(item.request_index));
                }
                previous = Some(usage);
            }
            (None, false, _) => {}
        }
    }
    Ok(())
}

/// The shared leaf-owned cause with this format's actual source point.
pub type RecordedDiagnosticCause = DiagnosticCause<DiagnosticWhere>;

/// A source-point reservation or allocation failure, retaining the original stop.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DiagnosticProjectionError {
    /// The genuine role has no admitted FR-322 occurrence spelling.
    #[error("native occurrence role has no provider locus spelling")]
    OccurrenceRole,
    /// The actual diagnostic owner denied a required charge.
    #[error("diagnostic point stopped: {0:?}")]
    Budget(BudgetStop),
    /// The admitted point traversal could not allocate its storage.
    #[error("diagnostic point allocation failed for {requested} bytes")]
    Allocation {
        /// The requested traversal storage.
        requested: u64,
    },
    /// The original cause has no admitted representation without invented data.
    #[error(transparent)]
    Wire(#[from] DiagnosticWireError),
}

impl From<BudgetStop> for DiagnosticProjectionError {
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn from(stop: BudgetStop) -> Self {
        Self::Budget(stop)
    }
}

type NativeStream = DiagnosticWarningStream<ModelTransition, RecordedDiagnosticCause>;

/// The existing FR-331 evaluation-point envelope for an actual native occurrence.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DiagnosticWhere {
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    locus: WireLocus,
    #[serde(skip)]
    payload_bytes: Option<u128>,
}

impl DiagnosticWhere {
    /// Preserve the node and occurrence actually supplied by native evaluation.
    /// Charges the same diagnostic owner before traversal storage or role copying.
    ///
    /// # Errors
    /// Preserves the original charge denial or an admitted allocation failure.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    pub fn from_occurrence(
        point: &OccurrenceKey,
        owner: &DiagnosticBudget,
    ) -> Result<Self, DiagnosticProjectionError> {
        Self::encode_occurrence(point.node(), point.origin(), owner)
    }

    /// Encode the actual borrowed node and origin supplied by native preparation.
    ///
    /// # Errors
    /// Preserves the original charge denial or an admitted allocation failure.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    pub fn from_native_parts(
        node: &NodeKey,
        origin: &Origin,
        owner: &DiagnosticBudget,
    ) -> Result<Self, FoundationProjectionError> {
        Self::encode_occurrence(node, origin, owner).map_err(|error| match error {
            DiagnosticProjectionError::OccurrenceRole => FoundationProjectionError::OccurrenceRole,
            DiagnosticProjectionError::Budget(stop) => FoundationProjectionError::Budget(stop),
            DiagnosticProjectionError::Allocation { requested } => {
                FoundationProjectionError::Allocation { requested }
            }
            DiagnosticProjectionError::Wire(error) => FoundationProjectionError::Wire(error),
        })
    }

    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn encode_occurrence(
        node: &NodeKey,
        origin: &Origin,
        owner: &DiagnosticBudget,
    ) -> Result<Self, DiagnosticProjectionError> {
        if filament_contract_model::CheckedOccurrenceRole::from_wire(origin.role().as_str())
            .is_none()
        {
            return Err(DiagnosticProjectionError::OccurrenceRole);
        }
        struct Admission<'a> {
            owner: &'a DiagnosticBudget,
            stack: u64,
        }
        impl super::DiagnosticNodeAdmission for Admission<'_> {
            type Error = DiagnosticProjectionError;
            fn visit(&mut self) -> Result<(), Self::Error> {
                self.owner
                    .bounds()
                    .poll()
                    .map_err(|stop| DiagnosticProjectionError::Budget(BudgetStop::from(stop)))
            }
            fn reserve(&mut self, bytes: u64) -> Result<(), Self::Error> {
                self.owner.retain(bytes.saturating_sub(self.stack))?;
                self.stack = bytes;
                Ok(())
            }
            fn allocation(&mut self, requested: u64) -> Self::Error {
                DiagnosticProjectionError::Allocation { requested }
            }
        }
        let node_bytes = super::measure_diagnostic_node(node, &mut Admission { owner, stack: 0 })?;
        let role_bytes = u64::try_from(origin.role().as_str().len()).unwrap_or(u64::MAX);
        owner.retain(role_bytes)?;
        let payload_bytes = node_bytes
            .saturating_add(u128::from(role_bytes))
            .saturating_add(u128::try_from(std::mem::size_of::<WireLocus>()).unwrap_or(u128::MAX));
        Ok(Self {
            locus: WireLocus::of_parts(node, origin),
            payload_bytes: Some(payload_bytes),
        })
    }

    #[implements("FR-069-AC-4")]
    pub(crate) fn measure<E>(
        &self,
        node_bytes: &mut impl FnMut(&filament_exact::NodeKey) -> Result<u128, E>,
    ) -> Result<u128, E> {
        match self.payload_bytes {
            Some(bytes) => Ok(bytes),
            None => self.locus.diagnostic_payload_bytes(node_bytes),
        }
    }
}

/// FR-286: the typed refusal pairs produced by replay and its spine.
pub(crate) const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[
    fsl_foundation::diagnostic::CatalogCode::new("cancelled", "caller-cancelled"),
    fsl_foundation::diagnostic::CatalogCode::new("foreign_reference", "foreign-universe"),
    fsl_foundation::diagnostic::CatalogCode::new("ill_typed", "type-mismatch"),
    fsl_foundation::diagnostic::CatalogCode::new("integer_out_of_domain", "outside-domain"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "not-statistical"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "absent-key"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "wrong-role-mapping"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "missing-member"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "unknown-member"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "invalid-value"),
    fsl_foundation::diagnostic::CatalogCode::new("missing_declaration", "missing-name"),
    fsl_foundation::diagnostic::CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
    fsl_foundation::diagnostic::CatalogCode::new("resource_exhausted", "max-automaton-states"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "runtime_invariant",
        "established-invariant-broken",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("unsupported_construct", "not-yet-implemented"),
    fsl_foundation::diagnostic::CatalogCode::new("unsupported_construct", "expression-form"),
    fsl_foundation::diagnostic::CatalogCode::new("unsupported_projection", "not-markov"),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "input-bytes-exceeded"),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "output-bytes-exceeded"),
    fsl_foundation::diagnostic::CatalogCode::new("stage_limit_exceeded", "work-budget-exceeded"),
];

#[implements("FSpec-FR-331-AC-80")]
fn registered_native_pair(code: &str, cause: &str) -> bool {
    [
        fsl_foundation::CATALOG_PAIRS,
        fsl_semantics::CATALOG_PAIRS,
        fsl_eval::CATALOG_PAIRS,
        fsl_package_read::CATALOG_PAIRS,
        CATALOG_PAIRS,
    ]
    .into_iter()
    .flatten()
    .any(|pair| pair.code() == code && pair.cause() == cause)
        || kernel_diagnostic_pair(code, cause)
}

/// FR-096's kernel rows always carry a located record and these catalog
/// fields. Family causes without a row have no fields; their optional
/// location cannot be inferred from their code alone.
#[ix_trace_rs::string_edge]
fn kernel_fields(code: &str) -> Option<&'static [&'static str]> {
    match code {
        "cardinality_out_of_bound" => Some(&["collection", "bound", "count"]),
        "foreign_reference" => Some(&["required", "supplied"]),
        "inexact_decimal"
        | "inexact_conversion"
        | "decimal_out_of_domain"
        | "division_out_of_domain"
        | "modulo_out_of_domain"
        | "text_length_out_of_domain"
        | "integer_out_of_domain"
        | "rational_out_of_domain"
        | "ieee_rational_out_of_domain" => Some(&["expected"]),
        "ieee_not_exact" => Some(&["expected", "flags"]),
        "ieee_nan_payload_not_representable" => Some(&["expected", "actual"]),
        _ => None,
    }
}

#[ix_trace_rs::string_edge]
fn kernel_causes(code: &str) -> Option<&'static [&'static str]> {
    match code {
        "cardinality_out_of_bound" => Some(&["above-maximum", "below-minimum"]),
        "foreign_reference" => Some(&["foreign-universe"]),
        "inexact_decimal" => Some(&["nonzero-discarded-digit"]),
        "inexact_conversion" => Some(&["inexact-conversion"]),
        "division_out_of_domain" => Some(&["quotient-outside-domain", "remainder-outside-domain"]),
        "ieee_not_exact" => Some(&["rounding-required"]),
        "ieee_nan_payload_not_representable" => Some(&["payload-exceeds-target"]),
        "decimal_out_of_domain"
        | "modulo_out_of_domain"
        | "text_length_out_of_domain"
        | "integer_out_of_domain"
        | "rational_out_of_domain"
        | "ieee_rational_out_of_domain" => Some(&["outside-domain"]),
        _ => None,
    }
}

/// Reuse the native kernel diagnostic owner's closed cause rows.
#[implements("FSpec-FR-331-AC-80")]
#[doc(hidden)]
pub fn kernel_diagnostic_pair(code: &str, cause: &str) -> bool {
    kernel_causes(code).is_some_and(|causes| causes.contains(&cause))
}

/// Required catalog-owned kernel payload names, shared by both native readers.
#[implements("FSpec-FR-331-AC-80")]
#[doc(hidden)]
pub fn kernel_diagnostic_fields(code: &str) -> Option<&'static [&'static str]> {
    kernel_fields(code)
}

/// Classify a request output-owner denial with its existing native catalog pair.
///
/// Callers retain the original failure separately when the diagnostic needs
/// its work/output counters or requested amount.
#[must_use]
#[implements("FR-255-AC-68")]
pub fn output_admission_catalog(
    failure: &fsl_foundation::budget::OutputAdmissionFailure,
) -> (Code, &'static str) {
    use filament_semantic_value::catalog::CatalogCoded;
    let catalog = failure.catalog_code();
    let code = Code::from_code(catalog.code()).expect("output admission uses a foundation code");
    (code, catalog.cause())
}

/// The catalog code and cause of a stop record. A cancel or deadline keeps
/// its own code; every other stop names the bound kind. No stop is a verdict
/// or an invalid input.
#[must_use]
pub fn stop_record_catalog(
    record: &fsl_foundation::stop_record::StopRecord,
) -> (Code, &'static str) {
    use fsl_foundation::stop_record::StopCause;
    match record.cause {
        StopCause::Cancelled => (Code::Cancelled, "requested"),
        StopCause::Deadline => (Code::Cancelled, "deadline"),
        StopCause::StorageLimit => (Code::ResourceExhausted, record.cause.as_str()),
        StopCause::ValueLimit
        | StopCause::SearchLimit
        | StopCause::LiveFrames
        | StopCause::InputLimit => (Code::StageLimitExceeded, record.cause.as_str()),
    }
}

/// The catalog code and cause of a record carried in place of a kernel stop:
/// the pair [`kernel_stop_catalog`] gives that stop. A search or input record
/// has no kernel stop and takes its [`stop_record_catalog`] row.
#[must_use]
pub fn stop_catalog(record: &fsl_foundation::stop_record::StopRecord) -> (Code, &'static str) {
    use fsl_foundation::stop_record::StopCause;
    match record.cause {
        StopCause::Cancelled | StopCause::Deadline => (Code::Cancelled, "cancelled"),
        StopCause::ValueLimit | StopCause::LiveFrames | StopCause::StorageLimit => {
            (Code::ResourceExhausted, "insufficient-next-charge")
        }
        StopCause::SearchLimit | StopCause::InputLimit => stop_record_catalog(record),
    }
}

/// Catalog classification for a kernel failure that has not become a
/// portable stop record, such as allocator or semantic failures.
#[must_use]
pub fn kernel_stop_catalog(stop: &filament_exact::Stop) -> (Code, &'static str) {
    use filament_exact::{PhysicalStop, Stop};
    match stop {
        Stop::Cancelled { .. } => (Code::Cancelled, "cancelled"),
        Stop::ValueLimit { .. } | Stop::Physical(PhysicalStop::WorkspaceLimit { .. }) => {
            (Code::ResourceExhausted, "insufficient-next-charge")
        }
        Stop::Physical(PhysicalStop::Allocation { .. }) => {
            (Code::ResourceExhausted, "allocation-failed")
        }
        Stop::Physical(PhysicalStop::Capacity { .. }) => {
            (Code::ResourceExhausted, "reservation-size-overflow")
        }
        Stop::Semantic(_) => (Code::RuntimeInvariant, "established-invariant-broken"),
    }
}

/// The byte request of an allocator failure, the only stop that names one.
#[must_use]
pub fn stop_allocation_bytes(stop: &filament_exact::Stop) -> Option<usize> {
    match stop {
        filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes,
        }) => Some(*requested_bytes),
        _ => None,
    }
}

/// A producer stream shared by the native model record and terminal projection.
/// Empty completion and fixed-data stops need no heap envelope, including when
/// retained_bytes is zero. Nonempty evidence uses a reservation made before work.
#[derive(Debug)]
pub struct RecordedDiagnosticStream {
    storage: Storage,
    recording_observation_reserved: bool,
}

#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "Zero retained-byte grants require fixed inline stop storage without a heap allocation"
)]
enum Storage {
    Inline(NativeStream),
    Shared(Arc<NativeStream>),
}

/// Storage and two retained references admitted before diagnostic production.
/// Finishing moves the existing warning vector and stop without another charge.
#[derive(Debug)]
pub struct DiagnosticStreamReservation {
    _private: (),
    recording_observation: bool,
}

impl DiagnosticStreamReservation {
    /// Bytes charged for the shared envelope and its model/terminal references.
    #[implements("FR-226-AC-13")]
    pub fn retained_bytes() -> u64 {
        u64::try_from(std::mem::size_of::<NativeStream>())
            .unwrap_or(u64::MAX)
            .saturating_add(
                u64::try_from(2 * std::mem::size_of::<std::sync::atomic::AtomicUsize>())
                    .unwrap_or(u64::MAX),
            )
            .saturating_add(
                u64::try_from(2 * std::mem::size_of::<Arc<NativeStream>>()).unwrap_or(u64::MAX),
            )
    }

    /// Reserve this storage from the actual request-wide owner before work.
    ///
    /// # Errors
    /// Preserves the exact denied retention/cancellation record.
    #[implements("FR-226-AC-13")]
    pub fn new(owner: &DiagnosticBudget) -> Result<Self, BudgetStop> {
        owner.retain(Self::retained_bytes())?;
        Ok(Self {
            _private: (),
            recording_observation: false,
        })
    }

    /// Reserve the ordinary shared stream plus one additional Arc handle for
    /// the original recording observation, from the same diagnostic owner.
    #[implements("FR-226-AC-13", "FR-621-AC-36", "FR-621-AC-42")]
    pub fn new_for_recording_observation(owner: &DiagnosticBudget) -> Result<Self, BudgetStop> {
        let observation_handle =
            u64::try_from(std::mem::size_of::<Arc<NativeStream>>()).unwrap_or(u64::MAX);
        owner.retain(Self::retained_bytes().saturating_add(observation_handle))?;
        Ok(Self {
            _private: (),
            recording_observation: true,
        })
    }

    /// Whether this reservation covers the extra recording observation handle.
    #[implements("FR-621-AC-36", "FR-621-AC-42")]
    pub fn is_for_recording_observation(&self) -> bool {
        self.recording_observation
    }

    /// Move an original completed or stopped stream into the admitted envelope.
    #[implements("FR-226-AC-13")]
    pub fn finish(self, stream: NativeStream) -> RecordedDiagnosticStream {
        RecordedDiagnosticStream {
            storage: Storage::Shared(Arc::new(stream)),
            recording_observation_reserved: self.recording_observation,
        }
    }
}

impl RecordedDiagnosticStream {
    /// Share this stream when its pre-work reservation funded the observation.
    /// Inline storage is never promoted here; it has no funded shared owner.
    #[implements("FR-621-AC-36", "FR-621-AC-42", "FR-895-AC-58")]
    pub(crate) fn share_for_recording_observation(&mut self) -> Option<Self> {
        if !self.recording_observation_reserved {
            return None;
        }

        if let Storage::Shared(stream) = &self.storage {
            let shared = Arc::clone(stream);
            self.recording_observation_reserved = false;
            return Some(Self {
                storage: Storage::Shared(shared),
                recording_observation_reserved: false,
            });
        }
        None
    }

    /// Retain an empty completion or a fixed-data empty stop without allocation.
    ///
    /// # Errors
    /// Returns the original stream unchanged when shared storage is required.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-81")]
    #[expect(
        clippy::result_large_err,
        reason = "Return the original stream by move without allocating after a zero-retained-byte stop"
    )]
    pub fn from_inline(stream: NativeStream) -> Result<Self, NativeStream> {
        let admissible = match &stream {
            DiagnosticWarningStream::Complete { warnings, .. } => warnings.is_empty(),
            DiagnosticWarningStream::Incomplete {
                warnings, cause, ..
            } => warnings.is_empty() && cause.is_fixed_storage(),
        };
        if admissible {
            Ok(Self {
                storage: Storage::Inline(stream),
                recording_observation_reserved: false,
            })
        } else {
            Err(stream)
        }
    }

    /// The original stream, with its native transition identities and typed stop.
    #[implements("FSpec-FR-331-AC-80")]
    pub fn native(&self) -> &NativeStream {
        match &self.storage {
            Storage::Inline(stream) => stream,
            Storage::Shared(stream) => stream,
        }
    }

    #[implements("FSpec-FR-331-AC-80")]
    pub(crate) fn validate_catalog(&self) -> Result<(), DiagnosticReadError> {
        if let DiagnosticWarningStream::Incomplete {
            cause: diagnostic, ..
        } = self.native()
        {
            if let Some((code, cause)) = diagnostic.catalog_pair() {
                if !registered_native_pair(code, cause) {
                    return Err(DiagnosticReadError::UnknownNativeDiagnostic {
                        code: code.into(),
                        cause: cause.into(),
                    });
                }
                if kernel_diagnostic_fields(code).is_some_and(|fields| {
                    fields
                        .iter()
                        .any(|name| !diagnostic.catalog_detail_is_text(name))
                }) {
                    return Err(DiagnosticReadError::NativeDiagnosticPayload {
                        code: code.into(),
                        cause: cause.into(),
                    });
                }
            }
        }
        Ok(())
    }

    /// The cumulative request-owner usage at this stream's settlement.
    #[implements("FSpec-FR-331-AC-81")]
    pub fn usage(&self) -> DiagnosticUsage {
        match self.native() {
            DiagnosticWarningStream::Complete { usage, .. }
            | DiagnosticWarningStream::Incomplete { usage, .. } => *usage,
        }
    }

    /// Check the actual caller grant; a standalone decoder has no such authority.
    #[implements("FSpec-FR-331-AC-81")]
    pub fn usage_within(&self, grant: &DiagnosticGrant) -> bool {
        let usage = self.usage();
        usage.retained_bytes <= grant.retained_bytes
    }

    #[implements("FR-069-AC-4")]
    pub(crate) fn measured_bytes<E>(
        &self,
        node_bytes: &mut impl FnMut(&filament_exact::NodeKey) -> Result<u128, E>,
    ) -> Result<u128, E> {
        let (warnings, cause) = match self.native() {
            DiagnosticWarningStream::Complete { warnings, .. } => (warnings, None),
            DiagnosticWarningStream::Incomplete {
                warnings, cause, ..
            } => (warnings, Some(cause)),
        };
        let mut bytes = u128::try_from(std::mem::size_of::<Self>()).unwrap_or(u128::MAX);
        for warning in warnings {
            let LoadBufferingWarning::LoadBufferingShape { load, store } = warning;
            bytes = bytes
                .saturating_add(
                    u128::try_from(std::mem::size_of::<LoadBufferingWarning<ModelTransition>>())
                        .unwrap_or(u128::MAX),
                )
                .saturating_add(TransitionIdentity::borrowed(load).retained_payload_bytes())
                .saturating_add(TransitionIdentity::borrowed(store).retained_payload_bytes());
        }
        if let Some(cause) = cause {
            // Each source point and each original kernel key shares this reader's
            // explicit traversal admission rather than the producer's usage.
            struct Measurement<'a, F>(&'a mut F);
            impl<F, E> DiagnosticMeasurement<DiagnosticWhere> for Measurement<'_, F>
            where
                F: FnMut(&filament_exact::NodeKey) -> Result<u128, E>,
            {
                type Error = E;
                fn point(&mut self, point: &DiagnosticWhere) -> Result<u128, E> {
                    point.measure(self.0)
                }
                fn node(&mut self, key: &filament_exact::NodeKey) -> Result<u128, E> {
                    (self.0)(key)
                }
            }
            bytes = bytes.saturating_add(cause.measured_bytes(&mut Measurement(node_bytes))?);
        }
        Ok(bytes)
    }
}

impl Serialize for RecordedDiagnosticStream {
    #[implements("FSpec-FR-331-AC-81", "FSpec-FR-331-AC-82")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.validate_catalog().map_err(serde::ser::Error::custom)?;
        self.native()
            .serialize_with_transition(serializer, TransitionIdentity::borrowed)
    }
}

impl<'de> Deserialize<'de> for RecordedDiagnosticStream {
    #[implements("FSpec-FR-331-AC-81", "FSpec-FR-331-AC-80")]
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let stream: DiagnosticWarningStream<TransitionIdentity<'static>, RecordedDiagnosticCause> =
            DiagnosticWarningStream::deserialize(decoder)?;
        let transitions = |warnings: Vec<LoadBufferingWarning<TransitionIdentity<'static>>>| {
            warnings
                .into_iter()
                .map(|warning| {
                    let LoadBufferingWarning::LoadBufferingShape { load, store } = warning;
                    LoadBufferingWarning::LoadBufferingShape {
                        load: load.into_model(),
                        store: store.into_model(),
                    }
                })
                .collect()
        };
        let stream = match stream {
            DiagnosticWarningStream::Complete { warnings, usage } => {
                DiagnosticWarningStream::Complete {
                    warnings: transitions(warnings),
                    usage,
                }
            }
            DiagnosticWarningStream::Incomplete {
                warnings,
                cause,
                usage,
            } => DiagnosticWarningStream::Incomplete {
                warnings: transitions(warnings),
                cause,
                usage,
            },
        };
        // Reading is admitted by its input owner; it cannot mint producer usage.
        let stream = Self {
            storage: Storage::Shared(Arc::new(stream)),
            recording_observation_reserved: false,
        };
        stream
            .validate_catalog()
            .map_err(serde::de::Error::custom)?;
        Ok(stream)
    }
}
