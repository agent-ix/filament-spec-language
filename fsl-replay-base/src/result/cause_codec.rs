// SPDX-License-Identifier: AGPL-3.0-or-later
//! The cause codec's refusal type, its borrowed catalog classification, the
//! state element shape check and FR-283's decisive wire form.

use filament_canonical::NodeRef;
use filament_exact::Value;
use filament_semantic_value::declaration::EnvironmentFailure;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::runtime_value_path_wire::{OccurrenceWire, RuntimeValuePathWire};
use fsl_foundation::value_wire::{encode_element, validate_element_shape};
use serde::Serialize;
use serde_json::value::RawValue;

use super::TemporalDecisive;

mod diagnostic;

/// Why a [`DisagreementCause`](crate::result::DisagreementCause) did not encode or read.
#[derive(Debug, thiserror::Error)]
pub enum CauseCodecError {
    /// The exact native rational-copy allocator or reservation failure.
    #[error("proof basis integer copy refused: {0:?}")]
    ProofBasisIntegerCopy(filament_exact::IntegerReserveError),
    /// A typed identity copy stopped under the caller's bounds.
    #[error("proof basis identity copy stopped: {0:?}")]
    ProofBasisIdentityCopy(filament_exact::Stop),
    /// The admitted native proof projection could not reserve its storage.
    #[error("proof basis projection could not allocate {requested} bytes")]
    ProofBasisAllocation {
        /// Number of bytes requested for the proof-basis projection.
        requested: usize,
    },
    /// Original error from the shared typed-value/path owner.
    #[error(transparent)]
    ValueWire(#[from] fsl_foundation::value_wire::ValueWireError),
    /// The document is not a cause this reader admits: malformed JSON, an
    /// unknown or missing member, an unknown tag, or a `null` member.
    #[error("the cause document does not read: {0}")]
    Malformed(#[from] serde_json::Error),
    /// A digest member is not 64 lowercase hexadecimal digits.
    #[error("the member {0} is not a 32-byte lowercase hex digest")]
    Digest(&'static str),
    /// An integer member is not a decimal integer.
    #[error("the member {0} is not a decimal integer")]
    Integer(&'static str),
    /// An identity member is empty.
    #[error("the member {0} is empty")]
    Empty(&'static str),
    /// A record naming a deciding quantifier carries no index: a collection
    /// quantifier's family assigns one (FSpec FR-351).
    #[error("a record naming a deciding quantifier carries no index")]
    MissingIndex,
    /// The document is not well-formed JSON the shared reader admits.
    #[error("the cause document is not readable JSON: {0}")]
    Read(#[from] filament_canonical::ReadError),
    /// `filament-canonical` refused to write or re-write a form.
    #[error("the cause document does not encode canonically: {0}")]
    Canonical(#[from] filament_canonical::Error),
    /// A deciding element's document is not one of the typed forms: a form
    /// that is no object, or lacks, repeats or adds a member.
    #[error("the deciding element is malformed: {0}")]
    Shape(&'static str),
    /// A deciding element of a kind this codec has no encoding for: a
    /// population, which no claim's domain holds.
    #[error("the deciding element's kind has no encoding")]
    UnsupportedElement,
    /// A declaration identity the checked package does not hold.
    #[error("the member {0} names no declaration of the checked package")]
    Unresolved(&'static str),
    /// A value member outside its kind's domain, or not in canonical form.
    #[error("the {0} is not a canonical value of its kind")]
    Value(&'static str),
    /// A refusal's code is not a catalog code, or its cause or a field name
    /// is empty or not a catalog spelling.
    #[error("the refusal's {0} is not a catalog spelling")]
    Spelling(&'static str),
    /// A semantic-incomplete snapshot has not completed its owner-funded projection.
    #[error("semantic-incomplete fields are unavailable at the wire boundary: {0:?}")]
    IncompleteProjection(fsl_foundation::semantic_incomplete::IncompleteProjectionState),
    /// Owner-funded projection stopped at the request's output owner.
    #[error("semantic-incomplete projection admission stopped: {0:?}")]
    IncompleteProjectionAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// Projection's native reserve/initialization failed after owner admission.
    #[error("semantic-incomplete projection could not materialize native output: {0:?}")]
    IncompleteProjectionNative(IncompleteProjectionNativeFailure),
    /// The kernel stopped the codec under the caller's bounds.
    #[error("the cause codec stopped: {0:?}")]
    Stopped(filament_exact::Stop),
    /// A runtime value path reached an output boundary without its request owner.
    #[error("runtime value path output has no request admission owner")]
    OutputAdmissionUnavailable,
    /// The request owner refused path-encoding work or retained output bytes.
    #[error("runtime value path output admission stopped: {0:?}")]
    OutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// Path work or byte counts overflowed native addressable size.
    #[error("runtime value path output size overflowed")]
    PathAdmissionSizeOverflow,
    /// A shared structural node comparison could not reserve its continuation.
    #[error("checked node comparison allocation failed: {0:?}")]
    NodeComparisonAllocation(
        filament_contract_model::CheckedNodeComparisonError<core::convert::Infallible>,
    ),
    /// A shared exact identity decoder refused its typed input or allocation.
    #[error("exact identity read failed: {0}")]
    IdentityRead(filament_exact::node_wire::NodeWireError),
    /// A shared exact identity comparison stopped under the caller's bounds.
    #[error("exact identity comparison stopped: {0:?}")]
    IdentityComparison(filament_exact::Stop),
    /// A member's membership in its declared type was not decided because
    /// the type environment could not reserve storage (`resource_exhausted`):
    /// never a [`Self::Value`] refusal.
    #[error("the {member} could not be admitted: {failure:?}")]
    Storage {
        /// The member whose admission was undecided.
        member: &'static str,
        /// The kernel's storage failure.
        failure: EnvironmentFailure,
    },
    /// A hybrid trace cause requires the checked model whose names it uses.
    #[error("a hybrid trace cause requires its checked model")]
    MissingHybridModel,
    /// A typed trace index does not name an entry in its checked model.
    #[error("the hybrid trace's {0} index is not present in the checked model")]
    HybridIndex(&'static str),
    /// A hybrid counterexample wire value `HybridCounterexample::from_wire` refuses.
    #[error(transparent)]
    HybridWire(#[from] crate::hybrid_replay::HybridWireRefusal),
    /// This cause codec currently admits only the formula counterexample arm.
    #[error("the hybrid counterexample kind is not supported by this codec")]
    HybridKind,
}

/// A native failure distinct from an output-owner refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IncompleteProjectionNativeFailure {
    /// The allocator denied an admitted reserve.
    Allocation {
        /// Number of bytes the allocator could not reserve.
        requested: usize,
    },
    /// A projected native layout could not be represented.
    Capacity {
        /// Number of bytes required by the projected layout.
        requested: usize,
    },
}

/// Package-independent shape check for a `/2` deciding element.
#[doc(hidden)]
pub fn validate_state_element(
    node: NodeRef<'_>,
    w: &WireLimits<'_>,
) -> Result<(), CauseCodecError> {
    validate_element_shape(node, w).map_err(|error| shape_or_stop(error, "deciding_element"))
}

/// A shape refusal names `member`; a kernel stop while checking it stays a stop.
#[doc(hidden)]
pub fn shape_or_stop(
    error: fsl_foundation::value_wire::ValueWireError,
    member: &'static str,
) -> CauseCodecError {
    match error {
        fsl_foundation::value_wire::ValueWireError::Stopped(stop) => CauseCodecError::Stopped(stop),
        _ => CauseCodecError::Shape(member),
    }
}

/// FR-283's `decisive` member of a temporal violation's monitor record and
/// item: `quantifier` and `index` absent when no quantifier decides.
#[derive(Serialize)]
#[doc(hidden)]
pub struct DecisiveWire {
    #[serde(skip_serializing_if = "Option::is_none")]
    quantifier: Option<OccurrenceWire>,
    element: Box<RawValue>,
    #[serde(skip_serializing_if = "Option::is_none")]
    index: Option<u64>,
    value_path: RuntimeValuePathWire,
    #[serde(skip_serializing_if = "Option::is_none")]
    aggregate: Option<OccurrenceWire>,
    #[serde(skip_serializing_if = "Option::is_none")]
    position: Option<u64>,
}

impl DecisiveWire {
    #[doc(hidden)]
    pub fn of(
        decisive: &TemporalDecisive,
        w: &WireLimits<'_>,
    ) -> Result<Self, CauseCodecError> {
        let occurrence = |key: Option<&OccurrenceKey>| {
            key.map(|key| OccurrenceWire::of(key, w)).transpose()
        };
        Ok(Self {
            quantifier: occurrence(decisive.quantifier.as_ref())?,
            element: encode_element(&decisive.element, w)?,
            index: decisive.index,
            value_path: RuntimeValuePathWire::of(&decisive.value_path, w)?,
            aggregate: occurrence(decisive.aggregate.as_ref())?,
            position: decisive.position,
        })
    }
}

/// Whether `left` and `right` have the same typed value encoding; a value
/// with no encoding is the same as nothing.
pub(super) fn same_encoding(
    left: &Value,
    right: &Value,
    w: &WireLimits<'_>,
) -> Result<bool, filament_exact::Stop> {
    let encoded = |value| match encode_element(value, w) {
        Ok(encoded) => Ok(Some(encoded)),
        Err(fsl_foundation::value_wire::ValueWireError::Stopped(stop)) => Err(stop),
        Err(_) => Ok(None),
    };
    Ok(match (encoded(left)?, encoded(right)?) {
        (Some(left), Some(right)) => left.get() == right.get(),
        _ => false,
    })
}

impl From<filament_exact::Stop> for CauseCodecError {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stopped(stop)
    }
}
