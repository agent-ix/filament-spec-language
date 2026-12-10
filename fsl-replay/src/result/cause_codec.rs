// SPDX-License-Identifier: AGPL-3.0-or-later
//! The cause codec's refusal type, its borrowed catalog classification, the
//! state-value codec and FR-283's decisive wire form.

use filament_canonical::NodeRef;
use filament_exact::Value;
use filament_semantic_value::declaration::EnvironmentFailure;
use fsl_foundation::runtime_value_path_wire::{OccurrenceWire, RuntimeValuePathWire};
use fsl_foundation::value_wire::{
    decode_element, encode_element, validate_element_shape, ValueWireContext,
};
use fsl_package::CheckedPackage;
use serde::Serialize;
use serde_json::value::RawValue;

use super::TemporalDecisive;

mod diagnostic;

/// Why a [`DisagreementCause`](crate::DisagreementCause) did not encode or read.
#[derive(Debug, thiserror::Error)]
pub enum CauseCodecError {
    /// The exact native rational-copy allocator or reservation failure.
    #[error("proof basis integer copy refused: {0:?}")]
    ProofBasisIntegerCopy(filament_exact::IntegerReserveError),
    /// A typed identity copy retained its original native failure.
    #[error("proof basis identity copy refused: {0:?}")]
    ProofBasisIdentityCopy(
        filament_exact::ValueFundingError<fsl_foundation::budget::OutputAdmissionFailure>,
    ),
    /// The admitted native proof projection could not reserve its storage.
    #[error("proof basis projection could not allocate {requested} bytes")]
    ProofBasisAllocation { requested: usize },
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
    /// A shared exact identity comparison retained its native or caller failure.
    #[error("exact identity comparison failed: {0:?}")]
    IdentityComparison(
        filament_exact::ValueFundingError<fsl_foundation::budget::OutputAdmissionFailure>,
    ),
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
    Allocation { requested: usize },
    /// A projected native layout could not be represented.
    Capacity { requested: usize },
}

/// Package-independent shape check for a `/2` deciding element.
pub(crate) fn validate_state_element(node: NodeRef<'_>) -> Result<(), CauseCodecError> {
    validate_element_shape(node).map_err(|_| CauseCodecError::Shape("deciding_element"))
}

/// FR-269's element encoding of `value`, as the canonical JSON text a carried
/// clause state writes a capture in (FR-820 "Bytes"); `None` when a
/// `filament-canonical` limit or number bound refuses it.
pub(crate) fn encode_state_value(value: &Value) -> Option<String> {
    encode_element(value).ok().map(|raw| raw.get().to_owned())
}

/// The value [`encode_state_value`] wrote, read against `package`'s admitted
/// declarations; `None` for text that is not one closed element form.
pub(crate) fn decode_state_value(package: &CheckedPackage, text: &str) -> Option<Value> {
    let document = filament_canonical::read(text.as_bytes(), u64::MAX).ok()?;
    validate_element_shape(document.root()).ok()?;
    decode_element(
        document.root(),
        ValueWireContext::new(package.graph().scope().types()),
    )
    .ok()
}

/// FR-283's `decisive` member of a temporal violation's monitor record and
/// item: `quantifier` and `index` absent when no quantifier decides.
#[derive(Serialize)]
pub(crate) struct DecisiveWire {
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
    pub(crate) fn of(decisive: &TemporalDecisive) -> Result<Self, CauseCodecError> {
        Ok(Self {
            quantifier: decisive.quantifier.as_ref().map(OccurrenceWire::of),
            element: encode_element(&decisive.element)?,
            index: decisive.index,
            value_path: RuntimeValuePathWire::of(&decisive.value_path)?,
            aggregate: decisive.aggregate.as_ref().map(OccurrenceWire::of),
            position: decisive.position,
        })
    }
}

/// Whether `left` and `right` have the same typed value encoding; a value
/// with no encoding is the same as nothing.
pub(crate) fn same_encoding(left: &Value, right: &Value) -> bool {
    matches!(
        (encode_element(left), encode_element(right)),
        (Ok(left), Ok(right)) if left.get() == right.get()
    )
}
