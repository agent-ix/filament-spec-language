// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-072 (ADR-013 O-27): the typed replay result and record carrier.
//!
//! The per-item result's `arm` is a sum of two distinct, independently
//! typed arm results -- [`WitnessArmResult`] and [`InputArmResult`] -- with
//! no `From`, `TryFrom`, `Into` or blanket conversion between them in
//! either direction (FR-072-AC-1). Each arm's only public constructor is
//! its own `settle`, which computes `Inconclusive` on any verdict
//! disagreement; no other public API on either type can turn a
//! disagreement into an agreement result (FR-072-AC-2, "never repaired").

use std::collections::BTreeMap;
use std::fmt;

use filament_exact::{compare_keys, Incomplete, ScalarLimits, Value};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::supplied_stop::SuppliedStop;
use filament_semantic_value::value_path::{
    InvocationBinding, InvocationIdentity, ObservationIdentity, RuntimeValuePath, ValuePathStep,
    ValuePathSubject,
};
use fsl_eval::temporal::{TemporalOutcome, TemporalPosition};
use fsl_eval::value::StopReport;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::value_wire::{
    decode_element, encode_element, validate_element_shape, ValueWireContext,
};
use fsl_foundation::witness::SeparationStep;
use fsl_package_base::CheckedPackage;

use crate::bounds::{BoundExceeded, ReplayLimits};
use crate::hybrid_replay::counterexample::HybridCounterexample;
use crate::hybrid_replay::{ExactRecord, ReplayRecord, StaticReplay};
use crate::model_check::counterexample::{
    ObservedTemporalKind, RefinementFailure, UndefinedEvaluation,
};

use crate::model_check::state_graph::GraphEvidenceEnvelope;
use crate::witness::{
    fmt_input_source, CanonicalAssignment, EnvelopeSource, Witness, WitnessEnvelope,
};

mod cause_codec;
pub mod identity_admission;
pub mod replay_values;
pub mod terminal_data;
pub mod wire;
use crate::identity::TracePosition;
pub use cause_codec::{validate_state_element, DecisiveWire};
pub use cause_codec::{CauseCodecError, IncompleteProjectionNativeFailure};
use filament_semantic_value::catalog::Category;
use fsl_foundation::expression_location_wire::ExpressionLocationWire;
use fsl_foundation::runtime_value_path_wire::{path_identity_count, path_output_work};
use fsl_foundation::source::provenance::SourceRegion;
use ix_trace_rs::implements;

/// FR-071: the request's `source` arm. `Witness` derives replay input from its
/// transcript; `Input` is replayed from its own stored canonical
/// assignments (a corpus counterexample), and settles
/// `reproduced-without-witness`, never backend evidence (FR-072). `Hybrid`
/// carries the FR-331 counterexample for a `state_clause` target.
/// `ClaimFree` explicitly marks a plain call whose completed value supplies
/// the verdict used for settlement; an empty `Input` remains a counterexample.
// Protocol analysis evidence retains native witness identity. The source
// keeps a shared handle so requests can retain it without cloning the evidence.
#[derive(Clone)]
pub enum ReplaySource {
    /// Replay derives its input from a backend transcript.
    Witness(Witness),
    /// Replay derives its input from stored canonical assignments (a corpus
    /// counterexample); nonempty assignments settle against a proved
    /// violation, never backend evidence. Empty assignments do not change
    /// that counterexample claim.
    Input(Vec<CanonicalAssignment>),
    /// Replay a plain call without a counterexample claim. This marker is
    /// distinct from `Input`, including an empty assignment list.
    ClaimFree,
    /// An observed temporal counterexample, whose envelope carries its
    /// counterexample payload and checked-item identity (FR-331).
    ObservedTemporal(Box<ObservedTemporalEnvelope>),
    /// A hybrid counterexample replayed through its `state_clause` target
    /// (FSpec FR-323, FR-193).
    Hybrid(Box<crate::hybrid_replay::counterexample::HybridCounterexample>),
    /// State-graph evidence replayed by FR-170. Its claim identity is carried
    /// by the graph envelope, so it has no generic replay target.
    ModelGraph(Box<GraphEvidenceEnvelope>),
    /// Internal FR-128 temporal replay selected by a typed `ModelSubject`
    /// target. The counterexample itself remains in its typed witness envelope.
    ModelTrace,
    /// A protocol analysis counterexample, re-walked against the checked
    /// graph (ADR-036 PA-20). It has no generic replay target.
    ProtocolAnalysis(
        std::sync::Arc<crate::proof_result::protocol_evidence::ProtocolAnalysisEvidence>,
    ),
}

/// Internal operations on [`ReplaySource`] used by higher replay layers.
#[doc(hidden)]
pub trait ReplaySourceExt: Sized {
    /// This source's measured encoded size: a witness transcript's length,
    /// or per assignment a 32-byte node id plus its value, which is 8 bytes
    /// for a Boolean, 16 for an i128 integer and the byte length of the escaped witness value
    /// text for any other (FR-070), or the nested temporal/hybrid envelope's
    /// size.
    fn measured_bytes(&self) -> usize;
    /// The same native measurement with the operation's poll on each source row.
    fn measured_bytes_with(
        &self,
        poll: &mut dyn FnMut() -> Result<(), filament_exact::CancelCause>,
    ) -> Result<usize, filament_exact::CancelCause>;
}

impl ReplaySourceExt for ReplaySource {
    fn measured_bytes(&self) -> usize {
        self.measured_bytes_with(&mut || Ok(()))
            .expect("infallible measurement poll")
    }
    #[implements("FR-121-AC-43")]
    fn measured_bytes_with(
        &self,
        poll: &mut dyn FnMut() -> Result<(), filament_exact::CancelCause>,
    ) -> Result<usize, filament_exact::CancelCause> {
        poll()?;
        Ok(match self {
            Self::Witness(witness) => witness.transcript().len(),
            Self::Input(assignments) => {
                return crate::witness::measured_assignments_with(assignments, poll)
            }
            Self::ClaimFree => 0,
            Self::ObservedTemporal(envelope) => envelope.measured_bytes(),
            Self::Hybrid(counterexample) => counterexample.measured_bytes(),
            Self::ModelGraph(envelope) => envelope.measured_bytes(),
            Self::ProtocolAnalysis(evidence) => evidence.measured_bytes(),
            Self::ModelTrace => 0,
        })
    }
}

impl From<EnvelopeSource> for ReplaySource {
    fn from(source: EnvelopeSource) -> Self {
        match source {
            EnvelopeSource::Witness(witness) => Self::Witness(witness),
            EnvelopeSource::Input(assignments) => Self::Input(assignments),
            EnvelopeSource::ModelTrace => Self::ModelTrace,
        }
    }
}

/// The family-specific envelope for an observed temporal counterexample.
pub type ObservedTemporalEnvelope =
    WitnessEnvelope<crate::model_check::counterexample::ObservedTemporalCounterexample>;

/// FR-073-AC-2/AC-3: no arm's rendering reproduces its full content.
/// The `Witness` arm delegates to [`Witness`]'s own redacted `Debug`; the
/// `Input` arm renders only its entry count, never any
/// [`CanonicalAssignment::value`] (the concrete-argument payload FR-073's
/// Behavior names).
impl fmt::Debug for ReplaySource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Witness(witness) => f.debug_tuple("Witness").field(witness).finish(),
            Self::Input(assignments) => fmt_input_source(assignments, f),
            Self::ClaimFree => f.write_str("ClaimFree"),
            Self::ObservedTemporal(envelope) => f
                .debug_struct("ObservedTemporal")
                .field("envelope", envelope)
                .finish(),
            Self::Hybrid(counterexample) => f
                .debug_struct("Hybrid")
                .field("states", &(counterexample.trace.jumps.len() + 1))
                .field("has_loop", &counterexample.trace.loop_to.is_some())
                .finish(),
            Self::ModelGraph(envelope) => f
                .debug_struct("ModelGraph")
                .field("envelope", envelope)
                .finish(),
            Self::ProtocolAnalysis(evidence) => f
                .debug_struct("ProtocolAnalysis")
                .field("evidence", evidence)
                .finish(),
            Self::ModelTrace => f.write_str("ModelTrace"),
        }
    }
}

// FR-122: the state-clause family's own payload, a state-clause
// counterexample.
mod state_clause;
pub use state_clause::StateClauseCounterexample;

/// FR-269's element encoding of `value`, as the canonical JSON text a carried
/// clause state writes a capture in (FR-820 "Bytes"); `None` when a
/// `filament-canonical` limit or number bound refuses it.
#[doc(hidden)]
pub fn encode_state_value(value: &Value) -> Option<String> {
    encode_element(value).ok().map(|raw| raw.get().to_owned())
}

/// The value [`encode_state_value`] wrote, read against `package`'s admitted
/// declarations; `None` for text that is not one closed element form.
#[doc(hidden)]
pub fn decode_state_value(package: &CheckedPackage, text: &str) -> Option<Value> {
    let document = filament_canonical::read(text.as_bytes(), u64::MAX).ok()?;
    validate_element_shape(document.root()).ok()?;
    decode_element(
        document.root(),
        ValueWireContext::new(package.checked().scope().types()),
    )
    .ok()
}

/// Serialize the canonical runtime value path for value-invariant items and
/// semantic-incomplete outcomes.
#[implements("FSpec-FR-145-AC-15", "FSpec-FR-207-AC-13", "FSpec-FR-331-AC-87")]
pub fn runtime_value_path_json(
    path: &RuntimeValuePath,
    owner: Option<&mut OutputAdmission>,
) -> Result<serde_json::Value, CauseCodecError> {
    let owner = owner.ok_or(CauseCodecError::OutputAdmissionUnavailable)?;
    let work = path_output_work(path)?;
    owner
        .admit_work(work)
        .map_err(CauseCodecError::OutputAdmission)?;
    // RuntimeValuePathWire owns the identity strings, step vector and canonical MapKey
    // RawValues. Reserve a conservative output-retention bound before those
    // copies/encodings are made. The source value's retained bytes bound the
    // counting pass; the exact encoded size is then charged as work before
    // RuntimeValuePathWire performs the encoding that creates each RawValue.
    let text_bound = usize::try_from(work)
        .ok()
        .and_then(|work| work.checked_mul(6))
        .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?;
    let identity_count = path_identity_count(path)?;
    let structure_count = path
        .steps
        .len()
        .checked_add(1)
        .and_then(|count| count.checked_add(identity_count))
        .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?;
    let structure_bytes = structure_count
        .checked_mul(64)
        .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?;
    let structure_bound = fsl_foundation::runtime_value_path_wire::RuntimeValuePathWire::materialized_structure_bytes(path)?
        .checked_add(structure_bytes)
        .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?;
    let materialization_bound = text_bound
        .checked_add(
            path.steps
                .len()
                .checked_add(1)
                .and_then(|count| count.checked_mul(256))
                .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?,
        )
        .and_then(|bytes| bytes.checked_add(structure_bound))
        .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?;
    owner
        .admit_output_bytes(materialization_bound)
        .map_err(CauseCodecError::OutputAdmission)?;
    let key_wire_bytes =
        fsl_foundation::runtime_value_path_wire::RuntimeValuePathWire::map_key_wire_bytes(path)?;
    let key_bound = path.steps.iter().try_fold(0_usize, |bytes, step| {
        let ValuePathStep::MapKey(key) = step else {
            return Ok(bytes);
        };
        bytes
            .checked_add(
                key.retained_bytes()
                    .checked_mul(6)
                    .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?,
            )
            .ok_or(CauseCodecError::PathAdmissionSizeOverflow)
    })?;
    if key_wire_bytes > key_bound {
        return Err(CauseCodecError::PathAdmissionSizeOverflow);
    }
    owner
        .admit_work(
            u64::try_from(key_wire_bytes)
                .map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?,
        )
        .map_err(CauseCodecError::OutputAdmission)?;
    let wire = fsl_foundation::runtime_value_path_wire::RuntimeValuePathWire::of(path)?;
    let output_bytes = wire.serialized_len()?;
    owner
        .admit_output_bytes(output_bytes)
        .map_err(CauseCodecError::OutputAdmission)?;
    Ok(serde_json::to_value(wire)?)
}

struct ProjectedFieldsRef<'a>(&'a filament_semantic_value::catalog::projection::ProjectedFields);

impl serde::Serialize for ProjectedFieldsRef<'_> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (name, value) in self.0.iter() {
            map.serialize_entry(name, value)?;
        }
        map.end()
    }
}

/// Serialize owner-projected fields into a JSON object under the same
/// request owner as the value path that accompanies them.
pub fn projected_fields_json(
    fields: &filament_semantic_value::catalog::projection::ProjectedFields,
    owner: &mut OutputAdmission,
) -> Result<serde_json::Value, CauseCodecError> {
    struct Counter(usize);
    impl std::io::Write for Counter {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0 = self
                .0
                .checked_add(bytes.len())
                .ok_or_else(|| std::io::Error::other("projected field size overflow"))?;
            Ok(bytes.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    let mut counter = Counter(0);
    serde_json::to_writer(&mut counter, &ProjectedFieldsRef(fields))?;
    owner
        .admit_output_bytes(counter.0)
        .map_err(CauseCodecError::OutputAdmission)?;
    Ok(serde_json::to_value(ProjectedFieldsRef(fields))?)
}

/// An incomplete cause's catalog fields as JSON, under its output owner:
/// fields already projected are written as held, and a pending cause is
/// projected from its original source.
///
/// # Errors
/// [`CauseCodecError`] when the family has no projection, a pending cause
/// retains no source, or the owner refuses the work or bytes.
#[implements("FSpec-FR-331-AC-87", "FR-090-AC-27")]
pub fn incomplete_fields_json(
    cause: &fsl_foundation::semantic_incomplete::SemanticIncomplete,
    owner: &mut OutputAdmission,
) -> Result<Option<serde_json::Value>, CauseCodecError> {
    use filament_semantic_value::catalog::projection::incomplete_fields_with_funding;
    use fsl_foundation::semantic_incomplete::IncompleteProjectionState;
    match cause.projected_fields() {
        Ok(fields) => {
            return fields
                .map(|fields| projected_fields_json(fields, owner))
                .transpose()
        }
        Err(IncompleteProjectionState::Pending) => {}
        Err(state) => return Err(CauseCodecError::IncompleteProjection(state)),
    }
    let source = cause
        .source
        .as_ref()
        .ok_or(CauseCodecError::IncompleteProjection(
            IncompleteProjectionState::Pending,
        ))?;
    let fields = incomplete_fields_with_funding(source.as_ref(), &mut |request| {
        owner
            .admit_value_funding(request)
            .map_err(CauseCodecError::IncompleteProjectionAdmission)
    })
    .map_err(|failure| match failure {
        filament_exact::ValueFundingError::Policy(error) => error,
        filament_exact::ValueFundingError::Allocation { requested } => {
            CauseCodecError::IncompleteProjectionNative(
                IncompleteProjectionNativeFailure::Allocation { requested },
            )
        }
        filament_exact::ValueFundingError::Capacity { requested } => {
            CauseCodecError::IncompleteProjectionNative(
                IncompleteProjectionNativeFailure::Capacity { requested },
            )
        }
    })?;
    let fields = fields.map_err(|_| {
        CauseCodecError::IncompleteProjection(IncompleteProjectionState::Unavailable)
    })?;
    fields
        .map(|fields| projected_fields_json(&fields, owner))
        .transpose()
}

/// [`incomplete_fields_json`] for a writer that owns its cause: the
/// projection is kept on the cause for the views written after this one.
///
/// # Errors
/// The refusals of [`incomplete_fields_json`].
#[implements("FSpec-FR-331-AC-87", "FR-090-AC-27")]
#[doc(hidden)]
pub fn keep_incomplete_fields_json(
    cause: &mut fsl_foundation::semantic_incomplete::SemanticIncomplete,
    owner: &mut OutputAdmission,
) -> Result<Option<serde_json::Value>, CauseCodecError> {
    use filament_exact::ValueFundingError;
    use fsl_foundation::semantic_incomplete::{
        IncompleteProjectionFailure, IncompleteProjectionState,
    };
    cause
        .project_fields(&mut |request| owner.admit_value_funding(request))
        .map_err(|failure| match failure {
            IncompleteProjectionFailure::Pending => {
                CauseCodecError::IncompleteProjection(IncompleteProjectionState::Pending)
            }
            IncompleteProjectionFailure::Unavailable => {
                CauseCodecError::IncompleteProjection(IncompleteProjectionState::Unavailable)
            }
            IncompleteProjectionFailure::Funding(ValueFundingError::Policy(error)) => {
                CauseCodecError::IncompleteProjectionAdmission(error)
            }
            IncompleteProjectionFailure::Funding(ValueFundingError::Allocation { requested }) => {
                CauseCodecError::IncompleteProjectionNative(
                    IncompleteProjectionNativeFailure::Allocation { requested },
                )
            }
            IncompleteProjectionFailure::Funding(ValueFundingError::Capacity { requested }) => {
                CauseCodecError::IncompleteProjectionNative(
                    IncompleteProjectionNativeFailure::Capacity { requested },
                )
            }
        })?;
    incomplete_fields_json(cause, owner)
}

#[doc(hidden)]
pub fn expression_location_json(location: &Location) -> serde_json::Value {
    serde_json::to_value(ExpressionLocationWire::of(location))
        .expect("expression location wire form is serializable")
}

/// The verdict a proved or replayed outcome settles to, taken from the
/// FSpec outcome-to-verdict map fixed per ADR-013 O-16 category (QC-8). A
/// newtype over the category, not a bare alias: FR-072 says the verdict
/// comes from "the FSpec outcome-to-verdict map fixed per O-16 category",
/// so [`Self::from_category`] is the one place that map lands, rather than
/// every `settle` call site treating plain category equality as agreement
/// by construction. Until that map lands, `from_category` is the identity
/// map, and this module needs only that two verdicts either agree or do
/// not, which the category's own equality already gives.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct ReplayResultVerdict(Category);

impl ReplayResultVerdict {
    /// The one place the FSpec outcome-to-verdict map (fixed per ADR-013
    /// O-16 category, QC-8) lands. Presently the identity map over the
    /// category -- the real map is FSpec's, not re-derived or guessed here
    /// -- so that when it lands, only this function's body changes.
    pub fn from_category(category: Category) -> Self {
        Self(category)
    }

    /// The category this verdict is presently defined as (identity map; see
    /// [`Self::from_category`]'s doc).
    pub fn category(self) -> Category {
        self.0
    }
}

/// One failure and its matching evaluation in a refinement replay disagreement.
#[derive(Clone, Debug, Eq)]
pub struct FailureEvidence {
    /// The recorded or independently recomputed failure.
    pub failure: RefinementFailure,
    /// Present exactly for undefined mapping and contract failures.
    pub evaluation: Option<UndefinedEvaluation>,
}

impl PartialEq for FailureEvidence {
    /// FR-323 compares the catalogued reason. Diagnostic fields attached
    /// to a family reason are outside the disagreement object.
    #[implements("FR-072-AC-8", "FR-145-AC-10")]
    fn eq(&self, other: &Self) -> bool {
        use crate::shared_wire::diagnostic::undefined_reason;
        self.failure == other.failure
            && match (&self.evaluation, &other.evaluation) {
                (None, None) => true,
                (Some(left), Some(right)) => {
                    left.site == right.site
                        && undefined_reason(&left.cause) == undefined_reason(&right.cause)
                }
                _ => false,
            }
    }
}

/// Why a replay settled `inconclusive` (FR-072-AC-2, FR-072-AC-8).
#[derive(Debug)]
pub enum DisagreementCause {
    /// Replay found a different refinement failure.
    Failure {
        /// What the counterexample records.
        expected: Box<FailureEvidence>,
        /// What replay actually found.
        recomputed: Box<FailureEvidence>,
    },
    /// The replay completed a value, and its verdict differs from the
    /// proved one.
    Verdicts {
        /// The verdict the original proving run reached.
        proved: ReplayResultVerdict,
        /// The verdict the replay run reached.
        replayed: ReplayResultVerdict,
    },
    /// The replay completed no value, so nothing decides it, whatever the
    /// two verdicts are.
    NoValue {
        /// The verdict the original proving run reached.
        proved: ReplayResultVerdict,
        /// The verdict the replay run reached.
        replayed: ReplayResultVerdict,
    },
    /// FR-269 (ADR-031 SW-12, SW-13): the verdicts agree but the
    /// separating witness does not: the payload's record differs from the
    /// re-derived one, is present on one side only, or fails the
    /// separation check.
    Witness {
        /// The verdict the original proving run reached.
        proved: ReplayResultVerdict,
        /// The verdict the replay run reached, equal to `proved`.
        replayed: ReplayResultVerdict,
        /// The payload's record, or its absence.
        given: Option<Box<SeparatingWitnessRecord>>,
        /// The re-derived record, or its absence.
        derived: Option<Box<SeparatingWitnessRecord>>,
        /// Why the witness does not agree.
        failure: WitnessFailure,
    },
    /// FR-450: exact replay did not reproduce a provider's hybrid counterexample.
    HybridTrace(HybridTraceDisagreement),
}

/// Why exact replay did not reproduce a provider's hybrid counterexample.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HybridTraceDisagreement {
    /// The trace is not a counterexample to the checked claim.
    NotReproduced {
        /// The complete provider counterexample that failed replay.
        counterexample: Box<HybridCounterexample>,
    },
    /// Exact replay could not decide this trace.
    NotExact {
        /// The complete provider counterexample that could not be replayed exactly.
        counterexample: Box<HybridCounterexample>,
    },
}

impl HybridTraceDisagreement {
    /// The complete provider counterexample that replay did not agree with.
    pub fn counterexample(&self) -> &HybridCounterexample {
        match self {
            Self::NotReproduced { counterexample } | Self::NotExact { counterexample } => {
                counterexample
            }
        }
    }

    /// The disagreement's wire `type` (FR-450).
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::NotReproduced { .. } => "not-reproduced",
            Self::NotExact { .. } => "not-exact",
        }
    }
}

impl DisagreementCause {
    /// The reason's wire spelling.
    #[implements("FR-072-AC-8")]
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Failure { .. } => "failure",
            Self::Verdicts { .. } => "verdicts",
            Self::NoValue { .. } => "no-value",
            Self::Witness { .. } => "witness",
            Self::HybridTrace(_) => "hybrid-trace",
        }
    }

    /// The verdict the original proving run reached.
    #[implements("FR-072-AC-8")]
    pub fn proved(&self) -> Option<ReplayResultVerdict> {
        match self {
            Self::Verdicts { proved, .. }
            | Self::NoValue { proved, .. }
            | Self::Witness { proved, .. } => Some(*proved),
            Self::HybridTrace(_) | Self::Failure { .. } => None,
        }
    }

    /// The verdict the replay run reached.
    #[implements("FR-072-AC-8")]
    pub fn replayed(&self) -> Option<ReplayResultVerdict> {
        match self {
            Self::Verdicts { replayed, .. }
            | Self::NoValue { replayed, .. }
            | Self::Witness { replayed, .. } => Some(*replayed),
            Self::HybridTrace(_) | Self::Failure { .. } => None,
        }
    }

    /// The cause of settling `proved` against `replayed`, where `completed`
    /// tells whether the replay completed a value and `witness` is the
    /// witness comparison: `None` exactly when the settlement agrees.
    fn of(
        proved: ReplayResultVerdict,
        replayed: ReplayResultVerdict,
        completed: bool,
        witness: WitnessCheck,
    ) -> (Option<Self>, Option<Box<SeparatingWitnessRecord>>) {
        if !completed {
            (Some(Self::NoValue { proved, replayed }), None)
        } else if proved != replayed {
            (Some(Self::Verdicts { proved, replayed }), None)
        } else {
            match witness {
                WitnessCheck::Agrees(record) => (None, record),
                WitnessCheck::Disagrees {
                    given,
                    derived,
                    failure,
                } => (
                    Some(Self::Witness {
                        proved,
                        replayed,
                        given,
                        derived,
                        failure,
                    }),
                    None,
                ),
            }
        }
    }
}

impl DisagreementCause {
    /// The bytes of this cause's variable-length members: the nested
    /// witness records and the failure's strings, location and refusal
    /// fields. Zero for a verdict-only cause.
    #[implements("FR-072-AC-5")]
    pub(crate) fn measured_bytes(&self) -> usize {
        match self {
            Self::Verdicts { .. } | Self::NoValue { .. } => 0,
            Self::Failure {
                expected,
                recomputed,
            } => expected
                .measured_bytes()
                .saturating_add(recomputed.measured_bytes()),
            Self::Witness {
                given,
                derived,
                failure,
                ..
            } => {
                given
                    .iter()
                    .chain(derived)
                    .map(|record| record.measured_bytes())
                    .sum::<usize>()
                    + failure.measured_bytes()
            }
            Self::HybridTrace(disagreement) => match disagreement {
                HybridTraceDisagreement::NotReproduced { counterexample }
                | HybridTraceDisagreement::NotExact { counterexample } => {
                    counterexample.measured_bytes()
                }
            },
        }
    }
}

/// FR-269: why a separating witness does not agree.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WitnessFailure {
    /// The payload's record differs from the re-derived one, or only one
    /// is present.
    Mismatch,
    /// The separation check failed at `step`, for `reason`.
    Separation {
        /// The failing FR-268 step.
        step: SeparationStep,
        /// Why it failed.
        reason: SeparationReason,
    },
}

/// The bytes of an expression origin's declared name; the index members
/// are fixed-width and not counted.
fn origin_bytes(origin: &Origin) -> usize {
    match origin {
        Origin::Body { function: name, .. }
        | Origin::Measure { function: name, .. }
        | Origin::TypeDeclaration { name }
        | Origin::StateClause { clause: name, .. }
        | Origin::ModelOperationClause {
            operation: name, ..
        } => name.len(),
        Origin::Expression | Origin::ProtocolAttempt { .. } => 0,
    }
}

impl WitnessFailure {
    /// The bytes of this failure's variable-length members.
    fn measured_bytes(&self) -> usize {
        match self {
            Self::Mismatch => 0,
            Self::Separation { reason, .. } => match reason {
                SeparationReason::Unmet => 0,
                SeparationReason::UndefinedEvaluation { expression, cause } => {
                    origin_bytes(&expression.origin)
                        + expression.depth() * std::mem::size_of::<usize>()
                        + cause.len()
                }
                SeparationReason::Refused(refusal) => {
                    refusal.code.len()
                        + refusal.cause.len()
                        + refusal
                            .fields
                            .iter()
                            .map(|(name, value)| name.len() + value.len())
                            .sum::<usize>()
                }
            },
        }
    }
}

/// FR-269: why a separation-check step failed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SeparationReason {
    /// The step's requirement does not hold.
    Unmet,
    /// The step's evaluation ended `undefined`: the expression where it
    /// arose and the undefined reason's tabled spelling (FR-100).
    UndefinedEvaluation {
        /// The expression the undefined result arose at.
        expression: Location,
        /// The undefined reason, as `filament.native.diagnostics/v1` spells
        /// it.
        cause: String,
    },
    /// The step's evaluation was refused, with its refusal record.
    Refused(SeparationRefusal),
}

/// FR-269: a separation-check evaluation's refusal record (ADR-013 O-17):
/// its catalog code and cause and its catalog fields.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SeparationRefusal {
    /// The catalog code's spelling.
    pub code: String,
    /// The catalog cause.
    pub cause: String,
    /// The catalog fields, by payload name.
    pub fields: BTreeMap<String, String>,
}

/// FR-268: how a replay's separating witness compares, given to
/// [`WitnessArmResult::settle`] and [`InputArmResult::settle`].
#[derive(Debug)]
pub enum WitnessCheck {
    /// The witness agrees: the record the result carries on agreement
    /// (present exactly when the settlement basis is decisive; always
    /// absent for a function or frame replay, which has no decisive
    /// occurrence, ADR-031 SW-7).
    Agrees(Option<Box<SeparatingWitnessRecord>>),
    /// The witness disagrees (FR-269).
    Disagrees {
        /// The payload's record, or its absence.
        given: Option<Box<SeparatingWitnessRecord>>,
        /// The re-derived record, or its absence.
        derived: Option<Box<SeparatingWitnessRecord>>,
        /// Why.
        failure: WitnessFailure,
    },
}

/// The `Witness`-arm settlement (ADR-013 O-27, AD-016 WP9).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WitnessSettlement {
    /// Agreement, with backend evidence: the only settlement CG's sealed
    /// backend-evidence-verdict type (AD-016, CG-owned) ever admits.
    ReproducedWithEvaluatedWitness,
    /// Disagreement; never repaired.
    Inconclusive,
}

/// The `Input`-arm settlement. A structurally distinct enum from
/// [`WitnessSettlement`] -- not the same type reused with a different
/// variant -- part of what keeps [`InputArmResult`] and [`WitnessArmResult`]
/// unconvertible.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InputSettlement {
    /// Agreement, but never backend evidence (a corpus counterexample
    /// replayed with no witness).
    ReproducedWithoutWitness,
    /// Disagreement; never repaired.
    Inconclusive,
}

/// The evaluated value a replay produced. A minimal stand-in for the
/// kernel `Value` (ADR-013 O-13), which has no structural equality to derive
/// this envelope's from: none of FR-072's acceptance criteria turn on this
/// value's own shape, only on arm distinctness, settlement and the nested
/// FR-351 record's typed fields. It holds the one scalar kind a replay
/// reads today: the Boolean a replayed predicate returns (FR-098).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EvaluatedValue {
    /// A Boolean value.
    Boolean(bool),
}

/// The deciding element of a [`SeparatingWitnessRecord`] (ADR-031 SW-5 as
/// amended by ADR-036 PA-24): the kernel value a quantifier bound, or the
/// canonical string of a protocol node's checked node id.
#[derive(Clone, Debug)]
pub enum DecidingElement {
    /// The kernel value bound to the quantifier's binder at the stop.
    Value(Value),
    /// The canonical string of a protocol element's checked node id.
    Protocol(String),
}

impl DecidingElement {
    /// The kernel value, `None` for a protocol element.
    pub fn value(&self) -> Option<&Value> {
        match self {
            Self::Value(value) => Some(value),
            Self::Protocol(_) => None,
        }
    }
}

impl PartialEq for DecidingElement {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Value(left), Self::Value(right)) => same_element(left, right),
            (Self::Protocol(left), Self::Protocol(right)) => left == right,
            _ => false,
        }
    }
}

impl Eq for DecidingElement {}

/// FSpec FR-351's separating witness record (ADR-031 SW-5, SW-7, amended by
/// ADR-036 PA-24): the deciding quantifier, the deciding element, its index,
/// its value path and its trace position. Compared componentwise, a kernel
/// deciding element under ADR-013 O-13 semantic equality.
#[derive(Clone, Debug)]
pub struct SeparatingWitnessRecord {
    /// The decisive quantifier's occurrence key (ADR-013 O-07); absent for a
    /// family with no quantifier occurrence (a protocol analysis).
    pub quantifier: Option<OccurrenceKey>,
    /// The deciding authored comparison occurrence, for a comparison-leaf
    /// witness.
    pub deciding_comparison: Option<OccurrenceKey>,
    /// The comparison's left and right operand values.
    pub operands: Option<[Value; 2]>,
    /// The claim nodes visited from its root through the deciding comparison.
    pub decision_path: Option<Vec<OccurrenceKey>>,
    /// The deciding element: the kernel value bound to the quantifier's
    /// binder at the stop, or a protocol element.
    pub deciding_element: DecidingElement,
    /// The element's zero-based position in its stored or built
    /// collection; absent for a family that assigns no position.
    pub index: Option<u64>,
    /// The FSpec FR-207 runtime value path of the element's location.
    pub value_path: RuntimeValuePath,
    /// The trace position; absent for a family that keeps no trace (a
    /// state clause reads one observation).
    pub trace_position: Option<TracePosition>,
}

/// Two deciding elements are the same under ADR-013 O-13 semantic
/// equality. A value holding a float has no canonical key (O-13 excludes
/// floats from `=`), so two such values are the same exactly when they
/// encode identically, bit pattern for bit pattern.
#[doc(hidden)]
pub fn same_element(left: &Value, right: &Value) -> bool {
    match compare_keys(left, right) {
        Some(order) => order == std::cmp::Ordering::Equal,
        None => cause_codec::same_encoding(left, right),
    }
}

/// FR-283 `decisive`, FR-330 Outputs' `ClauseRunReport::decisive`: the
/// decisive information of a temporal violation, which FR-107's clause
/// evaluator retains for the deciding `holds` atom. It sits beside the
/// counterexample, never inside it.
#[derive(Clone, Debug)]
pub struct TemporalDecisive {
    /// The deciding collection quantifier's occurrence key; absent when no
    /// quantifier decides the atom.
    pub quantifier: Option<OccurrenceKey>,
    /// The deciding element, or the atom's value `false` when no
    /// quantifier decides it.
    pub element: Value,
    /// The deciding element's index; absent when no quantifier decides.
    pub index: Option<u64>,
    /// The FSpec FR-207 value path: the deciding element's location, or the
    /// empty path at the observation's root.
    pub value_path: RuntimeValuePath,
    /// The aggregate formula occurrence for a trace-subject violation.
    pub aggregate: Option<OccurrenceKey>,
    /// The sample position that supplied the decisive aggregate.
    pub position: Option<u64>,
}

/// Internal operations on [`TemporalDecisive`] used by higher replay layers.
#[doc(hidden)]
pub trait TemporalDecisiveExt: Sized {
    /// This decisive information read at trace position `position`.
    fn at_position(self, position: u64) -> Self;
    /// The decisive information of a quantifier's stop.
    fn from_stop(report: &StopReport) -> Self;
    /// The decisive information of an atom no quantifier decides: its
    /// value `false` at `root`, the empty path at the observation's root.
    fn undecided(root: RuntimeValuePath) -> Self;
    /// The deciding trace-subject aggregate occurrence and sample position.
    fn aggregate(
        occurrence: OccurrenceKey,
        position: u64,
        observation: ObservationIdentity,
    ) -> Self;
}

impl TemporalDecisiveExt for TemporalDecisive {
    fn at_position(mut self, position: u64) -> Self {
        self.position = Some(position);
        self
    }
    fn from_stop(report: &StopReport) -> Self {
        Self {
            quantifier: Some(report.quantifier.clone()),
            element: report.element.clone(),
            index: Some(report.index),
            value_path: report.value_path.clone(),
            aggregate: None,
            position: None,
        }
    }
    fn undecided(root: RuntimeValuePath) -> Self {
        Self {
            quantifier: None,
            element: Value::Boolean(false),
            index: None,
            value_path: root,
            aggregate: None,
            position: None,
        }
    }
    fn aggregate(
        occurrence: OccurrenceKey,
        position: u64,
        observation: ObservationIdentity,
    ) -> Self {
        Self {
            quantifier: None,
            element: Value::Boolean(false),
            index: None,
            value_path: RuntimeValuePath {
                observation,
                subject: ValuePathSubject::Built(occurrence.clone()),
                steps: Vec::new(),
            },
            aggregate: Some(occurrence),
            position: Some(position),
        }
    }
}

impl SeparatingWitnessRecord {
    /// This record's own measured encoded size (FR-070-AC-7, FR-072-AC-5,
    /// ADR-031 SW-14): every variable-length member's byte length and a
    /// fixed width for each fixed-width one.
    pub fn measured_bytes(&self) -> usize {
        let observation = &self.value_path.observation;
        let subject = match &self.value_path.subject {
            ValuePathSubject::Object(object) => 64 + object.object().as_str().len(),
            ValuePathSubject::Invocation {
                invocation,
                binding,
            } => {
                let identity_bytes = match invocation {
                    InvocationIdentity::Observation(invocation) => {
                        invocation.authority.len() + invocation.identity.len()
                    }
                    InvocationIdentity::Document(invocation) => {
                        invocation.authority.len()
                            + invocation.identity.len()
                            + invocation.revision_namespace.len()
                            + invocation.revision.len()
                    }
                };
                identity_bytes
                    + match binding {
                        InvocationBinding::Parameter(parameter) => 1 + parameter.len(),
                        InvocationBinding::Result | InvocationBinding::Receiver => 1,
                    }
            }
            ValuePathSubject::Population(universe) => {
                32 + crate::id_text::universe_text(universe).map_or(0, |text| text.len())
            }
            ValuePathSubject::Built(occurrence) => {
                32 + occurrence.origin().role().as_str().len() + 8
            }
        };
        let steps: usize = self
            .value_path
            .steps
            .iter()
            .map(|step| match step {
                ValuePathStep::Field(name) | ValuePathStep::Member(name) => name.len(),
                ValuePathStep::Index(_) => 8,
                ValuePathStep::OptionValue => 1,
                ValuePathStep::MapKey(value) => {
                    encode_state_value(value).map_or(usize::MAX, |text| text.len())
                }
                ValuePathStep::Reference(object) => 64 + object.object().as_str().len(),
            })
            .sum();
        self.quantifier.as_ref().map_or(0, |quantifier| {
            32 + quantifier.origin().role().as_str().len()
        }) + 8
            + match &self.deciding_element {
                DecidingElement::Value(value) => value_bytes(value),
                DecidingElement::Protocol(node) => node.len(),
            }
            + 8
            + observation.authority.len()
            + observation.identity.len()
            + subject
            + steps
            + self
                .trace_position
                .as_ref()
                .map_or(0, |position| position.as_str().len())
    }
}

/// Internal operations on [`SeparatingWitnessRecord`] used by higher replay layers.
#[doc(hidden)]
pub trait SeparatingWitnessRecordExt: Sized {
    /// FR-268's state-clause record: FR-265's stop report, with no trace
    /// position.
    fn from_stop(report: &StopReport) -> Self;
    /// FR-265's state-clause record for a deciding authored comparison.
    fn from_comparison(
        comparison: &fsl_eval::value::ComparisonReport,
        decision_path: Vec<OccurrenceKey>,
        root: RuntimeValuePath,
    ) -> Self;
}

impl SeparatingWitnessRecordExt for SeparatingWitnessRecord {
    fn from_stop(report: &StopReport) -> Self {
        Self {
            quantifier: Some(report.quantifier.clone()),
            deciding_comparison: None,
            operands: None,
            decision_path: None,
            deciding_element: DecidingElement::Value(report.element.clone()),
            index: Some(report.index),
            value_path: report.value_path.clone(),
            trace_position: None,
        }
    }
    fn from_comparison(
        comparison: &fsl_eval::value::ComparisonReport,
        decision_path: Vec<OccurrenceKey>,
        root: RuntimeValuePath,
    ) -> Self {
        Self {
            quantifier: None,
            deciding_comparison: Some(comparison.comparison.clone()),
            operands: Some(comparison.operands.clone()),
            decision_path: Some(decision_path),
            deciding_element: DecidingElement::Value(Value::Boolean(comparison.result)),
            index: None,
            value_path: root,
            trace_position: None,
        }
    }
}

/// A kernel value's measured encoded size, summed over every nested
/// occurrence: each variable-length member (integer digits, text, object
/// identity) by its byte length, each digest by its 32 bytes and each other
/// fixed-width member by its width.
#[doc(hidden)]
pub fn value_bytes(value: &Value) -> usize {
    let digits = |integer: &filament_exact::Integer| integer.to_string().len();
    let mut total = 0usize;
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        total += match value {
            Value::Boolean(_) => 1,
            Value::Integer(integer) => digits(integer),
            Value::Rational(rational) => {
                digits(rational.numerator()) + digits(rational.denominator())
            }
            Value::Decimal(decimal) => digits(decimal.representation().coefficient()) + 4,
            Value::Float(_) => 8,
            Value::Uuid(_) | Value::Timestamp(_) => 16,
            Value::UnavailableSequenceOccurrence => std::mem::size_of::<Value>(),
            Value::String(text) => text.len(),
            Value::Bytes(bytes) => bytes.len(),
            Value::JsonObject(object) => object.canonical_text().len(),
            Value::Quantity(quantity) => {
                let magnitude = quantity.magnitude();
                digits(magnitude.numerator()) + digits(magnitude.denominator()) + 32
            }
            // The payload, then the type's two bounds and its profile.
            Value::Text(text) => {
                text.payload().as_str().len() + 16 + text.text_type().profile().as_str().len()
            }
            Value::Enum(_) => 32 + 4,
            Value::Population(_) => 32,
            Value::ClockReference(reference) => 64 + reference.text().len(),
            Value::Reference(reference) => 64 + reference.object().as_str().len(),
            Value::Collection(collection) => {
                pending.extend(collection.elements());
                8
            }
            Value::Map(map) => {
                for (key, value) in map.entries() {
                    pending.push(key);
                    pending.push(value);
                }
                map.entries().len().saturating_mul(16)
            }
            Value::Option(option) => {
                pending.extend(option.payload());
                1
            }
            // The variant digest, then the payload values.
            Value::Union(union) => {
                pending.extend(union.payload());
                32
            }
            Value::Composite(composite) => {
                pending.extend(composite.slots().iter().filter_map(|slot| match slot {
                    filament_exact::FieldValue::Present(value) => Some(value),
                    filament_exact::FieldValue::Absent | filament_exact::FieldValue::Null => None,
                }));
                32
            }
        };
    }
    total
}

/// FR-072/ADR-013 O-27: the `Witness`-arm per-item result. No `From`,
/// `TryFrom` or `Into` exists between this type and [`InputArmResult`], in
/// either direction (FR-072-AC-1): a call site typed to accept one can
/// never be satisfied by the other.
#[derive(Debug)]
pub struct WitnessArmResult {
    settlement: WitnessSettlement,
    disagreement: Option<DisagreementCause>,
    category: Category,
    value: Option<EvaluatedValue>,
    record: Option<Box<SeparatingWitnessRecord>>,
    resolved_regions: Vec<SourceRegion>,
    charges: ScalarLimits,
    limit: Option<Incomplete>,
    pre_call: Option<Box<SuppliedStop>>,
    function_parameter_paths: Vec<RuntimeValuePath>,
}

impl WitnessArmResult {
    /// The only public constructor (FR-072-AC-2): settles
    /// `ReproducedWithEvaluatedWitness` only when the replay completed a
    /// value, `proved` and `replayed` agree and the witness agrees, with
    /// the agreeing record attached when there is one (ADR-031 SW-7: the
    /// record is its own `Option`, independent of the value); otherwise
    /// `Inconclusive` with no record and a typed [`DisagreementCause`]. No
    /// other public API on this type can turn a disagreement, or a replay
    /// that completed no value, into an agreement result (FR-098, FR-269).
    pub fn settle(
        proved: ReplayResultVerdict,
        replayed: ReplayResultVerdict,
        category: Category,
        value: Option<EvaluatedValue>,
        witness: WitnessCheck,
        resolved_regions: Vec<SourceRegion>,
        charges: ScalarLimits,
    ) -> Self {
        let (disagreement, record) =
            DisagreementCause::of(proved, replayed, value.is_some(), witness);
        Self {
            settlement: if disagreement.is_none() {
                WitnessSettlement::ReproducedWithEvaluatedWitness
            } else {
                WitnessSettlement::Inconclusive
            },
            disagreement,
            category,
            value,
            record,
            resolved_regions,
            charges,
            limit: None,
            pre_call: None,
            function_parameter_paths: Vec::new(),
        }
    }

    /// FR-122: settles a state-clause replay whose post snapshot holds an
    /// integer outside its declared range (FR-106 check 6.5). The range
    /// violation is itself the witness, so the arm settles
    /// `ReproducedWithEvaluatedWitness` with category `Violation`
    /// whatever the clause did over the exact value: `value` is the
    /// clause's own boolean when it completed one, `None` when it refused,
    /// ran out of budget or faulted. It carries no FR-351 record.
    pub fn settle_range_violation(
        value: Option<EvaluatedValue>,
        resolved_regions: Vec<SourceRegion>,
        charges: ScalarLimits,
    ) -> Self {
        Self {
            settlement: WitnessSettlement::ReproducedWithEvaluatedWitness,
            disagreement: None,
            category: Category::Violation,
            value,
            record: None,
            resolved_regions,
            charges,
            limit: None,
            pre_call: None,
            function_parameter_paths: Vec::new(),
        }
    }

    /// The accounting limit that stopped the replay, when one did: the
    /// `Incomplete` outcome naming the counter, its configured value and the
    /// count reached (FR-098).
    pub fn limit(&self) -> Option<&Incomplete> {
        self.limit.as_ref()
    }

    /// This result carrying `limit` as the accounting limit that stopped
    /// the replay.
    #[must_use]
    pub fn with_limit(mut self, limit: Incomplete) -> Self {
        self.limit = Some(limit);
        self
    }

    /// The phase-marked pre-call limit that stopped the replay before any
    /// call, when one did (FR-277): the conversion or admission phase, the
    /// parameter, the actual event, the configured ceiling, the successful
    /// spend and the denied amount, with no charge point.
    pub fn pre_call_limit(&self) -> Option<&SuppliedStop> {
        self.pre_call.as_deref()
    }

    /// FSpec FR-207-AC-13 paths rooted at this function replay's actual
    /// invocation document, in declared parameter order.
    pub fn function_parameter_paths(&self) -> &[RuntimeValuePath] {
        &self.function_parameter_paths
    }

    /// Attach the parameter paths selected by the function replay request.
    #[must_use]
    pub(crate) fn with_function_parameter_paths(mut self, paths: Vec<RuntimeValuePath>) -> Self {
        self.function_parameter_paths = paths;
        self
    }

    /// This result carrying `stop` as the pre-call limit that stopped the
    /// replay.
    #[must_use]
    pub fn with_pre_call(mut self, stop: Box<SuppliedStop>) -> Self {
        self.pre_call = Some(stop);
        self
    }

    /// Whether this arm settled with evaluated-witness backend evidence or
    /// went inconclusive.
    pub fn settlement(&self) -> WitnessSettlement {
        self.settlement
    }
    /// Move the original disagreement from a completed witness replay.
    pub fn into_disagreement(self) -> Option<DisagreementCause> {
        self.disagreement
    }
    /// The typed disagreement cause, present only when settlement went
    /// `Inconclusive`.
    pub fn disagreement(&self) -> Option<&DisagreementCause> {
        self.disagreement.as_ref()
    }
    /// The category this arm's settlement carries.
    pub fn category(&self) -> Category {
        self.category
    }
    /// The evaluated value this arm produced, or `None` when the replay
    /// completed no value.
    pub fn value(&self) -> Option<EvaluatedValue> {
        self.value
    }
    /// The nested FR-351 record, present only when the settlement basis is
    /// decisive (an agreement).
    pub fn record(&self) -> Option<&SeparatingWitnessRecord> {
        self.record.as_deref()
    }
    /// The resolved source regions this arm's result cites.
    pub fn resolved_regions(&self) -> &[SourceRegion] {
        &self.resolved_regions
    }
    /// The accounting charges this arm's replay run incurred.
    pub fn charges(&self) -> ScalarLimits {
        self.charges
    }
}

/// FR-072/ADR-013 O-27: the `Input`-arm per-item result. Structurally
/// distinct from [`WitnessArmResult`] -- it carries no nested FR-351 record
/// field at all, since an `Input`-arm agreement is never decisive backend
/// evidence -- reinforcing FR-072-AC-1's type-boundary property beyond just
/// "no conversion impl exists".
#[derive(Debug)]
pub struct InputArmResult {
    settlement: InputSettlement,
    disagreement: Option<DisagreementCause>,
    category: Category,
    value: Option<EvaluatedValue>,
    resolved_regions: Vec<SourceRegion>,
    charges: ScalarLimits,
    limit: Option<Incomplete>,
    pre_call: Option<Box<SuppliedStop>>,
    function_parameter_paths: Vec<RuntimeValuePath>,
}

impl InputArmResult {
    /// The only public constructor: settles `ReproducedWithoutWitness` only
    /// when the replay completed a value, `proved` and `replayed` agree and
    /// the witness agrees; otherwise `Inconclusive` with a typed
    /// [`DisagreementCause`]. Agreement here is never backend evidence, and
    /// this arm carries no record.
    pub fn settle(
        proved: ReplayResultVerdict,
        replayed: ReplayResultVerdict,
        category: Category,
        value: Option<EvaluatedValue>,
        witness: WitnessCheck,
        resolved_regions: Vec<SourceRegion>,
        charges: ScalarLimits,
    ) -> Self {
        let (disagreement, _) = DisagreementCause::of(proved, replayed, value.is_some(), witness);
        Self {
            settlement: if disagreement.is_none() {
                InputSettlement::ReproducedWithoutWitness
            } else {
                InputSettlement::Inconclusive
            },
            disagreement,
            category,
            value,
            resolved_regions,
            charges,
            limit: None,
            pre_call: None,
            function_parameter_paths: Vec::new(),
        }
    }

    /// FR-122: [`WitnessArmResult::settle_range_violation`]'s `Input`-arm
    /// counterpart: settles `ReproducedWithoutWitness` with category
    /// `Violation`.
    pub fn settle_range_violation(
        value: Option<EvaluatedValue>,
        resolved_regions: Vec<SourceRegion>,
        charges: ScalarLimits,
    ) -> Self {
        Self {
            settlement: InputSettlement::ReproducedWithoutWitness,
            disagreement: None,
            category: Category::Violation,
            value,
            resolved_regions,
            charges,
            limit: None,
            pre_call: None,
            function_parameter_paths: Vec::new(),
        }
    }

    /// The accounting limit that stopped the replay, when one did: the
    /// `Incomplete` outcome naming the counter, its configured value and the
    /// count reached (FR-098).
    pub fn limit(&self) -> Option<&Incomplete> {
        self.limit.as_ref()
    }

    /// This result carrying `limit` as the accounting limit that stopped
    /// the replay.
    #[must_use]
    pub fn with_limit(mut self, limit: Incomplete) -> Self {
        self.limit = Some(limit);
        self
    }

    /// The phase-marked pre-call limit that stopped the replay before any
    /// call, when one did (FR-277): the conversion or admission phase, the
    /// parameter, the actual event, the configured ceiling, the successful
    /// spend and the denied amount, with no charge point.
    pub fn pre_call_limit(&self) -> Option<&SuppliedStop> {
        self.pre_call.as_deref()
    }

    /// FSpec FR-207-AC-13 paths rooted at this function replay's actual
    /// invocation document, in declared parameter order.
    pub fn function_parameter_paths(&self) -> &[RuntimeValuePath] {
        &self.function_parameter_paths
    }

    /// Attach the parameter paths selected by the function replay request.
    #[must_use]
    pub(crate) fn with_function_parameter_paths(mut self, paths: Vec<RuntimeValuePath>) -> Self {
        self.function_parameter_paths = paths;
        self
    }

    /// This result carrying `stop` as the pre-call limit that stopped the
    /// replay.
    #[must_use]
    pub fn with_pre_call(mut self, stop: Box<SuppliedStop>) -> Self {
        self.pre_call = Some(stop);
        self
    }

    /// Whether this arm settled without a witness or went inconclusive.
    pub fn settlement(&self) -> InputSettlement {
        self.settlement
    }
    /// Move the original disagreement from a completed input replay.
    pub fn into_disagreement(self) -> Option<DisagreementCause> {
        self.disagreement
    }
    /// The typed disagreement cause, present only when settlement went
    /// `Inconclusive`.
    pub fn disagreement(&self) -> Option<&DisagreementCause> {
        self.disagreement.as_ref()
    }
    /// The category this arm's settlement carries.
    pub fn category(&self) -> Category {
        self.category
    }
    /// The evaluated value this arm produced, or `None` when the replay
    /// completed no value.
    pub fn value(&self) -> Option<EvaluatedValue> {
        self.value
    }
    /// The resolved source regions this arm's result cites.
    pub fn resolved_regions(&self) -> &[SourceRegion] {
        &self.resolved_regions
    }
    /// The accounting charges this arm's replay run incurred.
    pub fn charges(&self) -> ScalarLimits {
        self.charges
    }
}

/// The settlement of an observed temporal counterexample replay (FR-331).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObservedTemporalSettlement {
    /// The typed evaluation reproduced the packet's value at its position.
    ReproducedWithEvaluatedWitness,
    /// The evaluation differs from the packet; its complete typed value is
    /// retained for a replay-parity report.
    Inconclusive,
}

/// Why an observed temporal value did not reproduce its packet. Both the
/// expected payload and actual evaluator outcome remain typed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedTemporalParity {
    expected: ObservedTemporalKind,
    expected_position: TemporalPosition,
    actual_locus: Option<filament_checked::model::temporal::FormulaNodeId>,
}

impl ObservedTemporalParity {
    /// The packet's claimed value.
    pub fn expected(&self) -> &ObservedTemporalKind {
        &self.expected
    }

    /// The packet's claimed position.
    pub fn expected_position(&self) -> TemporalPosition {
        self.expected_position
    }

    /// The first atom actually observed as undefined, if any.
    pub fn actual_locus(&self) -> Option<filament_checked::model::temporal::FormulaNodeId> {
        self.actual_locus
    }
}

/// FR-072's observed temporal replay result. It keeps the packet position,
/// evaluator value (including insufficient-data and incomplete details),
/// undefined locus, and replay-parity cause as typed members.
#[derive(Debug)]
pub struct ObservedTemporalResult {
    settlement: ObservedTemporalSettlement,
    position: TemporalPosition,
    outcome: TemporalOutcome,
    undefined_locus: Option<filament_checked::model::temporal::FormulaNodeId>,
    parity: Option<ObservedTemporalParity>,
    charges: ScalarLimits,
    limit: Option<Incomplete>,
}

impl ObservedTemporalResult {
    /// Settle against the payload's expected value and position.
    pub fn settle(
        expected: ObservedTemporalKind,
        expected_position: TemporalPosition,
        outcome: TemporalOutcome,
        actual_locus: Option<filament_checked::model::temporal::FormulaNodeId>,
        charges: ScalarLimits,
    ) -> Self {
        let reproduced = match (&expected, &outcome, actual_locus) {
            (ObservedTemporalKind::Formula, TemporalOutcome::Violated { at }, _) => {
                *at == expected_position
            }
            (
                ObservedTemporalKind::UndefinedEvaluation { locus, cause },
                TemporalOutcome::Undefined(actual),
                Some(actual_locus),
            ) => {
                actual.at == expected_position
                    && *locus
                        == fsl_eval::temporal::ObservedLocus::Atom(
                            filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                                actual_locus.index(),
                            ),
                        )
                    && actual.cause == *cause
            }
            _ => false,
        };
        let limit = match &outcome {
            TemporalOutcome::Incomplete(incomplete) => Some(incomplete.clone()),
            TemporalOutcome::FamilyIncomplete(_) => None,
            _ => None,
        };
        Self {
            settlement: if reproduced {
                ObservedTemporalSettlement::ReproducedWithEvaluatedWitness
            } else {
                ObservedTemporalSettlement::Inconclusive
            },
            position: expected_position,
            outcome,
            undefined_locus: actual_locus,
            parity: (!reproduced).then_some(ObservedTemporalParity {
                expected,
                expected_position,
                actual_locus,
            }),
            charges,
            limit,
        }
    }

    /// The packet position used by the evaluator.
    pub fn position(&self) -> TemporalPosition {
        self.position
    }

    /// The complete typed temporal evaluation.
    pub fn outcome(&self) -> &TemporalOutcome {
        &self.outcome
    }

    /// The first atom actually observed as undefined, if any.
    pub fn undefined_locus(&self) -> Option<filament_checked::model::temporal::FormulaNodeId> {
        self.undefined_locus
    }

    /// The typed replay-parity cause when settlement is inconclusive.
    pub fn parity(&self) -> Option<&ObservedTemporalParity> {
        self.parity.as_ref()
    }

    /// Whether the packet's temporal value was reproduced.
    pub fn settlement(&self) -> ObservedTemporalSettlement {
        self.settlement
    }

    /// The replay's O-16 category.
    pub fn category(&self) -> Category {
        self.outcome.category()
    }

    /// The accounting charges incurred.
    pub fn charges(&self) -> ScalarLimits {
        self.charges
    }

    /// The accounting limit that stopped the temporal replay, when one did.
    pub fn limit(&self) -> Option<&Incomplete> {
        self.limit.as_ref()
    }

    /// This result carrying the accounting limit that stopped the replay.
    #[must_use]
    pub fn with_limit(mut self, limit: Incomplete) -> Self {
        self.limit = Some(limit);
        self
    }

    #[implements("FR-072-AC-5")]
    fn measured_bytes(&self) -> usize {
        let family_bytes = |cause: &fsl_foundation::semantic_incomplete::SemanticIncomplete| {
            std::mem::size_of_val(cause)
                .saturating_add(cause.code.len())
                .saturating_add(cause.cause.len())
                .saturating_add(cause.projected_fields().map_or(usize::MAX, |fields| {
                    fields.map_or(0, |fields| {
                        fields.iter().fold(0usize, |bytes, (key, value)| {
                            bytes.saturating_add(key.len()).saturating_add(value.len())
                        })
                    })
                }))
        };
        let outcome_bytes = match &self.outcome {
            TemporalOutcome::Undefined(undefined) => format!("{:?}", undefined.cause).len(),
            TemporalOutcome::Incomplete(incomplete) => incomplete.next_charge.to_string().len(),
            TemporalOutcome::FamilyIncomplete(cause) => family_bytes(cause),
            TemporalOutcome::FamilyIncompleteShared(cause) => family_bytes(cause),
            TemporalOutcome::MissingFairnessPremise { constraint } => {
                constraint.operation().name().len()
            }
            TemporalOutcome::Holds
            | TemporalOutcome::Violated { .. }
            | TemporalOutcome::InsufficientData(_)
            | TemporalOutcome::Pending
            | TemporalOutcome::WindowLimitReached(_) => 0,
        };
        let parity_bytes = self.parity.as_ref().map_or(0, |parity| {
            std::mem::size_of_val(parity)
                + match &parity.expected {
                    ObservedTemporalKind::Formula => 0,
                    ObservedTemporalKind::UndefinedEvaluation { cause, .. } => {
                        format!("{cause:?}").len()
                    }
                }
        });
        std::mem::size_of_val(self)
            .saturating_add(std::mem::size_of_val(&self.outcome))
            .saturating_add(outcome_bytes)
            .saturating_add(parity_bytes)
    }
}

/// FR-072/ADR-013 O-27: one per-item replay result, a sum of the
/// `Witness`-arm and `Input`-arm result types. No shared, arm-agnostic
/// Boolean or flag represents agreement across both arms; a caller must
/// match on the arm to read a settlement.
#[derive(Debug)]
pub enum ReplayResult {
    /// The `Witness`-arm result.
    Witness(WitnessArmResult),
    /// The `Input`-arm result.
    Input(InputArmResult),
    /// An observed temporal counterexample result (FR-331).
    ObservedTemporal(ObservedTemporalResult),
    /// State-graph evidence replay (FR-170).
    ModelGraph(crate::result::replay_values::GraphReplayResult),
    /// A protocol analysis counterexample replay (ADR-036 PA-20).
    ProtocolAnalysis(crate::result::replay_values::ProtocolReplayResult),
    /// A hybrid counterexample replay of a claim selected by `state_clause`
    /// (FSpec FR-323-AC-47).
    Hybrid(HybridReplayResult),
}

/// The settled FR-323 `hybrid` replay row.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridReplayResult {
    /// The hybrid replay's settlement and its typed evidence.
    pub settlement: HybridReplaySettlement,
    /// The corresponding FR-331 counterexample wire object, when this row
    /// either reproduced or disagreed with a supplied counterexample.
    pub(crate) counterexample_wire: Option<serde_json::Value>,
}

#[doc(hidden)]
pub fn hybrid_result(
    settlement: HybridReplaySettlement,
    counterexample_wire: Option<serde_json::Value>,
) -> HybridReplayResult {
    HybridReplayResult {
        settlement,
        counterexample_wire,
    }
}
#[doc(hidden)]
pub fn hybrid_counterexample(result: &HybridReplayResult) -> Option<&serde_json::Value> {
    result.counterexample_wire.as_ref()
}

impl HybridReplayResult {
    pub(crate) fn measured_bytes(&self) -> usize {
        let wire_bytes = self
            .counterexample_wire
            .as_ref()
            .map_or(0, |counterexample| counterexample.to_string().len());
        let replay_bytes = match &self.settlement {
            HybridReplaySettlement::Reproduced { replay, .. } => {
                static_replay_bytes(&replay.static_outcome)
            }
            HybridReplaySettlement::ReproducedWithValidatedWitness { replay } => {
                static_replay_bytes(&replay.static_outcome)
            }
            HybridReplaySettlement::Inconclusive { replay, .. } => {
                static_replay_bytes(&replay.static_outcome)
                    + replay.exact.as_ref().map_or(0, exact_replay_bytes)
            }
            HybridReplaySettlement::Incomplete { work_units } => work_units.to_string().len(),
        };
        wire_bytes + replay_bytes
    }
}

fn static_replay_bytes(replay: &StaticReplay) -> usize {
    match replay {
        StaticReplay::Consistent => 0,
        StaticReplay::Inconsistent { at, .. } => at.to_string().len(),
    }
}

fn exact_replay_bytes(replay: &ExactRecord) -> usize {
    match replay {
        ExactRecord::NotExact => 0,
        ExactRecord::NotReproduced { at, .. } => at.to_string().len(),
    }
}

/// A hybrid replay's possible settlements.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HybridReplaySettlement {
    /// The trace exactly reproduced the claim violation.
    Reproduced {
        /// Static and exact checks, including the reproduced counterexample.
        replay: HybridReplayRecord,
        /// The replayed counterexample (its kind is the replay's own).
        counterexample: Box<HybridCounterexample>,
    },
    /// Exact replay could not decide the trace, and its `validated-witness`
    /// was accepted (FSpec FR-652): the violation is established by exact
    /// interval enclosure.
    ReproducedWithValidatedWitness {
        /// Static and exact replay results; the exact check was `not-exact`.
        replay: ReplayRecord,
    },
    /// The trace was admitted but did not reproduce the claimed violation.
    Inconclusive {
        /// Static and exact replay results.
        replay: ReplayRecord,
        /// The request's counterexample and exact-replay disagreement.
        disagreement: HybridTraceDisagreement,
    },
    /// Replay exhausted the request's `work_units` budget.
    Incomplete {
        /// The configured `accounting.work_units` bound.
        work_units: u64,
    },
}

/// The successful hybrid replay's static and exact outcomes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridReplayRecord {
    /// The static replay outcome.
    pub static_outcome: StaticReplay,
    /// The exact replay reproduced the trace.
    pub exact_reproduced: bool,
}

impl ReplayResult {
    /// The invocation-rooted parameter paths produced by a function replay,
    /// or an empty slice for result arms that have no function target.
    pub fn function_parameter_paths(&self) -> &[RuntimeValuePath] {
        match self {
            Self::Witness(result) => result.function_parameter_paths(),
            Self::Input(result) => result.function_parameter_paths(),
            Self::ObservedTemporal(_)
            | Self::ModelGraph(_)
            | Self::ProtocolAnalysis(_)
            | Self::Hybrid(_) => &[],
        }
    }

    /// The accounting limit that stopped the replay, when one did (FR-098).
    pub fn limit(&self) -> Option<&Incomplete> {
        match self {
            Self::Witness(result) => result.limit(),
            Self::Input(result) => result.limit(),
            Self::ObservedTemporal(result) => result.limit(),
            Self::ModelGraph(_) | Self::ProtocolAnalysis(_) | Self::Hybrid(_) => None,
        }
    }

    /// This result carrying `limit` as the accounting limit that stopped the
    /// replay.
    #[must_use]
    pub fn with_limit(self, limit: Incomplete) -> Self {
        match self {
            Self::Witness(result) => Self::Witness(result.with_limit(limit)),
            Self::Input(result) => Self::Input(result.with_limit(limit)),
            Self::ObservedTemporal(result) => Self::ObservedTemporal(result.with_limit(limit)),
            Self::ModelGraph(result) => Self::ModelGraph(result),
            Self::ProtocolAnalysis(result) => Self::ProtocolAnalysis(result),
            Self::Hybrid(result) => Self::Hybrid(result),
        }
    }

    /// The phase-marked pre-call limit that stopped the replay before any
    /// call, when one did (FR-277).
    pub fn pre_call_limit(&self) -> Option<&SuppliedStop> {
        match self {
            Self::Witness(result) => result.pre_call_limit(),
            Self::Input(result) => result.pre_call_limit(),
            Self::ObservedTemporal(_) => None,
            Self::ModelGraph(_) | Self::ProtocolAnalysis(_) | Self::Hybrid(_) => None,
        }
    }

    /// This result carrying `stop` as the pre-call limit that stopped the
    /// replay.
    #[must_use]
    pub fn with_pre_call(self, stop: Box<SuppliedStop>) -> Self {
        match self {
            Self::Witness(result) => Self::Witness(result.with_pre_call(stop)),
            Self::Input(result) => Self::Input(result.with_pre_call(stop)),
            Self::ModelGraph(result) => Self::ModelGraph(result),
            Self::ProtocolAnalysis(result) => Self::ProtocolAnalysis(result),
            Self::ObservedTemporal(result) => Self::ObservedTemporal(result),
            Self::Hybrid(result) => Self::Hybrid(result),
        }
    }

    /// The category the result carries.
    pub fn category(&self) -> Category {
        match self {
            Self::Witness(result) => result.category(),
            Self::Input(result) => result.category(),
            Self::ObservedTemporal(result) => result.category(),
            Self::ModelGraph(result) => match &result.settlement {
                crate::result::replay_values::GraphReplaySettlement::Reproduced => {
                    Category::Success
                }
                crate::result::replay_values::GraphReplaySettlement::Inconclusive(_) => {
                    Category::Inconclusive
                }
                crate::result::replay_values::GraphReplaySettlement::Stopped(_) => {
                    Category::Incomplete
                }
            },
            Self::ProtocolAnalysis(result) => result.category(),
            Self::Hybrid(result) => match result.settlement {
                HybridReplaySettlement::Reproduced { .. }
                | HybridReplaySettlement::ReproducedWithValidatedWitness { .. } => {
                    Category::Success
                }
                HybridReplaySettlement::Inconclusive { .. } => Category::Inconclusive,
                HybridReplaySettlement::Incomplete { .. } => Category::Incomplete,
            },
        }
    }

    /// The typed disagreement cause, present when the replay settled
    /// `inconclusive`.
    pub fn disagreement(&self) -> Option<&DisagreementCause> {
        match self {
            Self::Witness(result) => result.disagreement(),
            Self::Input(result) => result.disagreement(),
            Self::ObservedTemporal(_) | Self::ProtocolAnalysis(_) => None,
            Self::ModelGraph(result) => match &result.settlement {
                crate::result::replay_values::GraphReplaySettlement::Inconclusive(cause) => {
                    Some(cause)
                }
                _ => None,
            },
            Self::Hybrid(_) => None,
        }
    }

    /// The accounting charges the replay's call incurred.
    pub fn charges(&self) -> ScalarLimits {
        match self {
            Self::Witness(result) => result.charges(),
            Self::Input(result) => result.charges(),
            Self::ObservedTemporal(result) => result.charges(),
            Self::ModelGraph(_) | Self::ProtocolAnalysis(_) => ScalarLimits {
                integer_bits: 0,
                decimal_digits: 0,
                scale_expansion: 0,
                text_input_bytes: 0,
                text_scalars: 0,
                normalized_scalars: 0,
                unit_edges: 0,
                value_occurrences: 0,
                work_units: 0,
                result_units: 0,
                projection_bytes: 0,
            },
            Self::Hybrid(_) => ScalarLimits {
                integer_bits: 0,
                decimal_digits: 0,
                scale_expansion: 0,
                text_input_bytes: 0,
                text_scalars: 0,
                normalized_scalars: 0,
                unit_edges: 0,
                value_occurrences: 0,
                work_units: 0,
                result_units: 0,
                projection_bytes: 0,
            },
        }
    }
}

/// Internal operations on [`ReplayResult`] used by higher replay layers.
#[doc(hidden)]
pub trait ReplayResultExt: Sized {
    /// Attach the selected function's invocation-rooted parameter paths.
    fn with_function_parameter_paths(self, paths: Vec<RuntimeValuePath>) -> Self;
}

impl ReplayResultExt for ReplayResult {
    #[must_use]
    fn with_function_parameter_paths(self, paths: Vec<RuntimeValuePath>) -> Self {
        match self {
            Self::Witness(result) => Self::Witness(result.with_function_parameter_paths(paths)),
            Self::Input(result) => Self::Input(result.with_function_parameter_paths(paths)),
            other => other,
        }
    }
}

/// `resolved_regions`' combined byte length -- shared by both arms of
/// [`measured_encoded_bytes`].
fn common_measured_bytes(resolved_regions: &[SourceRegion]) -> usize {
    resolved_regions
        .iter()
        .map(|region| {
            let source = region.source();
            source.authority().len() + source.identity().len()
        })
        .sum::<usize>()
}

/// [`read_bounded`]'s own measurement of `result`'s encoded size
/// (FR-072-AC-5): every variable-length member's own byte length -- the
/// nested FR-351 record's value-path segments and an incomplete record's
/// arbitrary-precision `next_charge` among them -- never a caller-declared
/// number a result could understate to launder oversized content past the
/// bound (B3).
pub(crate) fn measured_encoded_bytes(result: &ReplayResult) -> usize {
    let arm_bytes = match result {
        ReplayResult::Witness(arm) => {
            common_measured_bytes(arm.resolved_regions())
                + arm
                    .record()
                    .map_or(0, SeparatingWitnessRecord::measured_bytes)
                + arm
                    .disagreement()
                    .map_or(0, DisagreementCause::measured_bytes)
        }
        ReplayResult::Input(arm) => {
            common_measured_bytes(arm.resolved_regions())
                + arm
                    .disagreement()
                    .map_or(0, DisagreementCause::measured_bytes)
        }
        ReplayResult::ObservedTemporal(arm) => arm.measured_bytes(),
        ReplayResult::ModelGraph(arm) => std::mem::size_of_val(arm),
        ReplayResult::ProtocolAnalysis(arm) => std::mem::size_of_val(arm),
        ReplayResult::Hybrid(arm) => arm.measured_bytes(),
    };
    arm_bytes
        + result
            .limit()
            .map_or(0, |limit| limit.next_charge.to_string().len())
}

/// [`ReplayResult`]'s bound-checked reader (FR-072-AC-5): refuses an
/// oversized encoding rather than decoding a truncated result. B3: the
/// bound is measured from `result`'s own content -- there is no
/// caller-declared `encoded_bytes` a caller could understate to launder an
/// oversized value past the check.
pub fn read_bounded(
    result: ReplayResult,
    limits: ReplayLimits,
) -> Result<ReplayResult, BoundExceeded> {
    BoundExceeded::check(measured_encoded_bytes(&result), limits)?;
    Ok(result)
}

#[cfg(test)]
mod result_fixtures;

#[cfg(test)]
mod tests {
    use super::result_fixtures::*;
    use super::*;
    use crate::bounds::DEFAULT_INPUT_BYTES;
    use filament_semantic_value::value_path::{ObservationIdentity, ValuePathSubject};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn runtime_path_materialization_refuses_before_wire_encoding_when_output_is_exhausted() {
        let identity = |name: &str| ObservationIdentity {
            authority: "test".to_owned(),
            identity: name.to_owned(),
        };
        let path = RuntimeValuePath {
            observation: identity("q1"),
            subject: ValuePathSubject::Invocation {
                invocation: InvocationIdentity::Observation(identity("i1")),
                binding: InvocationBinding::Result,
            },
            steps: vec![ValuePathStep::Member("field".to_owned())],
        };
        let mut owner = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000,
            output_bytes: 1,
        });

        assert!(matches!(
            runtime_value_path_json(&path, Some(&mut owner)),
            Err(CauseCodecError::OutputAdmission(
                fsl_foundation::budget::OutputAdmissionFailure::OutputBytes { .. }
            ))
        ));
        assert_eq!(owner.output_bytes(), 0);
    }

    fn projected_test_fields() -> filament_semantic_value::catalog::projection::ProjectedFields {
        use filament_semantic_value::catalog::projection::{
            incomplete_fields_with_funding, FieldFormatter, ProjectedFields, ProjectionFailure,
        };
        use filament_semantic_value::incomplete::IncompleteCoded;
        use std::convert::Infallible;

        #[derive(Debug)]
        struct Cause;

        impl IncompleteCoded for Cause {
            fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
                filament_semantic_value::catalog::CatalogCode::new(
                    "semantic_incomplete",
                    "missing-value",
                )
            }

            fn project_incomplete_fields(
                &self,
                output: &mut FieldFormatter<'_>,
            ) -> Result<Option<()>, ProjectionFailure> {
                output.text("field", "Aλ")?;
                Ok(Some(()))
            }
        }

        incomplete_fields_with_funding(&Cause, &mut |_| Ok::<(), Infallible>(()))
            .expect("the test owner accepts every field projection request")
            .expect("the test cause provides fields")
            .expect("the field projection is available")
    }

    #[test]
    fn native_string_result_size_uses_utf8_bytes() {
        assert_eq!(value_bytes(&Value::String("Aλ雪".to_owned())), 6);
        assert_eq!(value_bytes(&Value::String(String::new())), 0);
    }

    /// FR-072-AC-5: family-incomplete result bounds include each catalog
    /// field's key and UTF-8 value bytes, including the exact limit boundary.
    #[trace("FR-072-AC-5")]
    #[test]
    fn bounded_family_incomplete_result_counts_owned_field_bytes() {
        use fsl_foundation::semantic_incomplete::SemanticIncomplete;

        for shared in [false, true] {
            let fields = Some(projected_test_fields());
            let replay = || {
                let outcome = TemporalOutcome::FamilyIncomplete(Box::new(SemanticIncomplete {
                    code: "semantic_incomplete".to_owned(),
                    cause: "missing-value".to_owned(),
                    fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(
                        fields.clone(),
                    ),
                    occurrence_index: Some(2),
                    value_path: None,
                    source: None,
                }));
                let outcome = if shared {
                    outcome
                        .try_share_family(&mut OutputAdmission::new(
                            fsl_foundation::budget::OutputAdmissionLimits {
                                work_units: 100_000,
                                output_bytes: 100_000,
                            },
                        ))
                        .expect("the fixture retains its original cause")
                } else {
                    outcome
                };
                ReplayResult::ObservedTemporal(ObservedTemporalResult::settle(
                    ObservedTemporalKind::Formula,
                    TemporalPosition::new(0),
                    outcome,
                    None,
                    charges(),
                ))
            };

            let result = replay();
            let measured = measured_encoded_bytes(&result);
            let expected_field_bytes = "field".len() + "Aλ".len();
            let without_fields = ReplayResult::ObservedTemporal(ObservedTemporalResult::settle(
                ObservedTemporalKind::Formula,
                TemporalPosition::new(0),
                TemporalOutcome::FamilyIncomplete(Box::new(SemanticIncomplete {
                    code: "semantic_incomplete".to_owned(),
                    cause: "missing-value".to_owned(),
                    fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
                    occurrence_index: Some(2),
                    value_path: None,
                    source: None,
                })),
                None,
                charges(),
            ));
            assert_eq!(
                measured - measured_encoded_bytes(&without_fields),
                expected_field_bytes
            );

            let exact = ReplayLimits::default()
                .with_input_bytes(u64::try_from(measured).expect("small family-incomplete result"));
            assert!(read_bounded(replay(), exact).is_ok());
            let one_short = ReplayLimits::default().with_input_bytes(
                u64::try_from(measured - 1).expect("small family-incomplete result"),
            );
            assert!(matches!(
                read_bounded(replay(), one_short),
                Err(BoundExceeded { bound, actual })
                    if bound == one_short.input_bytes
                        && actual == u128::try_from(measured).expect("small family-incomplete result")
            ));
        }
    }

    fn witness_cause(
        given: Option<SeparatingWitnessRecord>,
        derived: Option<SeparatingWitnessRecord>,
        failure: WitnessFailure,
    ) -> DisagreementCause {
        DisagreementCause::Witness {
            proved: ReplayResultVerdict::from_category(Category::Violation),
            replayed: ReplayResultVerdict::from_category(Category::Violation),
            given: given.map(Box::new),
            derived: derived.map(Box::new),
            failure,
        }
    }

    /// FR-069-AC-4 (TC-178): a replay-parity cause measures every
    /// variable-length member it carries -- both nested witness records, and
    /// each failure's location, strings and refusal fields -- so none of it
    /// escapes the reader bound. Each expected total is summed from the
    /// parts independently of `measured_bytes`.
    #[trace("TC-178", "FR-069-AC-4")]
    #[test]
    fn a_disagreement_cause_measures_its_records_and_failure() {
        let one = record(vec!["a"]).measured_bytes();
        let two = record(vec!["a", "bb"]).measured_bytes();
        assert!(one > 0 && two > one);

        let verdicts = DisagreementCause::Verdicts {
            proved: ReplayResultVerdict::from_category(Category::Violation),
            replayed: ReplayResultVerdict::from_category(Category::Success),
        };
        assert_eq!(verdicts.measured_bytes(), 0);

        let mismatch = witness_cause(
            Some(record(vec!["a"])),
            Some(record(vec!["a", "bb"])),
            WitnessFailure::Mismatch,
        );
        assert_eq!(mismatch.measured_bytes(), one + two);

        let undefined = witness_cause(
            None,
            None,
            WitnessFailure::Separation {
                step: SeparationStep::Body,
                reason: SeparationReason::UndefinedEvaluation {
                    expression: Location::at(
                        Origin::Body {
                            function: "check".to_owned(),
                            index: 0,
                        },
                        &[1, 2, 3],
                    ),
                    cause: "division-by-zero".to_owned(),
                },
            },
        );
        assert_eq!(
            undefined.measured_bytes(),
            "check".len() + 3 * std::mem::size_of::<usize>() + "division-by-zero".len()
        );

        let refused = witness_cause(
            None,
            None,
            WitnessFailure::Separation {
                step: SeparationStep::Domain,
                reason: SeparationReason::Refused(SeparationRefusal {
                    code: "invalid_runtime_input".to_owned(),
                    cause: "invalid-value".to_owned(),
                    fields: BTreeMap::from([("path".to_owned(), "/x/y".to_owned())]),
                }),
            },
        );
        assert_eq!(
            refused.measured_bytes(),
            "invalid_runtime_input".len() + "invalid-value".len() + "path".len() + "/x/y".len()
        );
    }

    /// FR-072-AC-1 (TC-189): a `Witness`-arm agreement settles
    /// `ReproducedWithEvaluatedWitness`, an `Input`-arm agreement settles
    /// `ReproducedWithoutWitness`, the two are distinct values, and the two
    /// arm-result types are structurally distinct (no shared conversion; an
    /// `Input`-arm result's record field does not exist at all, so a call
    /// site expecting `WitnessArmResult::record()` cannot be satisfied by
    /// `InputArmResult`, which has no such method).
    /// A resolved region's measured bytes are its source's authority and
    /// identity lengths: `registry` 8 + `pkg-a` 5 = 13.
    #[test]
    fn common_measured_bytes_counts_each_source_member() {
        assert_eq!(common_measured_bytes(&regions()), 13);
    }

    /// A disagreement's retained failure text is part of the replay result
    /// whose reader limit is checked.
    #[trace("TC-191", "FR-072-AC-5")]
    #[test]
    fn bounded_replay_counts_disagreement_evidence() {
        let verdict = ReplayResultVerdict::from_category(Category::Violation);
        let replay = ReplayResult::Witness(WitnessArmResult::settle(
            verdict,
            verdict,
            Category::Violation,
            Some(EvaluatedValue::Boolean(false)),
            WitnessCheck::Disagrees {
                given: None,
                derived: None,
                failure: WitnessFailure::Separation {
                    step: SeparationStep::Body,
                    reason: SeparationReason::Refused(SeparationRefusal {
                        code: "invalid_runtime_input".to_owned(),
                        cause: "x".repeat(DEFAULT_INPUT_BYTES + 1),
                        fields: BTreeMap::new(),
                    }),
                },
            },
            Vec::new(),
            charges(),
        ));
        assert!(read_bounded(replay, ReplayLimits::default()).is_err());
    }

    fn limit_with_next_charge(digits: &str) -> Incomplete {
        Incomplete {
            limit_kind: filament_exact::LimitKind::WorkUnits,
            limit: 1,
            consumed: 1,
            next_charge: digits.parse().unwrap(),
            charge_point: filament_exact::ChargePoint::TextInputBytes,
        }
    }

    /// Both replay arms measure the mathematical integer retained in their
    /// optional incomplete record, including the exact one-byte boundary.
    #[trace("TC-191", "FR-072-AC-5")]
    #[test]
    fn bounded_replay_counts_next_charge_on_both_arms() {
        for arm in ["witness", "input"] {
            let make = |digits| match arm {
                "witness" => ReplayResult::Witness(
                    WitnessArmResult::settle_range_violation(None, Vec::new(), charges())
                        .with_limit(limit_with_next_charge(digits)),
                ),
                "input" => ReplayResult::Input(
                    InputArmResult::settle_range_violation(None, Vec::new(), charges())
                        .with_limit(limit_with_next_charge(digits)),
                ),
                _ => unreachable!(),
            };
            let limits = ReplayLimits::default().with_input_bytes(1);
            assert!(read_bounded(make("9"), limits).is_ok(), "{arm}");
            assert!(
                matches!(
                    read_bounded(make("99"), limits),
                    Err(BoundExceeded {
                        bound: 1,
                        actual: 2
                    })
                ),
                "{arm}"
            );
        }
    }

    #[trace("TC-189", "FR-072-AC-1")]
    #[test]
    fn tc_189_witness_and_input_arms_stay_distinct() {
        let witness_result = WitnessArmResult::settle(
            ReplayResultVerdict::from_category(Category::Success),
            ReplayResultVerdict::from_category(Category::Success),
            Category::Success,
            Some(EvaluatedValue::Boolean(true)),
            agrees(record(vec!["field"])),
            regions(),
            charges(),
        );
        let input_result = InputArmResult::settle(
            ReplayResultVerdict::from_category(Category::Success),
            ReplayResultVerdict::from_category(Category::Success),
            Category::Success,
            Some(EvaluatedValue::Boolean(true)),
            WitnessCheck::Agrees(None),
            regions(),
            charges(),
        );

        assert_eq!(
            witness_result.settlement(),
            WitnessSettlement::ReproducedWithEvaluatedWitness
        );
        assert_eq!(
            input_result.settlement(),
            InputSettlement::ReproducedWithoutWitness
        );

        // Structurally distinct types: a function requiring a
        // `WitnessArmResult` cannot be called with `input_result` -- there
        // is no `From`/`TryFrom`/`Into` between them to attempt.
        fn requires_witness_arm(_: &WitnessArmResult) {}
        requires_witness_arm(&witness_result);
        // requires_witness_arm(&input_result); // would not compile: no conversion exists.
        let _ = &input_result;
    }

    /// FR-072-AC-2 (TC-190): a proved/replayed verdict disagreement settles
    /// `Inconclusive` with a typed [`DisagreementCause`]; the only public
    /// constructor is `settle`, which computes this from the two verdicts
    /// with no way to override it into an agreement.
    #[trace("TC-190", "FR-072-AC-2")]
    #[test]
    fn tc_190_disagreement_settles_inconclusive_and_is_never_repaired() {
        let disagreeing = WitnessArmResult::settle(
            ReplayResultVerdict::from_category(Category::Success),
            ReplayResultVerdict::from_category(Category::Refusal),
            Category::Refusal,
            Some(EvaluatedValue::Boolean(false)),
            agrees(record(vec!["field"])),
            regions(),
            charges(),
        );
        assert_eq!(disagreeing.settlement(), WitnessSettlement::Inconclusive);
        assert!(
            matches!(disagreeing.disagreement(), Some(DisagreementCause::Verdicts { proved, replayed })
            if *proved == ReplayResultVerdict::from_category(Category::Success)
                && *replayed == ReplayResultVerdict::from_category(Category::Refusal))
        );
        // A disagreement never carries a decisive record.
        assert!(disagreeing.record().is_none());

        let disagreeing_input = InputArmResult::settle(
            ReplayResultVerdict::from_category(Category::Success),
            ReplayResultVerdict::from_category(Category::Refusal),
            Category::Refusal,
            Some(EvaluatedValue::Boolean(false)),
            WitnessCheck::Agrees(None),
            regions(),
            charges(),
        );
        assert_eq!(
            disagreeing_input.settlement(),
            InputSettlement::Inconclusive
        );
    }

    /// FR-072-AC-2, FR-098-AC-5 (TC-190): a replay that completed no value
    /// settles `Inconclusive` on either arm even when the two verdicts
    /// agree -- nothing decides it -- with a `NoValue` cause and no record.
    #[trace("TC-190", "FR-072-AC-2")]
    #[test]
    fn tc_190_a_replay_with_no_value_never_agrees() {
        let violation = ReplayResultVerdict::from_category(Category::Violation);
        let witness = WitnessArmResult::settle(
            violation,
            violation,
            Category::Violation,
            None,
            WitnessCheck::Agrees(None),
            regions(),
            charges(),
        );
        assert_eq!(witness.settlement(), WitnessSettlement::Inconclusive);
        assert!(
            matches!(witness.disagreement(), Some(DisagreementCause::NoValue { proved, replayed })
            if *proved == violation && *replayed == violation)
        );
        assert!(witness.record().is_none());
        assert_eq!(witness.value(), None);

        let input = InputArmResult::settle(
            violation,
            violation,
            Category::Violation,
            None,
            WitnessCheck::Agrees(None),
            regions(),
            charges(),
        );
        assert_eq!(input.settlement(), InputSettlement::Inconclusive);
        assert_eq!(
            input.disagreement().map(DisagreementCause::replayed),
            Some(Some(violation))
        );
    }

    /// FR-072-AC-4 (TC-192): a minimal function-application exemplar,
    /// standing in for #217's real integration, is fully representable
    /// with only the FR-069 through FR-072 types -- no new witness or
    /// replay type is defined for it. A second, structurally different
    /// function (different arity) reuses the identical types unchanged.
    ///
    /// N1: no `#[trace]` tag -- TC-192's literal claim ("no fifth type is
    /// defined for #217's exemplar") is a fact about #217's own, separate
    /// repository scope that nothing runnable in this repo can observe.
    #[test]
    fn tc_192_function_exemplar_reuses_the_four_types_with_none_new() {
        use crate::proof_result::{
            read_backend_provider_envelope, BackendProviderSource, TerminalRecord, TerminalValue,
        };
        use crate::witness::{origin, NoPayload, Witness, WitnessEnvelope, WitnessPacket};
        use filament_exact::Identifier;
        use filament_semantic_value::provenance::OccurrenceKey;
        use fsl_foundation::QualifiedName;

        // FR-069: a proof-result envelope for a `Counterexample` Kani run.
        let proof_source = BackendProviderSource {
            backend_identity: "kani-backend-1".to_owned(),
            items: vec![TerminalRecord::from_value(
                fsl_foundation::RequestIndex::new(0),
                TerminalValue::Refuted,
            )],
        };
        let proof_envelopes =
            read_backend_provider_envelope(&proof_source, crate::ReplayLimits::default()).unwrap();
        assert_eq!(proof_envelopes[0].category(), Category::Violation);

        // FR-070: a witness envelope decoding a function call's
        // counterexample, built for two structurally different functions
        // (one and two arguments) to confirm no per-arity type is needed.
        let build_witness_envelope =
            |function_name: &str, values: &str| -> WitnessEnvelope<NoPayload> {
                let witness =
                    Witness::parse(format!("<<<assertion|harness|check|{values}>>>")).unwrap();
                let packet = WitnessPacket::<NoPayload> {
                    obligation_identity: Some(crate::ObligationIdentity::new(
                        crate::test_support::fixture_node(2),
                        None,
                        0,
                    )),
                    occurrence_key: Some(OccurrenceKey::new(
                        crate::test_support::fixture_node(3),
                        origin("reference", 0),
                    )),
                    clause_node: Some(crate::test_support::fixture_node(4)),
                    replay_target: crate::ReplayTargetMembers::function(
                        QualifiedName::new(vec![
                            Identifier::new("module").unwrap(),
                            Identifier::new(function_name).unwrap(),
                        ])
                        .unwrap(),
                    ),
                    profile_selections: Some(vec![]),
                    run_limits: Some(charges()),
                    declared_domains: Some(vec![]),
                    backend: Some("kani-backend-1".to_owned()),
                    trace_position: Some(None),
                    source: Some(crate::EnvelopeSource::Witness(witness)),
                    family_payload: Some(NoPayload),
                };
                WitnessEnvelope::reconstruct(packet, crate::ReplayLimits::default()).unwrap()
            };
        let one_arg = build_witness_envelope("one_arg_fn", "x=1");
        let two_arg = build_witness_envelope("two_arg_fn", "x=1;y=2");
        for envelope in [&one_arg, &two_arg] {
            let Some(function) = envelope.replay_target().as_function() else {
                panic!("the packet's target is a function");
            };
            assert_eq!(function.segments().len(), 2);
        }

        // FR-072: the replay result, built with exactly this module's own
        // types -- no fifth type is defined anywhere in this test.
        let result = ReplayResult::Witness(WitnessArmResult::settle(
            ReplayResultVerdict::from_category(Category::Violation),
            ReplayResultVerdict::from_category(Category::Violation),
            Category::Violation,
            Some(EvaluatedValue::Boolean(true)),
            agrees(record(vec!["x"])),
            regions(),
            charges(),
        ));
        assert!(matches!(result, ReplayResult::Witness(_)));
    }
}

#[cfg(test)]
mod clock_reference_tests {
    use super::value_bytes;
    use crate::test_clock_reference::clock_reference;
    use ix_trace_rs::trace;

    /// FR-230-AC-71: a clock-place reference is measured by its identity: the
    /// fixed 64 bytes and the place text.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_is_measured_by_its_place_text() {
        let value = clock_reference();
        let filament_exact::Value::ClockReference(reference) = &value else {
            panic!("a clock reference");
        };
        assert_eq!(value_bytes(&value), 64 + reference.text().len());
    }
}
