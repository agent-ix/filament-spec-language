// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-070 (ADR-013 O-25): the typed counterexample/witness envelope.
//!
//! Two nested types, matching ADR-013 O-25's own split:
//!
//! - [`Witness`] is the backend witness: exactly one stored field, the
//!   admitted transcript, with every other witness fact derived from it on
//!   every call. [`Witness::decode`] reads its typed [`WitnessValue`]s
//!   against the caller's [`WitnessBinding`]s. CG's backend adapter parses
//!   a backend run into the transcript [`Witness::parse`] admits.
//! - [`WitnessEnvelope`] is the common ADR-013 O-25 carrier: every member
//!   FR-070's Behavior section lists, plus the [`FamilyPayload`] extension
//!   point a family (starting with #186's state `forall`) attaches its own
//!   typed payload through.

use crate::target::ReplayTargetMembersExt as _;
use filament_exact::NodeKey;
use std::fmt;

#[cfg(test)]
use filament_exact::Origin;
use filament_exact::ValueLimits;

use crate::bounds::{BoundExceeded, ReplayLimits};
use crate::identity::{DeclaredDomain, ProfileSelection, TracePosition};
use crate::target::{
    ModelSubjectTarget, ReplayTarget, ReplayTargetMembers, TargetMember, TargetSelectionRefusal,
};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::bound::FiniteBound;
use fsl_foundation::BackendId;
use fsl_package_base::ObligationIdentity;
use ix_trace_rs::implements;

mod value;
mod value_text;
pub use value::{QuantityMagnitude, WitnessField, WitnessSlot, WitnessValue};
pub use value_text::{BoundedWitnessReadError, EntryFault, EntryReadError, ValueTextError};

// ---------------------------------------------------------------------------
// `Witness`: the one-stored-field transcript carrier (ADR-013 O-25, QC-13).
// ---------------------------------------------------------------------------

/// [`Witness::parse`]'s admission failure.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum MalformedTranscript {
    /// The transcript names no assertion block at all.
    #[error("transcript names no assertion block")]
    NoAssertionBlock,
    /// The transcript names more than one assertion block.
    #[error("transcript names more than one assertion block")]
    MultipleAssertionBlocks,
    /// The transcript's one block is a cover-playback (or other non-assertion)
    /// block, never admitted.
    #[error("transcript names a cover-playback block, not an assertion block")]
    NotAnAssertionBlock,
    /// The transcript carries bytes outside its single assertion block.
    #[error("transcript carries bytes outside its single assertion block")]
    Untrimmed,
}

/// A transcript entry that is not a `name=value` pair.
#[derive(Clone, Copy, Debug, thiserror::Error)]
#[error("`{0}` is not a `name=value` pair")]
struct NotAPair<'a>(&'a str);

/// The admitted backend witness (ADR-013 O-25). Exactly one field: the
/// selected, trimmed assertion-block transcript. `harness_symbol()`,
/// `check()`, `check_text()`, `concrete_values()` and `decode` each
/// recompute their answer from `transcript` on every call; none is cached
/// alongside it, so no code path can leave a derived fact disagreeing with
/// the stored transcript (FR-070-AC-1).
///
/// filament:canonical
#[derive(Clone, Eq, PartialEq)]
pub struct Witness {
    transcript: String,
}

impl Witness {
    /// Admit `transcript`: it must contain exactly one assertion block, and
    /// the whole string must be exactly that block (no leading or trailing
    /// bytes). A cover-playback block, zero blocks, more than one block, or
    /// extra surrounding bytes each refuse; none produces a
    /// partially-built `Witness`.
    #[ix_trace_rs::string_edge]
    pub fn parse(transcript: impl Into<String>) -> Result<Self, MalformedTranscript> {
        let transcript = transcript.into();
        let blocks = find_blocks(&transcript);
        let block = match blocks.as_slice() {
            [] => return Err(MalformedTranscript::NoAssertionBlock),
            [only] => *only,
            _ => return Err(MalformedTranscript::MultipleAssertionBlocks),
        };
        if block != transcript {
            return Err(MalformedTranscript::Untrimmed);
        }
        let fields = parse_block(block).ok_or(MalformedTranscript::NoAssertionBlock)?;
        if fields.kind != "assertion" {
            return Err(MalformedTranscript::NotAnAssertionBlock);
        }
        Ok(Self { transcript })
    }

    /// The full, unredacted transcript. A typed accessor (FR-073): always
    /// returns the complete content, unaffected by `Debug`/`Display`'s
    /// redaction.
    pub fn transcript(&self) -> &str {
        &self.transcript
    }

    fn fields(&self) -> BlockFields<'_> {
        parse_block(&self.transcript).expect("an admitted transcript always re-parses")
    }

    /// The harness symbol, recomputed from the stored transcript.
    pub fn harness_symbol(&self) -> &str {
        self.fields().harness
    }

    /// The check kind (always `"assertion"` for an admitted `Witness`),
    /// recomputed from the stored transcript.
    pub fn check(&self) -> &str {
        self.fields().kind
    }

    /// The check's text, recomputed from the stored transcript.
    pub fn check_text(&self) -> &str {
        self.fields().check_text
    }

    /// The transcript's raw `(name, value text)` entries, split but not yet
    /// parsed -- an entry whose text does not parse still appears here,
    /// unlike [`Self::concrete_values`], so [`Self::decode`] can tell "no
    /// entry names this parameter" apart from "an entry names it but its
    /// value is malformed". An entry that is not a `name=value` pair is its
    /// own `Err`, so decode can refuse it rather than drop it.
    fn raw_bindings(&self) -> Vec<Result<(&str, &str), NotAPair<'_>>> {
        self.fields()
            .values
            .split(';')
            .filter(|entry| !entry.is_empty())
            .map(|entry| entry.split_once('=').ok_or(NotAPair(entry)))
            .collect()
    }

    /// The transcript's concrete `(name, value)` bindings, recomputed from
    /// the stored transcript on every call, read without a schema: an entry
    /// that is not a `name=value` pair, or whose value does not parse as an
    /// integer, is skipped here, where
    /// [`Self::decode`] reads each entry as its binding's declared type and
    /// refuses a malformed one.
    pub fn concrete_values(&self) -> Vec<(String, i128)> {
        self.raw_bindings()
            .into_iter()
            .filter_map(|entry| {
                let (name, value) = entry.ok()?;
                Some((name.to_owned(), value.parse().ok()?))
            })
            .collect()
    }

    /// The transcript's values for `bindings`, one typed [`WitnessValue`]
    /// per binding, in `bindings` order (ADR-013 O-25: harness argument
    /// order equals `arguments` order). Each transcript entry is joined to
    /// the binding whose parameter node id it names, never by position,
    /// and its text is read as the binding's declared
    /// [`WitnessValueType`]. Refuses with [`DecodeRefusal::MalformedEntry`]
    /// when an entry is not a `name=value` pair, [`DecodeRefusal::Unbound`]
    /// when an entry names no binding's parameter,
    /// [`DecodeRefusal::Duplicate`] when a parameter has more than one entry,
    /// [`DecodeRefusal::EntryOrder`] when the entries are not in strictly
    /// ascending parameter node id order (FR-070), [`DecodeRefusal::Missing`]
    /// when a binding's parameter has no entry, and
    /// [`DecodeRefusal::Malformed`] when an entry's text is not a value of
    /// the binding's type. No refusal leaves a partial result. A stop under
    /// the caller's `bounds` or `storage` is [`DecodeRefusal::Stopped`].
    pub fn decode(
        &self,
        bindings: &[WitnessBinding],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Vec<WitnessValue>, DecodeRefusal> {
        self.decode_optional(bindings, |_| false, bounds, storage)
            .map(|values| values.into_iter().flatten().collect())
    }
}

/// Internal operations on [`Witness`] used by higher replay layers.
#[doc(hidden)]
pub trait WitnessExt: Sized {
    /// [`Self::decode`] where a binding for which `optional` holds may have
    /// no entry: its slot is `None` rather than [`DecodeRefusal::Missing`]
    /// (FR-098 "unread parameters"). Every other refusal is `decode`'s.
    fn decode_optional(
        &self,
        bindings: &[WitnessBinding],
        optional: impl Fn(&WitnessBinding) -> bool,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Vec<Option<WitnessValue>>, DecodeRefusal>;
}

impl WitnessExt for Witness {
    fn decode_optional(
        &self,
        bindings: &[WitnessBinding],
        optional: impl Fn(&WitnessBinding) -> bool,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Vec<Option<WitnessValue>>, DecodeRefusal> {
        let entries = self
            .raw_bindings()
            .into_iter()
            .collect::<Result<Vec<_>, _>>()
            .map_err(|NotAPair(entry)| DecodeRefusal::MalformedEntry(entry.to_owned()))?;
        let named = entries
            .iter()
            .map(|(name, text)| {
                parameter_node(name, bounds, storage)
                    .map_err(DecodeRefusal::Stopped)?
                    .map(|node| (node, *name, *text))
                    .ok_or_else(|| DecodeRefusal::Unbound((*name).to_owned()))
            })
            .collect::<Result<Vec<_>, _>>()?;
        if let Some((_, name, _)) = named
            .iter()
            .find(|(node, _, _)| !bindings.iter().any(|bound| bound.parameter == *node))
        {
            return Err(DecodeRefusal::Unbound((*name).to_owned()));
        }
        for binding in bindings {
            if named
                .iter()
                .filter(|(node, _, _)| *node == binding.parameter)
                .count()
                > 1
            {
                return Err(DecodeRefusal::Duplicate(binding.parameter.clone()));
            }
        }
        for pair in named.windows(2) {
            if let [(before, _, _), (after, name, _)] = pair {
                if after <= before {
                    return Err(DecodeRefusal::EntryOrder((*name).to_owned()));
                }
            }
        }
        bindings
            .iter()
            .map(|binding| {
                let Some((_, _, text)) =
                    named.iter().find(|(node, _, _)| *node == binding.parameter)
                else {
                    return if optional(binding) {
                        Ok(None)
                    } else {
                        Err(DecodeRefusal::Missing(binding.parameter.clone()))
                    };
                };
                binding
                    .value_type
                    .read(text, bounds, storage)
                    .map(Some)
                    .map_err(|error| match error {
                        EntryReadError::Fault(fault) => DecodeRefusal::Malformed {
                            parameter: binding.parameter.clone(),
                            value_type: binding.value_type,
                            fault,
                        },
                        EntryReadError::Stopped(stop) => DecodeRefusal::Stopped(stop),
                    })
            })
            .collect()
    }
}

/// The parameter node a transcript entry's name spells: the percent-decoded
/// name is the node's compact JSON object. A name that spells no node is
/// `None`; a stop of the read under the caller's bounds is a stop.
pub(crate) fn parameter_node(
    name: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<NodeKey>, filament_exact::Stop> {
    let Some(json) = percent_decode(name, bounds)? else {
        return Ok(None);
    };
    match fsl_foundation::node_wire::node_key_from_text(&json, bounds, storage) {
        Ok(node) => Ok(Some(node)),
        Err(filament_exact::Stop::Semantic(_)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

fn percent_decode(
    text: &str,
    bounds: &filament_exact::Bounds,
) -> Result<Option<String>, filament_exact::Stop> {
    let raw = text.as_bytes();
    let mut bytes = Vec::with_capacity(raw.len());
    let mut index = 0;
    while let Some(&byte) = raw.get(index) {
        bounds.poll()?;
        if byte == b'%' {
            let Some(pair) = text.get(index + 1..index + 3) else {
                return Ok(None);
            };
            if !pair
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_lowercase())
            {
                return Ok(None);
            }
            let Ok(decoded) = u8::from_str_radix(pair, 16) else {
                return Ok(None);
            };
            bytes.push(decoded);
            index += 3;
        } else {
            bytes.push(byte);
            index += 1;
        }
    }
    utf8_from_bytes(&bytes, bounds)
}

fn utf8_from_bytes(
    bytes: &[u8],
    bounds: &filament_exact::Bounds,
) -> Result<Option<String>, filament_exact::Stop> {
    let mut text = String::with_capacity(bytes.len());
    let mut index = 0;
    while let Some(&lead) = bytes.get(index) {
        bounds.poll()?;
        let width = match lead {
            0x00..=0x7f => 1,
            0xc2..=0xdf => 2,
            0xe0..=0xef => 3,
            0xf0..=0xf4 => 4,
            _ => return Ok(None),
        };
        let Some(end) = index.checked_add(width) else {
            return Ok(None);
        };
        let Some(sequence) = bytes.get(index..end) else {
            return Ok(None);
        };
        let Ok(character) = std::str::from_utf8(sequence) else {
            return Ok(None);
        };
        text.push_str(character);
        index = end;
    }
    Ok(Some(text))
}

/// The declared type of one harness argument (ADR-013 O-25): how its
/// transcript entry is read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WitnessValueType {
    /// A Boolean, written `0` (`false`) or `1` (`true`) in a transcript, as
    /// a backend's one-byte encoding carries it.
    Boolean,
    /// A signed 128-bit integer (FR-091's i128 ceiling), written in decimal
    /// in a transcript.
    I128,
    /// Every other parameter: a witness value text (FR-070), the escaped RFC
    /// 8785 encoding of the value in its typed canonical form.
    Canonical,
}

impl WitnessValueType {
    /// `text` as a value of this type, or the fault that makes it none.
    #[ix_trace_rs::string_edge]
    fn read(
        self,
        text: &str,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<WitnessValue, EntryReadError> {
        match self {
            Self::Boolean => match text {
                "0" => Ok(WitnessValue::Boolean(false)),
                "1" => Ok(WitnessValue::Boolean(true)),
                _ => Err(EntryFault::Scalar.into()),
            },
            Self::I128 => text
                .parse()
                .map(WitnessValue::Integer)
                .map_err(|_| EntryFault::Scalar.into()),
            Self::Canonical => WitnessValue::from_value_text(text, bounds, storage),
        }
    }
}

/// One declared harness argument [`Witness::decode`] reads: the parameter
/// node id the transcript entry names, and the argument's declared type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WitnessBinding {
    /// The parameter this argument binds.
    pub parameter: NodeKey,
    /// The argument's declared primitive type.
    pub value_type: WitnessValueType,
}

/// [`Witness::decode`]'s structured refusal. Each join failure is its own
/// variant, so a malformed value is never reported as an absent one.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DecodeRefusal {
    /// No transcript entry names this parameter.
    #[error("no witness entry for parameter {node_0}", node_0 = fsl_foundation::identity_text::node_for_message(&.0))]
    Missing(NodeKey),
    /// More than one transcript entry names this parameter.
    #[error("more than one witness entry for parameter {node_0}", node_0 = fsl_foundation::identity_text::node_for_message(&.0))]
    Duplicate(NodeKey),
    /// A transcript entry names no binding's parameter.
    #[error("witness entry {0:?} names no bound parameter")]
    Unbound(String),
    /// A transcript entry is not a `name=value` pair.
    #[error("witness entry {0:?} is not a name=value pair")]
    MalformedEntry(String),
    /// A transcript entry's text is not a value of its binding's type. It
    /// names the parameter and the fault, never the entry's content
    /// (FR-073).
    #[error("witness entry for parameter {parameter} is not a {value_type:?} value: {fault:?}", parameter = fsl_foundation::identity_text::node_for_message(&.parameter))]
    Malformed {
        /// The parameter the entry names.
        parameter: NodeKey,
        /// The binding's declared type.
        value_type: WitnessValueType,
        /// What is wrong with the entry.
        fault: EntryFault,
    },
    /// The transcript's entries are not in strictly ascending parameter node
    /// id order; this names the first entry out of order (FR-070).
    #[error("witness entry {0:?} is out of ascending node id order")]
    EntryOrder(String),
    /// The decode stopped under the caller's bounds or storage; the
    /// transcript is neither accepted nor judged.
    #[error("witness decode stopped: {0:?}")]
    Stopped(filament_exact::Stop),
}

/// FR-073: `Debug` never reproduces the full transcript -- only a bounded
/// descriptor (its byte length).
impl fmt::Debug for Witness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Witness")
            .field("transcript_len", &self.transcript.len())
            .finish()
    }
}

/// FR-073: `Display` never reproduces the full transcript either.
impl fmt::Display for Witness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "witness({} bytes)", self.transcript.len())
    }
}

struct BlockFields<'a> {
    kind: &'a str,
    harness: &'a str,
    check_text: &'a str,
    values: &'a str,
}

/// This module's transcript grammar: a block is
/// `<<<kind|harness|check_text|values>>>`, `values` a `;`-separated list
/// of `name=value` entries, `name` a parameter node id. It carries exactly
/// the structure ADR-013 O-25 admission and decode read: a cover/assertion
/// kind distinction, a single trimmed block, and per-parameter entries.
fn find_blocks(text: &str) -> Vec<&str> {
    let mut blocks = Vec::new();
    let mut offset = 0;
    while let Some(start) = text[offset..].find("<<<") {
        let start = offset + start;
        if let Some(end_rel) = text[start..].find(">>>") {
            let end = start + end_rel + 3;
            blocks.push(&text[start..end]);
            offset = end;
        } else {
            break;
        }
    }
    blocks
}

#[ix_trace_rs::string_edge]
fn parse_block(block: &str) -> Option<BlockFields<'_>> {
    let inner = block.strip_prefix("<<<")?.strip_suffix(">>>")?;
    let mut parts = inner.splitn(4, '|');
    let kind = parts.next()?;
    let harness = parts.next()?;
    let check_text = parts.next()?;
    let values = parts.next().unwrap_or("");
    Some(BlockFields {
        kind,
        harness,
        check_text,
        values,
    })
}

// ---------------------------------------------------------------------------
// `EnvelopeSource`, `WitnessEnvelope<P>`: the common O-25 carrier.
// ---------------------------------------------------------------------------

/// A counterexample's canonical assignment when it did not come from a
/// backend transcript (the `EnvelopeSource::Input` arm): a parameter's wire
/// node id and its typed concrete value.
#[derive(Debug, Eq, PartialEq)]
pub struct CanonicalAssignment {
    /// The parameter this assignment binds.
    pub parameter: NodeKey,
    /// The parameter's concrete value.
    pub value: WitnessValue,
}

impl CanonicalAssignment {
    /// A copy of the assignment under the caller's bounds and storage.
    ///
    /// # Errors
    /// The kernel stop of a copied value.
    pub fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            parameter: self.parameter.clone(),
            value: self.value.checked_copy(bounds, storage)?,
        })
    }
}

/// The non-recursive source nested inside a counterexample envelope. An
/// observed temporal envelope may be a request source, but cannot itself
/// contain another observed temporal envelope (FR-070/FR-331).
#[derive(Eq, PartialEq)]
pub enum EnvelopeSource {
    /// Replay derives its input from a backend transcript.
    Witness(Witness),
    /// Replay derives its input from canonical assignments.
    Input(Vec<CanonicalAssignment>),
    /// The typed FR-128 model-trace source; its counterexample is the
    /// envelope's family payload, not an FR-323 source member.
    ModelTrace,
}

impl EnvelopeSource {
    /// A copy of the source under the caller's bounds and storage; the
    /// assignment list is reserved before it grows.
    ///
    /// # Errors
    /// The kernel stop of a copied assignment or of the list's allocation.
    pub fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(match self {
            Self::Witness(witness) => Self::Witness(witness.clone()),
            Self::Input(assignments) => {
                let mut copied = Vec::new();
                copied.try_reserve_exact(assignments.len()).map_err(|_| {
                    filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                        requested_bytes: assignments
                            .len()
                            .saturating_mul(std::mem::size_of::<CanonicalAssignment>()),
                    })
                })?;
                for assignment in assignments {
                    copied.push(assignment.checked_copy(bounds, storage)?);
                }
                Self::Input(copied)
            }
            Self::ModelTrace => Self::ModelTrace,
        })
    }

    pub(crate) fn measured_bytes(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<usize, filament_exact::Stop> {
        Ok(match self {
            Self::Witness(witness) => witness.transcript().len(),
            Self::Input(assignments) => measured_assignments(assignments, bounds, storage)?,
            Self::ModelTrace => 0,
        })
    }
}

#[implements("FR-070-AC-11")]
pub(crate) fn measured_assignments(
    assignments: &[CanonicalAssignment],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<usize, filament_exact::Stop> {
    measured_assignments_with(assignments, &mut || Ok(()), bounds, storage)
}

#[implements("FR-121-AC-43")]
pub(crate) fn measured_assignments_with(
    assignments: &[CanonicalAssignment],
    poll: &mut dyn FnMut() -> Result<(), filament_exact::CancelCause>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<usize, filament_exact::Stop> {
    let mut total = 0usize;
    for assignment in assignments {
        poll().map_err(|cause| filament_exact::Stop::Cancelled { cause })?;
        total = total.saturating_add(32_usize.saturating_add(match &assignment.value {
            WitnessValue::Boolean(_) => 8,
            WitnessValue::Integer(_) => 16,
            other => other.value_text_len(bounds, storage)?,
        }));
    }
    Ok(total)
}

#[implements("FR-073-AC-3")]
pub(crate) fn fmt_input_source(
    assignments: &[CanonicalAssignment],
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    f.debug_struct("Input")
        .field("entries", &assignments.len())
        .finish()
}

impl fmt::Debug for EnvelopeSource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Witness(witness) => f.debug_tuple("Witness").field(witness).finish(),
            Self::Input(assignments) => fmt_input_source(assignments, f),
            Self::ModelTrace => f.write_str("ModelTrace"),
        }
    }
}

pub use crate::witness_payload::FamilyPayload;

/// The payload for a family with nothing of its own to attach (e.g. a
/// function-application exemplar, TC-192).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct NoPayload;
impl FamilyPayload for NoPayload {}

// FR-116: the `ProtocolClause` family's own payload, a frame counterexample.
mod frame;
pub use crate::target::FrameOperation;
pub use frame::{ClaimedChange, FrameCounterexample};

/// FR-070/ADR-013 O-25: the typed counterexample/witness envelope, generic
/// over its family-owned payload `P` (the extension point FR-070-AC-5
/// requires). Every field below is one of ADR-013 O-25's own listed
/// members; there is no `String`-keyed or otherwise untyped extra field.
///
/// `derive(Debug)` is safe here for FR-073: the bulk-content fields this
/// type can carry are the transcript (through `source`'s
/// `EnvelopeSource::Witness(Witness)` arm) and the canonical assignment
/// values (through `source`'s `EnvelopeSource::Input(Vec<CanonicalAssignment>)`
/// arm), and [`EnvelopeSource`] implements its own redacted `Debug` covering
/// both arms -- the derive here delegates to that impl for the nested field
/// rather than dumping raw content itself.
#[derive(Debug, Eq, PartialEq)]
pub struct WitnessEnvelope<P: FamilyPayload> {
    obligation_identity: ObligationIdentity,
    occurrence_key: OccurrenceKey,
    clause_node: NodeKey,
    replay_target: ReplayTarget,
    profile_selections: Vec<ProfileSelection>,
    run_limits: ValueLimits,
    declared_domains: Vec<DeclaredDomain>,
    backend: BackendId,
    trace_position: Option<TracePosition>,
    source: EnvelopeSource,
    family_payload: P,
}

impl<P: FamilyPayload> WitnessEnvelope<P> {
    /// The CG-computed obligation identity this counterexample belongs to.
    pub fn obligation_identity(&self) -> ObligationIdentity {
        self.obligation_identity.clone()
    }
    /// The occurrence key this counterexample was produced at.
    pub fn occurrence_key(&self) -> &OccurrenceKey {
        &self.occurrence_key
    }
    /// The clause node this counterexample witnesses against.
    pub fn clause_node(&self) -> &NodeKey {
        &self.clause_node
    }
    /// The typed replay selector. Model-subject selectors are internal and
    /// intentionally have no FR-323 wire member.
    pub fn replay_target(&self) -> &ReplayTarget {
        &self.replay_target
    }
    /// The typed model selector used by an internal model-derived replay.
    pub fn model_subject_target(&self) -> Option<&ModelSubjectTarget> {
        match &self.replay_target {
            ReplayTarget::ModelSubject(target) => Some(target),
            _ => None,
        }
    }
    /// The semantic profile selections in effect for the proving run.
    pub fn profile_selections(&self) -> &[ProfileSelection] {
        &self.profile_selections
    }
    /// The proving run's `filament.value.accounting/v1` limits (ADR-014 B-2).
    /// They are resource limits, not proof bounds: the finite domains the
    /// run was requested over are [`Self::declared_domains`].
    pub fn run_limits(&self) -> ValueLimits {
        self.run_limits
    }
    /// The parameter domains declared for the proving run.
    pub fn declared_domains(&self) -> &[DeclaredDomain] {
        &self.declared_domains
    }
    /// The backend that produced this counterexample.
    pub fn backend(&self) -> &BackendId {
        &self.backend
    }
    /// The trace position this counterexample was produced at, if the
    /// backend reported one.
    pub fn trace_position(&self) -> Option<&TracePosition> {
        self.trace_position.as_ref()
    }
    /// The witness or input source nested in the counterexample envelope.
    pub fn source(&self) -> &EnvelopeSource {
        &self.source
    }
    /// The family-owned typed extension payload (FR-070-AC-5).
    pub fn family_payload(&self) -> &P {
        &self.family_payload
    }
}

#[cfg(test)]
mod witness_tests {
    /// A parameter name is an injective, reversible spelling: keys whose
    /// text holds the transcript's separators and the escape character
    /// round-trip and stay distinct, and no separator occurs in a name.
    #[test]
    fn parameter_names_are_injective_and_separator_free() {
        let key = |text: &str| {
            crate::test_support::fixture_key(
                "fixture",
                vec![filament_exact::PathSegment::Text(text.to_owned())],
                0,
            )
        };
        let texts = [
            "a=b", "a;b", "a|b", "a%3Db", "a%", "%25", "a<<<b>>>", "a=b;c|d%",
        ];
        let names: Vec<String> = texts.iter().map(|text| pn_(&key(text))).collect();
        for (text, name) in texts.iter().zip(&names) {
            assert!(!name.contains(['=', ';', '|', '<', '>']), "{name}");
            assert_eq!(
                super::parameter_node(name, fixture_bounds(), fixture_storage()),
                Ok(Some(key(text))),
                "{text}"
            );
        }
        let distinct: std::collections::BTreeSet<_> = names.iter().collect();
        assert_eq!(distinct.len(), names.len());
    }

    fn pn_(node: &NodeKey) -> String {
        crate::test_support::pn(node)
    }

    use super::*;
    use crate::test_support::{fixture_bounds, fixture_storage};
    use ix_trace_rs::trace;

    fn assertion(harness: &str, check: &str, values: &str) -> String {
        format!("<<<assertion|{harness}|{check}|{values}>>>")
    }

    fn integer(parameter: NodeKey) -> WitnessBinding {
        WitnessBinding {
            parameter,
            value_type: WitnessValueType::I128,
        }
    }

    fn boolean(parameter: NodeKey) -> WitnessBinding {
        WitnessBinding {
            parameter,
            value_type: WitnessValueType::Boolean,
        }
    }

    /// N5: `check()` and `check_text()` are named in FR-070's Behavior
    /// (`harness_symbol()`, `check()`/`check_text()`, `concrete_values()`
    /// and `decode()` "each recompute their answer from the stored
    /// transcript"), but neither had a test.
    #[test]
    fn check_and_check_text_recompute_from_the_stored_transcript() {
        let witness = Witness::parse(assertion("harness_a", "x == 1", "x=1")).unwrap();
        assert_eq!(witness.check(), "assertion");
        assert_eq!(witness.check_text(), "x == 1");

        let other = Witness::parse(assertion("harness_b", "y != 0", "y=2")).unwrap();
        assert_eq!(other.check_text(), "y != 0");
        assert_ne!(witness.check_text(), other.check_text());
    }

    /// FR-070-AC-1 (TC-180): the type has exactly one field (the
    /// transcript), so an exhaustive no-`..` destructure naming only it
    /// compiles; this is the falsifier a construction-time cache (e.g. a
    /// `OnceCell` alongside `transcript`) would fail, since it would add a
    /// second field this pattern would then have to name.
    #[trace("TC-180", "FR-070-AC-1")]
    #[test]
    fn tc_180_exactly_one_field_and_derived_facts_track_the_stored_transcript() {
        let x = crate::test_support::fixture_node(1);
        let y = crate::test_support::fixture_node(2);
        let bindings = [integer(x.clone()), integer(y.clone())];
        let text = assertion(
            "harness_a",
            "x == 1",
            &format!("{x}=1;{y}=2", x = pn_(&x), y = pn_(&y)),
        );
        let witness = Witness::parse(text.clone()).unwrap();
        // Step 1: exhaustive destructure naming only `transcript`.
        let Witness { transcript } = witness;
        assert_eq!(transcript, text);

        // Step 2: repeated calls agree with each other.
        let witness = Witness::parse(text.clone()).unwrap();
        assert_eq!(witness.harness_symbol(), witness.harness_symbol());
        assert_eq!(witness.concrete_values(), witness.concrete_values());
        assert_eq!(
            witness.decode(&bindings, fixture_bounds(), fixture_storage()),
            Ok(vec![WitnessValue::Integer(1), WitnessValue::Integer(2)])
        );
        assert_eq!(
            witness.decode(&bindings, fixture_bounds(), fixture_storage()),
            witness.decode(&bindings, fixture_bounds(), fixture_storage())
        );

        // Step 3: a second envelope from identical bytes via a distinct
        // path (simulated here as a second independent `parse` call, this
        // module's stand-in for deserialization) matches the first.
        let second = Witness::parse(text).unwrap();
        assert_eq!(witness.concrete_values(), second.concrete_values());
        assert_eq!(witness.harness_symbol(), second.harness_symbol());

        // Step 4: a differing transcript produces a differing derived value.
        let third_text = assertion(
            "harness_a",
            "x == 1",
            &format!("{x}=99;{y}=2", x = pn_(&x), y = pn_(&y)),
        );
        let third = Witness::parse(third_text).unwrap();
        assert_ne!(witness.concrete_values(), third.concrete_values());
        assert_eq!(
            third.decode(&bindings, fixture_bounds(), fixture_storage()),
            Ok(vec![WitnessValue::Integer(99), WitnessValue::Integer(2)])
        );
    }

    /// FR-070-AC-2 (TC-181, transcript half): a cover-playback transcript,
    /// an untrimmed transcript, and a transcript with zero or two assertion
    /// blocks each refuse at construction, with no readable partial value.
    #[trace("TC-181", "FR-070-AC-2")]
    #[test]
    fn tc_181_refuses_malformed_transcripts() {
        assert_eq!(
            Witness::parse("<<<cover|h|c|>>>"),
            Err(MalformedTranscript::NotAnAssertionBlock)
        );
        assert_eq!(
            Witness::parse(format!("leading {}", assertion("h", "c", ""))),
            Err(MalformedTranscript::Untrimmed)
        );
        assert_eq!(
            Witness::parse(format!("{} trailing", assertion("h", "c", ""))),
            Err(MalformedTranscript::Untrimmed)
        );
        assert_eq!(
            Witness::parse("no blocks here"),
            Err(MalformedTranscript::NoAssertionBlock)
        );
        let two_blocks = format!("{}{}", assertion("a", "c", ""), assertion("b", "c", ""));
        assert_eq!(
            Witness::parse(two_blocks),
            Err(MalformedTranscript::MultipleAssertionBlocks)
        );
    }

    /// FR-098-AC-2: `decode` reads one typed value per binding, in binding
    /// order whatever order the bindings list their parameters in, joined by
    /// parameter node id from entries in ascending node id order: `0`/`1` as a Boolean binding's `false`/`true`, and
    /// decimal text as an integer binding's value, `i128::MIN` and
    /// `i128::MAX` included.
    #[trace("TC-444", "FR-098-AC-2")]
    #[test]
    fn tc_444_decode_reads_typed_values_by_parameter_node_id() {
        let flag = crate::test_support::fixture_node(1);
        let low = crate::test_support::fixture_node(2);
        let high = crate::test_support::fixture_node(3);
        let values = format!(
            "{}=1;{}={};{}={}",
            pn_(&flag),
            pn_(&low),
            i128::MIN,
            pn_(&high),
            i128::MAX
        );
        let witness = Witness::parse(assertion("h", "c", &values)).unwrap();
        assert_eq!(
            witness.decode(
                &[boolean(flag.clone()), integer(low), integer(high)],
                fixture_bounds(),
                fixture_storage()
            ),
            Ok(vec![
                WitnessValue::Boolean(true),
                WitnessValue::Integer(i128::MIN),
                WitnessValue::Integer(i128::MAX),
            ])
        );
        let off =
            Witness::parse(assertion("h", "c", &format!("{flag}=0", flag = pn_(&flag)))).unwrap();
        assert_eq!(
            off.decode(&[boolean(flag)], fixture_bounds(), fixture_storage()),
            Ok(vec![WitnessValue::Boolean(false)])
        );
    }

    /// FR-098-AC-4: each join failure refuses with its own typed variant --
    /// a parameter with no entry, a parameter with two, an entry naming no
    /// bound parameter, an entry that is not a `name=value` pair, and an
    /// entry whose text is not a value of its
    /// binding's type (`2` for a Boolean, non-decimal text and a value past
    /// `i128::MAX` for an integer).
    #[trace("TC-444", "FR-098-AC-4")]
    #[test]
    fn tc_444_decode_refuses_each_join_failure_with_its_own_variant() {
        let x = crate::test_support::fixture_node(1);
        let b = crate::test_support::fixture_node(2);
        let decode = |values: String, bindings: &[WitnessBinding]| {
            Witness::parse(assertion("h", "c", &values))
                .unwrap()
                .decode(bindings, fixture_bounds(), fixture_storage())
        };

        assert_eq!(
            decode(
                format!("{x}=1", x = pn_(&x)),
                &[integer(x.clone()), boolean(b.clone())]
            ),
            Err(DecodeRefusal::Missing(b.clone()))
        );
        assert_eq!(
            decode(format!("{x}=1;{x}=2", x = pn_(&x)), &[integer(x.clone())]),
            Err(DecodeRefusal::Duplicate(x.clone()))
        );
        assert_eq!(
            decode(
                format!("{x}=1;{b}=0", x = pn_(&x), b = pn_(&b)),
                &[integer(x.clone())]
            ),
            Err(DecodeRefusal::Unbound(
                fsl_foundation::node_wire::node_key_to_text(
                    &b,
                    fixture_bounds(),
                    fixture_storage()
                )
                .unwrap()
                .as_str()
                .to_owned()
            ))
        );
        assert_eq!(
            decode(format!("{x}=1;junk", x = pn_(&x)), &[integer(x.clone())]),
            Err(DecodeRefusal::MalformedEntry("junk".to_owned()))
        );
        assert_eq!(
            decode(format!("{b}=2", b = pn_(&b)), &[boolean(b.clone())]),
            Err(DecodeRefusal::Malformed {
                parameter: b,
                value_type: WitnessValueType::Boolean,
                fault: EntryFault::Scalar,
            })
        );
        let past_max = format!("{}0", i128::MAX);
        for text in ["not-a-number", past_max.as_str()] {
            assert_eq!(
                decode(format!("{x}={text}", x = pn_(&x)), &[integer(x.clone())]),
                Err(DecodeRefusal::Malformed {
                    parameter: x.clone(),
                    value_type: WitnessValueType::I128,
                    fault: EntryFault::Scalar,
                })
            );
        }
    }

    /// FR-073-AC-1 (TC-209): neither `Debug` nor `Display` of a constructed
    /// `Witness` reproduces the full transcript text; a distinctive marker
    /// embedded in a long transcript never appears in either rendering, and
    /// the typed accessor still returns it in full.
    #[trace("TC-209", "FR-073-AC-1")]
    #[test]
    fn tc_209_debug_and_display_never_reproduce_the_full_transcript() {
        let marker = "MARKER-6f1e2a3b-distinctive";
        let padding = "x".repeat(4096);
        let values = format!("{marker}=1;padding_{padding}=2");
        let text = assertion("harness_a", "check", &values);
        let witness = Witness::parse(text.clone()).unwrap();

        let debug = format!("{witness:?}");
        let display = witness.to_string();
        assert!(!debug.contains(marker));
        assert!(!display.contains(marker));
        assert!(debug.len() < text.len());
        assert!(display.len() < text.len());

        // The typed accessor is unaffected by rendering redaction.
        assert!(witness
            .concrete_values()
            .iter()
            .any(|(name, _)| name == marker));
        assert_eq!(witness.transcript(), text);
    }
}

// ---------------------------------------------------------------------------
// Reconstruction (FR-070-AC-3, FR-070-AC-4, FR-070-AC-6, FR-070-AC-7).
// ---------------------------------------------------------------------------

/// The wire shape of one [`WitnessEnvelope`]'s O-25 members: every member
/// is `Option`, so omitting one (rather than supplying an empty/default
/// value) is exactly how a caller models "this member is missing"
/// (FR-070-AC-4/TC-183). `trace_position` is `Option<Option<TracePosition>>`
/// because ADR-013 O-25 distinguishes "the packet did not say" (outer
/// `None`, refuses) from "this family has none" (`Some(None)`, admitted).
#[derive(Debug)]
pub struct WitnessPacket<P: FamilyPayload> {
    /// The CG-computed obligation identity.
    pub obligation_identity: Option<ObligationIdentity>,
    /// The occurrence key this counterexample was produced at.
    pub occurrence_key: Option<OccurrenceKey>,
    /// The clause node this counterexample witnesses against.
    pub clause_node: Option<NodeKey>,
    /// The replay target members (FSpec FR-323): exactly one must be
    /// present.
    pub replay_target: ReplayTargetMembers,
    /// The semantic profile selections in effect for the proving run.
    pub profile_selections: Option<Vec<ProfileSelection>>,
    /// The proving run's `filament.value.accounting/v1` limits (ADR-014 B-2).
    pub run_limits: Option<ValueLimits>,
    /// The parameter domains declared for the proving run.
    pub declared_domains: Option<Vec<DeclaredDomain>>,
    /// The provider identity of the backend that produced this
    /// counterexample (ADR-013 O-19: the identity string alone).
    pub backend: Option<String>,
    /// The family's trace position: outer `None` means the packet omitted
    /// the member (refuses); `Some(None)` means the family has none
    /// (admitted).
    pub trace_position: Option<Option<TracePosition>>,
    /// The witness or input replay source.
    pub source: Option<EnvelopeSource>,
    /// The family-owned typed extension payload.
    pub family_payload: Option<P>,
}

impl<P: FamilyPayload> Default for WitnessPacket<P> {
    fn default() -> Self {
        Self {
            obligation_identity: None,
            occurrence_key: None,
            clause_node: None,
            replay_target: ReplayTargetMembers::default(),
            profile_selections: None,
            run_limits: None,
            declared_domains: None,
            backend: None,
            trace_position: None,
            source: None,
            family_payload: None,
        }
    }
}

/// The reader's own measurement of `packet`'s encoded size (FR-070-AC-7):
/// the sum of every variable-length member's own byte length -- never a
/// caller-declared number a packet could understate to launder an oversized
/// transcript or byte-provision content past the bound (B3). `Option`s the
/// packet omitted contribute zero, exactly like an absent wire member would.
fn measured_encoded_bytes<P: FamilyPayload>(
    packet: &WitnessPacket<P>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<usize, filament_exact::Stop> {
    let mut total = 0usize;
    total += packet.replay_target.measured_bytes();
    total += packet.profile_selections.as_ref().map_or(0, |selections| {
        selections
            .iter()
            .map(|s| s.profile().len() + s.value().len())
            .sum()
    });
    total += packet.declared_domains.as_ref().map_or(0, |domains| {
        domains
            .iter()
            .map(|declared| {
                finite_bound_bytes(declared.bound())
                    + match declared.domain() {
                        DomainKey::Node { path, .. } => std::mem::size_of_val(path.as_slice()),
                        DomainKey::Population { ordinal, .. } => std::mem::size_of_val(ordinal),
                    }
            })
            .sum()
    });
    total += packet.backend.as_ref().map_or(0, String::len);
    total += packet
        .trace_position
        .as_ref()
        .and_then(|position| position.as_ref())
        .map_or(0, |position| position.as_str().len());
    total += match &packet.source {
        Some(source) => source.measured_bytes(bounds, storage)?,
        None => 0,
    };
    total += packet
        .family_payload
        .as_ref()
        .map_or(0, FamilyPayload::measured_bytes);
    Ok(total)
}

/// A declared domain's measured size: 32 bytes for its parameter node id,
/// then 8 per fixed-width maximum, or the decimal spelling length of both
/// ends of an integer range, whose ends are unbounded integers. The
/// spelling length is measured from the magnitude's bit length, so it is
/// never below the actual spelling and no text is built.
#[doc(hidden)]
pub fn finite_bound_bytes(bound: &FiniteBound) -> usize {
    32 + match bound {
        FiniteBound::Cardinality { .. } | FiniteBound::Depth { .. } => 8,
        FiniteBound::IntegerRange(range) => decimal_spelling_bytes(range.lower())
            .saturating_add(decimal_spelling_bytes(range.upper())),
        FiniteBound::Variants { members } => members.iter().map(String::len).sum(),
    }
}

/// The length of `value`'s canonical decimal spelling, at most one digit
/// over: `floor(bits * log10 2) + 1` digits and a sign.
fn decimal_spelling_bytes(value: &filament_exact::Integer) -> usize {
    let digits = u128::from(value.magnitude_bits()) * 30_103 / 100_000 + 1;
    let sign = u128::from(value.is_negative());
    usize::try_from(digits + sign).unwrap_or(usize::MAX)
}

/// [`WitnessEnvelope::reconstruct`]'s structured refusal.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum WitnessRefusal {
    /// A required O-25 member is absent from the packet.
    #[error("missing_declaration: O-25 member {0:?} is absent")]
    MissingMember(&'static str),
    /// More than one FSpec FR-323 replay target member is present: the
    /// members the packet carries, in FR-323's order.
    #[error("invalid_runtime_input/invalid-value: the packet carries more than one replay target")]
    ConflictingTarget {
        /// The members present.
        members: Vec<TargetMember>,
    },
    /// A typed model target cannot be combined with an FR-323 target member.
    #[error(
        "invalid_runtime_input/invalid-value: a model-subject envelope carries an FR-323 target"
    )]
    ModelSubjectHasExternalTarget,
    /// The `backend` member is empty (`invalid_identifier`, ADR-013 O-19).
    #[error("invalid_identifier: the backend identity is empty")]
    EmptyBackendIdentity,
    /// The encoded packet exceeds the configured reader bound.
    #[error(transparent)]
    BoundExceeded(#[from] BoundExceeded),
    /// The caller's bounds or storage stopped copying the packet; no packet.
    #[error("the packet copy stopped: {0:?}")]
    Stopped(filament_exact::Stop),
}

impl<P: FamilyPayload> WitnessEnvelope<P> {
    pub(crate) fn measured_bytes(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<usize, filament_exact::Stop> {
        Ok(std::mem::size_of_val(self)
            .saturating_add(self.occurrence_key.render(bounds, storage)?.len())
            .saturating_add(
                self.profile_selections
                    .iter()
                    .map(|selection| selection.profile().len() + selection.value().len())
                    .sum::<usize>(),
            )
            .saturating_add(self.backend.as_str().len())
            .saturating_add(
                self.trace_position
                    .as_ref()
                    .map_or(0, |position| position.as_str().len()),
            )
            .saturating_add(self.source.measured_bytes(bounds, storage)?)
            .saturating_add(self.family_payload.measured_bytes()))
    }

    /// Reconstruct a positive envelope from `packet`. Refuses (with no
    /// partially-built envelope returned) if the encoded size is over the
    /// configured bound, if any O-25 member is absent, or if a digest names a domain outside the closed FR-201 set.
    #[ix_trace_rs::string_edge]
    pub fn reconstruct(
        packet: WitnessPacket<P>,
        limits: ReplayLimits,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, WitnessRefusal> {
        Self::reconstruct_with_model_target(packet, limits, None, bounds, storage)
    }

    /// Reconstruct a model-derived envelope without inventing an FR-323
    /// function, frame or state-clause target.
    #[implements("FR-071-AC-34")]
    pub fn reconstruct_model_subject(
        packet: WitnessPacket<P>,
        limits: ReplayLimits,
        target: ModelSubjectTarget,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, WitnessRefusal> {
        Self::reconstruct_with_model_target(packet, limits, Some(target), bounds, storage)
    }

    #[implements("FR-070-AC-3", "FR-071-AC-34")]
    fn reconstruct_with_model_target(
        packet: WitnessPacket<P>,
        limits: ReplayLimits,
        model_subject_target: Option<ModelSubjectTarget>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, WitnessRefusal> {
        BoundExceeded::check(
            measured_encoded_bytes(&packet, bounds, storage).map_err(WitnessRefusal::Stopped)?,
            limits,
        )?;

        let obligation_identity = packet
            .obligation_identity
            .ok_or(WitnessRefusal::MissingMember("obligation_identity"))?;
        let occurrence_key = packet
            .occurrence_key
            .ok_or(WitnessRefusal::MissingMember("occurrence_key"))?;
        let clause_node = packet
            .clause_node
            .ok_or(WitnessRefusal::MissingMember("clause_node"))?;
        let replay_target = if let Some(target) = model_subject_target {
            match packet.replay_target.select() {
                Err(TargetSelectionRefusal::Missing) => ReplayTarget::ModelSubject(target),
                Err(TargetSelectionRefusal::Conflicting { members }) => {
                    return Err(WitnessRefusal::ConflictingTarget { members });
                }
                Err(TargetSelectionRefusal::OwnerWithoutFunction) => {
                    return Err(WitnessRefusal::MissingMember("function"));
                }
                Ok(_) => return Err(WitnessRefusal::ModelSubjectHasExternalTarget),
            }
        } else {
            packet
                .replay_target
                .select()
                .map_err(|refusal| match refusal {
                    TargetSelectionRefusal::Missing => {
                        WitnessRefusal::MissingMember("replay_target")
                    }
                    TargetSelectionRefusal::Conflicting { members } => {
                        WitnessRefusal::ConflictingTarget { members }
                    }
                    TargetSelectionRefusal::OwnerWithoutFunction => {
                        WitnessRefusal::MissingMember("function")
                    }
                })?
        };
        let profile_selections = packet
            .profile_selections
            .ok_or(WitnessRefusal::MissingMember("profile_selections"))?;
        let run_limits = packet
            .run_limits
            .ok_or(WitnessRefusal::MissingMember("run_limits"))?;
        let declared_domains = packet
            .declared_domains
            .ok_or(WitnessRefusal::MissingMember("declared_domains"))?;
        let backend_identity = packet
            .backend
            .ok_or(WitnessRefusal::MissingMember("backend"))?;
        if backend_identity.is_empty() {
            return Err(WitnessRefusal::EmptyBackendIdentity);
        }
        let backend = BackendId::new(backend_identity);
        let trace_position = packet
            .trace_position
            .ok_or(WitnessRefusal::MissingMember("trace_position"))?;
        let source = packet
            .source
            .ok_or(WitnessRefusal::MissingMember("source"))?;
        if matches!(&source, EnvelopeSource::ModelTrace)
            != matches!(replay_target, ReplayTarget::ModelSubject(_))
        {
            return Err(WitnessRefusal::MissingMember("model_subject_source"));
        }
        let family_payload = packet
            .family_payload
            .ok_or(WitnessRefusal::MissingMember("family_payload"))?;

        Ok(Self {
            obligation_identity,
            occurrence_key,
            clause_node,
            replay_target,
            profile_selections,
            run_limits,
            declared_domains,
            backend,
            trace_position,
            source,
            family_payload,
        })
    }

    /// This envelope's members, in wire-packet shape, for round-tripping
    /// through [`Self::reconstruct`] (FR-070-AC-3's construct -> serialize
    /// -> read round trip; #231 uses this in-process shape rather than a
    /// byte-level wire format, since no FR-322/`counterexamples` wire
    /// writer exists yet on `origin/main`).
    ///
    /// # Errors
    ///
    /// Returns [`WitnessRefusal::ModelSubjectHasExternalTarget`] for a typed
    /// model-subject envelope; use [`Self::to_model_subject_packet`] to retain
    /// its internal selector.
    #[implements("FR-071-AC-34")]
    pub fn to_packet(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<WitnessPacket<P>, WitnessRefusal>
    where
        P: Clone,
    {
        if matches!(&self.replay_target, ReplayTarget::ModelSubject(_)) {
            return Err(WitnessRefusal::ModelSubjectHasExternalTarget);
        };
        let members = ReplayTargetMembers::try_from(self.replay_target.clone())
            .map_err(|_| WitnessRefusal::ModelSubjectHasExternalTarget)?;
        self.packet_with_target(members, bounds, storage)
            .map_err(WitnessRefusal::Stopped)
    }

    /// Return the in-process packet and selector needed to reconstruct this
    /// typed model-subject envelope. The selector remains outside the
    /// FR-323 target-member set.
    #[implements("FR-071-AC-34")]
    ///
    /// # Errors
    /// The kernel stop of a copied declared domain.
    pub fn to_model_subject_packet(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<(WitnessPacket<P>, ModelSubjectTarget)>, filament_exact::Stop>
    where
        P: Clone,
    {
        let ReplayTarget::ModelSubject(target) = &self.replay_target else {
            return Ok(None);
        };
        Ok(Some((
            self.packet_with_target(ReplayTargetMembers::default(), bounds, storage)?,
            target.clone(),
        )))
    }

    fn packet_with_target(
        &self,
        replay_target: ReplayTargetMembers,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<WitnessPacket<P>, filament_exact::Stop>
    where
        P: Clone,
    {
        let mut declared_domains = Vec::new();
        declared_domains
            .try_reserve_exact(self.declared_domains.len())
            .map_err(|_| {
                filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: self
                        .declared_domains
                        .len()
                        .saturating_mul(std::mem::size_of::<DeclaredDomain>()),
                })
            })?;
        for declared in &self.declared_domains {
            declared_domains.push(declared.checked_copy(bounds, storage)?);
        }
        Ok(WitnessPacket {
            obligation_identity: Some(self.obligation_identity.clone()),
            occurrence_key: Some(self.occurrence_key.clone()),
            clause_node: Some(self.clause_node.clone()),
            replay_target,
            profile_selections: Some(self.profile_selections.clone()),
            run_limits: Some(self.run_limits),
            declared_domains: Some(declared_domains),
            backend: Some(self.backend.as_str().to_owned()),
            trace_position: Some(self.trace_position.clone()),
            source: Some(self.source.checked_copy(bounds, storage)?),
            family_payload: Some(self.family_payload.clone()),
        })
    }
}

/// Build an [`Origin`] from a role string and ordinal, this module's own
/// small convenience over the fixture origin. `#[cfg(test)]`: used
/// only to build occurrence keys in this module's and its siblings' test
/// fixtures, never part of the CG-facing public API this module re-exports
/// (ADR-011 FB-05) -- genuinely test-only, not product surface, so it lives
/// under the same cfg as its callers rather than behind `#[allow(dead_code)]`.
#[cfg(test)]
pub(crate) fn origin(role: &str, ordinal: u64) -> Origin {
    crate::test_support::fixture_origin(role, ordinal)
}

#[cfg(test)]
mod envelope_tests {
    use super::*;
    use crate::bounds::DEFAULT_INPUT_BYTES;
    use crate::test_support::{fixture_bounds, fixture_storage};
    use fsl_foundation::bound::DomainKind;
    use fsl_foundation::bound::ProofBound;
    use fsl_foundation::QualifiedName;
    use ix_trace_rs::trace;

    fn scalar_limits(seed: u64) -> ValueLimits {
        ValueLimits {
            integer_bits: seed,
            decimal_digits: seed,
            scale_expansion: seed,
            text_input_bytes: seed,
            text_scalars: seed,
            normalized_scalars: seed,
            unit_edges: seed,
            value_occurrences: seed,
        }
    }

    pub(in crate::witness) fn full_packet(occurrence_ordinal: u64) -> WitnessPacket<NoPayload> {
        WitnessPacket {
            obligation_identity: Some(ObligationIdentity::new(
                crate::test_support::fixture_node(1),
                None,
                0,
            )),
            occurrence_key: Some(OccurrenceKey::new(
                crate::test_support::fixture_node(2),
                origin("reference", occurrence_ordinal),
            )),
            clause_node: Some(crate::test_support::fixture_node(3)),
            replay_target: ReplayTargetMembers::function(
                QualifiedName::new(vec![crate::test_support::fixture_identifier("f")]).unwrap(),
            ),
            profile_selections: Some(vec![ProfileSelection::new(
                "filament.profile.v1".to_owned(),
                "finite-state".to_owned(),
            )]),
            run_limits: Some(scalar_limits(64)),
            declared_domains: Some(vec![DeclaredDomain::new(
                ProofBound::new(
                    DomainKey::Node {
                        node: crate::test_support::fixture_node(6),
                        path: Vec::new(),
                    },
                    Some(DomainKind::Integer),
                    FiniteBound::integer_range(
                        filament_exact::Integer::from(0_i64),
                        filament_exact::Integer::from(u64::from(u32::MAX)),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .expect("a non-empty range"),
                )
                .unwrap(),
            )]),
            backend: Some("kani-backend-1".to_owned()),
            trace_position: Some(Some(TracePosition::new("frame-0".to_owned()))),
            source: Some(EnvelopeSource::Witness(
                Witness::parse("<<<assertion|h|c|x=1>>>").unwrap(),
            )),
            family_payload: Some(NoPayload),
        }
    }

    /// FR-071-AC-34: an internal model-subject envelope reports its
    /// existing typed refusal when asked for the external FR-323 packet.
    #[trace("FR-071-AC-34")]
    #[test]
    fn model_subject_to_packet_returns_its_typed_refusal() {
        let occurrence =
            OccurrenceKey::new(crate::test_support::fixture_node(4), origin("generated", 0));
        let model_target = ModelSubjectTarget::from_occurrence(&occurrence)
            .expect("generated model occurrence selects its subject");
        let mut packet = full_packet(0);
        packet.replay_target = ReplayTargetMembers::default();
        packet.source = Some(EnvelopeSource::ModelTrace);
        let envelope = WitnessEnvelope::reconstruct_model_subject(
            packet,
            crate::ReplayLimits::default(),
            model_target,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the internal model-subject envelope reconstructs");

        assert!(matches!(
            envelope.to_packet(fixture_bounds(), fixture_storage()),
            Err(WitnessRefusal::ModelSubjectHasExternalTarget)
        ));
    }

    /// FR-070-AC-3 (TC-182): a positive envelope's construct -> serialize
    /// (`to_packet`) -> read (`reconstruct`) round trip preserves the
    /// transcript and every O-25 member exactly, and two occurrences of the
    /// same node id stay distinguishable by role/ordinal after the round
    /// trip.
    #[trace("TC-182", "FR-070-AC-3", "FR-270-AC-5")]
    #[test]
    fn tc_182_round_trip_preserves_every_o25_member_and_the_transcript() {
        let envelope_a = WitnessEnvelope::reconstruct(
            full_packet(0),
            crate::ReplayLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
        let envelope_b = WitnessEnvelope::reconstruct(
            full_packet(1),
            crate::ReplayLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();

        let round_tripped_a = WitnessEnvelope::reconstruct(
            envelope_a
                .to_packet(fixture_bounds(), fixture_storage())
                .unwrap(),
            crate::ReplayLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
        assert_eq!(envelope_a, round_tripped_a);
        let round_tripped_b = WitnessEnvelope::reconstruct(
            envelope_b
                .to_packet(fixture_bounds(), fixture_storage())
                .unwrap(),
            crate::ReplayLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
        assert_eq!(envelope_b, round_tripped_b);

        // Same node id, distinguishable by role/ordinal, after round trip.
        assert_eq!(
            round_tripped_a.occurrence_key().node(),
            round_tripped_b.occurrence_key().node()
        );
        assert_ne!(
            round_tripped_a.occurrence_key().origin().ordinal(),
            round_tripped_b.occurrence_key().origin().ordinal()
        );
        assert_ne!(
            round_tripped_a.occurrence_key(),
            round_tripped_b.occurrence_key()
        );

        // `Input`-arm envelope round trip too.
        let mut input_packet = full_packet(0);
        input_packet.source = Some(EnvelopeSource::Input(vec![CanonicalAssignment {
            parameter: crate::test_support::fixture_node(9),
            value: WitnessValue::Integer(42),
        }]));
        let input_envelope = WitnessEnvelope::reconstruct(
            input_packet,
            crate::ReplayLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
        let input_round_tripped = WitnessEnvelope::reconstruct(
            input_envelope
                .to_packet(fixture_bounds(), fixture_storage())
                .unwrap(),
            crate::ReplayLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
        assert_eq!(input_envelope, input_round_tripped);
    }

    /// FR-070-AC-3 (TC-182; ADR-014 §1, §11): the proving run's accounting
    /// limits travel as `run_limits` (B-2) and its per-parameter finite
    /// domains as typed `FiniteBound`s (B-4); each round-trips as itself,
    /// and a packet without `run_limits` refuses by that member's name.
    #[trace("TC-182", "FR-070-AC-3", "FR-270-AC-5")]
    #[test]
    fn tc_182_run_limits_and_declared_domains_round_trip_as_their_own_kinds() {
        let mut packet = full_packet(0);
        // Two bounds on one parameter, at the parameter's own position and
        // at its element: distinct by their domain keys.
        let parameter = crate::test_support::fixture_node(6);
        let whole = DomainKey::Node {
            node: parameter.clone(),
            path: Vec::new(),
        };
        let element = DomainKey::Node {
            node: parameter.clone(),
            path: vec![0],
        };
        packet.declared_domains = Some(vec![
            DeclaredDomain::new(
                ProofBound::new(
                    whole.clone(),
                    Some(DomainKind::Collection),
                    FiniteBound::cardinality(8),
                )
                .unwrap(),
            ),
            DeclaredDomain::new(
                ProofBound::new(
                    element.clone(),
                    Some(DomainKind::Recursive),
                    FiniteBound::depth(3).unwrap(),
                )
                .unwrap(),
            ),
        ]);
        let envelope = WitnessEnvelope::reconstruct(
            packet,
            crate::ReplayLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
        assert_eq!(envelope.run_limits(), scalar_limits(64));
        assert_eq!(
            envelope
                .declared_domains()
                .iter()
                .map(|declared| (declared.domain(), declared.bound()))
                .collect::<Vec<_>>(),
            [
                (&whole, &FiniteBound::cardinality(8)),
                (&element, &FiniteBound::depth(3).unwrap()),
            ]
        );
        assert!(envelope.declared_domains().iter().all(|declared| matches!(
            declared.domain(),
            DomainKey::Node { node, .. } if *node == parameter
        )));
        let round_tripped = WitnessEnvelope::reconstruct(
            envelope
                .to_packet(fixture_bounds(), fixture_storage())
                .unwrap(),
            crate::ReplayLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
        assert_eq!(round_tripped, envelope);

        let mut missing = full_packet(0);
        missing.run_limits = None;
        assert!(matches!(
            WitnessEnvelope::reconstruct(
                missing,
                crate::ReplayLimits::default(),
                fixture_bounds(),
                fixture_storage()
            ),
            Err(WitnessRefusal::MissingMember("run_limits"))
        ));
    }

    /// FR-070-AC-4 (TC-183): reconstruction refuses when any one required
    /// O-25 member is absent, with no defaulted value substituted.
    #[trace("TC-183", "FR-070-AC-4")]
    #[test]
    fn tc_183_refuses_reconstruction_when_any_o25_member_is_missing() {
        let mut missing_backend = full_packet(0);
        missing_backend.backend = None;
        assert!(matches!(
            WitnessEnvelope::reconstruct(
                missing_backend,
                crate::ReplayLimits::default(),
                fixture_bounds(),
                fixture_storage()
            ),
            Err(WitnessRefusal::MissingMember("backend"))
        ));

        let mut missing_trace_position = full_packet(0);
        missing_trace_position.trace_position = None;
        assert!(matches!(
            WitnessEnvelope::reconstruct(
                missing_trace_position,
                crate::ReplayLimits::default(),
                fixture_bounds(),
                fixture_storage()
            ),
            Err(WitnessRefusal::MissingMember("trace_position"))
        ));

        let mut missing_obligation = full_packet(0);
        missing_obligation.obligation_identity = None;
        assert!(matches!(
            WitnessEnvelope::reconstruct(
                missing_obligation,
                crate::ReplayLimits::default(),
                fixture_bounds(),
                fixture_storage()
            ),
            Err(WitnessRefusal::MissingMember("obligation_identity"))
        ));
    }

    fn frame_operation() -> FrameOperation {
        FrameOperation {
            object: QualifiedName::new(vec![
                crate::test_support::fixture_identifier("Config"),
                crate::test_support::fixture_identifier("ConfigVersion"),
            ])
            .unwrap(),
            operation: crate::test_support::fixture_identifier("attemptUpdate"),
        }
    }

    fn clause_name() -> QualifiedName {
        QualifiedName::new(vec![crate::test_support::fixture_identifier(
            "VersionUnchanged",
        )])
        .unwrap()
    }

    /// FR-070-AC-18 (TC-183 step 6): a function, a frame and a state-clause
    /// packet each reconstruct and round-trip with their one target; the
    /// same packets with the target removed refuse
    /// `MissingMember("replay_target")`; a second member refuses
    /// `ConflictingTarget` naming the two, and no envelope is built.
    #[trace("TC-183", "FR-070-AC-18")]
    #[test]
    fn tc_183_replay_target_round_trips_and_refuses_none_and_two() {
        let function =
            QualifiedName::new(vec![crate::test_support::fixture_identifier("f")]).unwrap();
        let targets = [
            ReplayTarget::function(function.clone(), None),
            ReplayTarget::FrameOperation(frame_operation()),
            ReplayTarget::state_clause(clause_name()),
        ];
        for target in targets {
            let mut packet = full_packet(0);
            packet.replay_target = target
                .clone()
                .try_into()
                .expect("the fixture target is external");
            let envelope = WitnessEnvelope::reconstruct(
                packet,
                crate::ReplayLimits::default(),
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap();
            assert_eq!(envelope.replay_target(), &target);
            let again = WitnessEnvelope::reconstruct(
                envelope
                    .to_packet(fixture_bounds(), fixture_storage())
                    .unwrap(),
                crate::ReplayLimits::default(),
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap();
            assert_eq!(again.replay_target(), &target);

            let mut removed = full_packet(0);
            removed.replay_target = ReplayTargetMembers::default();
            assert_eq!(
                WitnessEnvelope::reconstruct(
                    removed,
                    crate::ReplayLimits::default(),
                    fixture_bounds(),
                    fixture_storage()
                ),
                Err(WitnessRefusal::MissingMember("replay_target"))
            );
        }

        let mut with_frame = full_packet(0);
        with_frame.replay_target = ReplayTargetMembers {
            function: Some(function.clone()),
            function_owner: None,
            frame_operation: Some(frame_operation()),
            state_clause: None,
        };
        assert_eq!(
            WitnessEnvelope::reconstruct(
                with_frame,
                crate::ReplayLimits::default(),
                fixture_bounds(),
                fixture_storage()
            ),
            Err(WitnessRefusal::ConflictingTarget {
                members: vec![TargetMember::Function, TargetMember::FrameOperation]
            })
        );
        let mut with_clause = full_packet(0);
        with_clause.replay_target = ReplayTargetMembers {
            function: Some(function),
            function_owner: None,
            frame_operation: None,
            state_clause: Some(clause_name()),
        };
        assert_eq!(
            WitnessEnvelope::reconstruct(
                with_clause,
                crate::ReplayLimits::default(),
                fixture_bounds(),
                fixture_storage()
            ),
            Err(WitnessRefusal::ConflictingTarget {
                members: vec![TargetMember::Function, TargetMember::StateClause]
            })
        );
    }

    /// FR-070-AC-5 (TC-184): the extension point is a generic parameter
    /// bounded by [`FamilyPayload`], never a `String`-keyed map. A new
    /// family-owned payload type (standing in for #186's state `forall`)
    /// attaches with no edit to this module.
    #[trace("TC-184", "FR-070-AC-5")]
    #[test]
    fn tc_184_family_payload_is_a_typed_extension_point() {
        #[derive(Clone, Debug, Eq, PartialEq)]
        struct StateForallPayload {
            bound_index: u32,
        }
        impl FamilyPayload for StateForallPayload {}

        let mut packet = full_packet(0).into_generic();
        packet.family_payload = Some(StateForallPayload { bound_index: 3 });
        let envelope = WitnessEnvelope::reconstruct(
            packet,
            crate::ReplayLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
        assert_eq!(envelope.family_payload().bound_index, 3);
        let round_tripped = WitnessEnvelope::reconstruct(
            envelope
                .to_packet(fixture_bounds(), fixture_storage())
                .unwrap(),
            crate::ReplayLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
        assert_eq!(envelope, round_tripped);

        // The extension point is a generic type parameter, not a
        // `String`-keyed map: there is no `envelope.get_extra("bound_index")`
        // or `envelope.payload["bound_index"]` API on `WitnessEnvelope` at
        // all -- that call site does not exist to attempt compiling.
    }

    /// ADR-013 O-19: an empty `backend` member refuses reconstruction.
    #[test]
    fn an_empty_backend_member_refuses() {
        let mut packet = full_packet(0);
        packet.backend = Some(String::new());
        assert_eq!(
            WitnessEnvelope::reconstruct(
                packet,
                crate::ReplayLimits::default(),
                fixture_bounds(),
                fixture_storage()
            ),
            Err(WitnessRefusal::EmptyBackendIdentity)
        );
    }

    /// FR-070-AC-7 (TC-181, bound half): an oversized encoding refuses, and
    /// no envelope is returned.
    #[trace("TC-181", "FR-070-AC-7")]
    #[test]
    fn tc_181_refuses_an_oversized_encoding() {
        // B3: the bound check measures the packet's own content -- there is
        // no `encoded_bytes` field a caller could understate -- so an
        // oversized packet has to actually carry oversized content.
        let mut packet = full_packet(0);
        if let Some(identity) = packet.backend.as_mut() {
            *identity = "x".repeat(DEFAULT_INPUT_BYTES + 1);
        } else {
            panic!("full_packet carries a backend");
        }
        assert!(matches!(
            WitnessEnvelope::reconstruct(
                packet,
                crate::ReplayLimits::default(),
                fixture_bounds(),
                fixture_storage()
            ),
            Err(WitnessRefusal::BoundExceeded(_))
        ));
    }

    /// TC-181 (FR-070-AC-7): a declared domain's key path counts toward the
    /// measured size, so a path long enough to pass the reader bound on its
    /// own refuses, where the same domain with a one-entry path admits.
    #[trace("TC-181", "FR-070-AC-7")]
    #[test]
    fn tc_181_a_long_declared_domain_path_counts_toward_the_bound() {
        let domain = |path: Vec<u32>| {
            DeclaredDomain::new(
                ProofBound::new(
                    DomainKey::Node {
                        node: crate::test_support::fixture_node(6),
                        path,
                    },
                    Some(DomainKind::Collection),
                    FiniteBound::cardinality(8),
                )
                .unwrap(),
            )
        };
        let mut short = full_packet(0);
        short.declared_domains = Some(vec![domain(vec![0])]);
        assert!(WitnessEnvelope::reconstruct(
            short,
            crate::ReplayLimits::default(),
            fixture_bounds(),
            fixture_storage()
        )
        .is_ok());

        let entries = DEFAULT_INPUT_BYTES / std::mem::size_of::<u32>() + 1;
        let mut long = full_packet(0);
        long.declared_domains = Some(vec![domain(vec![0; entries])]);
        assert!(matches!(
            WitnessEnvelope::reconstruct(
                long,
                crate::ReplayLimits::default(),
                fixture_bounds(),
                fixture_storage()
            ),
            Err(WitnessRefusal::BoundExceeded(_))
        ));
    }

    impl WitnessPacket<NoPayload> {
        /// Test helper: re-tag a `NoPayload` packet's `family_payload` slot
        /// as `None` under a different `P`, so TC-184 can supply its own
        /// family payload type without constructing a whole new packet by
        /// hand.
        fn into_generic<P: FamilyPayload>(self) -> WitnessPacket<P> {
            WitnessPacket {
                obligation_identity: self.obligation_identity,
                occurrence_key: self.occurrence_key,
                clause_node: self.clause_node,
                replay_target: self.replay_target,
                profile_selections: self.profile_selections,
                run_limits: self.run_limits,
                declared_domains: self.declared_domains,
                backend: self.backend,
                trace_position: self.trace_position,
                source: self.source,
                family_payload: None,
            }
        }
    }
}

#[cfg(test)]
mod deep_parameter_tests {
    use super::*;
    use crate::test_support::{fixture_bounds, fixture_storage};

    fn deep_key() -> filament_exact::NodeKey {
        let mut key = crate::test_support::fixture_key(
            "fixture",
            vec![filament_exact::PathSegment::Text("leaf".into())],
            0,
        );
        for ordinal in 1..=200 {
            key = crate::test_support::fixture_key(
                "fixture",
                vec![filament_exact::PathSegment::Node(key)],
                ordinal,
            );
        }
        key
    }

    #[test]
    fn a_deeply_nested_parameter_node_round_trips_through_its_name() {
        let key = deep_key();
        let name = crate::test_support::pn(&key);
        assert_eq!(
            parameter_node(&name, fixture_bounds(), fixture_storage()),
            Ok(Some(key))
        );
    }
}
