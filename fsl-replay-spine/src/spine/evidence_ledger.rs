// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-526, FR-975: the evidence ledger file a run writes and a correction
//! reads, the relation a request names to an earlier result and the refusal
//! of a relation that changes nothing.

use filament_canonical::{Encode, Error as CanonicalError, Limits, Sink, Writer};
use serde::{Deserialize, Deserializer, Serialize};

/// The format tag of the evidence ledger file a run writes (FR-975).
pub const EVIDENCE_LEDGER_FORMAT: &str =
    fsl_foundation::wire_format::WireFormat::EvidenceLedger.as_str();

/// The largest `lineage` the file form carries (FR-975).
#[doc(hidden)]
pub const LINEAGE_CEILING: u64 = 9_007_199_254_740_991;

/// The relation of a run's result to an earlier one (FR-526).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub enum RunRelation {
    /// The first result of a chain (the default).
    #[default]
    Original,
    /// The result replaces the predecessor with this `result_identity`.
    Superseding(String),
    /// The result retracts the predecessor with this `result_identity`.
    Invalidating(String),
}

impl RunRelation {
    /// The relation's kind label.
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Original => "original",
            Self::Superseding(_) => "superseding",
            Self::Invalidating(_) => "invalidating",
        }
    }

    /// The predecessor's `result_identity`, for a correction.
    pub fn predecessor(&self) -> Option<&str> {
        match self {
            Self::Original => None,
            Self::Superseding(previous) | Self::Invalidating(previous) => Some(previous),
        }
    }

    /// The run result's `relation` member: `"original"`, or
    /// `{"superseding": ID}` / `{"invalidating": ID}`.
    pub fn wire(&self) -> serde_json::Value {
        match self.predecessor() {
            None => serde_json::json!(self.kind()),
            Some(previous) => serde_json::json!({ self.kind(): previous }),
        }
    }
}

/// The evidence ledger file a run writes and a correction reads (FR-975).
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EvidenceLedgerFile {
    pub(super) format: String,
    pub(super) results: Vec<LedgerResult>,
}

impl EvidenceLedgerFile {
    /// Count the ledger's canonical bytes under `limit`, without copying its
    /// correspondence trees or retaining the encoded document.
    pub fn canonical_byte_len(&self, limit: u64) -> Result<u64, CanonicalError> {
        struct Discard;
        impl Sink for Discard {
            fn write_bytes(&mut self, _: &[u8]) -> Result<(), CanonicalError> {
                Ok(())
            }
        }
        filament_canonical::encode(&mut Discard, self, Limits::new(limit))
    }
}

impl Encode for EvidenceLedgerFile {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), CanonicalError> {
        writer.begin_object()?;
        writer.name("format")?;
        writer.string(&self.format)?;
        writer.name("results")?;
        writer.begin_array()?;
        for entry in &self.results {
            writer.begin_object()?;
            writer.name("correspondence")?;
            match &entry.correspondence {
                Some(value) => value.encode_into(writer)?,
                None => writer.null()?,
            }
            writer.name("input_identity")?;
            writer.string(&entry.input_identity)?;
            writer.name("key")?;
            entry.key.encode_into(writer)?;
            writer.name("lineage")?;
            writer.integer(i128::from(entry.lineage))?;
            writer.name("result_identity")?;
            writer.string(&entry.result_identity)?;
            writer.name("superseded")?;
            writer.serialize(&entry.superseded)?;
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.end_object()
    }
}

/// The obligation instance an evidence ledger entry is of (FR-975 `key`).
/// Its derived order is the file's entry order: package, clause, occurrence
/// role and ordinal, then trigger with `null` first.
#[derive(
    Clone,
    Debug,
    Eq,
    Ord,
    PartialEq,
    PartialOrd,
    Serialize,
    Deserialize,
    filament_canonical::FixedShape,
)]
#[serde(deny_unknown_fields)]
pub struct EvidenceKey {
    pub(super) package: String,
    pub(super) clause: String,
    pub(super) occurrence: KeyOccurrence,
    #[serde(deserialize_with = "nullable")]
    pub(super) trigger: Option<String>,
}

impl EvidenceKey {
    /// The key of `clause` (its declaration node key's canonical text) at
    /// the occurrence `{ role, ordinal }` of `package`, assessing no trigger
    /// instance.
    pub fn new(package: String, clause: String, role: String, ordinal: u64) -> Self {
        Self {
            package,
            clause,
            occurrence: KeyOccurrence { role, ordinal },
            trigger: None,
        }
    }
}

/// The selected clause occurrence (FR-516 `occurrence`).
#[derive(
    Clone,
    Debug,
    Eq,
    Ord,
    PartialEq,
    PartialOrd,
    Serialize,
    Deserialize,
    filament_canonical::FixedShape,
)]
#[serde(deny_unknown_fields)]
pub(super) struct KeyOccurrence {
    pub(super) role: String,
    pub(super) ordinal: u64,
}

/// One obligation instance's latest result in the ledger.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct LedgerResult {
    pub(super) key: EvidenceKey,
    pub(super) result_identity: String,
    pub(super) input_identity: String,
    #[serde(deserialize_with = "nullable")]
    pub(super) correspondence: Option<serde_json::Value>,
    pub(super) lineage: u64,
    pub(super) superseded: Vec<String>,
}

/// A member that must be present and may be `null`.
fn nullable<'de, D, T>(deserializer: D) -> Result<Option<T>, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    Option::<T>::deserialize(deserializer)
}

/// A malformed evidence ledger file.
#[derive(Debug, thiserror::Error)]
#[error("a closed {EVIDENCE_LEDGER_FORMAT} document: {reason}")]
pub struct EvidenceLedgerReadError {
    /// Why the file is not one.
    pub reason: String,
}

/// Read the evidence ledger file a prior run wrote.
///
/// # Errors
///
/// [`EvidenceLedgerReadError`] for bytes that are not a closed ledger
/// document of [`EVIDENCE_LEDGER_FORMAT`]: not JSON, a duplicate, missing or
/// unknown member, another `format`, entries out of key order or repeating a
/// key, a `lineage` past the ceiling, or a `superseded` list whose length
/// differs from its entry's `lineage`.
#[ix_trace_rs::string_edge]
pub fn read_evidence_ledger(bytes: &[u8]) -> Result<EvidenceLedgerFile, EvidenceLedgerReadError> {
    // The canonical reader refuses duplicate members before serde sees them.
    filament_canonical::read(bytes, u64::MAX).map_err(|error| malformed(error.to_string()))?;
    let ledger: EvidenceLedgerFile =
        serde_json::from_slice(bytes).map_err(|error| malformed(error.to_string()))?;
    if ledger.format != EVIDENCE_LEDGER_FORMAT {
        return Err(malformed(format!("format {:?}", ledger.format)));
    }
    if ledger
        .results
        .windows(2)
        .any(|pair| pair[0].key >= pair[1].key)
    {
        return Err(malformed(
            "results are in ascending key order with no key repeated",
        ));
    }
    for (index, entry) in ledger.results.iter().enumerate() {
        if entry.lineage > LINEAGE_CEILING {
            return Err(malformed(format!(
                "results[{index}].lineage is at most {LINEAGE_CEILING}"
            )));
        }
        if u64::try_from(entry.superseded.len()).ok() != Some(entry.lineage) {
            return Err(malformed(format!(
                "results[{index}].superseded holds as many identities as its lineage"
            )));
        }
    }
    Ok(ledger)
}

/// Builds a malformed evidence-ledger refusal.
fn malformed(reason: impl Into<String>) -> EvidenceLedgerReadError {
    EvidenceLedgerReadError {
        reason: reason.into(),
    }
}

/// A relation the run refuses (FR-526, FR-966): stage `evaluate`,
/// `invalid_runtime_input`/`invalid-value`, its `cause` and `member`.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("the correction is refused at member {member}: {cause}")]
pub struct CorrectionRefusal {
    /// The FR-516 cause.
    pub cause: &'static str,
    /// The request member at fault: `relation` or `admit_late`.
    pub member: &'static str,
    /// For `admitted-not-late`, the name no late observation carries.
    pub observation: Option<String>,
}

/// Internal operations on [`CorrectionRefusal`] used by higher replay layers.
#[doc(hidden)]
pub trait CorrectionRefusalExt: Sized {
    fn of(cause: &'static str, member: &'static str) -> Self;
}

impl CorrectionRefusalExt for CorrectionRefusal {
    fn of(cause: &'static str, member: &'static str) -> Self {
        Self {
            cause,
            member,
            observation: None,
        }
    }
}

/// Borrow the ledger without granting access to its representation.
#[doc(hidden)]
pub trait LedgerView {
    fn rows(&self) -> &[LedgerResult];
    fn format_tag(&self) -> &str;
}

impl LedgerView for EvidenceLedgerFile {
    fn rows(&self) -> &[LedgerResult] { &self.results }
    fn format_tag(&self) -> &str { &self.format }
}

/// Ordered comparison inputs for the correction reader.
#[doc(hidden)]
pub trait EvidenceKeyView {
    fn labels(&self) -> [&str; 3];
    fn ordinal(&self) -> u64;
    fn trigger(&self) -> Option<&str>;
}

impl EvidenceKeyView for EvidenceKey {
    fn labels(&self) -> [&str; 3] { [&self.package, &self.clause, &self.occurrence.role] }
    fn ordinal(&self) -> u64 { self.occurrence.ordinal }
    fn trigger(&self) -> Option<&str> { self.trigger.as_deref() }
}

impl LedgerResult {
    #[doc(hidden)]
    pub fn key(&self) -> &EvidenceKey { &self.key }
    #[doc(hidden)]
    pub fn result_identity(&self) -> &str { &self.result_identity }
    #[doc(hidden)]
    pub fn input_identity(&self) -> &str { &self.input_identity }
    #[doc(hidden)]
    pub fn has_correspondence(&self) -> bool { self.correspondence.is_some() }
    #[doc(hidden)]
    pub fn lineage(&self) -> u64 { self.lineage }
    #[doc(hidden)]
    pub fn superseded(&self) -> &[String] { &self.superseded }
}
