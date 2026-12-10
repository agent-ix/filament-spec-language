// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-029 PL-7: the plugin refusal types, the FSL-only cause kinds and the
//! `invalid_result` cause spellings. Pure data, its spellings and the
//! refusal of an FSL-only kind; the settlement lives in `plugin`.

use super::{
    InconclusiveCause, TerminalRecord, PREMISE_UNPROVED_KIND, PROOF_NOT_CERTIFIED_KIND,
    PROVIDER_ANSWER_UNCONFIRMED_KIND, REPLAY_PARITY_KIND, REPLAY_REFUSED_KIND,
    TRANSFER_NOT_PRESERVING_KIND,
};
use crate::outcome::OutcomeDiagnostic;
use fsl_foundation::{BackendId, RequestIndex};

/// A cause settled by FSL's own replay or Kani mapping, never by a provider
/// (ADR-029 PL-7). The wire spells only the kind; the typed payload exists
/// on the FSL side alone.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FslOnlyCause {
    /// `replay-parity`.
    ReplayParity,
    /// `replay-refused`.
    ReplayRefused,
    /// `kani_vacuous_proof`, spelled as the plugin wire spells it.
    KaniVacuousProof,
    /// `premise-unproved`: only the verification planner settles it (FSpec
    /// FR-331 "planner-only cause", FSL FR-529).
    PremiseUnproved,
    /// `transfer-not-preserving`: only the verification planner settles it.
    TransferNotPreserving,
    /// `provider-answer-unconfirmed`: only the producer's proof guard settles
    /// it (FSpec FR-331 "Result entries").
    ProviderAnswerUnconfirmed,
    /// `proof-not-certified`: only the producer settles it, for a request
    /// that requires certified proofs (FSpec FR-331 "Certification").
    ProofNotCertified,
}

/// The plugin wire's spelling of the vacuity cause. FSpec FR-331 keeps the
/// AD-016 underscore spelling for it (`kani_vacuous_proof` is outside the
/// hyphenated cause table), whereas FSL's outcome document writes
/// `kani-vacuous-proof` ([`super::KANI_VACUOUS_PROOF_KIND`]). The hyphenated
/// spelling is no cause FR-331 lists for a plugin, so it is an ordinary
/// unknown kind here.
pub(super) const PLUGIN_WIRE_KANI_VACUOUS_PROOF: &str = "kani_vacuous_proof";

impl FslOnlyCause {
    /// The cause kind's spelling on the plugin wire (FSpec FR-331).
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ReplayParity => REPLAY_PARITY_KIND,
            Self::ReplayRefused => REPLAY_REFUSED_KIND,
            Self::KaniVacuousProof => PLUGIN_WIRE_KANI_VACUOUS_PROOF,
            Self::PremiseUnproved => PREMISE_UNPROVED_KIND,
            Self::TransferNotPreserving => TRANSFER_NOT_PRESERVING_KIND,
            Self::ProviderAnswerUnconfirmed => PROVIDER_ANSWER_UNCONFIRMED_KIND,
            Self::ProofNotCertified => PROOF_NOT_CERTIFIED_KIND,
        }
    }
}

/// Read the cause kind a plugin's `inconclusive` result names: an FSL-only
/// kind is refused, any other kind is the caller's to read.
#[ix_trace_rs::string_edge]
pub fn read_plugin_cause_kind(kind: &str) -> Result<(), PluginResultRefusal> {
    let claimed = match kind {
        REPLAY_PARITY_KIND => FslOnlyCause::ReplayParity,
        REPLAY_REFUSED_KIND => FslOnlyCause::ReplayRefused,
        PLUGIN_WIRE_KANI_VACUOUS_PROOF => FslOnlyCause::KaniVacuousProof,
        PREMISE_UNPROVED_KIND => FslOnlyCause::PremiseUnproved,
        TRANSFER_NOT_PRESERVING_KIND => FslOnlyCause::TransferNotPreserving,
        PROVIDER_ANSWER_UNCONFIRMED_KIND => FslOnlyCause::ProviderAnswerUnconfirmed,
        PROOF_NOT_CERTIFIED_KIND => FslOnlyCause::ProofNotCertified,
        _ => return Ok(()),
    };
    Err(PluginResultRefusal::FslOnlyCause(claimed))
}

/// A plugin result FSL refuses; the item settles `failed` (ADR-029 PL-7,
/// FR-290). Every pointer is an RFC 6901 JSON pointer: relative to the result
/// entry for a `basis`, `certification` or `cause`, and to the
/// `counterexamples` entry for assignments.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PluginResultRefusal {
    /// The result claims a cause only FSL settles.
    #[error("a plugin result claims the FSL-only cause {}", .0.as_str())]
    FslOnlyCause(FslOnlyCause),
    /// The `proved` result reports a basis only the core establishes: the
    /// Kani check count (`bounded-proof`), a core-recomputed closed form or
    /// a replayed witness, or a core-checked `exact-value`, `value-bounds` or
    /// `zone-certified`.
    #[error("a plugin proof reports a basis only the core establishes")]
    CoreOnlyBasis,
    /// A `refuted` result with nothing to replay as canonical assignments:
    /// no `counterexample`, or one that is not `assignments` (ADR-029 PL-7).
    #[error("a plugin `refuted` result has no counterexample to replay at {pointer}")]
    MissingCounterexample {
        /// `/counterexample` or `/counterexample/type`.
        pointer: String,
        /// Which `invalid_result` cause applies.
        cause: ValueFault,
    },
    /// The `type` is no spelling FR-331 lists for the member.
    #[error("the plugin result spells a `type` FR-331 does not list at {pointer}")]
    UnknownSpelling {
        /// The pointer of the `type`.
        pointer: String,
    },
    /// A required member is absent.
    #[error("the plugin result lacks the member at {pointer}")]
    MissingMember {
        /// The pointer of the absent member.
        pointer: String,
    },
    /// A member FR-331 does not define for this spelling is present.
    #[error("the plugin result holds the undefined member at {pointer}")]
    UnknownMember {
        /// The pointer of the member.
        pointer: String,
    },
    /// A member is outside its FR-331 domain: a wrong JSON kind, an
    /// out-of-range number or a value its reader refuses.
    #[error("the plugin result holds a malformed value at {pointer}")]
    Malformed {
        /// The pointer of the value.
        pointer: String,
        /// Which `invalid_result` cause applies: `WrongValueKind` when the
        /// member's JSON kind is not the kind its domain takes, otherwise
        /// `InvalidValue`.
        cause: ValueFault,
    },
    /// A valid FR-331 value that FSL's type cannot hold for a plugin.
    #[error("FSL cannot hold the plugin result feature `{feature}` at {pointer}")]
    Unsupported {
        /// The pointer of the value.
        pointer: String,
        /// The received spelling.
        feature: String,
    },
    /// A `certification` of `certified` or `uncertified`: only the core and
    /// first-party engines may claim them.
    #[error("a plugin proof claims the certification `{received}`, not `trusted`")]
    CertificationNotTrusted {
        /// The received string.
        received: String,
    },
}

/// A rejected typed plugin cause and the exact original native source.
#[derive(Debug, thiserror::Error)]
#[error("{refusal}")]
pub struct PluginInconclusiveRefused {
    /// The same logical plugin refusal reported by the wire boundary.
    pub refusal: PluginResultRefusal,
    /// The original owned or retained cause, moved without projection.
    pub original: InconclusiveCause,
}

/// The `invalid_result` cause of a value that is absent or outside its FR-331
/// domain (FSpec FR-272).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ValueFault {
    /// `missing-member`.
    MissingMember,
    /// `wrong-value-kind`: the JSON kind is not the kind the domain takes.
    WrongValueKind,
    /// `invalid-value`: the right kind, outside the domain.
    InvalidValue,
}

impl ValueFault {
    /// The FR-272 cause spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MissingMember => "missing-member",
            Self::WrongValueKind => "wrong-value-kind",
            Self::InvalidValue => "invalid-value",
        }
    }
}

impl PluginResultRefusal {
    /// The FR-272 `(code, cause)` pair of this refusal and its pointer, the
    /// structured form of [`Self::diagnostic`]: `invalid_result` with the
    /// cause its table gives and the pointer it names, or
    /// `unknown_required_feature`/`unsupported-feature` with the pointer of
    /// the unsupported value.
    pub fn catalog(&self) -> (&'static str, &'static str, Option<&str>) {
        const INVALID: &str = "invalid_result";
        match self {
            Self::FslOnlyCause(_) => (INVALID, "unknown-cause", Some("/cause/type")),
            Self::CoreOnlyBasis => (INVALID, "unknown-cause", Some("/basis/type")),
            Self::UnknownSpelling { pointer } => (INVALID, "unknown-cause", Some(pointer)),
            Self::MissingMember { pointer } => (INVALID, "missing-member", Some(pointer)),
            Self::MissingCounterexample { pointer, cause } | Self::Malformed { pointer, cause } => {
                (INVALID, cause.as_str(), Some(pointer))
            }
            Self::UnknownMember { pointer } => (INVALID, "unknown-member", Some(pointer)),
            Self::CertificationNotTrusted { .. } => {
                (INVALID, "certification-mismatch", Some("/certification"))
            }
            Self::Unsupported { pointer, .. } => (
                "unknown_required_feature",
                "unsupported-feature",
                Some(pointer),
            ),
        }
    }

    /// The outcome-document diagnostic for this refusal (FR-290
    /// "Diagnostics", ADR-029 CB-4), with the FR-272 code and cause the table
    /// gives. Every `invalid_result` cause names `document_pointer`, the
    /// refusal's pointer, and `CertificationNotTrusted`
    /// (`certification-mismatch`) also names `expected` `trusted` and
    /// `actual`. `Unsupported` is `unknown_required_feature`/
    /// `unsupported-feature`. `item_index` is the result item's index and
    /// `received` the spelling or JSON kind the plugin sent, which the driver
    /// holds as wire text.
    pub fn diagnostic(&self, item_index: usize, received: &str) -> OutcomeDiagnostic {
        let invalid = |cause: &'static str, pointer: &str, extra: &str| {
            OutcomeDiagnostic::new(
                Some(cause),
                "invalid_result",
                None,
                format!(
                    "result item {item_index}: document_pointer `{pointer}`, \
                     received `{received}`{extra}"
                ),
            )
        };
        match self {
            Self::FslOnlyCause(_) => invalid("unknown-cause", "/cause/type", ""),
            Self::CoreOnlyBasis => invalid("unknown-cause", "/basis/type", ""),
            Self::UnknownSpelling { pointer } => invalid("unknown-cause", pointer, ""),
            Self::MissingMember { pointer } => invalid("missing-member", pointer, ""),
            Self::MissingCounterexample { pointer, cause } => invalid(cause.as_str(), pointer, ""),
            Self::UnknownMember { pointer } => invalid("unknown-member", pointer, ""),
            Self::Malformed { pointer, cause } => invalid(cause.as_str(), pointer, ""),
            Self::CertificationNotTrusted { received: actual } => invalid(
                "certification-mismatch",
                "/certification",
                &format!(", expected `trusted`, actual `{actual}`"),
            ),
            Self::Unsupported { pointer, feature } => OutcomeDiagnostic::new(
                Some("unsupported-feature"),
                "unknown_required_feature",
                None,
                format!(
                    "result item {item_index}: member `{pointer}`, feature `{feature}` is not \
                     held by plugin settlement"
                ),
            ),
        }
    }

    /// The item's terminal record: `failed`, naming the plugin. The record
    /// carries no diagnostic; the driver carries the refusal in the outcome
    /// document (`OutcomeDiagnostic::new`).
    pub fn record(self, request_index: RequestIndex, plugin: BackendId) -> TerminalRecord {
        TerminalRecord::failed(request_index, plugin)
    }
}
