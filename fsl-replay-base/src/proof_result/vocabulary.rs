// SPDX-License-Identifier: AGPL-3.0-or-later
//! Data-only refusal vocabulary shared by result readers.

/// A cause that process providers cannot report.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FslOnlyCause {
    /// `replay-parity`.
    ReplayParity,
    /// `replay-refused`.
    ReplayRefused,
    /// `kani_vacuous_proof`.
    KaniVacuousProof,
    /// `verus-obligation-unproved` is reserved for the linked Verus backend.
    VerusObligationUnproved,
    /// `premise-unproved`.
    PremiseUnproved,
    /// `transfer-not-preserving`.
    TransferNotPreserving,
    /// `provider-answer-unconfirmed`.
    ProviderAnswerUnconfirmed,
    /// `proof-not-certified`.
    ProofNotCertified,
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
    /// A `certification` string of FSpec FR-331 that is not the label of the
    /// registered party (FR-290-AC-22): `certified` is the core's alone.
    #[error("a plugin proof claims the certification `{received}`, not `{}`", .expected.as_str())]
    CertificationMismatch {
        /// The label the registered party may claim.
        expected: super::Certification,
        /// The received string.
        received: String,
    },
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
