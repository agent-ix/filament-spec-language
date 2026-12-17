// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-029 PL-7: the plugin refusal types, the FSL-only cause kinds, the
//! `invalid_result` cause spellings, and the terminal records of a plugin's
//! `proved` and `inconclusive` results. A `proved` settles as a `trusted`
//! proof, and a result that claims an FSL-only cause is refused. The replayed
//! counterexample arm lives in `plugin`.

use super::vocabulary::{FslOnlyCause, PluginResultRefusal, ValueFault};
use super::{
    Certification, InconclusiveCause, ProofBasis, TerminalValue, PREMISE_UNPROVED_KIND,
    PROOF_NOT_CERTIFIED_KIND, PROVIDER_ANSWER_UNCONFIRMED_KIND, REPLAY_PARITY_KIND,
    REPLAY_REFUSED_KIND, TRANSFER_NOT_PRESERVING_KIND,
};
use crate::outcome::OutcomeDiagnostic;
use fsl_foundation::{BackendId, RequestIndex};
use ix_trace_rs::implements;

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
            Self::VerusObligationUnproved => "verus-obligation-unproved",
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
        "verus-obligation-unproved" => FslOnlyCause::VerusObligationUnproved,
        PREMISE_UNPROVED_KIND => FslOnlyCause::PremiseUnproved,
        TRANSFER_NOT_PRESERVING_KIND => FslOnlyCause::TransferNotPreserving,
        PROVIDER_ANSWER_UNCONFIRMED_KIND => FslOnlyCause::ProviderAnswerUnconfirmed,
        PROOF_NOT_CERTIFIED_KIND => FslOnlyCause::ProofNotCertified,
        _ => return Ok(()),
    };
    Err(PluginResultRefusal::FslOnlyCause(claimed))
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
            Self::CertificationMismatch { .. } => {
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
    /// refusal's pointer, and `CertificationMismatch`
    /// (`certification-mismatch`) also names `expected` and `actual`. `Unsupported` is `unknown_required_feature`/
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
            Self::CertificationMismatch {
                expected,
                received: actual,
            } => invalid(
                "certification-mismatch",
                "/certification",
                &format!(", expected `{}`, actual `{actual}`", expected.as_str()),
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
    pub fn record<A>(
        self,
        request_index: RequestIndex,
        plugin: BackendId,
    ) -> super::TerminalStorage<A> {
        super::TerminalStorage::<A>::failed(request_index, plugin)
    }
}

impl<A> super::TerminalStorage<A> {
    /// A plugin's `proved` result: `proved` with the basis the plugin
    /// reports, the certification `trusted` and `plugin`'s identity
    /// (ADR-029 PL-7, RU-4). The Kani check-count basis is refused, and so
    /// is a `bounded-solver` basis, which only a hybrid claim's coverage can
    /// admit (`hybrid_plugin_proof_record`, FR-250): it is
    /// `Malformed` at `/basis/type`.
    pub fn from_plugin_proof(
        request_index: RequestIndex,
        plugin: BackendId,
        basis: ProofBasis,
    ) -> Result<Self, PluginResultRefusal> {
        if matches!(basis, ProofBasis::BoundedSolver { .. }) {
            return Err(PluginResultRefusal::Malformed {
                pointer: "/basis/type".to_owned(),
                cause: ValueFault::InvalidValue,
            });
        }
        // Exhaustive on purpose: a new `ProofBasis` variant must be decided
        // here. A basis whose certificate or evidence the core checks
        // (ADR-018 §1, ADR-026, ADR-028) is never a plugin's to claim.
        match basis {
            ProofBasis::Checks { .. }
            | ProofBasis::Verus { .. }
            | ProofBasis::ClosedForm { .. }
            | ProofBasis::ExactValue { .. }
            | ProofBasis::ValueBounds { .. }
            | ProofBasis::ZoneCertified
            | ProofBasis::Witness { .. }
            | ProofBasis::Linked { .. } => {
                return Err(PluginResultRefusal::CoreOnlyBasis);
            }
            ProofBasis::Exhaustive
            | ProofBasis::BoundedComplete { .. }
            | ProofBasis::Inductive { .. }
            | ProofBasis::BoundedSolver { .. }
            | ProofBasis::InductiveSolver { .. }
            | ProofBasis::Reduced { .. } => {}
        }
        Ok(Self::with_backend(
            request_index,
            plugin,
            TerminalValue::Proved {
                basis,
                certification: Certification::Trusted,
            },
        ))
    }

    /// A plugin's `inconclusive` result with the typed cause the driver read
    /// from the wire. `replay-parity` and `replay-refused` are FSL's own and
    /// are refused (the cause `kani_vacuous_proof` has no
    /// [`InconclusiveCause`] value; `read_plugin_cause_kind` refuses its
    /// spelling).
    /// A refusal retains the complete original typed cause.
    #[implements(
        "FR-289-AC-12",
        "FR-1052-AC-4",
        "FSpec-FR-331-AC-91"
    )]
    #[allow(
        clippy::result_large_err,
        reason = "Return the original native cause without another allocation"
    )]
    pub fn from_plugin_inconclusive(
        request_index: RequestIndex,
        plugin: BackendId,
        cause: InconclusiveCause,
    ) -> Result<Self, PluginInconclusiveRefused> {
        let refused = match &cause {
            InconclusiveCause::ReplayParity(_)
            | InconclusiveCause::ObservedReplayParity
            | InconclusiveCause::RetainedRefinementReplayParity(_) => {
                Some(FslOnlyCause::ReplayParity)
            }
            InconclusiveCause::ReplayRefused(_)
            | InconclusiveCause::ObservedReplayRefusal
            | InconclusiveCause::ReplayRefusedAtBound { .. }
            | InconclusiveCause::ReplayRefusedAtLimit { .. } => Some(FslOnlyCause::ReplayRefused),
            InconclusiveCause::VerusObligationUnproved => {
                Some(FslOnlyCause::VerusObligationUnproved)
            }
            InconclusiveCause::PremiseUnproved { .. } => Some(FslOnlyCause::PremiseUnproved),
            InconclusiveCause::TransferNotPreserving { .. } => {
                Some(FslOnlyCause::TransferNotPreserving)
            }
            InconclusiveCause::ProviderAnswerUnconfirmed { .. } => {
                Some(FslOnlyCause::ProviderAnswerUnconfirmed)
            }
            InconclusiveCause::ProofNotCertified { .. }
            | InconclusiveCause::RetainedProofNotCertified(_) => {
                Some(FslOnlyCause::ProofNotCertified)
            }
            _ => None,
        };
        match refused {
            Some(kind) => Err(PluginInconclusiveRefused {
                refusal: PluginResultRefusal::FslOnlyCause(kind),
                original: cause,
            }),
            None => Ok(Self::with_backend(
                request_index,
                plugin,
                TerminalValue::Inconclusive(cause),
            )),
        }
    }
}

#[cfg(test)]
mod linked_basis_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-331-AC-91")]
    fn plugin_proof_reader_refuses_the_linked_result_wrapper() {
        let result = super::super::TerminalRecord::from_plugin_proof(
            RequestIndex::new(0),
            BackendId::new("verus"),
            ProofBasis::Linked {
                basis: Box::new(ProofBasis::Exhaustive),
                scope: std::sync::Arc::new(serde_json::Value::Array(Vec::new())),
            },
        );
        assert!(matches!(result, Err(PluginResultRefusal::CoreOnlyBasis)));
    }
}

use crate::hybrid_replay::counterexample::{HybridCounterexampleKind, UndefinedPackage};
use crate::hybrid_replay::{HybridTrace, HybridWireRefusal};
use fsl_semantics::check::CheckedHybridModel;
use serde_json::Value;

/// Builds a malformed plugin-value refusal with its domain-specific class.
#[doc(hidden)]
pub fn malformed(kind_ok: bool, pointer: String) -> PluginResultRefusal {
    PluginResultRefusal::Malformed {
        pointer,
        cause: if kind_ok {
            ValueFault::InvalidValue
        } else {
            ValueFault::WrongValueKind
        },
    }
}

fn invalid(pointer: String) -> PluginResultRefusal {
    malformed(true, pointer)
}

/// Resolve the FR-290 counterexample kind with the wire reader's pointer convention.
#[doc(hidden)]
pub fn read_hybrid_kind(
    kind_value: &Value,
    kind_pointer: &str,
    package: Option<&UndefinedPackage<'_>>,
) -> Result<HybridCounterexampleKind, PluginResultRefusal> {
    // The `undefined-evaluation` envelope's pointers are rooted at the kind
    // (`/kind/where/locus`), the rest at the counterexample.
    let undefined = kind_value.get("type").and_then(Value::as_str) == Some("undefined-evaluation");
    let kind_text = if undefined { "/kind" } else { kind_pointer };
    let kind_at = kind_text
        .parse()
        .map_err(|_| invalid(kind_pointer.to_owned()))?;
    HybridCounterexampleKind::from_wire(kind_value, &kind_at, package).map_err(refusal)
}

/// A plugin refusal for a [`HybridWireRefusal`]: the one hybrid decoder's
/// member-level defects, as FR-290 spells them.
fn refusal(error: HybridWireRefusal) -> PluginResultRefusal {
    use crate::shared_wire::WireDefectKind as Kind;
    match error {
        HybridWireRefusal::Shape { pointer, kind } => {
            let pointer = pointer.as_str().to_owned();
            match kind {
                Kind::Missing => PluginResultRefusal::MissingMember { pointer },
                Kind::UnknownMember => PluginResultRefusal::UnknownMember { pointer },
                Kind::WrongKind => malformed(false, pointer),
                Kind::Invalid | Kind::UnknownVariant => invalid(pointer),
            }
        }
        HybridWireRefusal::Trace(refusal) => invalid(refusal.pointer.as_str().to_owned()),
    }
}

/// A `HybridTrace` in FSpec FR-193's wire form over `model`, after the
/// correspondence refusals of "Hybrid trace".
#[doc(hidden)]
pub fn read_trace(
    model: &CheckedHybridModel,
    value: &Value,
    pointer: &str,
) -> Result<HybridTrace, PluginResultRefusal> {
    let at = pointer.parse().map_err(|_| invalid(pointer.to_owned()))?;
    HybridTrace::from_wire_at(value, &at, model).map_err(refusal)
}
