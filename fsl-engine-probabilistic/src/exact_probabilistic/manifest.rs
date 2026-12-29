// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5's FR-331 provider manifest (FR-280, ADR-028 SP-3): the data this
//! engine publishes so the registry can route items to it. It is data of
//! this module, not of `fsl-route`, which holds the registry and FR-288's
//! conversion and no engine's manifest.
//!
//! EN-5 settles one (kind, mode) pair, `probabilistic-satisfaction` over a
//! `unbounded` extent, with the evidence kind `exact` and no other: EN-4 holds
//! `statistical` for the same kind, and one claim requested with either kind
//! is two items (ADR-028 SP-3). Its `domains` are the boundable domains its
//! product explores: `population` and `integer`.

use filament_checked::model::capability::Capability;
use fsl_foundation::bound::DomainKind;
use fsl_route::{
    descriptor_from_manifest, BackendDescriptor, Candidate, EvidenceKind, ManifestMembers, Mode,
    ProviderOrigin, RegistrationRefusal,
};
use fsl_semantics::check::capability_wire;
use ix_trace_rs::implements;

/// EN-5's backend identity, the identity its terminal records name.
pub const BACKEND_ID: &str = "en-5";

/// Per-item, closed EN-5 route selection (FR-741).
pub const EXACT_ROUTE: &str = "exact_probability_route";
/// Per-item opt-in to independent checking and evidence.
pub const EXACT_EVIDENCE: &str = "exact_probability_evidence";
/// Supplied canonical compact certificate, in the request's string options.
pub const EXACT_CHECK: &str = "exact_probability_check";
/// The expanded probability certificate form.
pub const EXPANDED: &str = "expanded";
/// Existing explicit product route.
pub const PRODUCT: &str = "product/v1";
/// Require a checked stationary bounded-survival quotient.
pub const STATIONARY_SURVIVAL: &str = "stationary-survival/v1";

/// The linked engine never guesses a required route from the model.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ExactRoute {
    /// Ordinary explicit product.
    #[default]
    Product,
    /// Required stationary survival proof.
    StationarySurvival,
}

impl ExactRoute {
    /// Reject unknown option values rather than executing the default.
    #[implements("FR-741-AC-11")]
    pub fn read(value: Option<&str>) -> Option<Self> {
        match value {
            None | Some(PRODUCT) => Some(Self::Product),
            Some(STATIONARY_SURVIVAL) => Some(Self::StationarySurvival),
            Some(_) => None,
        }
    }
}

/// Certificate form selected independently of the execution route.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ExactEvidence {
    /// Return the computed result directly.
    #[default]
    None,
    /// Produce and independently check expanded evidence.
    Expanded,
    /// Produce and independently check stationary recurrence evidence.
    Stationary,
}

impl ExactEvidence {
    /// Read a present or omitted evidence setting.
    #[implements("FR-741-AC-20", "FR-741-AC-21")]
    pub fn read(value: Option<&str>) -> Option<Self> {
        match value {
            None => Some(Self::None),
            Some(EXPANDED) => Some(Self::Expanded),
            Some(STATIONARY_SURVIVAL) => Some(Self::Stationary),
            Some(_) => None,
        }
    }
}

/// Execution and evidence selected for one exact item.
#[derive(Clone, Debug, Default)]
pub struct ExactSelection {
    /// Construction and solve route.
    pub route: ExactRoute,
    /// Optional certificate form.
    pub evidence: ExactEvidence,
    /// An independent check of the supplied canonical JSON, if requested.
    pub check: Option<std::sync::Arc<str>>,
}

impl ExactSelection {
    /// Select the expanded product certificate explicitly.
    pub const EXPANDED_PRODUCT: Self = Self {
        route: ExactRoute::Product,
        evidence: ExactEvidence::Expanded,
        check: None,
    };

    /// Read both item option selectors.
    #[implements("FR-741-AC-20")]
    pub fn read(options: &std::collections::BTreeMap<String, String>) -> Option<Self> {
        Some(Self {
            route: ExactRoute::read(options.get(EXACT_ROUTE).map(String::as_str))?,
            evidence: ExactEvidence::read(options.get(EXACT_EVIDENCE).map(String::as_str))?,
            check: options
                .get(EXACT_CHECK)
                .filter(|value| !value.is_empty())
                .map(|value| value.as_str().into()),
        })
    }
}

/// The (kind, mode) pairs EN-5 advertises: exactly one.
pub const ADVERTISED: [(Option<&str>, Option<&str>); 1] = [(
    Some(capability_wire(Capability::ProbabilisticSatisfaction)),
    Some(Mode::Unbounded.to_wire()),
)];

/// The boundable domain kinds EN-5's product explores.
pub const DOMAINS: [&str; 2] = [
    DomainKind::Population.to_wire(),
    DomainKind::Integer.to_wire(),
];

/// The evidence kinds EN-5 settles: `exact` only.
pub const EVIDENCE_KINDS: [&str; 1] = [EvidenceKind::Exact.to_wire()];

/// EN-5's routed descriptor, converted from [`ADVERTISED`], [`DOMAINS`] and
/// [`EVIDENCE_KINDS`] by FR-288's conversion. `origin` is the host's fact
/// (ADR-029 PV-1).
///
/// # Errors
///
/// Only if the registry's admission rules refuse this module's own data,
/// which the tests of this module rule out.
pub fn descriptor(origin: ProviderOrigin) -> Result<BackendDescriptor, RegistrationRefusal> {
    descriptor_from_manifest(
        Candidate::new(fsl_foundation::BackendId::new(BACKEND_ID)),
        origin,
        fsl_route::ProviderParty::FirstParty,
        ADVERTISED,
        ManifestMembers {
            domains: Some(&DOMAINS),
            fairness_kinds: None,
            evidence_kinds: Some(&EVIDENCE_KINDS),
            memory_models: None,
            reductions: None,
        },
    )
    .map(|descriptor| {
        descriptor
            .with_options([
                (EXACT_ROUTE.to_owned(), PRODUCT.to_owned()),
                (EXACT_CHECK.to_owned(), String::new()),
            ])
            .with_option_values(
                EXACT_EVIDENCE,
                [EXPANDED.to_owned(), STATIONARY_SURVIVAL.to_owned()],
            )
            .with_option_values(
                EXACT_ROUTE,
                [PRODUCT.to_owned(), STATIONARY_SURVIVAL.to_owned()],
            )
    })
}
