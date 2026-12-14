// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-6's FR-331 provider manifest (FR-280): the data the zone engine
//! publishes so the registry can route items to it, converted by FR-288's
//! conversion as EN-1's is ([`fsl_engine_kernel::model_check::manifest`]).
//!
//! EN-6 settles `temporal-satisfaction` over a `bounded` and an `unbounded`
//! domain: the timed claims, deadlock-freedom and time-lock-freedom items it
//! decides on zones. Zones are symbolic, so a timed item needs no finite
//! bound on time (FR-239); an unbounded population root is still refused
//! in-engine with `RequiresBound` (FR-239-AC-4). It
//! decides under weak and strong fairness read over time (FR-240), and
//! applies symmetry and no other reduction (FSpec FR-430).

use filament_checked::model::capability::Capability;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::ReductionKind;
use fsl_route::{
    descriptor_from_manifest, BackendDescriptor, Candidate, FairnessKindsMember, FairnessLabel,
    ManifestMembers, Mode, ProviderOrigin, RegistrationRefusal,
};
use fsl_semantics::check::capability_wire;

/// EN-6's backend identity, the identity its terminal records name.
pub const BACKEND_ID: &str = "en-6";

/// EN-6 advertises bounded and unbounded temporal checking and bounded
/// release-backed schedulability over task products.
pub const ADVERTISED: [(Option<&str>, Option<&str>); 3] = [
    (
        Some(capability_wire(Capability::TemporalSatisfaction)),
        Some(Mode::Bounded.to_wire()),
    ),
    (
        Some(capability_wire(Capability::TemporalSatisfaction)),
        Some(Mode::Unbounded.to_wire()),
    ),
    (
        Some(capability_wire(Capability::Schedulability)),
        Some(Mode::Bounded.to_wire()),
    ),
];

/// The boundable domain kinds EN-6's subject universes bound.
pub const DOMAINS: [&str; 2] = [
    DomainKind::Population.to_wire(),
    DomainKind::Integer.to_wire(),
];

/// The fairness kinds EN-6 decides under, read over time (FR-240).
pub const FAIRNESS_KINDS: [FairnessLabel<'static>; 2] =
    [FairnessLabel::Text("weak"), FairnessLabel::Text("strong")];

/// The reductions EN-6 applies: symmetry only (FSpec FR-430).
pub const REDUCTIONS: [&str; 1] = [ReductionKind::Symmetry.as_str()];

/// The provider option that selects a timed route (FR-243, FR-632).
pub const METHOD: &str = fsl_engine_kernel::engine_kernel::manifest_ids::METHOD;

/// EN-6's one `method` value, its default: zone search (FR-239).
pub const METHOD_ZONES: &str = "zones";

/// The timed state-graph forms EN-6 decides over its checked zone graph
/// (FSpec FR-331, FR-390).
pub const STATE_GRAPH_FORMS: [fsl_route::StateGraphFormKind; 3] = [
    fsl_route::StateGraphFormKind::Possible,
    fsl_route::StateGraphFormKind::AlwaysPossible,
    fsl_route::StateGraphFormKind::UniquePath,
];

/// EN-6's routed descriptor, converted from [`ADVERTISED`], [`DOMAINS`],
/// [`FAIRNESS_KINDS`] and [`REDUCTIONS`] by FR-288's conversion, and
/// marked as deciding a `time dense` subject, so an item over one routes to
/// EN-6 alone (FSL FR-243, FR-430). `origin` is the host's fact (ADR-029 PV-1).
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
            fairness_kinds: Some(FairnessKindsMember::List(&FAIRNESS_KINDS)),
            evidence_kinds: None,
            memory_models: None,
            reductions: Some(&REDUCTIONS),
        },
    )
    .map(|descriptor| {
        descriptor
            .with_timed()
            .with_state_graph_forms(STATE_GRAPH_FORMS)
            .with_task_product()
            .with_option_values(METHOD, [METHOD_ZONES.to_owned()])
    })
}
