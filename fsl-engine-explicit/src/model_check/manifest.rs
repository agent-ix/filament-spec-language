// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-1's FR-331 provider manifest (FR-280): the data this engine publishes
//! so the registry can route items to it. It is data of this module, not of
//! `fsl-route`, which holds the registry and FR-288's conversion and no
//! engine's manifest.
//!
//! EN-1 advertises `temporal-satisfaction` in both `bounded` and `unbounded`
//! modes: the reachable invariants, bounded clauses, liveness and
//! deadlock-freedom items its explicit-state search decides over a finite
//! subject (ADR-018). It decides under weak and strong fairness. Its
//! `domains` are the boundable domains the subject's universes bound:
//! `population` and `integer`. Every label is spelled by the type that owns
//! it, so this module restates no wire string but the two fairness kinds
//! `fsl-route` reads by their literal spelling.

use filament_checked::model::capability::Capability;
use filament_semantic_value::memory::MemoryModelName;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::ReductionKind;
use fsl_route::{
    descriptor_from_manifest, BackendDescriptor, Candidate, FairnessKindsMember, FairnessLabel,
    ManifestMembers, Mode, ProviderOrigin, RegistrationRefusal,
};
use fsl_semantics::check::capability_wire;

/// EN-1's backend identity, the identity its terminal records name.
pub const BACKEND_ID: &str = fsl_route::tie::EN1;

/// The default case budget for EN-1's operation-contract items.
pub const DEFAULT_MAX_CASES: std::num::NonZeroU64 =
    fsl_engine_kernel::engine_kernel::manifest_ids::CONTRACT_DEFAULT_MAX_CASES;

/// The (kind, mode) pairs EN-1 advertises: both temporal extent modes, for
/// `temporal-satisfaction` and for an invariant's `operation-contract`.
pub const ADVERTISED: [(Option<&str>, Option<&str>); 4] = [
    (
        Some(capability_wire(Capability::TemporalSatisfaction)),
        Some(Mode::Bounded.to_wire()),
    ),
    (
        Some(capability_wire(Capability::TemporalSatisfaction)),
        Some(Mode::Unbounded.to_wire()),
    ),
    // FR-489, FR-625: an `invariant` state clause over a model subject, in
    // the modes `temporal-satisfaction` has.
    (
        Some(capability_wire(Capability::OperationContract)),
        Some(Mode::Bounded.to_wire()),
    ),
    (
        Some(capability_wire(Capability::OperationContract)),
        Some(Mode::Unbounded.to_wire()),
    ),
];

/// The boundable domain kinds EN-1's subject universes bound.
pub const DOMAINS: [&str; 2] = [
    DomainKind::Population.to_wire(),
    DomainKind::Integer.to_wire(),
];

/// The fairness kinds EN-1 decides under (ADR-019).
pub const FAIRNESS_KINDS: [FairnessLabel<'static>; 2] =
    [FairnessLabel::Text("weak"), FairnessLabel::Text("strong")];

/// The memory models EN-1 decides (FR-226, FSpec FR-331-AC-30).
pub const MEMORY_MODELS: [MemoryModelName; 3] = [
    MemoryModelName::Sc,
    MemoryModelName::Tso,
    MemoryModelName::Ra,
];

/// The reductions EN-1 applies (FR-159 "Capability"), as FSpec FR-382's
/// `reductions` member spells them.
pub const REDUCTIONS: [&str; 3] = [
    ReductionKind::Symmetry.as_str(),
    ReductionKind::PartialOrder.as_str(),
    ReductionKind::StateConstraint.as_str(),
];

/// EN-1's digital-clock route over a closed timed
/// subject's integer-clock reading (FR-243, FR-632).
pub const METHOD_DIGITAL_CLOCKS: &str = "digital-clocks";

/// Require EN-1's symbolic bounded Possible method.
pub const METHOD_SYMBOLIC_POSSIBLE: &str =
    fsl_replay_base::model_check::state_graph::SYMBOLIC_POSSIBLE_METHOD;

/// First horizon at which automatic Possible may try the symbolic route.
pub const AUTOMATIC_SYMBOLIC_POSSIBLE_MIN_DEPTH: usize = 8;

/// The state-graph claim forms EN-1 decides (FSpec FR-331 `state_graph_forms`,
/// FR-390): its explicit-state search over the explored graph (FR-168).
pub const STATE_GRAPH_FORMS: [fsl_route::StateGraphFormKind; 3] = [
    fsl_route::StateGraphFormKind::Possible,
    fsl_route::StateGraphFormKind::AlwaysPossible,
    fsl_route::StateGraphFormKind::UniquePath,
];

/// EN-1's routed descriptor, converted from [`ADVERTISED`], [`DOMAINS`],
/// [`FAIRNESS_KINDS`], [`MEMORY_MODELS`] and [`REDUCTIONS`] by FR-288's
/// conversion. `origin` is the host's fact (ADR-029 PV-1).
///
/// # Errors
///
/// Only if the registry's admission rules refuse this module's own data, which
/// the tests of this module rule out.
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
            memory_models: Some(&MEMORY_MODELS),
            reductions: Some(&REDUCTIONS),
        },
    )
    .map(|descriptor| {
        descriptor
            .with_max_cases(DEFAULT_MAX_CASES)
            .with_state_graph_forms(STATE_GRAPH_FORMS)
            .with_option_values(
                fsl_engine_kernel::engine_kernel::manifest_ids::METHOD,
                [
                    METHOD_DIGITAL_CLOCKS.to_owned(),
                    METHOD_SYMBOLIC_POSSIBLE.to_owned(),
                ],
            )
    })
}
