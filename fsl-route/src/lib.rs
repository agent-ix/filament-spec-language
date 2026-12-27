// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! `fsl-route`: the ADR-011 §6.1 layer **R** crate (ADR-011 §7.3
//! X-9) -- the `#185` capability-backend registry and router (ADR-012 §6,
//! §7). Among the workspace crates it depends only on `fsl-semantics`
//! (layer 3) and `fsl-foundation` (layer F), and on the layer-SV leaf
//! `filament-semantic-value` for the [`deadlock`] item's property form; its
//! third-party dependency is `thiserror`.
//!
//! `route` answers one question -- **which registered backends, if any,
//! advertise the capability kind a requested item needs** -- and nothing
//! else. It computes a candidate set from an explicitly-built [`Registry`]
//! value (ADR-012 §7.1), matching on the canonical
//! [`filament_checked::model::capability::Capability`] kind alone (FR-075): mode
//! (`bounded`/`unbounded`) never filters the initial set (FR-075-AC-5).
//! A selected authored induction further requires explicit support for the
//! whole obligation in unbounded mode (FSpec FR-347). Fairness kinds filter (FR-134): a backend is a
//! candidate for an item only when it advertises every fairness kind the
//! item's fairness set uses ([`Registry::candidates_for_fairness`]). So do
//! memory models (FR-226): an item over a subject with a weak `parallel` is
//! given only backends advertising its resolved models
//! ([`Registry::candidates_for_models`]).
//!
//! `route` negotiates nothing and settles no disposition. An item whose
//! kind no registered backend advertises reports an ordinary, well-formed
//! empty candidate set -- never a refusal, a panic, a hold, or a deferred/
//! pending outcome (FR-076). Every disposition -- `supported`,
//! `requires-bound`, `unsupported` (warned) and `invalid-request` -- is
//! settled downstream by `filament-contract-codegen`'s `negotiate_*`
//! (ADR-012 §7.2, filament-contract-codegen#86). The routing step
//! ([`routing`], FR-057) reads those settled dispositions back as input
//! data and gives a target only to a `supported` item; it produces no
//! disposition of its own.
//!
//! A backend registers from the labels its FR-331 provider manifest states
//! ([`descriptor_from_manifest`], FR-057-AC-8): each advertised kind and
//! mode is admitted under the same exact-label rules as a requested pair,
//! and an absent or unknown kind or an unknown mode refuses the whole
//! registration, keyed by backend identity. A candidate is the ADR-013
//! O-19 `backend` value: the backend identity alone ([`Candidate`]). Two
//! registrations of one identity are told apart by identity alone: a
//! differing second registration conflicts and the identity is refused
//! once (`duplicate-backend`, FR-290).
//!
//! The registry is an ordinary value (FR-075 "The registry is an ordinary
//! value, not ambient state"; FR-075-CON-1): it is built by the
//! orchestrating driver and passed as an argument to every consumer. This
//! module defines no `static`, `OnceLock` or `thread_local!`, and depends
//! on no plugin-discovery crate (`inventory`, `linkme`, `ctor`); FR-080
//! records the gates (`make route-lint`, `cargo deny check bans`) that hold
//! both of those.

pub mod deadlock;
pub mod declaration;
pub mod model_request;
pub mod reductions;
pub mod request;

/// FR-286: the typed request-refusal pairs produced by routing.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "unknown-member"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "invalid-value"),
];
pub mod routing;
pub mod tie;

use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::CatalogCode;
#[cfg(test)]
use filament_semantic_value::catalog::Category;
use filament_semantic_value::fairness::FairnessKind;
use filament_semantic_value::memory::MemoryModelName;
use fsl_foundation::bound::DomainKind;
pub use fsl_foundation::ObligationForm;
use fsl_foundation::{BackendId, ReductionKind};
#[cfg(test)]
use fsl_foundation::{Code, EmptyBackendIdentity};
use fsl_semantics::check::capability_from_wire;
pub use fsl_semantics::check::{NegotiationCause, NegotiationOutcome};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet, HashSet};

/// FR-331 backend-provider envelope version. FSL layer R owns the version
/// used by provider manifests, Codegen negotiation and the driver.
pub const BACKEND_PROVIDER_CONTRACT: &str = "filament.backend-provider/v1";

/// Whether a backend advertises a capability kind over a bounded domain
/// only, or over an unbounded domain too (ADR-012 §1.1).
///
/// `route` never compares `Mode` against a requested item's extent: that
/// comparison is `negotiate_*`'s work, after candidates are computed
/// (FR-075 "Candidate computation matches on capability kind alone"; an
/// advertised mode never excludes a registrant from a candidate set).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Mode {
    /// The backend admits only a finite, bounded domain.
    Bounded,
    /// The backend admits an unbounded domain (and, per ADR-012 §1.1, a
    /// bounded one too).
    Unbounded,
}

impl Mode {
    /// Both FR-290 modes. The order carries no meaning; the slice exists so
    /// [`Mode::from_wire`] derives from [`Mode::to_wire`] rather than
    /// restating the two labels.
    pub const ALL: &'static [Mode] = &[Mode::Bounded, Mode::Unbounded];

    /// The FR-290 wire spelling: exactly `bounded` or `unbounded`.
    pub const fn to_wire(self) -> &'static str {
        match self {
            Mode::Bounded => "bounded",
            Mode::Unbounded => "unbounded",
        }
    }

    /// Read a mode from its exact FR-290 wire spelling, with no
    /// normalization or default. Any other label (FR-290 "a mode outside
    /// these two") is `None`; [`descriptor_from_manifest`] turns that into
    /// `invalid_capability`/`unknown-mode`.
    pub fn from_wire(label: &str) -> Option<Mode> {
        Mode::ALL
            .iter()
            .copied()
            .find(|mode| mode.to_wire() == label)
    }
}

/// A probabilistic evidence kind (FR-290 "Evidence kinds"): what a
/// `probabilistic-satisfaction` provider produces and what an item asks for.
/// The two are never substituted for each other (FR-075-AC-13).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum EvidenceKind {
    /// A measured result with an error guarantee (EN-4).
    Statistical,
    /// An exact probability over the full finite subject.
    Exact,
}

/// A temporal provider's declared dynamics (FR-075-AC-19).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum DynamicsKind {
    /// Discrete state transitions and clocks.
    Discrete,
    /// Continuous variables or flows requiring a hybrid solver.
    Hybrid,
}

impl DynamicsKind {
    /// The exact FR-331 manifest spelling.
    pub const fn to_wire(self) -> &'static str {
        match self {
            Self::Discrete => "discrete",
            Self::Hybrid => "hybrid",
        }
    }

    /// Read an exact manifest spelling.
    #[ix_trace_rs::string_edge]
    pub fn from_wire(label: &str) -> Option<Self> {
        match label {
            "discrete" => Some(Self::Discrete),
            "hybrid" => Some(Self::Hybrid),
            _ => None,
        }
    }
}

impl From<fsl_semantics::family::ClaimEvidence> for EvidenceKind {
    fn from(evidence: fsl_semantics::family::ClaimEvidence) -> Self {
        match evidence {
            fsl_semantics::family::ClaimEvidence::Statistical => EvidenceKind::Statistical,
            fsl_semantics::family::ClaimEvidence::Exact => EvidenceKind::Exact,
        }
    }
}

/// The bounds a hybrid provider publishes in its descriptor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SolverBounds {
    /// The provider's solver step budget.
    pub max_solver_steps: Option<u64>,
    /// The provider's solver time budget, in seconds.
    pub max_solver_time: Option<u64>,
}

impl EvidenceKind {
    /// Both FR-290 evidence kinds. The order carries no meaning; the slice
    /// exists so [`EvidenceKind::from_wire`] derives from
    /// [`EvidenceKind::to_wire`] rather than restating the two labels.
    pub const ALL: &'static [EvidenceKind] = &[EvidenceKind::Statistical, EvidenceKind::Exact];

    /// The FR-290 wire spelling: exactly `statistical` or `exact`.
    pub const fn to_wire(self) -> &'static str {
        match self {
            EvidenceKind::Statistical => "statistical",
            EvidenceKind::Exact => "exact",
        }
    }

    /// Read an evidence kind from its exact wire spelling, with no
    /// normalization or default.
    pub fn from_wire(label: &str) -> Option<EvidenceKind> {
        EvidenceKind::ALL
            .iter()
            .copied()
            .find(|kind| kind.to_wire() == label)
    }
}

/// The evidence kind a `probabilistic-satisfaction` item names, preserved as
/// the item carries it (FR-075 "Candidate computation matches probabilistic
/// evidence exactly"). An absent or unknown value yields no candidate and
/// stays on the [`CandidateSet`] for negotiation to refuse as
/// `absent-evidence-kind` or `unknown-evidence-kind`; it is never turned into
/// a supported candidate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ItemEvidence {
    /// The item names no evidence kind.
    Absent,
    /// The item names a label that is neither `statistical` nor `exact`;
    /// carries the exact received bytes.
    Unknown(String),
    /// The item names one of the two evidence kinds.
    Kind(EvidenceKind),
}

impl ItemEvidence {
    /// Read an item's evidence label, `None` when the item names none.
    pub fn from_label(label: Option<&str>) -> Self {
        match label {
            None => ItemEvidence::Absent,
            Some(label) => EvidenceKind::from_wire(label).map_or_else(
                || ItemEvidence::Unknown(label.to_owned()),
                ItemEvidence::Kind,
            ),
        }
    }
}

/// A candidate: the backend identity of a registered backend (FR-290
/// "Candidate set and negotiation": "A candidate is the backend identity of
/// a registered backend"), which is also the ADR-013 O-19 `backend` value.
///
/// Candidates order bytewise by identity, as FR-290 orders them.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Candidate {
    id: BackendId,
}

impl Candidate {
    /// The candidate for a backend identity.
    pub fn new(id: BackendId) -> Self {
        Self { id }
    }

    /// The backend identity.
    pub fn id(&self) -> &BackendId {
        &self.id
    }
}

/// Where a registered provider comes from (ADR-029 PV-1, FR-288). The host
/// knows this fact; the provider never states it about itself, so no
/// manifest member carries it and a plugin cannot claim to be linked.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ProviderOrigin {
    /// A compile-time `Provider` linked into the binary.
    Linked,
    /// A plugin process that gave its manifest in a `hello` frame.
    Process,
}

/// Who wrote a registered provider (FSpec FR-305, FR-288). The host's
/// registration call states it; no manifest member carries it. It decides the
/// certification of a provider's `proved` that no core checker re-checked,
/// never the transport ([`ProviderOrigin`]).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ProviderParty {
    /// An FSL engine, or a provider the producer runs as its own engine,
    /// linked or as a process.
    FirstParty,
    /// A plugin (FSpec FR-305).
    ThirdParty,
}

/// One backend's registration (FR-075 Inputs): its identity, its
/// [`ProviderOrigin`], its [`ProviderParty`], the `(capability kind, mode)` pairs it advertises,
/// and the boundable domain kinds its manifest accepts a finite bound for
/// (`domains`). Two descriptors of one identity that differ in origin
/// differ in a member, so they conflict like any other differing pair
/// (FR-288-AC-6).
///
/// FSL owns this registry descriptor. Codegen reuses the typed descriptor
/// when building its negotiation envelope; its settlement-only bounds and
/// profile remain in Codegen's envelope type (ADR-013 T-7).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BackendDescriptor {
    backend: Candidate,
    origin: ProviderOrigin,
    party: ProviderParty,
    advertises: HashSet<(Capability, Mode)>,
    domains: Option<BTreeSet<DomainKind>>,
    fairness_kinds: BTreeSet<FairnessKind>,
    memory_models: BTreeSet<MemoryModelName>,
    reductions: BTreeSet<ReductionKind>,
    obligation_forms: BTreeSet<ObligationForm>,
    state_graph_forms: BTreeSet<StateGraphFormKind>,
    evidence_kinds: BTreeSet<EvidenceKind>,
    dynamics: Option<BTreeSet<DynamicsKind>>,
    solver_bounds: Option<SolverBounds>,
    max_cases: Option<std::num::NonZeroU64>,
    timed: bool,
    task_product: bool,
    induction: bool,
    options: BTreeSet<String>,
    option_defaults: BTreeMap<String, String>,
    option_values: BTreeMap<String, BTreeSet<String>>,
}

/// The optional FR-331 manifest members [`descriptor_from_manifest`] reads
/// beside the advertised pairs, each `None` when the manifest has none.
#[derive(Clone, Copy, Debug, Default)]
pub struct ManifestMembers<'a> {
    /// The `domains` member.
    pub domains: Option<&'a [&'a str]>,
    /// The `fairness_kinds` member exactly as supplied.
    pub fairness_kinds: Option<FairnessKindsMember<'a>>,
    /// The evidence-kind labels.
    pub evidence_kinds: Option<&'a [&'a str]>,
    /// The `memory_models` member (FSpec FR-331-AC-30).
    pub memory_models: Option<&'a [MemoryModelName]>,
    /// The `reductions` member (FR-159 "Capability", FSpec FR-382): the
    /// state-space reductions the backend applies.
    pub reductions: Option<&'a [&'a str]>,
}

/// Convert one already-read FR-331 provider manifest into its routed
/// descriptor. The driver supplies the manifest fields as data; this is the
/// sole manifest conversion entry point shared by linked and process
/// providers (FR-288, C-28).
///
/// `fairness_kinds` is the FR-331 manifest's `fairness_kinds` member exactly
/// as supplied, `None` when the manifest has none (FR-134 "Manifest
/// `fairness_kinds` admission"). It is judged after every advertised pair and
/// `domains`, and only for a backend that advertises `temporal-satisfaction`:
/// a member of any other backend is ignored. For a temporal backend a
/// defective member refuses `invalid-fairness-kinds` retaining the
/// [`FairnessKindsDefect`]: `absent`, `not-a-list`, `unknown-label` (the first
/// in member order) or `duplicate-label`. An empty list is admitted and
/// advertises none.
///
/// `memory_models` is the manifest's `memory_models` member (FSpec
/// FR-331-AC-30), `None` when it has none. It is judged after
/// `evidence_kinds` and before `reductions`. A temporal backend's member that is empty or repeats a
/// model refuses with the cause `invalid-memory-models` retaining the
/// [`MemoryModelsDefect`], as does the member on a backend that does not
/// advertise `temporal-satisfaction`; a descriptor with no
/// member advertises `sc` only (FR-226-AC-2).
///
/// `reductions` is the manifest's `reductions` member (FR-159
/// "Capability", FSpec FR-382), `None` when it has none, which advertises
/// no reduction. It is judged after `memory_models`, for a backend of any
/// kind. A member that is empty, holds a label other than `symmetry`,
/// `partial-order` or `constraint` (the first in member order), or repeats
/// one refuses retaining the [`ReductionsDefect`]. No FSpec registration
/// cause names it yet (spec gap STD-493), so it reports under the sibling
/// member's cause `invalid-dynamics`.
///
/// `evidence_kinds` is the manifest's evidence-kind labels, `None` when it
/// has none. It is judged after every advertised pair, `domains` and
/// `fairness_kinds` and before `memory_models`, and only for a backend that advertises
/// `probabilistic-satisfaction`: a member of any other backend is ignored.
/// For a probabilistic backend an absent or empty set, or a label that is
/// not byte-equal to `statistical` or `exact`, refuses
/// `unknown-evidence-kind` (FR-075-AC-11); a repeated label is one member.
#[implements("FR-075-AC-24", "FR-288-AC-7")]
pub fn descriptor_from_manifest<'a>(
    backend: Candidate,
    origin: ProviderOrigin,
    party: ProviderParty,
    advertised: impl IntoIterator<Item = (Option<&'a str>, Option<&'a str>)>,
    members: ManifestMembers<'_>,
) -> Result<BackendDescriptor, RegistrationRefusal> {
    let ManifestMembers {
        domains,
        fairness_kinds,
        evidence_kinds,
        memory_models,
        reductions,
    } = members;
    let refuse = |cause| RegistrationRefusal {
        backend: backend.clone(),
        cause,
    };
    let mut advertises = HashSet::new();
    for (kind, mode) in advertised {
        let kind = kind.ok_or_else(|| refuse(RegistrationCause::AbsentKind))?;
        let kind = capability_from_wire(kind).map_err(|unknown| {
            refuse(RegistrationCause::UnknownKind(
                unknown.received().to_owned(),
            ))
        })?;
        let mode = mode
            .and_then(Mode::from_wire)
            .ok_or_else(|| refuse(RegistrationCause::UnknownMode(mode.map(str::to_owned))))?;
        advertises.insert((kind, mode));
    }
    let advertises_bounded = advertises
        .iter()
        .any(|&(_, mode)| matches!(mode, Mode::Bounded));
    let domains = admit_domains(domains, advertises_bounded)
        .map_err(|defect| refuse(RegistrationCause::InvalidDomains(defect)))?;
    let advertises_temporal = advertises
        .iter()
        .any(|&(kind, _)| matches!(kind, Capability::TemporalSatisfaction));
    let fairness_kinds = if advertises_temporal {
        admit_fairness_kinds(fairness_kinds).map_err(refuse)?
    } else {
        BTreeSet::new()
    };
    let evidence_kinds = if advertises_probabilistic(&advertises) {
        admit_evidence_kinds(evidence_kinds)
            .map_err(|defect| refuse(RegistrationCause::UnknownEvidenceKind(defect)))?
    } else {
        BTreeSet::new()
    };
    let memory_models = admit_memory_models(memory_models, advertises_temporal)
        .map_err(|defect| refuse(RegistrationCause::InvalidMemoryModels(defect)))?;
    let reductions = admit_reductions(reductions)
        .map_err(|defect| refuse(RegistrationCause::InvalidReductions(defect)))?;
    Ok(BackendDescriptor {
        backend,
        origin,
        party,
        advertises,
        domains,
        fairness_kinds,
        evidence_kinds,
        dynamics: None,
        solver_bounds: None,
        max_cases: None,
        memory_models,
        reductions,
        obligation_forms: BTreeSet::new(),
        state_graph_forms: BTreeSet::new(),
        timed: false,
        task_product: false,
        induction: false,
        options: BTreeSet::new(),
        option_defaults: BTreeMap::new(),
        option_values: BTreeMap::new(),
    })
}

/// FR-159 "Capability": a `reductions` member is a nonempty,
/// duplicate-free list of reduction spellings; an absent member advertises
/// none.
fn admit_reductions(member: Option<&[&str]>) -> Result<BTreeSet<ReductionKind>, ReductionsDefect> {
    let Some(labels) = member else {
        return Ok(BTreeSet::new());
    };
    if labels.is_empty() {
        return Err(ReductionsDefect::Empty);
    }
    let mut seen = BTreeSet::new();
    for label in labels {
        let kind = ReductionKind::from_wire(label)
            .ok_or_else(|| ReductionsDefect::UnknownLabel((*label).to_owned()))?;
        if !seen.insert(kind) {
            return Err(ReductionsDefect::DuplicateLabel((*label).to_owned()));
        }
    }
    Ok(seen)
}

/// FR-331-AC-30: a `memory_models` member is a nonempty, duplicate-free list
/// on a temporal descriptor only; an absent member is the empty set.
#[implements("FR-075-AC-24")]
fn admit_memory_models(
    member: Option<&[MemoryModelName]>,
    temporal: bool,
) -> Result<BTreeSet<MemoryModelName>, MemoryModelsDefect> {
    let Some(models) = member else {
        return Ok(BTreeSet::new());
    };
    if !temporal {
        return Err(MemoryModelsDefect::NonTemporal);
    }
    if models.is_empty() {
        return Err(MemoryModelsDefect::Empty);
    }
    let mut seen = BTreeSet::new();
    for model in models {
        if !seen.insert(*model) {
            return Err(MemoryModelsDefect::DuplicateModel(model.label()));
        }
    }
    Ok(seen)
}

/// A manifest's supplied `dynamics` member before validation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DynamicsMember<'a> {
    /// Labels in source order, including repetitions.
    List(&'a [&'a str]),
    /// A present member whose value is not an array.
    NotAList,
}

/// [`descriptor_from_manifest`] for a check arm: a backend that advertises
/// `value-validity` or `operation-contract` SHALL publish a positive
/// `max_cases` default under `bounds` (FSpec FR-483 "Descriptor modes,
/// domains and registration"), which the descriptor keeps
/// ([`BackendDescriptor::max_cases`]). A member of any other backend is
/// ignored.
///
/// # Errors
///
/// A [`RegistrationRefusal`] for every defect [`descriptor_from_manifest`]
/// refuses, and `InvalidMaxCases` for an absent, non-count or zero default.
#[implements("FR-075-AC-24", "FR-288-AC-7")]
pub fn descriptor_from_manifest_with_max_cases<'a>(
    backend: Candidate,
    origin: ProviderOrigin,
    party: ProviderParty,
    advertised: impl IntoIterator<Item = (Option<&'a str>, Option<&'a str>)>,
    members: ManifestMembers<'_>,
    max_cases: MaxCasesMember,
) -> Result<BackendDescriptor, RegistrationRefusal> {
    let descriptor = descriptor_from_manifest(backend, origin, party, advertised, members)?;
    if !(descriptor.advertises_kind(Capability::ValueValidity)
        || descriptor.advertises_kind(Capability::OperationContract))
    {
        return Ok(descriptor);
    }
    let defect = match max_cases {
        MaxCasesMember::Absent => MaxCasesDefect::Absent,
        MaxCasesMember::NotACount => MaxCasesDefect::NotACount,
        MaxCasesMember::Count(count) => match std::num::NonZeroU64::new(count) {
            Some(count) => return Ok(descriptor.with_max_cases(count)),
            None => MaxCasesDefect::Zero,
        },
    };
    Err(RegistrationRefusal {
        backend: descriptor.backend.clone(),
        cause: RegistrationCause::InvalidMaxCases(defect),
    })
}

/// Convert a provider manifest including its optional temporal dynamics.
/// Checks the existing descriptor fields first, then dynamics, preserving
/// FR-075's refusal precedence and an absent member exactly.
#[implements("FR-075-AC-24", "FR-288-AC-7")]
pub fn descriptor_from_manifest_with_dynamics<'a>(
    backend: Candidate,
    origin: ProviderOrigin,
    party: ProviderParty,
    advertised: impl IntoIterator<Item = (Option<&'a str>, Option<&'a str>)>,
    members: ManifestMembers<'_>,
    dynamics: Option<DynamicsMember<'_>>,
    bounds: Option<SolverBounds>,
) -> Result<BackendDescriptor, RegistrationRefusal> {
    let descriptor = descriptor_from_manifest(backend, origin, party, advertised, members)?;
    if !descriptor.advertises_kind(Capability::TemporalSatisfaction) {
        return Ok(descriptor);
    }
    let kinds = match dynamics {
        None => None,
        Some(DynamicsMember::NotAList) => {
            return Err(descriptor.dynamics_refusal(DynamicsDefect::NotAList));
        }
        Some(DynamicsMember::List([])) => {
            return Err(descriptor.dynamics_refusal(DynamicsDefect::Empty));
        }
        Some(DynamicsMember::List(labels)) => {
            let mut kinds = BTreeSet::new();
            for label in labels {
                let Some(kind) = DynamicsKind::from_wire(label) else {
                    return Err(descriptor
                        .dynamics_refusal(DynamicsDefect::UnknownLabel((*label).to_owned())));
                };
                kinds.insert(kind);
            }
            if kinds.len() != labels.len() {
                let mut seen = BTreeSet::new();
                let repeated = labels.iter().find(|label| !seen.insert(**label));
                if let Some(label) = repeated {
                    return Err(descriptor
                        .dynamics_refusal(DynamicsDefect::DuplicateLabel((*label).to_string())));
                }
            }
            Some(kinds)
        }
    };
    descriptor.with_dynamics(kinds, bounds)
}

/// One element of a manifest's `fairness_kinds` list as the driver read it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FairnessLabel<'a> {
    /// A string element, its exact bytes.
    Text(&'a str),
    /// An element that is not a string, rendered as the manifest wrote it
    /// (such as `1` or `null`); it is never a fairness kind.
    Other(&'a str),
}

/// A manifest's present `fairness_kinds` member, exactly as supplied.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FairnessKindsMember<'a> {
    /// A list, in member order.
    List(&'a [FairnessLabel<'a>]),
    /// A value that is not a list, rendered as the manifest wrote it (such
    /// as `null`, `"weak"` or `{}`).
    NotAList(&'a str),
}

/// Admit a temporal backend's `fairness_kinds` member (FR-134-AC-3 to
/// AC-5): the first unknown element wins over any repeat, and a repeat is
/// never collapsed.
fn admit_fairness_kinds(
    member: Option<FairnessKindsMember<'_>>,
) -> Result<BTreeSet<FairnessKind>, RegistrationCause> {
    let labels = match member {
        None => {
            return Err(RegistrationCause::InvalidFairnessKinds(
                FairnessKindsDefect::Absent,
            ))
        }
        Some(FairnessKindsMember::NotAList(value)) => {
            return Err(RegistrationCause::InvalidFairnessKinds(
                FairnessKindsDefect::NotAList(value.to_owned()),
            ))
        }
        Some(FairnessKindsMember::List(labels)) => labels,
    };
    let kinds = labels
        .iter()
        .map(|label| match *label {
            FairnessLabel::Text("weak") => Ok((FairnessKind::Weak, "weak")),
            FairnessLabel::Text("strong") => Ok((FairnessKind::Strong, "strong")),
            FairnessLabel::Text(other) | FairnessLabel::Other(other) => {
                Err(RegistrationCause::InvalidFairnessKinds(
                    FairnessKindsDefect::UnknownLabel(other.to_owned()),
                ))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut seen = BTreeSet::new();
    for (kind, label) in &kinds {
        if !seen.insert(*kind) {
            return Err(RegistrationCause::InvalidFairnessKinds(
                FairnessKindsDefect::DuplicateLabel((*label).to_owned()),
            ));
        }
    }
    Ok(seen)
}

impl BackendDescriptor {
    /// Build a descriptor from already-typed FR-331 provider-manifest
    /// fields (FR-075 Inputs). `domains` is the manifest's `domains`,
    /// `None` when it has none.
    ///
    /// The same `domains` rules as [`descriptor_from_manifest`] apply: an
    /// absent set while a `bounded` pair is advertised, an empty set, or a
    /// kind that is not boundable refuses `invalid_capability`/
    /// `invalid-domains`, keyed by `backend`. (A set holds no repeat.)
    ///
    /// `evidence_kinds` is required and nonempty exactly when a
    /// `probabilistic-satisfaction` pair is advertised, else
    /// `unknown-evidence-kind` (FR-075-AC-11); it is ignored for any other
    /// backend (FR-075-AC-12). Judged after `domains`.
    #[implements("FR-288-AC-7")]
    pub fn new(
        backend: Candidate,
        origin: ProviderOrigin,
        party: ProviderParty,
        advertises: impl IntoIterator<Item = (Capability, Mode)>,
        domains: Option<BTreeSet<DomainKind>>,
        evidence_kinds: Option<BTreeSet<EvidenceKind>>,
    ) -> Result<Self, RegistrationRefusal> {
        let advertises: HashSet<_> = advertises.into_iter().collect();
        let advertises_bounded = advertises
            .iter()
            .any(|&(_, mode)| matches!(mode, Mode::Bounded));
        check_domains(domains.as_ref(), advertises_bounded).map_err(|defect| {
            RegistrationRefusal {
                backend: backend.clone(),
                cause: RegistrationCause::InvalidDomains(defect),
            }
        })?;
        let evidence_kinds = if advertises_probabilistic(&advertises) {
            check_evidence_kinds(evidence_kinds.as_ref()).map_err(|defect| {
                RegistrationRefusal {
                    backend: backend.clone(),
                    cause: RegistrationCause::UnknownEvidenceKind(defect),
                }
            })?;
            evidence_kinds.unwrap_or_default()
        } else {
            BTreeSet::new()
        };
        Ok(Self {
            backend,
            origin,
            party,
            advertises,
            domains,
            fairness_kinds: BTreeSet::new(),
            memory_models: BTreeSet::new(),
            reductions: BTreeSet::new(),
            obligation_forms: BTreeSet::new(),
            state_graph_forms: BTreeSet::new(),
            evidence_kinds,
            dynamics: None,
            solver_bounds: None,
            max_cases: None,
            timed: false,
            task_product: false,
            induction: false,
            options: BTreeSet::new(),
            option_defaults: BTreeMap::new(),
            option_values: BTreeMap::new(),
        })
    }

    /// The descriptor of an engine that decides timed items, over a `time
    /// dense` or a `time tick` subject (FSL FR-243, FR-430): EN-6. The attribute is FSL's own, read
    /// by [`Registry::restrict_to_timed`]; FR-331's manifest has no
    /// member for it, so it is never read from or written to a manifest.
    #[must_use]
    pub fn with_timed(mut self) -> Self {
        self.timed = true;
        self
    }

    /// Publish the default `max_cases` of a check arm (FSpec FR-483
    /// "Descriptor modes, domains and registration": the descriptor's
    /// `bounds` key `max_cases`). A `PositiveCount` by type.
    #[must_use]
    pub fn with_max_cases(mut self, max_cases: std::num::NonZeroU64) -> Self {
        self.max_cases = Some(max_cases);
        self
    }

    /// The published default `max_cases`, when the descriptor has one.
    pub fn max_cases(&self) -> Option<std::num::NonZeroU64> {
        self.max_cases
    }

    /// Whether the engine decides timed items (FSL FR-243).
    pub fn decides_timed(&self) -> bool {
        self.timed
    }

    /// Mark a registration that can decide release-backed task-set claims
    /// by constructing and checking a task-product timed subject.
    #[must_use]
    pub fn with_task_product(mut self) -> Self {
        self.task_product = true;
        self
    }

    /// Whether the registration can read a task-product requirement.
    pub fn decides_task_product(&self) -> bool {
        self.task_product
    }

    /// Opt in to authored induction at registration, independently of the
    /// FR-331 manifest. Only an unbounded value-validity provider can use it.
    #[must_use]
    #[implements("FSpec-FR-347-AC-2")]
    pub fn with_induction(mut self) -> Self {
        self.induction = true;
        self
    }

    /// Declare the exact FSpec FR-349 obligation forms this backend decides.
    /// An empty set omits `obligation_forms` from the FR-331 manifest.
    #[must_use]
    #[implements("FR-075-AC-25", "FSpec-FR-349-AC-2")]
    pub fn with_obligation_forms(
        mut self,
        forms: impl IntoIterator<Item = ObligationForm>,
    ) -> Self {
        self.obligation_forms = forms.into_iter().collect();
        self
    }

    /// The backend's published FR-349 obligation forms.
    pub fn obligation_forms(&self) -> &BTreeSet<ObligationForm> {
        &self.obligation_forms
    }

    /// Whether this backend accepts the complete induction obligation.
    #[implements("FSpec-FR-347-AC-2")]
    pub fn supports_induction(&self) -> bool {
        (self.induction || self.obligation_forms.contains(&ObligationForm::Induction))
            && self
                .advertises
                .contains(&(Capability::ValueValidity, Mode::Unbounded))
    }

    /// Admit typed temporal dynamics and their published solver bounds.
    /// An absent member stays absent, although candidates read it as
    /// `{discrete}`. A non-temporal descriptor ignores the supplied member.
    pub fn with_dynamics(
        mut self,
        dynamics: Option<BTreeSet<DynamicsKind>>,
        bounds: Option<SolverBounds>,
    ) -> Result<Self, RegistrationRefusal> {
        if !self.advertises_kind(Capability::TemporalSatisfaction) {
            return Ok(self);
        }
        if let Some(ref kinds) = dynamics {
            if kinds.is_empty() {
                return Err(self.dynamics_refusal(DynamicsDefect::Empty));
            }
            if kinds.contains(&DynamicsKind::Hybrid) {
                let Some(bounds) = bounds else {
                    return Err(
                        self.dynamics_refusal(DynamicsDefect::MissingBounds("max_solver_steps"))
                    );
                };
                if bounds.max_solver_steps.is_none() {
                    return Err(
                        self.dynamics_refusal(DynamicsDefect::MissingBounds("max_solver_steps"))
                    );
                }
                if bounds.max_solver_time.is_none() {
                    return Err(
                        self.dynamics_refusal(DynamicsDefect::MissingBounds("max_solver_time"))
                    );
                }
                if bounds.max_solver_steps == Some(0) {
                    return Err(
                        self.dynamics_refusal(DynamicsDefect::InvalidBound("max_solver_steps"))
                    );
                }
                if bounds.max_solver_time == Some(0) {
                    return Err(
                        self.dynamics_refusal(DynamicsDefect::InvalidBound("max_solver_time"))
                    );
                }
            }
        }
        self.dynamics = dynamics;
        self.solver_bounds = bounds;
        Ok(self)
    }

    fn dynamics_refusal(&self, defect: DynamicsDefect) -> RegistrationRefusal {
        RegistrationRefusal {
            backend: self.backend.clone(),
            cause: RegistrationCause::InvalidDynamics(defect),
        }
    }

    /// The solver bounds a hybrid descriptor publishes.
    pub fn solver_bounds(&self) -> Option<SolverBounds> {
        self.solver_bounds
    }

    /// The descriptor member as supplied; `None` stays absent on the wire.
    pub fn dynamics(&self) -> Option<&BTreeSet<DynamicsKind>> {
        self.dynamics.as_ref()
    }

    /// Whether the temporal provider serves this item's dynamics.
    fn serves_dynamics(&self, kind: Capability, hybrid: bool) -> bool {
        if kind != Capability::TemporalSatisfaction {
            return true;
        }
        let wanted = if hybrid {
            DynamicsKind::Hybrid
        } else {
            DynamicsKind::Discrete
        };
        self.dynamics
            .as_ref()
            .map_or(!hybrid, |kinds| kinds.contains(&wanted))
    }

    /// Advertise the fairness kinds this backend decides (FR-134, FSpec
    /// FR-368 `fairness_kinds`). A descriptor built without this call
    /// advertises none, so it is no candidate for an item whose fairness
    /// set uses a kind.
    #[must_use]
    pub fn with_fairness_kinds(mut self, kinds: impl IntoIterator<Item = FairnessKind>) -> Self {
        self.fairness_kinds = kinds.into_iter().collect();
        self
    }

    /// The fairness kinds this backend advertises (FR-134).
    pub fn fairness_kinds(&self) -> &BTreeSet<FairnessKind> {
        &self.fairness_kinds
    }

    /// Advertise the memory models this backend decides (FR-226, ADR-025
    /// MX-7, FSpec FR-439), by the names of the `memory` clause. A
    /// descriptor built without this call advertises `sc` only (FSpec
    /// FR-331), so it is no candidate for an item resolved to `tso` or `ra`.
    #[must_use]
    pub fn with_memory_models(mut self, models: impl IntoIterator<Item = MemoryModelName>) -> Self {
        self.memory_models = models.into_iter().collect();
        self
    }

    /// The memory models this backend advertises (FR-226).
    pub fn memory_models(&self) -> &BTreeSet<MemoryModelName> {
        &self.memory_models
    }

    /// Advertise the reductions this backend applies (FR-159
    /// "Capability"). A descriptor built without this call applies none.
    #[must_use]
    pub fn with_reductions(mut self, reductions: impl IntoIterator<Item = ReductionKind>) -> Self {
        self.reductions = reductions.into_iter().collect();
        self
    }

    /// The reductions this backend advertises (FR-159).
    pub fn reductions(&self) -> &BTreeSet<ReductionKind> {
        &self.reductions
    }

    /// Advertise the state-graph claim forms this backend decides (FSpec
    /// FR-331 `state_graph_forms`, FR-390). A descriptor built without this
    /// call decides none, so it is no candidate for a state-graph item.
    #[must_use]
    pub fn with_state_graph_forms(
        mut self,
        forms: impl IntoIterator<Item = StateGraphFormKind>,
    ) -> Self {
        self.state_graph_forms = forms.into_iter().collect();
        self
    }

    /// The state-graph claim forms this backend advertises.
    pub fn state_graph_forms(&self) -> &BTreeSet<StateGraphFormKind> {
        &self.state_graph_forms
    }

    /// Publish the options this backend's manifest `options` hold, each a
    /// name and its default (FSpec FR-331, FR-779). A descriptor built
    /// without this call publishes none, so an item naming it with any
    /// option settles `unknown-option`.
    #[must_use]
    pub fn with_options(mut self, options: impl IntoIterator<Item = (String, String)>) -> Self {
        self.option_defaults = options.into_iter().collect();
        self.options = self.option_defaults.keys().cloned().collect();
        self
    }

    /// The default of each option published through [`Self::with_options`],
    /// by name.
    pub fn option_defaults(&self) -> &BTreeMap<String, String> {
        &self.option_defaults
    }

    /// The option names this backend publishes.
    pub fn options(&self) -> &BTreeSet<String> {
        &self.options
    }

    /// The least of `requested` in byte order that this backend does not
    /// publish (FSpec FR-779 `option`), if any.
    pub fn unpublished_option<'n>(
        &self,
        requested: impl IntoIterator<Item = &'n String>,
    ) -> Option<&'n String> {
        requested
            .into_iter()
            .filter(|name| !self.options.contains(*name))
            .min()
    }

    /// Publish the option `name` with exactly the values `values` (FSL
    /// FR-243: EN-6 publishes `method` with the one value `zones`, EN-1 with
    /// the one value `digital-clocks`). The name joins [`Self::options`]; an
    /// item naming the option with another value does not negotiate to this
    /// backend.
    #[must_use]
    pub fn with_option_values(
        mut self,
        name: &str,
        values: impl IntoIterator<Item = String>,
    ) -> Self {
        self.options.insert(name.to_owned());
        self.option_values
            .insert(name.to_owned(), values.into_iter().collect());
        self
    }

    /// The values this backend publishes for the option `name`, when it
    /// publishes the option with a closed set of values.
    pub fn option_values(&self, name: &str) -> Option<&BTreeSet<String>> {
        self.option_values.get(name)
    }

    /// Whether this backend admits every option of `options` (FSL FR-243,
    /// FR-635): it publishes each name, and for a name published with a
    /// closed set of values, the item's value is one of them.
    pub fn admits_options(&self, options: &BTreeMap<String, String>) -> bool {
        options.iter().all(|(name, value)| {
            self.options.contains(name)
                && self
                    .option_values
                    .get(name)
                    .is_none_or(|values| values.contains(value))
        })
    }

    /// Whether `options` select this backend by value: the item names an
    /// option this backend publishes with a closed set of values, with one
    /// of them (FSL FR-243: `method` `digital-clocks` selects EN-1 for a
    /// timed subject).
    pub fn selected_by(&self, options: &BTreeMap<String, String>) -> bool {
        options.iter().any(|(name, value)| {
            self.option_values
                .get(name)
                .is_some_and(|values| values.contains(value))
        })
    }

    /// Whether this backend decides an item whose subject resolves its
    /// outermost `parallel` controls to `resolved` (FR-226): it advertises
    /// every resolved model, and a descriptor with no `memory_models`
    /// advertises `sc` only (FSpec FR-331). An item over a subject with no
    /// `parallel` resolves no model and is decided by every backend.
    fn decides_models(&self, resolved: &BTreeSet<MemoryModelName>) -> bool {
        if self.memory_models.is_empty() {
            resolved.iter().all(|model| !model.is_weak())
        } else {
            resolved.is_subset(&self.memory_models)
        }
    }

    /// The evidence kinds this backend produces for
    /// `probabilistic-satisfaction` (FR-075-AC-10); empty for a backend that
    /// does not advertise that kind.
    pub fn evidence_kinds(&self) -> &BTreeSet<EvidenceKind> {
        &self.evidence_kinds
    }

    /// Whether this backend is a candidate for an item of `kind` naming
    /// `evidence`: for `probabilistic-satisfaction` its evidence-kind set
    /// must contain the item's exact evidence kind (neither kind substitutes
    /// for the other), and an absent or unknown item evidence matches no
    /// backend (FR-075-AC-13); any other kind ignores evidence.
    fn serves_evidence(&self, kind: Capability, evidence: &ItemEvidence) -> bool {
        if !matches!(kind, Capability::ProbabilisticSatisfaction) {
            return true;
        }
        match evidence {
            ItemEvidence::Kind(wanted) => self.evidence_kinds.contains(wanted),
            ItemEvidence::Absent | ItemEvidence::Unknown(_) => false,
        }
    }

    /// The boundable domain kinds the manifest accepts a finite bound for
    /// (FR-331 `domains`), or `None` when it stated none, which only a
    /// descriptor advertising no `bounded` pair can hold: both
    /// constructors refuse the rest.
    pub fn domains(&self) -> Option<&BTreeSet<DomainKind>> {
        self.domains.as_ref()
    }

    /// This descriptor's backend identity.
    pub fn id(&self) -> &BackendId {
        &self.backend.id
    }

    /// This backend as a candidate: its identity alone.
    pub fn candidate(&self) -> &Candidate {
        &self.backend
    }

    /// Where this provider comes from: linked at compile time, or a plugin
    /// process (ADR-029 PV-1, PV-4).
    pub fn origin(&self) -> ProviderOrigin {
        self.origin
    }

    /// Who wrote this provider: an FSL first-party provider, or a plugin
    /// (FR-288). The host states it at registration.
    #[implements("FR-288-AC-7")]
    pub fn party(&self) -> ProviderParty {
        self.party
    }

    /// Every advertised `(kind, mode)` pair, in no particular order: the
    /// data the FR-331 `manifest` restates per registered backend (FR-057
    /// "Stage ownership"). Mode is carried for `negotiate_*`; candidate
    /// computation never reads it (FR-075).
    pub fn advertises(&self) -> impl Iterator<Item = (Capability, Mode)> + '_ {
        self.advertises.iter().copied()
    }

    /// Whether this descriptor advertises `kind`, in any mode -- mode
    /// never filters candidacy (FR-075).
    ///
    /// ADR-012 §5.1 S7's "registry advertisement check" seam: exhaustive by
    /// hand over [`Capability`]'s twelve members, with no wildcard arm, so a
    /// variant added to `Capability` fails this match to compile
    /// (FR-080-AC-5) instead of silently comparing unequal. Checked in as an
    /// S7 seam-probe location (`xtask seam_probe::checked_in_locations`,
    /// `same_kind`): `cargo xtask seam-probe` builds this crate under
    /// `RUSTFLAGS=--cfg seam_probe --cfg seam_probe_downstream`, which adds a
    /// `#[cfg(seam_probe)]` probe variant to `Capability`
    /// (`fsl-semantics-check/src/check/capability.rs`), and confirms this match
    /// fails to compile with `E0004` (non-exhaustive) against it.
    fn advertises_kind(&self, kind: Capability) -> bool {
        /// FR-063-AC-7: `#[deny(...)]` closes the `_ => unsupported(...)`
        /// escape hatch the seam probe alone cannot see.
        #[deny(clippy::wildcard_enum_match_arm)]
        fn same_kind(a: Capability, b: Capability) -> bool {
            match a {
                Capability::ValueValidity => matches!(b, Capability::ValueValidity),
                Capability::OperationContract => matches!(b, Capability::OperationContract),
                Capability::FiniteReplay => matches!(b, Capability::FiniteReplay),
                Capability::TemporalSatisfaction => matches!(b, Capability::TemporalSatisfaction),
                Capability::GlobalConformance => matches!(b, Capability::GlobalConformance),
                Capability::Monitorability => matches!(b, Capability::Monitorability),
                Capability::LocalProjection => matches!(b, Capability::LocalProjection),
                Capability::Refinement => matches!(b, Capability::Refinement),
                Capability::Realizability => matches!(b, Capability::Realizability),
                Capability::Composition => matches!(b, Capability::Composition),
                Capability::ProbabilisticSatisfaction => {
                    matches!(b, Capability::ProbabilisticSatisfaction)
                }
                Capability::Schedulability => matches!(b, Capability::Schedulability),
                // The arm exists only in the probe builds of the crates
                // above this one, which depend on it.
                #[cfg(seam_probe_route_downstream)]
                Capability::__SeamProbe => {
                    unreachable!("never constructed outside the probe build")
                }
            }
        }
        self.advertises.iter().any(|(k, _)| same_kind(*k, kind))
    }
}

/// Whether the advertised pairs include `probabilistic-satisfaction`.
fn advertises_probabilistic(advertises: &HashSet<(Capability, Mode)>) -> bool {
    advertises
        .iter()
        .any(|&(kind, _)| matches!(kind, Capability::ProbabilisticSatisfaction))
}

/// Admit a probabilistic backend's evidence-kind labels (FR-075-AC-11): the
/// first label that is neither `statistical` nor `exact` wins, then
/// [`check_evidence_kinds`].
fn admit_evidence_kinds(
    labels: Option<&[&str]>,
) -> Result<BTreeSet<EvidenceKind>, EvidenceKindsDefect> {
    let Some(labels) = labels else {
        return Err(EvidenceKindsDefect::Absent);
    };
    let mut parsed = BTreeSet::new();
    for &label in labels {
        let kind = EvidenceKind::from_wire(label)
            .ok_or_else(|| EvidenceKindsDefect::Unknown(label.to_owned()))?;
        parsed.insert(kind);
    }
    check_evidence_kinds(Some(&parsed))?;
    Ok(parsed)
}

/// The FR-075 evidence-kind rule over typed kinds: present and nonempty.
fn check_evidence_kinds(
    evidence_kinds: Option<&BTreeSet<EvidenceKind>>,
) -> Result<(), EvidenceKindsDefect> {
    match evidence_kinds {
        None => Err(EvidenceKindsDefect::Absent),
        Some(kinds) if kinds.is_empty() => Err(EvidenceKindsDefect::Empty),
        Some(_) => Ok(()),
    }
}

/// Admit a manifest's `domains` labels (FR-290 "Advertised mode"): parse
/// them, then apply [`check_domains`].
fn admit_domains(
    labels: Option<&[&str]>,
    advertises_bounded: bool,
) -> Result<Option<BTreeSet<DomainKind>>, DomainsDefect> {
    let Some(labels) = labels else {
        check_domains(None, advertises_bounded)?;
        return Ok(None);
    };
    let mut parsed = BTreeSet::new();
    for &label in labels {
        let kind = DomainKind::from_wire(label)
            .ok_or_else(|| DomainsDefect::NotBoundable(label.to_owned()))?;
        if !parsed.insert(kind) {
            return Err(DomainsDefect::Repeated(kind));
        }
    }
    check_domains(Some(&parsed), advertises_bounded)?;
    Ok(Some(parsed))
}

/// The FR-290 `domains` rules over typed kinds: absent only without a
/// `bounded` pair, never empty, every kind boundable.
fn check_domains(
    domains: Option<&BTreeSet<DomainKind>>,
    advertises_bounded: bool,
) -> Result<(), DomainsDefect> {
    let Some(domains) = domains else {
        return if advertises_bounded {
            Err(DomainsDefect::Absent)
        } else {
            Ok(())
        };
    };
    if domains.is_empty() {
        return Err(DomainsDefect::Empty);
    }
    match domains.iter().find(|kind| kind.finite_kind().is_none()) {
        Some(kind) => Err(DomainsDefect::NotBoundable(kind.to_wire().to_owned())),
        None => Ok(()),
    }
}

/// What is wrong with a manifest's `domains` (FR-290 "Advertised mode"):
/// the detail of [`RegistrationCause::InvalidDomains`].
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum DomainsDefect {
    /// No `domains`, though a `bounded` pair is advertised.
    Absent,
    /// `domains` is present and empty.
    Empty,
    /// A label that is not `collection`, `population`, `integer` or
    /// `recursive`; carries the exact received bytes.
    NotBoundable(String),
    /// A kind listed twice.
    Repeated(DomainKind),
}

/// What is wrong with a probabilistic backend's evidence kinds (FR-075-AC-11):
/// the detail of [`RegistrationCause::UnknownEvidenceKind`].
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum EvidenceKindsDefect {
    /// No evidence-kind set, though `probabilistic-satisfaction` is
    /// advertised.
    Absent,
    /// The evidence-kind set is present and empty.
    Empty,
    /// A label that is neither `statistical` nor `exact`; carries the first
    /// such label in member order, exactly as received.
    Unknown(String),
}

/// What is wrong with a manifest's `fairness_kinds` (FSpec FR-272): the
/// detail of [`RegistrationCause::InvalidFairnessKinds`].
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum FairnessKindsDefect {
    /// A temporal backend's manifest has no `fairness_kinds` member.
    Absent,
    /// The member is not a list; carries it as supplied.
    NotAList(String),
    /// An element is not byte-equal to `weak` or `strong`; carries the first
    /// such element in member order.
    UnknownLabel(String),
    /// A label repeats; carries the first element that repeats an earlier
    /// one.
    DuplicateLabel(String),
}

/// A state-graph claim form, spelled as the FSpec FR-331 `state_graph_forms`
/// member spells it (FR-390).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum StateGraphFormKind {
    /// `possible`.
    Possible,
    /// `always possible`.
    AlwaysPossible,
    /// `unique path`.
    UniquePath,
}

impl StateGraphFormKind {
    /// The `state_graph_forms` spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Possible => "possible",
            Self::AlwaysPossible => "always-possible",
            Self::UniquePath => "unique-path",
        }
    }

    /// The form of a checked claim.
    pub fn of(form: &filament_checked::model::state_graph::StateGraphForm) -> Self {
        match form.view() {
            filament_checked::model::state_graph::StateGraphFormView::Possible { .. } => {
                Self::Possible
            }
            filament_checked::model::state_graph::StateGraphFormView::AlwaysPossible { .. } => {
                Self::AlwaysPossible
            }
            filament_checked::model::state_graph::StateGraphFormView::UniquePath { .. } => {
                Self::UniquePath
            }
        }
    }
}

/// Why a `memory_models` member was refused (FSpec FR-331-AC-30).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum MemoryModelsDefect {
    /// The list had no models.
    Empty,
    /// A model occurred more than once; its label.
    DuplicateModel(&'static str),
    /// The member is on a descriptor that does not advertise
    /// `temporal-satisfaction`.
    NonTemporal,
}

/// Why a `reductions` member was refused (FR-159 "Capability").
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ReductionsDefect {
    /// The list had no labels.
    Empty,
    /// A label was not `symmetry`, `partial-order` or `constraint`; the
    /// first such, in member order.
    UnknownLabel(String),
    /// A label occurred more than once.
    DuplicateLabel(String),
}

/// The `bounds.max_cases` member of a check arm's manifest as the driver read
/// it (FSpec FR-483): what the wire held, before it is a count.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MaxCasesMember {
    /// No `bounds` member, or a `bounds` member without `max_cases`.
    Absent,
    /// A `max_cases` that is not a count.
    NotACount,
    /// A count, which may be zero.
    Count(u64),
}

/// Why a check arm's `max_cases` default was refused.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum MaxCasesDefect {
    /// The manifest published no `max_cases`.
    Absent,
    /// The `max_cases` was not a count.
    NotACount,
    /// The `max_cases` was zero.
    Zero,
}

/// Why a temporal provider's `dynamics` member was refused.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum DynamicsDefect {
    /// The supplied member was not a list.
    NotAList,
    /// The list had no labels.
    Empty,
    /// A label was neither `discrete` nor `hybrid`.
    UnknownLabel(String),
    /// A label occurred more than once.
    DuplicateLabel(String),
    /// A hybrid provider omitted this required published bound.
    MissingBounds(&'static str),
    /// A published hybrid solver bound was zero.
    InvalidBound(&'static str),
}

/// Why a registration is refused: the FR-290 registration causes, all
/// under code `invalid_capability` (FR-057-AC-8).
///
/// `Ord` exists only so [`RegistrationRefusal`] can order refusals under
/// one backend deterministically; it ranks no cause above another.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum RegistrationCause {
    /// A registration of an identity whose admitted registrations are not
    /// all equal (FR-290-AC-10; FR-075-AC-4).
    DuplicateBackend,
    /// An advertised pair names no kind.
    AbsentKind,
    /// An advertised capability kind is not byte-equal to an FR-290 label;
    /// carries the exact received bytes. A fairness label is never this
    /// cause (see [`Self::InvalidFairnessKinds`]).
    UnknownKind(String),
    /// An advertised mode is absent, or neither `bounded` nor `unbounded`;
    /// carries the exact received bytes, `None` when there were none.
    UnknownMode(Option<String>),
    /// The manifest's `domains` is defective (FR-290 "Advertised mode").
    InvalidDomains(DomainsDefect),
    /// A `temporal-satisfaction` backend's `fairness_kinds` is defective
    /// (FR-134-AC-3 to AC-5; FSpec FR-368-AC-8).
    InvalidFairnessKinds(FairnessKindsDefect),
    /// A `probabilistic-satisfaction` backend's evidence kinds are defective
    /// (FR-075-AC-11).
    UnknownEvidenceKind(EvidenceKindsDefect),
    /// A temporal provider supplied defective dynamics or missing solver bounds.
    InvalidDynamics(DynamicsDefect),
    /// The manifest's `memory_models` member is defective (FSpec
    /// FR-331-AC-30; FR-075-AC-24), reported as `invalid-memory-models`.
    InvalidMemoryModels(MemoryModelsDefect),
    /// The manifest's `reductions` member is defective (FR-159
    /// "Capability"). No FSpec cause names it yet (spec gap STD-493); it
    /// reports under `invalid-dynamics`.
    InvalidReductions(ReductionsDefect),
    /// A `value-validity` or `operation-contract` backend's `bounds` member
    /// does not hold a positive `max_cases` count (FSpec FR-483 "Descriptor
    /// modes, domains and registration"). No FSpec cause names it yet; it
    /// reports under `invalid-dynamics`, as `reductions` does.
    InvalidMaxCases(MaxCasesDefect),
}

impl RegistrationCause {
    /// The catalog cause under `invalid_capability`.
    #[implements("FR-075-AC-24")]
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::DuplicateBackend => "duplicate-backend",
            Self::AbsentKind => "absent-kind",
            Self::UnknownKind(_) => "unknown-kind",
            Self::UnknownMode(_) => "unknown-mode",
            Self::InvalidDomains(_) => "invalid-domains",
            Self::InvalidFairnessKinds(_) => "invalid-fairness-kinds",
            Self::UnknownEvidenceKind(_) => "unknown-evidence-kind",
            Self::InvalidDynamics(_) => "invalid-dynamics",
            Self::InvalidMemoryModels(_) => "invalid-memory-models",
            Self::InvalidReductions(_) | Self::InvalidMaxCases(_) => "invalid-dynamics",
        }
    }
}

/// A registration refused outright, keyed by backend identity (FR-290
/// "Advertised mode", "Candidate set and negotiation"; FR-057-AC-8).
/// Structurally distinct from [`CandidateOutcome`] (FR-076-AC-3, TC-198) --
/// a caller cannot mistake a registration refusal for an empty candidate
/// set or an unknown-backend marker by pattern-matching alone.
///
/// Refusals order as FR-290 reports them: bytewise by backend identity
/// (`Ord` is derived over `(backend, cause)` in that field order).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, thiserror::Error)]
#[error("invalid_capability/{}: registration of {} refused", cause.as_str(), backend.id)]
pub struct RegistrationRefusal {
    backend: Candidate,
    cause: RegistrationCause,
}

impl RegistrationRefusal {
    /// The identity whose registration was refused.
    pub fn identity(&self) -> &BackendId {
        &self.backend.id
    }

    /// The refused registration's candidate.
    pub fn backend(&self) -> &Candidate {
        &self.backend
    }

    /// Why it was refused.
    pub fn cause(&self) -> &RegistrationCause {
        &self.cause
    }

    /// `invalid_capability` with this refusal's cause.
    #[implements("FR-075-AC-24")]
    pub fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("invalid_capability", self.cause.as_str())
    }
}

/// A requested item's candidate set (FR-075 Outputs).
///
/// Retains the data an `unsupported` warning needs even when the set is
/// empty (FR-076-AC-2): the requested capability kind and, when the
/// request named one, that backend's identity. Both are exposed by this
/// type's own accessors -- a caller never has to re-derive them from data
/// held before the call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CandidateSet {
    kind: Capability,
    requested_backend: Option<BackendId>,
    candidates: Vec<Candidate>,
    fairness: BTreeMap<Candidate, BTreeSet<FairnessKind>>,
    missing_fairness: BTreeSet<FairnessKind>,
    missing_reduction: Option<ReductionKind>,
    evidence: Option<ItemEvidence>,
    /// The candidates a timing restriction set aside, with their fairness
    /// kinds: an option value that selects one readmits it (FSL FR-243).
    set_aside: BTreeMap<Candidate, BTreeSet<FairnessKind>>,
}

impl CandidateSet {
    /// An empty candidate set for an item of `kind` that has no engine route,
    /// preserving any explicitly named backend for negotiation.
    pub fn none(kind: Capability, named: Option<&BackendId>) -> Self {
        Self {
            kind,
            requested_backend: named.cloned(),
            candidates: Vec::new(),
            fairness: BTreeMap::new(),
            missing_fairness: BTreeSet::new(),
            missing_reduction: None,
            evidence: None,
            set_aside: BTreeMap::new(),
        }
    }

    /// This set with the member `backend` removed, every other member
    /// unchanged: FR-962's exclusion of a provider no row of the item's
    /// claim form selects.
    #[must_use]
    pub fn without(&self, backend: &BackendId) -> Self {
        Self {
            candidates: self
                .candidates
                .iter()
                .filter(|candidate| candidate.id() != backend)
                .cloned()
                .collect(),
            fairness: self
                .fairness
                .iter()
                .filter(|(candidate, _)| candidate.id() != backend)
                .map(|(candidate, kinds)| (candidate.clone(), kinds.clone()))
                .collect(),
            ..self.clone()
        }
    }

    /// This set narrowed to its one member `backend`, every other member
    /// unchanged: the set a tie rule's row selects (FR-962). `None` when
    /// `backend` is not a member.
    #[must_use]
    pub fn narrowed_to(&self, backend: &BackendId) -> Option<Self> {
        let kept = self
            .candidates
            .iter()
            .find(|candidate| candidate.id() == backend)?
            .clone();
        let fairness = self
            .fairness
            .iter()
            .filter(|(candidate, _)| candidate.id() == backend)
            .map(|(candidate, kinds)| (candidate.clone(), kinds.clone()))
            .collect();
        Some(Self {
            candidates: vec![kept],
            fairness,
            ..self.clone()
        })
    }

    /// The evidence value a `probabilistic-satisfaction` item named,
    /// preserved unchanged for negotiation (FR-075 "Candidate computation
    /// matches probabilistic evidence exactly"); `None` for an item of any
    /// other kind.
    pub fn evidence(&self) -> Option<&ItemEvidence> {
        self.evidence.as_ref()
    }

    /// The requested item's capability kind.
    pub fn kind(&self) -> Capability {
        self.kind
    }

    /// The `BackendId` the request named, if any.
    pub fn requested_backend(&self) -> Option<&BackendId> {
        self.requested_backend.as_ref()
    }

    /// Every candidate, ordered bytewise by identity (FR-290 "Candidate set and negotiation"), independent of
    /// registration order (FR-075-AC-2). Empty when no registrant
    /// advertises `kind` (FR-076): an ordinary, well-formed value, never a
    /// refusal or a hold.
    pub fn candidates(&self) -> &[Candidate] {
        &self.candidates
    }

    /// The fairness kinds `candidate` advertises, carried unchanged from its
    /// registration (FR-134). `None` when `candidate` is not in this set.
    pub fn fairness_kinds(&self, candidate: &Candidate) -> Option<&BTreeSet<FairnessKind>> {
        self.fairness.get(candidate)
    }

    /// The fairness kinds that emptied this set (FR-134-AC-2): the requested
    /// kinds that a backend advertising the capability kind in scope lacks.
    /// Empty when the set is not empty, when the item uses no fairness kind,
    /// or when no backend advertises the capability kind at all (backend
    /// absence, FR-076).
    pub fn missing_fairness_kinds(&self) -> &BTreeSet<FairnessKind> {
        &self.missing_fairness
    }

    /// The selected reduction that emptied this set (FR-159 "Capability"):
    /// the first, in the order symmetry, partial-order, constraint, that a
    /// candidate left out does not advertise. The item settles V-8
    /// `unsupported-requested-capability` naming it. `None` when the set is
    /// not empty or was empty before the reductions were read.
    pub fn missing_reduction(&self) -> Option<ReductionKind> {
        self.missing_reduction
    }

    /// Whether this set has no candidates (backend absence, FR-076).
    pub fn is_empty(&self) -> bool {
        self.candidates.is_empty()
    }
}

/// A candidate-set computation's result (FR-075 Outputs): either a computed
/// set (possibly empty; FR-076) or the distinct unknown-backend marker
/// (FR-075-AC-3).
///
/// Neither variant is a refusal, a panic, or a hold: this is ordinary data
/// about what the registry currently holds, computed once per call and
/// never deferred (FR-076-AC-3, TC-198).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CandidateOutcome {
    /// The computed candidate set, ordinary data even when empty.
    Candidates(CandidateSet),
    /// The request named a `BackendId` the registry does not hold. Never
    /// reported as, or confused with, an empty candidate set
    /// (FR-075-AC-3).
    UnknownBackend(BackendId),
}

impl CandidateOutcome {
    /// Retain only explicitly capable providers for an authored induction.
    /// An unknown backend remains a lookup error, distinct from an empty set.
    #[implements("FSpec-FR-347-AC-2")]
    pub fn restrict_to_induction<'a>(
        &mut self,
        descriptor: impl Fn(&BackendId) -> Option<&'a BackendDescriptor>,
    ) {
        if let Self::Candidates(set) = self {
            set.candidates.retain(|candidate| {
                descriptor(candidate.id()).is_some_and(BackendDescriptor::supports_induction)
            });
            set.fairness
                .retain(|candidate, _| set.candidates.contains(candidate));
        }
    }
}

/// The `#185` registry: an ordinary value built by the orchestrating driver
/// and passed as an argument to every consumer (ADR-012 §7.1). No consumer
/// reads registrations through a global, a `static`, a `OnceLock`, a
/// `thread_local!`, or a plugin-discovery mechanism such as `inventory`,
/// `linkme` or `ctor` (FR-075-CON-1).
///
/// Two registries built from the same set of descriptors, added in any
/// order, are equal, and compute identical candidate sets, in identical
/// order, for every item, including a set with two or more registrations
/// of one identity (FR-075-AC-2, FR-290-AC-10).
/// This holds because `held` is a `BTreeMap` keyed by `BackendId` (whose
/// iteration and equality are already order-independent), `conflicts` is a
/// `BTreeSet` (also order-independent), and each descriptor's `advertises`
/// set is a `HashSet` (also order-independent); candidate output is
/// explicitly sorted (see [`Registry::candidates`]).
///
/// `conflicts` records every conflicted `BackendId` (FR-290 "Candidate set
/// and negotiation"). Once an identity appears here it is permanently
/// unregistered: `held` never holds that identity again, so `candidates`
/// reports it as [`CandidateOutcome::UnknownBackend`] for the rest of the
/// registry's life, independent of any later registration of it (FR-290:
/// "A registration of an identity that conflicts is refused whenever it
/// arrives").
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Registry {
    held: BTreeMap<BackendId, BackendDescriptor>,
    conflicts: BTreeSet<BackendId>,
}

impl Registry {
    /// An empty registry.
    pub fn new() -> Self {
        Self {
            held: BTreeMap::new(),
            conflicts: BTreeSet::new(),
        }
    }

    /// Register one backend (FR-290 "Candidate set and negotiation"),
    /// telling registrations apart by backend identity.
    ///
    /// - When `descriptor`'s identity is already conflicted, this
    ///   registration is refused on arrival, and `held` is left untouched
    ///   (it already holds nothing for this identity).
    /// - When the identity is already held, whatever the descriptors'
    ///   members (an equal repeat included), the two registrations conflict:
    ///   the held registration is withdrawn, the identity is recorded as
    ///   conflicted and refused (FR-290-AC-10).
    /// - Otherwise the descriptor is newly held.
    ///
    /// A capability kind outside the FR-290 vocabulary, or a mode other than
    /// `bounded`/`unbounded`, cannot reach this function at all: a
    /// [`BackendDescriptor`] holds only typed [`Capability`] and [`Mode`]
    /// values, and [`descriptor_from_manifest`] refuses such labels before a
    /// descriptor exists.
    ///
    /// # Errors
    ///
    /// The identity's `duplicate-backend` refusal when the registration
    /// conflicts or arrives for a conflicted identity.
    #[implements("FR-075-AC-4", "FR-075-AC-7")]
    pub fn register(&mut self, descriptor: BackendDescriptor) -> Result<(), RegistrationRefusal> {
        let id = descriptor.id().clone();
        let refusal = |id: BackendId| RegistrationRefusal {
            backend: Candidate::new(id),
            cause: RegistrationCause::DuplicateBackend,
        };
        if self.conflicts.contains(&id) {
            return Err(refusal(id));
        }
        match self.held.get(&id) {
            None => {
                self.held.insert(id, descriptor);
                Ok(())
            }
            Some(_) => {
                self.held.remove(&id);
                self.conflicts.insert(id.clone());
                Err(refusal(id))
            }
        }
    }

    /// Every `duplicate-backend` refusal the registry currently holds, one
    /// per conflicted identity, ordered bytewise by identity (FR-290
    /// "Candidate set and negotiation", FR-290-AC-10). Stable for as long as
    /// the conflict stands, independent of registration order or of how
    /// many further registrations of the identity have since arrived.
    pub fn refusals(&self) -> impl Iterator<Item = RegistrationRefusal> + '_ {
        self.conflicts.iter().map(|id| RegistrationRefusal {
            backend: Candidate::new(id.clone()),
            cause: RegistrationCause::DuplicateBackend,
        })
    }

    /// Every registered descriptor, in registry (identity-sorted) order:
    /// the registry snapshot the FR-331 `manifest` restates, one descriptor
    /// per registered backend (FR-057 "Stage ownership"). Never includes a
    /// conflicted identity (FR-290-AC-10).
    pub fn descriptors(&self) -> impl Iterator<Item = &BackendDescriptor> {
        self.held.values()
    }

    /// Every registered backend's identity, in registry (sorted) order.
    /// Not part of candidate computation's own contract; provided for
    /// diagnostics and tests. Never includes a conflicted identity.
    pub fn backends(&self) -> impl Iterator<Item = &BackendId> {
        self.held.keys()
    }

    /// The registered descriptor of `backend`, if the registry holds it.
    pub fn descriptor(&self, backend: &BackendId) -> Option<&BackendDescriptor> {
        self.held.get(backend)
    }

    /// Compute `kind`'s candidate set (FR-075), naming `named` when the
    /// caller requests one specific backend.
    ///
    /// - `named` absent: the set is every registered backend that
    ///   advertises `kind`, sorted by identity.
    /// - `named` present and registered: the set is that one backend when
    ///   it advertises `kind`, and empty otherwise.
    /// - `named` present and unregistered, including a conflicted identity:
    ///   [`CandidateOutcome::UnknownBackend`], never reported as an empty
    ///   set (FR-075-AC-3, FR-290-AC-10).
    pub fn candidates(&self, kind: Capability, named: Option<&BackendId>) -> CandidateOutcome {
        self.candidates_for_fairness(kind, named, &BTreeSet::new())
    }

    /// Compute `kind`'s candidate set for an item whose fairness set uses
    /// the kinds `required` (FR-134, ADR-019 DS-2): as [`Self::candidates`],
    /// leaving out every backend that does not advertise each kind in
    /// `required`. Each candidate carries its registration's fairness kinds
    /// unchanged. When the filter empties the set,
    /// [`CandidateSet::missing_fairness_kinds`] names the kinds that did it.
    pub fn candidates_for_fairness(
        &self,
        kind: Capability,
        named: Option<&BackendId>,
        required: &BTreeSet<FairnessKind>,
    ) -> CandidateOutcome {
        self.candidates_for_models(kind, named, required, &BTreeSet::new())
    }

    /// Compute `kind`'s candidate set for an item whose fairness set uses
    /// the kinds `required` and whose subject resolves its outermost
    /// `parallel` controls to the models `resolved` (FR-226, ADR-025 MX-7):
    /// as [`Self::candidates_for_fairness`], leaving out every backend that
    /// does not advertise each resolved model (a backend advertising no
    /// models advertises `sc` only). The
    /// models are never weakened to fit a backend; when none advertises
    /// them the set is empty, an ordinary set (FR-075).
    pub fn candidates_for_models(
        &self,
        kind: Capability,
        named: Option<&BackendId>,
        required: &BTreeSet<FairnessKind>,
        resolved: &BTreeSet<MemoryModelName>,
    ) -> CandidateOutcome {
        self.compute(
            kind,
            &ItemEvidence::Absent,
            named,
            required,
            resolved,
            false,
        )
    }

    /// Compute the candidate set of a `probabilistic-satisfaction` item
    /// naming `evidence` (FR-075-AC-13): a backend is a candidate only when
    /// its evidence-kind set contains the item's exact evidence kind, so
    /// `statistical` never stands for `exact` or the reverse. An absent or
    /// unknown `evidence` gives no candidate and is preserved on the set
    /// ([`CandidateSet::evidence`]). This entry applies neither the fairness
    /// nor the memory-model filter, which a probabilistic item has none of: a
    /// `temporal-satisfaction` item goes through
    /// [`Self::candidates_for_models`], and any other `kind` here matches by
    /// kind alone.
    pub fn candidates_for_evidence(
        &self,
        kind: Capability,
        evidence: &ItemEvidence,
        named: Option<&BackendId>,
    ) -> CandidateOutcome {
        self.compute(
            kind,
            evidence,
            named,
            &BTreeSet::new(),
            &BTreeSet::new(),
            false,
        )
    }

    /// Compute candidates for a temporal item, filtering by the item's
    /// `hybrid-dynamics` requirement (FR-075-AC-19). For other capability
    /// kinds the flag has no effect.
    pub fn candidates_for_dynamics(
        &self,
        kind: Capability,
        named: Option<&BackendId>,
        hybrid: bool,
    ) -> CandidateOutcome {
        self.candidates_for_temporal_dynamics(
            kind,
            named,
            &BTreeSet::new(),
            &BTreeSet::new(),
            hybrid,
        )
    }

    /// Apply fairness, memory-model, and dynamics filters to one temporal
    /// item's candidate set without weakening any of them.
    pub fn candidates_for_temporal_dynamics(
        &self,
        kind: Capability,
        named: Option<&BackendId>,
        fairness: &BTreeSet<FairnessKind>,
        models: &BTreeSet<MemoryModelName>,
        hybrid: bool,
    ) -> CandidateOutcome {
        self.compute(kind, &ItemEvidence::Absent, named, fairness, models, hybrid)
    }

    /// FR-159 "Capability": `outcome`, a candidate set computed for an
    /// item, restricted to the candidates advertising every reduction in
    /// `selected`. Negotiation never drops, adds or replaces a selected
    /// reduction, so when the restriction empties the set it names the
    /// first selected reduction, in the order symmetry, partial-order,
    /// constraint, that a left-out candidate does not advertise
    /// ([`CandidateSet::missing_reduction`]). An unknown named backend is
    /// returned unchanged.
    pub fn restrict_to_reductions(
        &self,
        outcome: CandidateOutcome,
        selected: &BTreeSet<ReductionKind>,
    ) -> CandidateOutcome {
        let CandidateOutcome::Candidates(mut set) = outcome else {
            return outcome;
        };
        let advertised = |candidate: &Candidate| {
            self.held
                .get(&candidate.id)
                .map_or_else(BTreeSet::new, |descriptor| descriptor.reductions.clone())
        };
        let (kept, left_out): (Vec<Candidate>, Vec<Candidate>) = set
            .candidates
            .drain(..)
            .partition(|candidate| selected.is_subset(&advertised(candidate)));
        if kept.is_empty() && !left_out.is_empty() {
            set.missing_reduction = ReductionKind::ALL.into_iter().find(|reduction| {
                selected.contains(reduction)
                    && left_out
                        .iter()
                        .any(|candidate| !advertised(candidate).contains(reduction))
            });
        }
        set.fairness.retain(|candidate, _| kept.contains(candidate));
        set.candidates = kept;
        CandidateOutcome::Candidates(set)
    }

    /// FSL FR-243 and FR-430: `outcome`, a candidate set computed for an
    /// item, restricted to the engines that decide timed items when the
    /// item is one (`timed`), so such an item routes to EN-6 alone. Any
    /// other item keeps its candidates. An unknown named backend is returned
    /// unchanged.
    pub fn restrict_to_timed(&self, outcome: CandidateOutcome, timed: bool) -> CandidateOutcome {
        if timed {
            self.keep_timing(outcome, BackendDescriptor::decides_timed)
        } else {
            outcome
        }
    }

    /// FSL FR-075: a schedulability registration marked as task-product
    /// capable matches only an item whose checked task set has a release
    /// binding. Other schedulability registrations remain candidates for
    /// either kind of item.
    pub fn restrict_to_task_product(
        &self,
        outcome: CandidateOutcome,
        task_product: bool,
    ) -> CandidateOutcome {
        self.keep_candidates(outcome, |descriptor| {
            !descriptor.decides_task_product() || task_product
        })
    }

    /// FSpec FR-390: `outcome`, a candidate set computed for a state-graph
    /// item, restricted to the backends whose manifest lists the claim's
    /// `form` in `state_graph_forms`. An unknown named backend is returned
    /// unchanged.
    pub fn restrict_to_state_graph_form(
        &self,
        outcome: CandidateOutcome,
        form: StateGraphFormKind,
    ) -> CandidateOutcome {
        self.keep_candidates(outcome, |descriptor| {
            descriptor.state_graph_forms.contains(&form)
        })
    }

    /// FSL FR-243: `outcome` restricted to the engines whose timing matches
    /// the item's subject: the engines that decide timed items for a timed
    /// subject (`timed`), and the others for an untimed one, so an untimed
    /// clause item read from an analyze document routes to EN-1 and a timed
    /// one to EN-6. An unknown named backend is returned unchanged.
    pub fn restrict_to_timing(&self, outcome: CandidateOutcome, timed: bool) -> CandidateOutcome {
        self.keep_timing(outcome, |descriptor| descriptor.decides_timed() == timed)
    }

    /// FSL FR-243 and FR-635: `outcome` restricted to the backends that
    /// admit the item's `options` (each name published, each value among a
    /// closed set's values), then to the engines whose timing matches the
    /// item's subject as [`Self::restrict_to_timing`] keeps them, where a
    /// backend `options` select by value also decides a timed subject: an
    /// item naming `method` `digital-clocks` over a timed subject has EN-1's
    /// digital-clock route as its only candidate. With no options this is
    /// [`Self::restrict_to_timing`]. An unknown named backend is returned
    /// unchanged.
    pub fn restrict_to_options_and_timing(
        &self,
        outcome: CandidateOutcome,
        options: &BTreeMap<String, String>,
        timed: bool,
    ) -> CandidateOutcome {
        if options.is_empty() {
            return self.restrict_to_timing(outcome, timed);
        }
        let CandidateOutcome::Candidates(mut set) = outcome else {
            return outcome;
        };
        // A candidate an earlier timing restriction set aside, which the
        // options select by value, is readmitted: it met every other rule.
        if timed {
            let readmitted: Vec<(Candidate, BTreeSet<FairnessKind>)> = set
                .set_aside
                .iter()
                .filter(|(candidate, _)| {
                    self.held
                        .get(&candidate.id)
                        .is_some_and(|descriptor| descriptor.selected_by(options))
                })
                .map(|(candidate, kinds)| (candidate.clone(), kinds.clone()))
                .collect();
            for (candidate, kinds) in readmitted {
                if !set.candidates.contains(&candidate) {
                    set.candidates.push(candidate.clone());
                }
                set.fairness.insert(candidate, kinds);
            }
            set.candidates.sort();
        }
        self.keep_timing(CandidateOutcome::Candidates(set), |descriptor| {
            descriptor.admits_options(options)
                && (descriptor.decides_timed() == timed
                    || (timed && descriptor.selected_by(options)))
        })
    }

    /// [`Self::keep_candidates`] for a timing restriction: the candidates it
    /// drops are set aside with their fairness kinds (FSL FR-243).
    fn keep_timing(
        &self,
        outcome: CandidateOutcome,
        keep: impl Fn(&BackendDescriptor) -> bool,
    ) -> CandidateOutcome {
        let CandidateOutcome::Candidates(mut set) = outcome else {
            return outcome;
        };
        let (kept, dropped): (Vec<Candidate>, Vec<Candidate>) = set
            .candidates
            .iter()
            .cloned()
            .partition(|candidate| self.held.get(&candidate.id).is_some_and(&keep));
        for candidate in dropped {
            if let Some(kinds) = set.fairness.remove(&candidate) {
                set.set_aside.insert(candidate, kinds);
            }
        }
        set.candidates = kept;
        CandidateOutcome::Candidates(set)
    }

    /// FR-144 and FSpec FR-430: `outcome`, a candidate set computed for a
    /// refinement record over an untimed or `time tick` concrete subject,
    /// restricted to the engines that do not decide timed items (EN-1, and
    /// SMT unrolling by ADR-020 RE-3), since EN-6's refinement product reads
    /// only a dense concrete subject. An unknown named backend is returned
    /// unchanged.
    pub fn restrict_to_untimed_refinement(&self, outcome: CandidateOutcome) -> CandidateOutcome {
        self.keep_candidates(outcome, |descriptor| !descriptor.decides_timed())
    }

    /// `outcome` keeping the candidates whose descriptor `keep` holds for.
    fn keep_candidates(
        &self,
        outcome: CandidateOutcome,
        keep: impl Fn(&BackendDescriptor) -> bool,
    ) -> CandidateOutcome {
        let CandidateOutcome::Candidates(mut set) = outcome else {
            return outcome;
        };
        set.candidates
            .retain(|candidate| self.held.get(&candidate.id).is_some_and(&keep));
        let kept = set.candidates.clone();
        set.fairness.retain(|candidate, _| kept.contains(candidate));
        CandidateOutcome::Candidates(set)
    }

    fn compute(
        &self,
        kind: Capability,
        evidence: &ItemEvidence,
        named: Option<&BackendId>,
        required: &BTreeSet<FairnessKind>,
        resolved: &BTreeSet<MemoryModelName>,
        hybrid: bool,
    ) -> CandidateOutcome {
        let in_scope: Vec<&BackendDescriptor> = match named {
            Some(id) => match self.held.get(id) {
                None => return CandidateOutcome::UnknownBackend(id.clone()),
                Some(descriptor) => vec![descriptor],
            },
            None => self.held.values().collect(),
        };
        let capable: Vec<&BackendDescriptor> = in_scope
            .into_iter()
            .filter(|descriptor| {
                descriptor.advertises_kind(kind)
                    && descriptor.serves_evidence(kind, evidence)
                    && descriptor.decides_models(resolved)
                    && descriptor.serves_dynamics(kind, hybrid)
            })
            .collect();
        let (kept, left_out): (Vec<&BackendDescriptor>, Vec<&BackendDescriptor>) = capable
            .into_iter()
            .partition(|descriptor| required.is_subset(&descriptor.fairness_kinds));
        let missing_fairness = if kept.is_empty() {
            left_out
                .iter()
                .flat_map(|descriptor| required.difference(&descriptor.fairness_kinds).copied())
                .collect()
        } else {
            BTreeSet::new()
        };
        let mut candidates: Vec<Candidate> = kept
            .iter()
            .map(|descriptor| descriptor.backend.clone())
            .collect();
        candidates.sort();
        let fairness = kept
            .iter()
            .map(|descriptor| {
                (
                    descriptor.backend.clone(),
                    descriptor.fairness_kinds.clone(),
                )
            })
            .collect();
        CandidateOutcome::Candidates(CandidateSet {
            kind,
            requested_backend: named.cloned(),
            candidates,
            fairness,
            missing_fairness,
            missing_reduction: None,
            evidence: matches!(kind, Capability::ProbabilisticSatisfaction)
                .then(|| evidence.clone()),
            set_aside: BTreeMap::new(),
        })
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    fn candidate(id: &str) -> Candidate {
        Candidate::new(BackendId::new(id))
    }

    /// FSL FR-243-AC-4: `method` is negotiated by its published values. A
    /// timed item with no method reaches the zone engine; `digital-clocks`
    /// readmits the engine the timing restriction set aside and drops the zone
    /// engine; a value no engine publishes leaves no candidate.
    #[test]
    #[trace("TC-2290", "FR-243-AC-4")]
    fn the_method_option_selects_a_timed_route_by_its_value() {
        let temporal = [(Capability::TemporalSatisfaction, Mode::Bounded)];
        let mut registry = Registry::new();
        registry
            .register(
                descriptor("en-1", temporal)
                    .with_option_values("method", ["digital-clocks".to_owned()]),
            )
            .expect("en-1 registers");
        registry
            .register(
                descriptor("en-6", temporal)
                    .with_timed()
                    .with_option_values("method", ["zones".to_owned()]),
            )
            .expect("en-6 registers");
        let timed = || {
            registry.restrict_to_timed(
                registry.candidates(Capability::TemporalSatisfaction, None),
                true,
            )
        };
        let ids = |outcome: CandidateOutcome| match outcome {
            CandidateOutcome::Candidates(set) => set
                .candidates()
                .iter()
                .map(|candidate| candidate.id().as_str().to_owned())
                .collect::<Vec<_>>(),
            CandidateOutcome::UnknownBackend(_) => vec!["unknown".to_owned()],
        };
        let method = |value: &str| BTreeMap::from([("method".to_owned(), value.to_owned())]);
        assert_eq!(
            ids(registry.restrict_to_options_and_timing(timed(), &BTreeMap::new(), true)),
            ["en-6"]
        );
        assert_eq!(
            ids(registry.restrict_to_options_and_timing(timed(), &method("zones"), true)),
            ["en-6"]
        );
        assert_eq!(
            ids(registry.restrict_to_options_and_timing(timed(), &method("digital-clocks"), true)),
            ["en-1"]
        );
        assert!(
            ids(registry.restrict_to_options_and_timing(timed(), &method("regions"), true))
                .is_empty()
        );
    }

    fn descriptor(
        id: &str,
        advertises: impl IntoIterator<Item = (Capability, Mode)>,
    ) -> BackendDescriptor {
        BackendDescriptor::new(
            candidate(id),
            ProviderOrigin::Linked,
            ProviderParty::FirstParty,
            advertises,
            Some(BTreeSet::from([DomainKind::Collection])),
            None,
        )
        .expect("a well-formed descriptor")
    }

    /// FR-075-AC-5 (TC-193 step 6, narrowed to what a unit test -- not a
    /// source scan -- can assert): candidate matching goes through
    /// `Capability` alone, and two structurally different `Capability`
    /// values are never treated as the same kind.
    #[test]
    #[trace("TC-193", "FR-075-AC-5")]
    fn advertises_kind_matches_only_the_exact_capability() {
        let backend = descriptor("A", [(Capability::ValueValidity, Mode::Bounded)]);
        assert!(backend.advertises_kind(Capability::ValueValidity));
        assert!(!backend.advertises_kind(Capability::OperationContract));
    }

    /// FR-075-AC-23: only a registration that advertises task-product support
    /// is excluded from an ordinary schedulability claim.
    #[test]
    fn task_product_requirement_selects_the_timed_schedulability_engine() {
        let mut registry = Registry::new();
        registry
            .register(
                descriptor("en-6", [(Capability::Schedulability, Mode::Unbounded)])
                    .with_task_product(),
            )
            .expect("EN-6 descriptor registers");
        registry
            .register(descriptor(
                "en-7",
                [(Capability::Schedulability, Mode::Unbounded)],
            ))
            .expect("EN-7 descriptor registers");
        let ids = |outcome| match outcome {
            CandidateOutcome::Candidates(set) => set
                .candidates()
                .iter()
                .map(|candidate| candidate.id().as_str().to_owned())
                .collect::<Vec<_>>(),
            CandidateOutcome::UnknownBackend(id) => vec![id.as_str().to_owned()],
        };
        let all = registry.candidates(Capability::Schedulability, None);
        assert_eq!(
            ids(registry.restrict_to_task_product(all.clone(), false)),
            ["en-7"]
        );
        assert_eq!(
            ids(registry.restrict_to_task_product(all, true)),
            ["en-6", "en-7"]
        );
        assert!(ids(registry.restrict_to_task_product(
            registry.candidates(Capability::Schedulability, Some(&BackendId::new("en-6")),),
            false,
        ))
        .is_empty());
    }

    /// FR-075-AC-7 (filament-specification TC-282 DB-01, FR-290-AC-10):
    /// repeating an identical registration -- same id and advertised pairs
    /// -- is a second registration of one identity and is refused as a
    /// duplicate; the unrelated identity stands.
    #[test]
    #[trace("TC-448", "FR-075-AC-7")]
    fn identical_repeat_registration_is_refused_as_duplicate() {
        let a1 = descriptor("A", [(Capability::ValueValidity, Mode::Bounded)]);
        let a2 = descriptor("A", [(Capability::ValueValidity, Mode::Bounded)]);
        let b = descriptor("B", [(Capability::OperationContract, Mode::Bounded)]);

        // B, the unrelated identity, arrives before both A repeats, between
        // them, and after both -- the result must not depend on where.
        for b_position in 0..3 {
            let mut registrations = vec![a1.clone(), a2.clone()];
            registrations.insert(b_position, b.clone());

            let mut registry = Registry::new();
            let refused = registrations
                .into_iter()
                .filter(|r| registry.register(r.clone()).is_err())
                .count();

            assert_eq!(refused, 1, "b_position={b_position}");
            assert_eq!(
                registry
                    .refusals()
                    .map(|r| r.identity().as_str().to_owned())
                    .collect::<Vec<_>>(),
                ["A"],
                "b_position={b_position}"
            );
            assert_eq!(
                registry
                    .backends()
                    .map(BackendId::as_str)
                    .collect::<Vec<_>>(),
                ["B"],
                "b_position={b_position}"
            );
            assert_eq!(
                registry.candidates(Capability::ValueValidity, Some(&BackendId::new("A"))),
                CandidateOutcome::UnknownBackend(BackendId::new("A")),
                "b_position={b_position}"
            );
        }
    }

    /// FR-075-AC-4 (filament-specification TC-282 DB-03, FR-290-AC-10): two
    /// unequal descriptors under one `BackendId` conflict. Every
    /// registration of that identity is refused, the held registration is
    /// withdrawn, and the identity becomes unregistered -- under either
    /// arrival order.
    #[test]
    #[trace("TC-196", "FR-075-AC-4")]
    fn conflicting_descriptors_refuse_both_and_withdraw_the_held_registration() {
        for reversed in [false, true] {
            let mut registry = Registry::new();
            let a1 = descriptor("A", [(Capability::ValueValidity, Mode::Bounded)]);
            let a2 = descriptor("A", [(Capability::OperationContract, Mode::Bounded)]);
            let (first, second) = if reversed { (a2, a1) } else { (a1, a2) };

            registry
                .register(first)
                .expect("the first registration of a fresh identity succeeds");
            let refusal = registry
                .register(second)
                .expect_err("a conflicting descriptor under one identity is refused");

            assert_eq!(refusal.identity().as_str(), "A", "reversed={reversed}");
            assert_eq!(
                refusal.catalog_code().to_string(),
                "invalid_capability/duplicate-backend",
                "reversed={reversed}"
            );

            assert!(
                registry.descriptors().next().is_none(),
                "the held registration is withdrawn; reversed={reversed}"
            );
            assert_eq!(
                registry.candidates(Capability::ValueValidity, Some(&BackendId::new("A"))),
                CandidateOutcome::UnknownBackend(BackendId::new("A")),
                "reversed={reversed}"
            );
            assert_eq!(registry.refusals().count(), 1, "reversed={reversed}");
        }
    }

    /// ADR-012 §5.2 row: an unregistered named `BackendId`.
    #[test]
    fn unregistered_named_backend_yields_the_unknown_backend_marker() {
        let registry = Registry::new();
        let outcome = registry.candidates(Capability::ValueValidity, Some(&BackendId::new("Z")));
        assert_eq!(
            outcome,
            CandidateOutcome::UnknownBackend(BackendId::new("Z"))
        );
    }

    /// ADR-012 §5.2 row: a capability kind no registrant advertises
    /// (FR-076).
    #[test]
    fn unadvertised_kind_yields_an_ordinary_empty_set() {
        let mut registry = Registry::new();
        registry
            .register(descriptor(
                "A",
                [(Capability::ValueValidity, Mode::Bounded)],
            ))
            .unwrap();
        let CandidateOutcome::Candidates(set) =
            registry.candidates(Capability::TemporalSatisfaction, None)
        else {
            panic!("expected a computed candidate set, not an unknown-backend marker");
        };
        assert!(set.is_empty());
        assert_eq!(set.kind(), Capability::TemporalSatisfaction);
    }

    /// ADR-012 §5.2 row: more than one registrant matches and the request
    /// names none (routing ambiguity is `negotiate_*`'s to settle; the
    /// registry just reports every match, in order).
    #[test]
    fn more_than_one_match_with_no_named_backend_returns_every_candidate_in_order() {
        let mut registry = Registry::new();
        registry
            .register(descriptor(
                "B",
                [(Capability::ValueValidity, Mode::Bounded)],
            ))
            .unwrap();
        registry
            .register(descriptor(
                "A",
                [(Capability::ValueValidity, Mode::Bounded)],
            ))
            .unwrap();
        let CandidateOutcome::Candidates(set) =
            registry.candidates(Capability::ValueValidity, None)
        else {
            panic!("expected a computed candidate set");
        };
        let ids: Vec<&str> = set
            .candidates()
            .iter()
            .map(|candidate| candidate.id().as_str())
            .collect();
        assert_eq!(
            ids,
            ["A", "B"],
            "candidates are sorted bytewise by identity"
        );
    }

    /// ADR-013 O-19: the `backend` member is the identity string alone,
    /// kept verbatim, and two candidates are equal iff their identities are.
    #[test]
    #[trace("TC-433", "FR-075-AC-6")]
    fn backend_member_is_the_identity_string_alone() {
        let original = candidate(" Kani/1 ");
        assert_eq!(
            original.id().as_str(),
            " Kani/1 ",
            "identity is not normalized"
        );
        assert_eq!(original, Candidate::new(BackendId::new(" Kani/1 ")));
        assert_ne!(original, candidate("Kani/1"));
        assert_eq!(
            BackendId::from_wire(" Kani/1 ").unwrap().as_str(),
            " Kani/1 "
        );
        assert_eq!(
            BackendId::from_wire(original.id().as_str()).unwrap(),
            *original.id()
        );
    }

    /// FR-075-AC-6 (TC-433 step 2): an empty `backend` member refuses.
    #[test]
    #[trace("TC-433", "FR-075-AC-6")]
    fn an_empty_backend_member_refuses() {
        assert_eq!(BackendId::from_wire(""), Err(EmptyBackendIdentity));
    }

    /// FR-075-AC-6 (TC-433 step 2): the empty-identity refusal carries code
    /// `invalid_identifier` and category `refusal` (exit 20), so a caller
    /// forwards it without remapping.
    #[test]
    #[trace("TC-433", "FR-075-AC-6")]
    fn an_empty_backend_member_is_an_invalid_identifier_refusal() {
        let refusal = BackendId::from_wire("").unwrap_err();
        assert_eq!(refusal.code(), Code::InvalidIdentifier);
        assert_eq!(refusal.category(), Category::Refusal);
        assert_eq!(refusal.category().exit_code(), 20);
    }

    /// FR-290 "Advertised mode": exactly `bounded` and `unbounded`, read
    /// with no normalization.
    #[test]
    fn mode_reads_only_its_two_exact_labels() {
        assert_eq!(Mode::from_wire("bounded"), Some(Mode::Bounded));
        assert_eq!(Mode::from_wire("unbounded"), Some(Mode::Unbounded));
        for label in ["finite", "Bounded", " bounded", ""] {
            assert_eq!(Mode::from_wire(label), None, "{label:?}");
        }
    }
}
