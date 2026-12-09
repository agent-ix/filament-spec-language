// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `analyze` operation (FR-281, ADR-029 OP-2): decide claims over every
//! behaviour of a model with the layer-A engines, route each item to an
//! engine by the engines' published manifests, and settle each result as one
//! FR-331 terminal record.
//!
//! [`analyze`] owns the operation, not the engines: each [`Engine`] is its
//! manifest ([`crate::model_check::manifest`], [`crate::statistical::manifest`])
//! and each item is the work an engine runs ([`AnalyzeItem`]). Routing reads
//! only the manifests, through FR-288's descriptor and `fsl-route`'s
//! registry; an item whose claim kind no engine advertises settles
//! `unsupported`, naming the kind.
//!
//! AnalysisSettlement is the engine's own layer-6 map, never `analyze`'s opinion of
//! an engine's evidence: EN-1's results settle through `settle_model_check`
//! (its certificate checker and counterexample replay), EN-4's through
//! `check_statistical` and FR-192's map, and EN-5's through its solver,
//! qualified certificate checker and FR-203's map. The FR-280 provider
//! entry uses these same adapters, so `analyze` and the entry write one
//! record for one item. The item adapters ([`model_item`],
//! [`statistical_item`], [`exact_probabilistic_item`]) are the only
//! constructors of an engine's work, so no caller can hand `analyze` a
//! pre-built verdict, a checker or a replay outcome.
//!
//! `analyze` does not negotiate and reads no manifest to route: the caller
//! settles each item's [`RouteDisposition`] (CG's `negotiate_*`) and `analyze` runs
//! a `Supported` item on that one candidate and settles any other disposition
//! as it is, without running an engine. Every item has a record, so no
//! refusal ends the request: an engine refusal that its settlement map gives
//! no terminal record is settled by the FR-281 "Engine refusals" table.
//!
//! A cancelled [`Cancel`] settles every item that would run `incomplete`,
//! with the cancellation cause kept.

pub(crate) mod accounting;
mod clause_item;
mod derived_item;
pub(crate) mod diagnostics;
mod digital_item;
pub mod document;
mod exact;
mod finite_hyper_item;
mod hybrid_item;
mod hybrid_process;
mod hyper_route;
pub(crate) mod instance_records;
mod invariant_item;
pub(crate) mod items;
mod package_hyper;
pub(crate) mod protocol_item;
mod reduction_item;
pub(crate) mod reference_output;
mod refinement_item;
pub(crate) mod request;
pub(crate) use request::dependency_packages;
mod schedule_item;
mod task_product_item;
pub use task_product_item::TaskProductReport;
pub(crate) mod simulation_item;
mod state_graph_item;
mod timed_item;
pub(crate) use request::{analyze_bound, AnalyzeExecution};

pub use request::{
    analyze, ClaimItem, ClaimRefusal, CompositionItem, FiniteHyperItem, HybridItem, ItemForm,
    ItemOptions, NegotiatedItem, ProbabilisticItem, ProbabilisticLimits, ProvisionRefusal,
    SourceProvision, TemporalItem,
};

use filament_exact::{Cancel, ObjectReference, ScalarLimits};
use filament_semantic_value::catalog::{CatalogCode, Category};
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::ExpansionLimits;
use fsl_eval::simulation::protocol::ProtocolTransition;
use fsl_foundation::budget::{Budget, DiagnosticBudget, DiagnosticGrant};
use fsl_foundation::diagnostic::exit_category_of;
use fsl_foundation::{BackendId, RequestIndex, Setting};
use fsl_package::CheckedPackage;
use fsl_replay::statistical::StatisticalRecord;
use fsl_replay::CertificationPolicy;
use fsl_replay::{
    CounterexampleKind, CounterexampleWireError, OutcomeItemError, TemporalCounterexample,
};
use fsl_replay::{
    DeclineCode, IncompleteCause, ModelCheckRecord, Operation, OutcomeDiagnostic, OutcomeDocument,
    OutcomeItem, OutcomeStage, ProofRefusalCause, TerminalRecord, TerminalValue,
};
use fsl_route::routing::RouteDisposition;
use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, RegistrationRefusal};
use fsl_route::{NegotiationCause, NegotiationOutcome};
use fsl_semantics::check::{Capability, DeclarationFamily};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{AdmissionFailure, ObservationLimits};
use ix_trace_rs::implements;

pub use crate::contract_check::contract_item;
pub use crate::value_check::value_item;
pub(crate) use clause_item::replay_budget;
pub(crate) use clause_item::{
    read_package, replay_protocol_over, request_and_envelope, request_and_envelope_model_subject,
    ProtocolReplayInputs, ReplayShape, WireParts,
};
pub use clause_item::{
    ClauseItemRefusal, ClauseLimits, ClauseSubject, PackageClauseSubject, CLAUSE_TRANSCRIPT,
};
pub use derived_item::{deadlock_model_item, PackageDeadlockSubject};
pub(crate) use derived_item::{derived_target, NoLetters};
#[cfg(feature = "test-support")]
pub use diagnostics::{
    try_project_native_protocol_record, try_record_native_protocol_record,
    NativeCauseProtocolRecord, NativeProtocolRecord, RecordedProtocolRecord,
};
#[cfg(not(feature = "test-support"))]
pub(crate) use exact::claim_identity;
#[cfg(feature = "test-support")]
pub use exact::{
    acyclic_model_graph, acyclic_model_graph_with_identity, admit_cyclic_eventual_subject,
    admit_cyclic_eventual_subject_with_identity, admit_expected_reward_subject,
    admit_expected_reward_subject_with_identity, admit_fair_profile,
    exact_probabilistic_item_chain_tampered, exact_probabilistic_item_tampered,
    exact_probabilistic_item_witness_tampered, exact_work_checkpoints, fairness_records,
    long_run_document, long_run_subject, proof_members, reset_exact_work_checkpoints,
    settle_exact_engine_report, weighted_long_run_document, write_timed_fair_document,
    ExactWorkCheckpoint, ExactWorkPhase, LongRunSubject,
};
#[cfg(feature = "test-support")]
pub use exact::{claim_binding, claim_identity, monitor_context};
#[cfg(feature = "test-support")]
pub use exact::{
    cyclic_mdp_proof_document, partial_lower_proof_document, probability_proof_document,
};
pub use exact::{exact_probabilistic_item, ExactProbabilityEvidence};
#[cfg(feature = "test-support")]
pub use exact::{
    measure_objective, measure_product_key, measure_rank, on_each_outcome, MeasureSelection, OnEach,
};
pub(crate) use exact::{on_each_has_instance, OnEachInstances};
pub use invariant_item::{PackageInvariantSubject, PackageItemInputs};
pub(crate) use items::admission;
pub(crate) use items::model_settlement_refusal;
#[cfg(feature = "test-support")]
pub use items::settle_protocol_item_retaining_native;
pub use items::{
    derived_model_item, derived_protocol_item, derived_zone_item, hyper_form_item, model_item,
    protocol_item, statistical_item, timed_refinement_item, zone_item, DerivedItemMismatch,
    ModelItem, ProtocolItem, ProtocolReplayFn, RefinementReplayFn, TimedItem, TimedRefinementItem,
};
pub use simulation_item::{SimulationItem, SimulationMode, SimulationSelection};
#[cfg(feature = "test-support")]
pub use state_graph_item::AlterEvidence;
pub use state_graph_item::PackageStateGraphSubject;

use crate::provider::{
    ExternalProvider, ProviderOptions, ProviderRegistrationCause, ProviderRegistrationRefusal,
    ProviderReport,
};
use crate::zone_check::ZoneCheckRecord;
use crate::{contract_check, model_check, statistical, value_check, zone_check};

pub use fsl_replay::outcome::accounting::{BackendTool, EmptyToolMember};

fn linked_tool() -> BackendTool {
    BackendTool::new(env!("CARGO_PKG_NAME"), env!("CARGO_PKG_VERSION"))
        .expect("Cargo package identity is nonempty")
}

/// One layer-A engine as `analyze` runs it: its backend identity and the
/// descriptor FR-288 converts its manifest into.
#[derive(Clone, Debug)]
pub struct Engine {
    descriptor: BackendDescriptor,
    /// The code that decides this engine's results (FSpec FR-331).
    tool: BackendTool,
    /// The external provider an [`Engine::external`] engine decides items
    /// with; absent for the in-process engines.
    provider: Option<std::sync::Arc<dyn ExternalProvider>>,
    /// The in-process hybrid provider an [`Engine::hybrid`] engine decides
    /// hybrid items with (FR-750).
    hybrid: Option<std::sync::Arc<dyn fsl_replay::HybridProvider>>,
    /// The byte exchange of an [`Engine::hybrid_process`] engine (FR-750).
    hybrid_exchange: Option<std::sync::Arc<dyn HybridProcessExchange>>,
}

/// The transport of one process hybrid provider (FR-750, FR-635): it takes
/// the FR-447 process request frame bytes and the run's cancellation token
/// and returns the provider's FSpec FR-331 result frame bytes or a typed
/// exchange error. FSL writes the request and reads the result; starting the
/// process, FR-462 framing, limits, the deadline and cancellation belong to
/// the implementor, the driver's plugin host. Host stops return typed errors
/// after cleanup, without manufacturing an FR-331 result frame.
pub trait HybridProcessExchange: std::fmt::Debug + Send + Sync {
    /// Exchange one request frame for its result frame.
    ///
    /// # Errors
    ///
    /// A genuine tool failure or a host deadline/cancellation stop.
    fn exchange(
        &self,
        request: &[u8],
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<u8>, HybridExchangeError>;
}

/// A process exchange failure or host stop (FR-750).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HybridExchangeError {
    /// A genuine failure from FSpec FR-462's failure table.
    ToolFailure(fsl_replay::ToolFailure),
    /// The provider deadline expired; the caller's cancellation stays live.
    TimedOut,
    /// The caller cancelled while the exchange was open.
    Cancelled {
        /// The actual cause observed by the host.
        source: filament_exact::CancelCause,
    },
}

impl From<fsl_replay::ToolFailure> for HybridExchangeError {
    fn from(failure: fsl_replay::ToolFailure) -> Self {
        Self::ToolFailure(failure)
    }
}

impl std::fmt::Display for HybridExchangeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ToolFailure(failure) => {
                write!(formatter, "hybrid provider tool failure: {failure:?}")
            }
            Self::TimedOut => formatter.write_str("hybrid provider timed out"),
            Self::Cancelled { source } => {
                write!(formatter, "hybrid provider cancelled: {source:?}")
            }
        }
    }
}

impl std::error::Error for HybridExchangeError {}

impl Engine {
    /// The engine a descriptor describes: only the crate's own adapters name
    /// one.
    pub(crate) fn new(descriptor: BackendDescriptor) -> Self {
        Self {
            descriptor,
            tool: linked_tool(),
            provider: None,
            hybrid: None,
            hybrid_exchange: None,
        }
    }

    /// An engine that decides hybrid items with `provider` (FR-750).
    ///
    /// # Errors
    ///
    /// [`NotHybrid`] when `descriptor`'s `dynamics` lacks `hybrid` or it does
    /// not advertise `temporal-satisfaction`; no engine is made and
    /// `provider` is never called.
    pub fn hybrid(
        descriptor: BackendDescriptor,
        provider: Box<dyn fsl_replay::HybridProvider>,
    ) -> Result<Self, NotHybrid> {
        let hybrid = descriptor
            .dynamics()
            .is_some_and(|kinds| kinds.contains(&fsl_route::DynamicsKind::Hybrid))
            && descriptor
                .advertises()
                .any(|(kind, _)| kind == Capability::TemporalSatisfaction);
        if !hybrid {
            return Err(NotHybrid {
                backend: descriptor.id().clone(),
            });
        }
        Ok(Self {
            descriptor,
            tool: linked_tool(),
            provider: None,
            hybrid: Some(provider.into()),
            hybrid_exchange: None,
        })
    }

    /// The reference hybrid provider `fsl-hybrid-reference` (FR-1019), which
    /// `Engines::fsl()` leaves out.
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse the provider's own
    /// descriptor.
    pub fn hybrid_reference() -> Result<Self, RegistrationRefusal> {
        let descriptor = hybrid_reference_descriptor()?;
        Ok(Self {
            descriptor,
            tool: linked_tool(),
            provider: None,
            hybrid: Some(std::sync::Arc::new(fsl_hybrid_reference::ReferenceProvider)),
            hybrid_exchange: None,
        })
    }

    /// The linked value checker and reference hybrid solver as one opt-in
    /// backend identity. This engine is not included by [`Engines::fsl`] or
    /// [`Engines::fsl_with_reference_hybrid`].
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse the combined descriptor.
    #[implements("FR-075-AC-1", "FR-075-AC-19")]
    pub fn combined_value_hybrid_reference() -> Result<Self, RegistrationRefusal> {
        Ok(Self {
            descriptor: combined_value_hybrid_descriptor()?,
            tool: linked_tool(),
            provider: None,
            hybrid: Some(std::sync::Arc::new(fsl_hybrid_reference::ReferenceProvider)),
            hybrid_exchange: None,
        })
    }

    /// An engine whose hybrid provider runs in a process of its own
    /// (FR-750): `descriptor` is its `Process` descriptor, `tool` its FSpec
    /// FR-331 tool record and `exchange` the transport of its request and
    /// result frames. FSL writes the request, reads the result and settles it
    /// as it settles an in-process provider's answer, except that a `proved`
    /// entry is the plugin's `trusted` word unless FR-751 accepts its
    /// certificate.
    ///
    /// # Errors
    ///
    /// [`NotHybrid`] when `descriptor`'s `dynamics` lacks `hybrid` or it does
    /// not advertise `temporal-satisfaction`; no engine is made and `exchange`
    /// is never called.
    pub fn hybrid_process(
        descriptor: BackendDescriptor,
        tool: BackendTool,
        exchange: Box<dyn HybridProcessExchange>,
    ) -> Result<Self, NotHybrid> {
        let hybrid = descriptor
            .dynamics()
            .is_some_and(|kinds| kinds.contains(&fsl_route::DynamicsKind::Hybrid))
            && descriptor
                .advertises()
                .any(|(kind, _)| kind == Capability::TemporalSatisfaction);
        if !hybrid {
            return Err(NotHybrid {
                backend: descriptor.id().clone(),
            });
        }
        Ok(Self {
            descriptor,
            tool,
            provider: None,
            hybrid: None,
            hybrid_exchange: Some(exchange.into()),
        })
    }

    /// The process exchange this engine decides hybrid items with, if any.
    pub(crate) fn hybrid_exchange(&self) -> Option<&dyn HybridProcessExchange> {
        self.hybrid_exchange.as_deref()
    }

    /// The hybrid provider this engine decides items with, if any.
    pub(crate) fn hybrid_provider(&self) -> Option<&dyn fsl_replay::HybridProvider> {
        self.hybrid.as_deref()
    }

    /// An engine that decides its advertised items with `provider`, a
    /// registered decision procedure outside FSL (FR-968). A `refuted`
    /// verdict settles only after the item's counterexample replay reproduces.
    ///
    /// # Errors
    ///
    /// [`ProviderRegistrationRefusal`] when `descriptor` advertises no
    /// `(kind, mode)` pair, or advertises `value-validity` without the
    /// `unbounded` mode; no engine is made and `provider` is never called.
    /// `tool` is the provider's FSpec FR-331 tool record. The
    /// engine holds no limit: a run's FSpec FR-462 limits are the run's
    /// [`ProviderOptions`] (FR-964), which every request carries.
    pub fn external(
        descriptor: BackendDescriptor,
        tool: BackendTool,
        provider: Box<dyn ExternalProvider>,
    ) -> Result<Self, ProviderRegistrationRefusal> {
        let advertised: Vec<_> = descriptor.advertises().collect();
        let cause = if advertised.is_empty() {
            Some(ProviderRegistrationCause::AbsentKind)
        } else {
            let value_validity_modes: Vec<_> = advertised
                .iter()
                .filter_map(|(kind, mode)| (*kind == Capability::ValueValidity).then_some(*mode))
                .collect();
            (!value_validity_modes.is_empty() && !value_validity_modes.contains(&Mode::Unbounded))
                .then_some(ProviderRegistrationCause::ValueValidityNotUnbounded {
                    modes: value_validity_modes
                        .iter()
                        .map(|mode| mode.to_wire().to_owned())
                        .collect(),
                })
        };
        if let Some(cause) = cause {
            return Err(ProviderRegistrationRefusal {
                backend: descriptor.id().clone(),
                cause,
            });
        }
        Ok(Self {
            descriptor,
            provider: Some(provider.into()),
            hybrid: None,
            hybrid_exchange: None,
            tool,
        })
    }

    /// The external provider this engine decides items with, if any.
    pub(crate) fn provider(&self) -> Option<&dyn ExternalProvider> {
        self.provider.as_deref()
    }

    /// The descriptor this engine was registered with: for an external
    /// engine, the negotiated manifest entry its requests name.
    pub(crate) fn descriptor(&self) -> &BackendDescriptor {
        &self.descriptor
    }

    /// A probe engine `id` that advertises every capability kind in bounded
    /// mode: the engine [`AnalyzeItem::probe`] items run on, so a test sees
    /// which items `analyze` routes to an engine and which it refuses first.
    ///
    /// # Panics
    ///
    /// Never for a well-formed `id`.
    #[cfg(feature = "test-support")]
    pub fn probe(id: &str) -> Self {
        let advertisements = Capability::ALL
            .iter()
            .map(|kind| (Some(kind.to_wire()), Some(Mode::Bounded.to_wire())))
            .collect::<Vec<_>>();
        Self::new(
            fsl_route::descriptor_from_manifest(
                Candidate::new(BackendId::new(id)),
                ProviderOrigin::Linked,
                advertisements,
                fsl_route::ManifestMembers {
                    domains: Some(&[fsl_foundation::bound::DomainKind::Population.to_wire()]),
                    fairness_kinds: Some(fsl_route::FairnessKindsMember::List(&[])),
                    evidence_kinds: Some(&["statistical", "exact"]),
                    memory_models: None,
                    reductions: None,
                },
            )
            .expect("a well-formed probe engine that advertises every capability"),
        )
    }

    /// EN-1, the explicit-state model checker.
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse EN-1's own manifest.
    pub fn model_check() -> Result<Self, RegistrationRefusal> {
        model_check::manifest::descriptor(ProviderOrigin::Linked).map(Self::new)
    }

    /// EN-6, the zone engine, which decides items over a `time dense`
    /// subject (FR-243).
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse EN-6's own manifest.
    pub fn zone_check() -> Result<Self, RegistrationRefusal> {
        zone_check::manifest::descriptor(ProviderOrigin::Linked).map(Self::new)
    }

    /// EN-4, the statistical engine.
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse EN-4's own manifest.
    pub fn statistical() -> Result<Self, RegistrationRefusal> {
        statistical::manifest::descriptor(ProviderOrigin::Linked).map(Self::new)
    }

    /// EN-5, the exact probabilistic engine.
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse EN-5's own manifest.
    pub fn exact_probabilistic() -> Result<Self, RegistrationRefusal> {
        crate::exact_probabilistic::manifest::descriptor(ProviderOrigin::Linked).map(Self::new)
    }

    /// EN-7, the closed-form schedulability engine (FR-247), which decides
    /// `schedulability` items over a checked task set (FR-633).
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse EN-7's own manifest.
    pub fn schedulability() -> Result<Self, RegistrationRefusal> {
        crate::schedulability::manifest::descriptor(ProviderOrigin::Linked).map(Self::new)
    }

    /// The value-validity check arm (FSpec FR-483, FR-484).
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse the arm's own manifest.
    pub fn value_check() -> Result<Self, RegistrationRefusal> {
        value_check::manifest::descriptor(ProviderOrigin::Linked).map(Self::new)
    }

    /// The operation-contract check arm (FSpec FR-483, FR-485).
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse the arm's own manifest.
    pub fn contract_check() -> Result<Self, RegistrationRefusal> {
        contract_check::manifest::descriptor(ProviderOrigin::Linked).map(Self::new)
    }

    /// The protocol analysis engine: `local-projection` and
    /// `realizability` (ADR-036 PA-4).
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse the engine's own
    /// manifest.
    pub fn protocol_analysis() -> Result<Self, RegistrationRefusal> {
        crate::protocol_analysis::manifest::descriptor(ProviderOrigin::Linked).map(Self::new)
    }

    /// The value-validity arm publishing `max_cases` as its default case
    /// budget (FSpec FR-483 "Descriptor modes, domains and registration").
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse the arm's manifest.
    pub fn value_check_with_max_cases(
        max_cases: std::num::NonZeroU64,
    ) -> Result<Self, RegistrationRefusal> {
        value_check::manifest::descriptor_with(ProviderOrigin::Linked, max_cases).map(Self::new)
    }

    /// The default `max_cases` this engine's descriptor publishes.
    pub(crate) fn max_cases(&self) -> Option<std::num::NonZeroU64> {
        self.descriptor.max_cases()
    }

    /// The engine's backend identity.
    pub fn id(&self) -> &BackendId {
        self.descriptor.id()
    }

    /// The modes the engine's manifest advertises for `kind`, in wire-name
    /// order: the descriptor's own iteration order varies between runs, and
    /// the diagnostic that carries the modes is written into documents that
    /// must be stable (FR-565).
    fn modes(&self, kind: Capability) -> Vec<Mode> {
        let mut modes: Vec<Mode> = self
            .descriptor
            .advertises()
            .filter_map(|(advertised, mode)| (advertised == kind).then_some(mode))
            .collect();
        modes.sort_by_key(|mode| mode.to_wire());
        modes
    }
}

/// [`Engine::hybrid`] was given a descriptor that is no hybrid provider's
/// (FR-750): `invalid_capability`/`invalid-dynamics`.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error(
    "invalid-dynamics: {backend:?} does not publish `hybrid` dynamics for temporal-satisfaction"
)]
pub struct NotHybrid {
    /// The backend whose descriptor was refused.
    pub backend: BackendId,
}

fn hybrid_reference_descriptor() -> Result<BackendDescriptor, RegistrationRefusal> {
    use fsl_hybrid_reference::{BACKEND, MAX_SOLVER_STEPS, MAX_SOLVER_TIME, OPTION_DEFAULTS};
    fsl_route::descriptor_from_manifest_with_dynamics(
        Candidate::new(BackendId::new(BACKEND)),
        ProviderOrigin::Linked,
        [Mode::Bounded, Mode::Unbounded].map(|mode| {
            (
                Some(Capability::TemporalSatisfaction.to_wire()),
                Some(mode.to_wire()),
            )
        }),
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: Some(fsl_route::FairnessKindsMember::List(&[])),
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
        Some(fsl_route::DynamicsMember::List(&[
            fsl_route::DynamicsKind::Hybrid.to_wire(),
        ])),
        Some(fsl_route::SolverBounds {
            max_solver_steps: Some(MAX_SOLVER_STEPS),
            max_solver_time: Some(MAX_SOLVER_TIME),
        }),
    )
    .map(|descriptor| {
        descriptor.with_options(
            OPTION_DEFAULTS
                .iter()
                .map(|(name, default)| ((*name).to_owned(), (*default).to_owned())),
        )
    })
}

const COMBINED_VALUE_HYBRID_BACKEND: &str = "fsl-value-hybrid-reference";

fn combined_value_hybrid_descriptor() -> Result<BackendDescriptor, RegistrationRefusal> {
    use fsl_hybrid_reference::{MAX_SOLVER_STEPS, MAX_SOLVER_TIME, OPTION_DEFAULTS};
    use fsl_route::{DynamicsKind, DynamicsMember, FairnessKindsMember, SolverBounds};

    fsl_route::descriptor_from_manifest_with_dynamics(
        Candidate::new(BackendId::new(COMBINED_VALUE_HYBRID_BACKEND)),
        ProviderOrigin::Linked,
        [
            (
                Some(Capability::ValueValidity.to_wire()),
                Some(Mode::Bounded.to_wire()),
            ),
            (
                Some(Capability::TemporalSatisfaction.to_wire()),
                Some(Mode::Bounded.to_wire()),
            ),
            (
                Some(Capability::TemporalSatisfaction.to_wire()),
                Some(Mode::Unbounded.to_wire()),
            ),
        ],
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: Some(FairnessKindsMember::List(&[])),
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
        Some(DynamicsMember::List(&[DynamicsKind::Hybrid.to_wire()])),
        Some(SolverBounds {
            max_solver_steps: Some(MAX_SOLVER_STEPS),
            max_solver_time: Some(MAX_SOLVER_TIME),
        }),
    )
    .map(|descriptor| {
        descriptor
            .with_max_cases(value_check::manifest::DEFAULT_MAX_CASES)
            .with_options(
                OPTION_DEFAULTS
                    .iter()
                    .map(|(name, default)| ((*name).to_owned(), (*default).to_owned())),
            )
    })
}

/// `Engines::with` was given an engine whose `BackendId` the set holds
/// (FR-281): `invalid_capability`/`duplicate-backend`.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("duplicate-backend: the set already holds {backend:?}")]
pub struct DuplicateEngine {
    /// The `BackendId` the set holds.
    pub backend: BackendId,
}

impl DuplicateEngine {
    /// The refusal's catalog code.
    pub const fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("invalid_capability", "duplicate-backend")
    }
}

/// The engines `analyze` may run, at most one per `BackendId`, so a
/// candidate names at most one engine (FR-281).
#[derive(Clone, Debug, Default)]
pub struct Engines {
    engines: Vec<Engine>,
    /// The run's provider options (FR-964), which every provider request
    /// this run sends carries.
    options: ProviderOptions,
}

/// What every item of one analyze run reads of its package (FR-531,
/// FR-940): the checked package, and the model-check input the run builds
/// once, which each item's model system reads instead of building its own.
#[derive(Clone)]
pub struct RunInput<'a> {
    /// The checked package the run analyzes.
    pub package: &'a fsl_package::CheckedPackage,
    /// The model-check input every item's model system reads.
    pub model: fsl_eval::simulation::model::ModelCheckInput<'a>,
    /// Caller-selected function invocation identity used by analyzer-generated
    /// function-target replay requests (FSL FR-620).
    pub invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    /// Caller-selected source observation identity for function-target replay.
    pub source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
}

impl<'a> RunInput<'a> {
    /// The source route's run input (FR-531): the package and the input
    /// read from its `CheckedGraph`.
    pub fn source(package: &'a fsl_package::CheckedPackage) -> Self {
        Self {
            package,
            model: fsl_eval::simulation::model::ModelCheckInput::source(package),
            invocation: None,
            source_observation: None,
        }
    }

    /// Bind the caller-selected invocation identity without deriving it from
    /// the package, source identity, request id or snapshot.
    #[must_use]
    pub fn with_invocation(
        mut self,
        invocation: filament_semantic_value::value_path::InvocationDocumentRef,
    ) -> Self {
        self.invocation = Some(invocation);
        self
    }

    /// Bind the caller-selected source observation without deriving it from
    /// the invocation, package, object environment or function target.
    #[must_use]
    #[implements("FR-620-AC-22")]
    pub fn with_source_observation(
        mut self,
        source_observation: fsl_semantics::model::observation::DocumentRef,
    ) -> Self {
        self.source_observation = Some(source_observation);
        self
    }
}

/// FR-120's caller-supplied subject members other than the checked package,
/// one type with the checker's (QSL-3501): the provider and analyze
/// operations combine it with the package and [`AnalyzeLimits`] to admit one
/// model system before running any item.
pub use fsl_replay::SubjectBinding;

/// The run-side builders of a checked subject: one mapping from a run's
/// simulation request to the checker's plain-data subject (QSL-3501).
pub use fsl_replay::{checked_subject, subject_binding, subject_run_limits};

/// The binding of each of `subjects`, in order: what a product closure
/// request carries per alias (FR-1051 "No producer objects").
pub fn subject_bindings<'a>(
    subjects: &[fsl_eval::model_subject::ModelSubject<'a>],
) -> Vec<SubjectBinding<'a>> {
    subjects
        .iter()
        .map(|subject| subject_binding(&subject.simulation))
        .collect()
}

/// [`checked_subject`] of a producer's model `subject`, with its proof bounds.
pub fn checked_model_subject<'a>(
    subject: &fsl_eval::model_subject::ModelSubject<'a>,
) -> Option<fsl_replay::CheckedSubject<'a>> {
    checked_subject(&subject.simulation, subject.proof_bounds.clone())
}

/// Copy replay document bytes under the originating request's cumulative owner.
/// Bytes are copied exactly in the order the supplied iterator yields them.
///
/// # Errors
/// Returns the first actual work/output denial, checked-size overflow, or host
/// reservation failure. Debits for an already admitted prefix remain spent.
#[implements("FR-128-AC-20")]
pub fn copy_replay_documents<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Vec<Vec<u8>>, fsl_replay::ReplayRefusal> {
    let mut output = Vec::new();
    for bytes in documents {
        append_replay_document(&mut output, bytes, owner)?;
    }
    Ok(output)
}

fn reserve_replay_slot(
    output: &mut Vec<Vec<u8>>,
    initialized: usize,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(), fsl_replay::ReplayRefusal> {
    use fsl_replay::ReplayRefusal;
    let requested = output
        .len()
        .checked_add(1)
        .and_then(|len| len.checked_mul(std::mem::size_of::<Vec<u8>>()))
        .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
    owner
        .admit_output_materialization(initialized)
        .map_err(ReplayRefusal::OutputAdmission)?;
    output
        .try_reserve_exact(1)
        .map_err(|_| ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested })
}

fn append_replay_document(
    output: &mut Vec<Vec<u8>>,
    bytes: &[u8],
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(), fsl_replay::ReplayRefusal> {
    use fsl_replay::ReplayRefusal;
    owner
        .admit_work(1)
        .map_err(ReplayRefusal::OutputAdmission)?;
    let work = u64::try_from(bytes.len())
        .map_err(|_| ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
    let initialized = std::mem::size_of::<Vec<u8>>()
        .checked_add(bytes.len())
        .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
    owner
        .admit_work(work)
        .map_err(ReplayRefusal::OutputAdmission)?;
    reserve_replay_slot(output, initialized, owner)?;
    let mut document = Vec::new();
    document.try_reserve_exact(bytes.len()).map_err(|_| {
        ReplayRefusal::ReplayMaterializationHostAllocationFailed {
            requested: bytes.len(),
        }
    })?;
    document.extend_from_slice(bytes);
    output.push(document);
    Ok(())
}

#[derive(Default)]
struct JsonByteCounter(usize);

impl std::io::Write for JsonByteCounter {
    fn write(&mut self, buffer: &[u8]) -> std::io::Result<usize> {
        self.0 = self
            .0
            .checked_add(buffer.len())
            .ok_or_else(|| std::io::Error::other("serialized JSON length overflowed usize"))?;
        Ok(buffer.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn serialized_json_len(value: &serde_json::Value) -> usize {
    let mut counter = JsonByteCounter::default();
    serde_json::to_writer(&mut counter, value)
        .expect("a JSON value serializes into a counting writer");
    counter.0
}

fn replay_documents(
    binding: &SubjectBinding<'_>,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Vec<Vec<u8>>, fsl_replay::ReplayRefusal> {
    let mut output = Vec::new();
    for document in binding.packages.values() {
        owner
            .admit_work(1)
            .map_err(fsl_replay::ReplayRefusal::OutputAdmission)?;
        let byte_len = serialized_json_len(document.tree());
        let work = u64::try_from(byte_len)
            .map_err(|_| fsl_replay::ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
        owner
            .admit_work(work)
            .map_err(fsl_replay::ReplayRefusal::OutputAdmission)?;
        let initialized = std::mem::size_of::<Vec<u8>>()
            .checked_add(byte_len)
            .ok_or(fsl_replay::ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
        reserve_replay_slot(&mut output, initialized, owner)?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(byte_len).map_err(|_| {
            fsl_replay::ReplayRefusal::ReplayMaterializationHostAllocationFailed {
                requested: byte_len,
            }
        })?;
        serde_json::to_writer(&mut bytes, document.tree())
            .expect("a JSON value serializes into its admitted byte buffer");
        output.push(bytes);
    }
    for bytes in binding.snapshots.values() {
        if !document::effect_decision::is_receipt(bytes)
            .map_err(document::effect_decision::ReceiptError::into_replay_error)?
        {
            append_replay_document(&mut output, bytes, owner)?;
        }
    }
    Ok(output)
}

/// The analysis-item engine settings a caller can pass to `analyze`, and to
/// `monitor` beside routed `items`, that the item adapters enforce (FR-255
/// "Lifecycle caller-limit coverage"). A setting joins this list when its
/// engine reads the caller's bound. `certificate_check.max_rank` is the one
/// exception: it is accepted and carried in [`EngineBounds`], but no engine
/// in this repository reads it yet (FR-255 states only that it is carried).
/// `plan_search.*` is never listed: neither operation executes it.
pub const ENGINE_SETTINGS: [Setting; 48] = [
    Setting::IdentityInputBytes,
    Setting::ExpansionMaxCandidates,
    Setting::ModelCheckMaxStates,
    Setting::ModelCheckMaxTransitions,
    Setting::ModelCheckMaxAutomatonStates,
    Setting::ModelCheckWitnessSamples,
    Setting::ModelCheckMaxWalkSteps,
    Setting::ModelCheckMaxWitnessSet,
    Setting::ModelCheckMaxRelationTuples,
    Setting::ModelCheckMaxLiveInstances,
    Setting::ModelCheckMaxStoreBuffer,
    Setting::ModelCheckMaxMessages,
    Setting::HybridMaxSolverSteps,
    Setting::HybridMaxSolverTime,
    Setting::CertificateCheckMaxCertificateEdges,
    Setting::CertificateCheckMaxCertificateBytes,
    Setting::CertificateCheckMaxWorkingBytes,
    Setting::SmtEncodingMaxConstants,
    Setting::SmtEncodingMaxApplications,
    Setting::SmtEncodingMaxMonitorAtoms,
    Setting::SmtEncodingMaxMonitorStates,
    Setting::SmtEncodingMaxCandidates,
    Setting::SmtEncodingMaxScriptBytes,
    Setting::ZoneCheckMaxSymbolicStates,
    Setting::ZoneCheckMaxSymbolicTransitions,
    Setting::ZoneCheckMaxAutomatonStates,
    Setting::ZoneCheckMaxZoneBytes,
    Setting::ZoneCheckMaxCheckWork,
    Setting::AnalysisRetainedBytes,
    Setting::SimulationMaxSteps,
    Setting::ScheduleMaxDemandPoints,
    Setting::ExactProbMaxStates,
    Setting::ExactProbMaxTransitions,
    Setting::ExactProbMaxAutomatonStates,
    Setting::ExactProbMaxIterations,
    Setting::ExactProbPrecisionBits,
    Setting::ExactProbMaxPrecisionBits,
    Setting::ExactProbMaxRationalBits,
    Setting::ExactProbMaxPolicyIterations,
    Setting::ExactProbMaxWitnessPaths,
    Setting::ExactProbMaxClocks,
    Setting::ExactProbMaxClockScale,
    Setting::ExactProbMaxClockCap,
    Setting::StatisticalMaxSamples,
    Setting::StatisticalMaxDraws,
    Setting::StatisticalMaxCycleSteps,
    Setting::StatisticalMaxSampleSteps,
    Setting::CertificateCheckMaxRank,
];

/// The engine settings the caller set for one run: a bound is present only
/// when the caller named it, so an item that states the same limit in its own
/// `limits` member is refused rather than silently overridden (FR-255
/// "Caller limits and item limits").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EngineBounds {
    values: [Option<u64>; ENGINE_SETTINGS.len()],
}

impl Default for EngineBounds {
    fn default() -> Self {
        Self {
            values: [None; ENGINE_SETTINGS.len()],
        }
    }
}

impl EngineBounds {
    fn index(setting: Setting) -> Option<usize> {
        ENGINE_SETTINGS.iter().position(|engine| *engine == setting)
    }

    /// The caller's bound for `setting`, when it set one.
    #[must_use]
    pub fn get(&self, setting: Setting) -> Option<u64> {
        Self::index(setting).and_then(|index| self.values[index])
    }

    /// Record the caller's `bound` for `setting`; `false` when `setting` is
    /// no engine setting.
    pub fn set(&mut self, setting: Setting, bound: u64) -> bool {
        match Self::index(setting) {
            Some(index) => {
                self.values[index] = Some(bound);
                true
            }
            None => false,
        }
    }

    /// Whether the caller set no engine setting.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.values.iter().all(Option::is_none)
    }

    /// The first item that states, in its own members, a limit the caller also
    /// set (FR-255 "Caller limits and item limits"): its request position and
    /// the setting. No run depends on which of the two bounds wins.
    #[must_use]
    pub fn conflict(&self, items: &[document::ItemSelection]) -> Option<(usize, Setting)> {
        items.iter().enumerate().find_map(|(position, item)| {
            self.stated(item)
                .into_iter()
                .find(|setting| self.get(*setting).is_some())
                .map(|setting| (position, setting))
        })
    }

    /// FR-255 "Caller limits and item limits" over a run's resolved items,
    /// shared by the source and package routes: an item that states a bound
    /// the caller also set, in any of its members, and a caller bound no
    /// hybrid budget can carry, each refuse the run. `timed` is whether the
    /// item over a claim reads a timed model.
    ///
    /// # Errors
    ///
    /// [`AnalyzeRefusal::EngineConflict`] or [`AnalyzeRefusal::CallerBound`].
    #[implements("FR-255-AC-25", "FR-255-AC-49")]
    pub fn admit_items(
        &self,
        selections: &[document::ItemSelection],
        resolved: &[document::ResolvedItem],
        timed: impl Fn(&OccurrenceKey) -> bool,
    ) -> Result<(), AnalyzeRefusal> {
        self.admit_bounds()?;
        match self
            .conflict(selections)
            .or_else(|| self.resolved_conflict(selections, resolved, timed))
        {
            Some((position, setting)) => Err(AnalyzeRefusal::EngineConflict { position, setting }),
            None => Ok(()),
        }
    }

    /// [`EngineBounds::admit_items`] over a source package, whose models say
    /// which claim is timed.
    ///
    /// # Errors
    ///
    /// As [`EngineBounds::admit_items`].
    pub fn admit_source_items(
        &self,
        package: &CheckedPackage,
        binding: &SubjectBinding<'_>,
        selections: &[document::ItemSelection],
        resolved: &[document::ResolvedItem],
    ) -> Result<(), AnalyzeRefusal> {
        self.admit_items(selections, resolved, |claim| {
            document::claim_timed(package, claim, binding)
        })
    }

    /// Refuse a caller bound no hybrid budget can carry: 0, or above the
    /// `PositiveCount` maximum.
    ///
    /// # Errors
    ///
    /// [`AnalyzeRefusal::CallerBound`] naming the setting.
    #[implements("FR-255-AC-49")]
    pub fn admit_bounds(&self) -> Result<(), AnalyzeRefusal> {
        self.hybrid_budget(fsl_replay::SolverBudget::default())
            .map(drop)
    }

    /// `budget` under the caller's `hybrid.*` bounds.
    fn hybrid_budget(
        &self,
        budget: fsl_replay::SolverBudget,
    ) -> Result<fsl_replay::SolverBudget, AnalyzeRefusal> {
        let time = self.get(Setting::HybridMaxSolverTime);
        let steps = self.get(Setting::HybridMaxSolverSteps);
        budget.under_caller(time, steps).map_err(|refusal| {
            // The time bound is admitted first.
            let setting = match fsl_replay::SolverBudget::default().under_caller(time, None) {
                Err(_) => Setting::HybridMaxSolverTime,
                Ok(_) => Setting::HybridMaxSolverSteps,
            };
            AnalyzeRefusal::CallerBound { setting, refusal }
        })
    }

    /// [`EngineBounds::conflict`] for the `temporal` members, judged over the
    /// resolved items: on an item that reads a timed model `temporal.limits`
    /// states `zone_check.*` settings (FR-239 "Budget sources"), and on any
    /// other item `temporal.limits` and `temporal.witness_samples` state
    /// `model_check.*` settings. `selections` are the items the caller stated.
    #[implements("FR-255-AC-25")]
    fn resolved_conflict(
        &self,
        selections: &[document::ItemSelection],
        resolved: &[document::ResolvedItem],
        timed: impl Fn(&OccurrenceKey) -> bool,
    ) -> Option<(usize, Setting)> {
        resolved.iter().find_map(|item| {
            let document::ResolvedItem::Claim(claim) = item else {
                return None;
            };
            let item = &claim.item;
            let position = item.request_index.get();
            let selection = selections.get(position)?;
            if !timed(&item.claim) {
                return self
                    .explicit_state_stated(selection)
                    .map(|setting| (position, setting));
            }
            [
                (item.options.max_states, Setting::ZoneCheckMaxSymbolicStates),
                (
                    item.options.max_transitions,
                    Setting::ZoneCheckMaxSymbolicTransitions,
                ),
                (item.options.max_check_work, Setting::ZoneCheckMaxCheckWork),
            ]
            .into_iter()
            .find(|(member, setting)| member.is_some() && self.get(*setting).is_some())
            .map(|(_, setting)| (position, setting))
        })
    }

    /// The first `model_check.*` setting the caller set that an item over no
    /// timed model states in its `temporal` member.
    #[implements("FR-255-AC-49")]
    fn explicit_state_stated(&self, item: &document::ItemSelection) -> Option<Setting> {
        use Setting as S;
        let temporal = item.temporal.as_ref()?;
        let limits = temporal.limits.unwrap_or_default();
        [
            (limits.max_states.is_some(), S::ModelCheckMaxStates),
            (
                limits.max_transitions.is_some(),
                S::ModelCheckMaxTransitions,
            ),
            (
                limits.max_automaton_states.is_some(),
                S::ModelCheckMaxAutomatonStates,
            ),
            (
                temporal.witness_samples.is_some(),
                S::ModelCheckWitnessSamples,
            ),
            (limits.max_walk_steps.is_some(), S::ModelCheckMaxWalkSteps),
            (limits.max_witness_set.is_some(), S::ModelCheckMaxWitnessSet),
            (
                limits.max_relation_tuples.is_some(),
                S::ModelCheckMaxRelationTuples,
            ),
            (
                limits.max_live_instances.is_some(),
                S::ModelCheckMaxLiveInstances,
            ),
            (
                limits.max_store_buffer.is_some(),
                S::ModelCheckMaxStoreBuffer,
            ),
            (limits.max_messages.is_some(), S::ModelCheckMaxMessages),
        ]
        .into_iter()
        .find(|(stated, setting)| *stated && self.get(*setting).is_some())
        .map(|(_, setting)| setting)
    }

    /// The settings `item` states in its own members.
    fn stated(&self, item: &document::ItemSelection) -> Vec<Setting> {
        use Setting as S;
        let mut stated = Vec::new();
        if let Some(encoding) = item
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.smt_encoding.as_ref())
        {
            for (member, setting) in [
                ("max_constants", S::SmtEncodingMaxConstants),
                ("max_applications", S::SmtEncodingMaxApplications),
                ("max_monitor_atoms", S::SmtEncodingMaxMonitorAtoms),
                ("max_monitor_states", S::SmtEncodingMaxMonitorStates),
                ("max_candidates", S::SmtEncodingMaxCandidates),
                ("max_script_bytes", S::SmtEncodingMaxScriptBytes),
            ] {
                if encoding.get(member).is_some() {
                    stated.push(setting);
                }
            }
        }
        if let Some(limits) = item.hybrid.as_ref().and_then(|member| member.get("limits")) {
            for (member, setting) in [
                ("max_solver_steps", S::HybridMaxSolverSteps),
                ("max_solver_time", S::HybridMaxSolverTime),
            ] {
                if limits.get(member).is_some() {
                    stated.push(setting);
                }
            }
        }
        if item
            .simulation
            .as_ref()
            .is_some_and(|simulation| simulation.max_steps.is_some())
        {
            stated.push(S::SimulationMaxSteps);
        }
        if let Some(probabilistic) = &item.probabilistic {
            let limit = |member: &str| {
                probabilistic
                    .get("limits")
                    .is_some_and(|limits| limits.get(member).is_some())
            };
            for (member, setting) in [
                ("max_states", S::ExactProbMaxStates),
                ("max_transitions", S::ExactProbMaxTransitions),
                ("max_automaton_states", S::ExactProbMaxAutomatonStates),
                ("max_iterations", S::ExactProbMaxIterations),
                ("precision_bits", S::ExactProbPrecisionBits),
                ("max_precision_bits", S::ExactProbMaxPrecisionBits),
                ("max_rational_bits", S::ExactProbMaxRationalBits),
                ("max_policy_iterations", S::ExactProbMaxPolicyIterations),
                ("max_witness_paths", S::ExactProbMaxWitnessPaths),
                ("max_clocks", S::ExactProbMaxClocks),
                ("max_clock_scale", S::ExactProbMaxClockScale),
                ("max_clock_cap", S::ExactProbMaxClockCap),
                ("max_samples", S::StatisticalMaxSamples),
                ("max_draws", S::StatisticalMaxDraws),
                ("max_cycle_steps", S::StatisticalMaxCycleSteps),
            ] {
                if limit(member) {
                    stated.push(setting);
                }
            }
            if probabilistic
                .get("timed_sampling")
                .is_some_and(|sampling| sampling.get("max_sample_steps").is_some())
            {
                stated.push(S::StatisticalMaxSampleSteps);
            }
        }
        stated
    }
}

impl EngineBounds {
    /// Put each bound the caller set on the item that reads it. An item that
    /// states the same bound itself has already refused the request.
    #[implements("FR-255-AC-49")]
    pub(crate) fn apply_to(&self, item: &mut ClaimItem) -> Result<(), AnalyzeRefusal> {
        match &mut item.form {
            Some(ItemForm::Temporal(form)) => self.apply_to_temporal(form),
            Some(ItemForm::Hybrid(form)) => {
                form.limits = self.hybrid_budget(form.limits)?;
            }
            Some(
                ItemForm::FiniteHyper(_) | ItemForm::Probabilistic(_) | ItemForm::Composition(_),
            )
            | None => {}
        }
        Ok(())
    }

    /// The `smt_encoding.*` bounds the caller set, over the published
    /// defaults; `None` when it set none.
    #[implements("FR-255-AC-49")]
    fn smt_encoding(&self) -> Option<fsl_replay::SmtEncodingLimits> {
        use Setting as S;
        let mut limits = fsl_replay::SmtEncodingLimits::default();
        let mut set = false;
        for (setting, slot) in [
            (S::SmtEncodingMaxConstants, &mut limits.max_constants),
            (S::SmtEncodingMaxApplications, &mut limits.max_applications),
            (S::SmtEncodingMaxMonitorAtoms, &mut limits.max_monitor_atoms),
            (
                S::SmtEncodingMaxMonitorStates,
                &mut limits.max_monitor_states,
            ),
            (S::SmtEncodingMaxCandidates, &mut limits.max_candidates),
            (S::SmtEncodingMaxScriptBytes, &mut limits.max_script_bytes),
        ] {
            if let Some(bound) = self.get(setting) {
                *slot = bound;
                set = true;
            }
        }
        set.then_some(limits)
    }

    /// The temporal settings of an item that wrote none, under the caller's
    /// bounds.
    pub(crate) fn temporal_item(&self) -> TemporalItem {
        let mut form = TemporalItem::default();
        self.apply_to_temporal(&mut form);
        form
    }

    /// The `model_check.*` bounds over `form`'s published defaults. A member
    /// the item set is left as written: over a timed model it states a
    /// `zone_check.*` bound (FR-239 "Budget sources").
    #[implements("FR-255-AC-49")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn apply_to_temporal(&self, form: &mut TemporalItem) {
        if let Some(bound) = self.get(Setting::IdentityInputBytes) {
            form.limits.identity.input_bytes = bound;
        }
        use fsl_replay::ModelCheckLimit as Limit;
        use Setting as S;
        let narrow = |bound: u64| usize::try_from(bound).unwrap_or(usize::MAX);
        let written = form.requested_limits.clone();
        let silent = |setting, limit| self.get(setting).filter(|_| !written.contains(&limit));
        if let Some(bound) = silent(S::ModelCheckMaxStates, Limit::MaxStates) {
            form.limits.limits.max_states = narrow(bound);
        }
        if let Some(bound) = silent(S::ModelCheckMaxTransitions, Limit::MaxTransitions) {
            form.limits.limits.max_transitions = narrow(bound);
        }
        if let Some(bound) = silent(S::ModelCheckMaxAutomatonStates, Limit::MaxAutomatonStates) {
            form.limits.max_automaton_states = bound;
        }
        if let Some(bound) = silent(S::ModelCheckMaxWitnessSet, Limit::MaxWitnessSet) {
            form.limits.max_witness_set = bound;
        }
        if let Some(bound) = silent(S::ModelCheckMaxRelationTuples, Limit::MaxRelationTuples) {
            form.limits.max_relation_tuples = bound;
        }
        let published = fsl_replay::ModelCheckLimits::default().max_walk_steps;
        if let Some(bound) = self
            .get(S::ModelCheckMaxWalkSteps)
            .filter(|_| form.limits.max_walk_steps == published)
        {
            form.limits.max_walk_steps = bound;
        }
        if form.witness_samples.is_none() {
            if let Some(bound) = self.get(S::ModelCheckWitnessSamples) {
                form.limits.witness_samples = bound;
                form.witness_samples = Some(bound);
            }
        }
        form.max_live_instances = form
            .max_live_instances
            .or_else(|| self.get(S::ModelCheckMaxLiveInstances));
        form.max_store_buffer = form
            .max_store_buffer
            .or_else(|| self.get(S::ModelCheckMaxStoreBuffer));
        form.max_messages = form
            .max_messages
            .or_else(|| self.get(S::ModelCheckMaxMessages));
        form.smt_encoding = form.smt_encoding.or_else(|| self.smt_encoding());
    }

    /// One analysis item's allowance: every setting at the caller's bound,
    /// else its published default, polling `cancel`. The retained exploration
    /// state of the item draws on it (`analysis.retained_bytes`).
    #[must_use]
    pub fn item_budget(&self, accounting: ScalarLimits, cancel: &Cancel) -> Budget {
        Budget::from_settings(self, accounting, cancel)
    }
}

/// The caller's shared accounting, observation, normalization and deadline
/// limits for one analyze request (FR-277, FR-281).
///
/// The deadline must be stated explicitly; there is no implicit default.
/// ```compile_fail,E0277
/// use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
/// let limits = AnalyzeLimits { ..Default::default() };
/// ```
///
/// ```
/// use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
/// let limits = AnalyzeLimits::published(DeadlineSupply::Milliseconds(5));
/// assert_eq!(limits.deadline, DeadlineSupply::Milliseconds(5));
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AnalyzeLimits {
    /// Explicit request-wide diagnostic policy, separate from semantic budgets.
    /// Absence supplies no diagnostic allowance and establishes no completion.
    pub diagnostics: Option<fsl_foundation::budget::DiagnosticGrant>,
    /// The scalar evaluation budget.
    pub accounting: ScalarLimits,
    /// The snapshot observation budgets.
    pub observation: ObservationLimits,
    /// The model normalization budgets.
    pub normalization: ModelNormalizationLimits,
    /// The work of each model expansion (`expansion.max_candidates`).
    pub expansion: ExpansionLimits,
    /// The state exploration and trace length of a `model_based_test` plan
    /// step; an `analyze` item's own `simulation` member keeps its settings.
    pub simulation: SimulationLimits,
    /// The most model-domain positions of a model-based test. It has no
    /// FR-255 setting and is not the trace-step limit.
    pub position_limit: u64,
    /// The operation deadline in milliseconds, if one was supplied.
    pub deadline: DeadlineSupply,
    /// The ceiling on the canonical bytes of each package emission the
    /// analysis makes (`emit.output_bytes`, FR-264 Behavior 5).
    pub emit: fsl_package::EmitLimits,
    /// The strict reader's ceilings on each package the analysis reads back
    /// (`i2.*`, FR-255 "Lifecycle caller-limit coverage").
    pub read: fsl_package::V2ReadLimits,
    /// The bound on each replay read the analysis starts
    /// (`replay.input_bytes`, FR-255; FR-940-AC-22).
    pub replay: fsl_replay::ReplayLimits,
    /// The engine settings the caller named (FR-255 "Lifecycle caller-limit
    /// coverage"), each over the published default and each refused when an
    /// item states the same limit itself.
    pub engines: EngineBounds,
    /// Search identity and spill strategy forwarded to each exact state-key
    /// EN-1 route (FR-126-AC-33, FR-126-AC-34).
    pub model_check_search: ModelCheckSearchOptions,
}

/// Opt-in search settings shared by EN-1 analysis routes.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ModelCheckSearchOptions {
    /// Use inexact fingerprints for state coalescing; found evidence is still
    /// replayed through its route's ordinary path.
    pub fingerprint: Option<crate::model_check::FingerprintOptions>,
    /// Positive resident-memory ceiling for frontier and seen-set storage.
    pub spill_memory_ceiling_bytes: Option<u64>,
}

impl AnalyzeLimits {
    /// The `stage_limits` a replay request carries so the replay re-read of
    /// the package runs under the caller's `i2.*` limits and not the published
    /// defaults (FR-255 "Lifecycle caller-limit coverage"). Only the `i2.*`
    /// settings the replay route reads with are forwarded; `analysis.*` and the
    /// other settings native replay refuses (FR-255-AC-52) never are.
    #[implements("FR-255-AC-57")]
    #[must_use]
    pub fn replay_stage_limits(&self) -> std::collections::BTreeMap<String, u64> {
        fsl_foundation::SettingLimits::bounds(&self.read)
            .into_iter()
            .map(|(setting, bound)| (setting.name().to_owned(), bound))
            .collect()
    }

    /// Replay reader limits plus certificate-check bounds, when a replay
    /// carries a zone certificate that consumes them.
    #[implements("FR-255-AC-49", "FSpec-FR-461-AC-16")]
    pub(crate) fn replay_stage_limits_with_zone_certificate(
        &self,
        has_zone_certificate: bool,
    ) -> std::collections::BTreeMap<String, u64> {
        let mut limits = self.replay_stage_limits();
        if has_zone_certificate {
            for setting in [
                Setting::CertificateCheckMaxCertificateEdges,
                Setting::CertificateCheckMaxCertificateBytes,
                Setting::ZoneCheckMaxCheckWork,
            ] {
                if let Some(bound) = self.engines.get(setting) {
                    limits.insert(setting.name().to_owned(), bound);
                }
            }
        }
        limits
    }

    /// Semantic budgets at their published defaults and the caller's deadline.
    /// Diagnostic work has no default grant.
    #[implements("FR-281-AC-26")]
    #[implements("FR-226-AC-13")]
    #[must_use]
    pub fn published(deadline: DeadlineSupply) -> Self {
        let read =
            fsl_package::V2ReadLimits::bounded(fsl_replay::spine::I2_NATIVE_JOIN_STORAGE_DEFAULT);
        Self {
            diagnostics: None,
            accounting: fsl_replay::spine::default_accounting(
                fsl_replay::spine::DEFAULT_WORK_UNITS,
            ),
            observation: ObservationLimits::default(),
            normalization: ModelNormalizationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: const {
                    Setting::ExpansionMaxCandidates
                        .default_bound()
                        .expect("FR-255 tabulates a default")
                },
            },
            simulation: SimulationLimits::default(),
            position_limit: crate::plan::MODEL_BASED_POSITIONS,
            deadline,
            // One source for the I2 read limits: `read` states them and `emit`
            // carries them to the model-check read-back (FR-255-AC-24).
            emit: fsl_package::EmitLimits::new(fsl_replay::spine::EMIT_OUTPUT_BYTES_DEFAULT)
                .with_read(read),
            read,
            replay: fsl_replay::ReplayLimits::default(),
            engines: EngineBounds::default(),
            model_check_search: ModelCheckSearchOptions::default(),
        }
    }
}

/// Settle `records` under `certification`, after every item's own
/// settlement.
#[implements("FR-1052-AC-8")]
pub(crate) fn apply_certification_policy(
    certification: CertificationPolicy,
    mut records: Vec<AnalyzeRecord>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Vec<AnalyzeRecord>, AnalyzeRefusal> {
    if certification == CertificationPolicy::RequireCertified {
        for index in 0..records.len() {
            let original = records.swap_remove(index);
            let result = original.require_certified(output_owner);
            let (record, failure) = match result {
                Ok(record) => (record, None),
                Err((record, failure)) => (record, Some(failure)),
            };
            let last = records.len();
            records.push(record);
            records.swap(index, last);
            if let Some(failure) = failure {
                return Err(AnalyzeRefusal::CertificationRetention { records, failure });
            }
        }
    }
    Ok(records)
}

/// The exploration and trace-length limits of a `model_based_test` plan step
/// (FR-281 "Inputs").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SimulationLimits {
    /// `explore.states`: the distinct states discovered.
    pub max_states: u64,
    /// `explore.transitions`: the transitions explored.
    pub max_transitions: u64,
    /// `simulation.max_steps`: the positions of a generated trace.
    pub max_steps: u64,
}

impl Default for SimulationLimits {
    fn default() -> Self {
        Self {
            max_states: const {
                Setting::ExploreStates
                    .default_bound()
                    .expect("FR-255 tabulates a default")
            },
            max_transitions: const {
                Setting::ExploreTransitions
                    .default_bound()
                    .expect("FR-255 tabulates a default")
            },
            max_steps: const {
                Setting::SimulationMaxSteps
                    .default_bound()
                    .expect("FR-255 tabulates a default")
            },
        }
    }
}

/// An admitted-for-execution request: one subject binding and its negotiated
/// items. Each item is already typed by its layer-A adapter and carries the
/// disposition established by the caller's negotiation.
///
/// Each claim is resolved in this package; no request member carries an
/// independently constructed model subject or replay request.
pub struct AnalyzeRequest<'a> {
    /// The shared subject binding.
    pub binding: SubjectBinding<'a>,
    /// The negotiated items, in request order.
    pub items: Vec<NegotiatedItem>,
    /// Source bytes under every label the checked package names.
    pub provision: SourceProvision,
    /// Which proofs settle `proved`.
    pub certification: CertificationPolicy,
    /// The caller-selected function invocation identity, when the selected
    /// items can emit function-target replay (FSL FR-620).
    pub invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
}

/// The outcome of analyzing a request, preserving the typed result for each
/// item in request order.
#[derive(Debug)]
pub struct AnalyzeOutcome {
    pub(crate) recording_settlements: Vec<RecordingSettlement>,
    pub shared_recording_outputs:
        std::collections::BTreeMap<RequestIndex, fsl_replay::outcome::SharedRecordingOutput>,
    /// The per-item outcomes.
    pub records: Vec<TerminalRecord>,
    /// Actual dispatch and settlement facts before terminal record projection.
    pub(crate) diagnostic_items: Vec<fsl_replay::DiagnosticItemContext>,
    /// Exactly the counterexamples whose native replay reproduced a refutation.
    pub counterexamples: Vec<ItemCounterexample>,
    /// Diagnostics associated with individual provider-settled items.
    pub diagnostics: Vec<(RequestIndex, OutcomeDiagnostic)>,
    /// Aggregate availability joined from the settled records to the
    /// request's required indices (FR-507-AC-5); a gap when the request
    /// repeats an index.
    pub aggregate: Result<Aggregate, AggregateGap>,
    /// What each record's engine reported beside its terminal record, in
    /// request order (FR-621 `exploration` and `certificate`).
    pub details: Vec<ItemDetail>,
    /// Canonical source diagnostics owned by each item, keyed by request index.
    pub item_diagnostics: std::collections::BTreeMap<RequestIndex, Vec<OutcomeDiagnostic>>,
    /// The FR-990 global-conformance output for each settled conformance item.
    pub protocol_conformance:
        std::collections::BTreeMap<RequestIndex, fsl_replay::outcome::ProtocolConformanceOutput>,
    /// EN-7's closed-form outcome, with its evidence, for each item it
    /// settled (FR-247, FR-633).
    pub closed_form: std::collections::BTreeMap<RequestIndex, fsl_replay::ClosedFormOutcome>,
    /// The package graphs a result document writes its node ids against.
    pub graphs: DocumentGraphs,
    /// One request-owned budget shared across every document projection.
    pub(crate) output_admission: std::cell::RefCell<fsl_foundation::budget::OutputAdmission>,
}

/// The node graphs of the packages a run analyzed, which index the node ids of
/// its result document (FSpec FR-322 "Operand index segments"): the request's
/// own package and, for each item over a dependency, that dependency.
#[derive(Clone)]
pub struct DocumentGraphs {
    /// The graph of the request's own admitted package.
    pub own: Result<fsl_semantics::check::wire_id::WireGraph, GraphUnavailable>,
    /// The graph of each admitted dependency package of the request, by its
    /// package identity text: the graph an item over that dependency, and
    /// every id that names one of its nodes, indexes (FSpec FR-322).
    pub dependencies: std::collections::BTreeMap<
        String,
        Result<fsl_semantics::check::wire_id::WireGraph, GraphUnavailable>,
    >,
    /// Unavailable declarations in a retained complete graph: `None` selects
    /// the request graph, `Some(identity)` its named dependency graph.
    pub unavailable_nodes: std::collections::BTreeMap<
        Option<String>,
        std::collections::BTreeMap<filament_exact::NodeKey, GraphUnavailable>,
    >,
}

/// Why a package has no graph to write a result's node ids against.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GraphUnavailable {
    /// The package emitted no complete admitted bytes, and neither the
    /// emitter nor the strict reader named a refusal.
    NotEmitted,
    /// The emitter refused the package, or reached its limit: its own typed
    /// refusal, with the code and cause it carries (FSL FR-621-AC-17).
    EmitRefused(Box<fsl_package::EmitRefusal>),
    /// The admitted bytes hold no readable `semantic_graph`.
    Unreadable(String),
}

impl Default for DocumentGraphs {
    fn default() -> Self {
        Self {
            own: Err(GraphUnavailable::NotEmitted),
            dependencies: std::collections::BTreeMap::new(),
            unavailable_nodes: std::collections::BTreeMap::new(),
        }
    }
}

impl GraphUnavailable {
    /// The catalog code of the stop: the emitter's own code for its refusal
    /// (the emit limit is `stage_limit_exceeded`), or `invalid_package` for a
    /// package that emitted no admitted bytes or whose bytes cannot be read.
    pub fn code(&self) -> fsl_foundation::Code {
        match self {
            Self::EmitRefused(refusal) => refusal.code(),
            Self::NotEmitted | Self::Unreadable(_) => fsl_foundation::Code::InvalidPackage,
        }
    }

    /// The emitter's own catalog cause of its refusal, where it has one.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::EmitRefused(refusal) => refusal.cause(),
            Self::NotEmitted | Self::Unreadable(_) => None,
        }
    }

    /// The stop of a package whose read ended without an admission refusal:
    /// the emitter's refusal when it named one.
    pub(crate) fn of_not_admitted(refusal: Option<Box<fsl_package::EmitRefusal>>) -> Self {
        refusal.map_or(Self::NotEmitted, Self::EmitRefused)
    }
}

impl DocumentGraphs {
    /// The graph of the package whose emission is `bytes`.
    pub fn of_bytes(
        bytes: &[u8],
    ) -> Result<fsl_semantics::check::wire_id::WireGraph, GraphUnavailable> {
        fsl_semantics::check::wire_id::WireGraph::read_package_bytes(bytes)
            .map_err(|error| GraphUnavailable::Unreadable(error.to_string()))
    }

    /// The full canonical graph a result over `package` indexes, from strict
    /// read-back or the emitter's retained graph when only temporal clock
    /// selections are missing. This resolves held identities and provides no
    /// evaluation facts (FSL FR-621 "Node ids in an item").
    ///
    /// # Errors
    ///
    /// [`AnalyzeRefusal::Package`] with the reader's own refusal when the
    /// strict reader refuses the package, as the analyze route reports it;
    /// [`AnalyzeRefusal::Emission`] when no complete canonical graph is
    /// available or the emitted bytes hold no readable graph.
    #[implements("FR-621-AC-31", "FR-960-AC-5")]
    pub fn of_package(
        package: &CheckedPackage,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        emit: fsl_package::EmitLimits,
        read: fsl_package::V2ReadLimits,
    ) -> Result<fsl_semantics::check::wire_id::WireGraph, AnalyzeRefusal> {
        Self::of_package_with_temporal_selections(package, packages, emit, read, &[])
    }

    /// The original graph under the selections retained by the source call.
    ///
    /// # Errors
    /// Preserves strict admission, allocation and unavailable-graph refusals.
    #[implements("FR-621-AC-31", "FR-960-AC-5")]
    pub fn of_package_with_temporal_selections(
        package: &CheckedPackage,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        emit: fsl_package::EmitLimits,
        read: fsl_package::V2ReadLimits,
        selections: &[fsl_package::TemporalClockSelection],
    ) -> Result<fsl_semantics::check::wire_id::WireGraph, AnalyzeRefusal> {
        let (read, retained) =
            crate::provider::read_package_with_graph(package, packages, emit, read, selections);
        match read {
            Ok(read) => {
                Self::of_bytes(read.emission().package().bytes()).map_err(AnalyzeRefusal::Emission)
            }
            Err(crate::provider::NotAdmitted::Refused(refusal)) => {
                Err(AnalyzeRefusal::Package(refusal))
            }
            Err(crate::provider::NotAdmitted::HostAllocationFailed(failure)) => {
                Err(AnalyzeRefusal::HostAllocationFailed(failure))
            }
            Err(crate::provider::NotAdmitted::Other(refusal)) => match retained {
                Some(retained) => Ok(retained.into_parts().0),
                None => Err(AnalyzeRefusal::Emission(GraphUnavailable::of_not_admitted(
                    refusal,
                ))),
            },
        }
    }
}

impl std::fmt::Debug for DocumentGraphs {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("DocumentGraphs")
            .field("own", &self.own.as_ref().map(|_| ()))
            .field(
                "dependencies",
                &self.dependencies.keys().collect::<Vec<_>>(),
            )
            .finish()
    }
}

/// What an item's engine reported beside its terminal record (FR-621).
#[derive(Debug)]
pub struct ItemDetail {
    /// The actual refinement replay, retained independently of the verdict label.
    pub refinement_replay: Option<fsl_replay::RetainedRefinementTraceSettlement>,
    /// The item's request index.
    pub request_index: RequestIndex,
    /// The actual non-diagnostic accounting captured before route settlement.
    pub accounting: Result<
        fsl_replay::outcome::accounting::ItemAccounting,
        fsl_replay::outcome::accounting::AccountingError,
    >,
    /// The admitted recording identity, retained even if correspondence declines.
    pub recording_identity: Option<fsl_replay::ConformanceRecordingIdentity>,
    /// The original typed recording admission refusal, without inferred lifecycle authority.
    pub recording_refusal: Option<Box<crate::protocol_analysis::recording::RecordingRefusal>>,
    /// The states, transitions and automaton states an explicit-state
    /// engine explored; `None` for an engine that explores no states.
    pub exploration: Option<fsl_replay::RunStats>,
    /// The qualified-core checker that accepted a proof's certificate.
    pub checker: Option<fsl_replay::CertificateChecker>,
    /// The steps of the supplied trace a `finite-replay` proof replayed.
    pub replayed_steps: Option<u64>,
    /// FR-235's liveness premise, when established by EN-1 or EN-6.
    pub non_zeno: Option<fsl_replay::NonZeno>,
    /// The memory bound a weak-memory protocol run used and whether it was
    /// reached (FSpec FR-439, FR-225); `None` under `sc` and for a model
    /// subject.
    pub memory_bound: Option<fsl_replay::StatedMemoryBound>,
    /// What a `finite-replay` item reports of a protocol claim beyond its
    /// terminal record (FR-941).
    pub finite_replay: Option<FiniteReplayDetail>,
    /// A hybrid entry's certificate and its outcome (FSpec FR-652).
    pub hybrid_certificate: Option<fsl_replay::CertificateRecord>,
    /// The FR-286 spelling of the provider's complete counterexample in a
    /// `hybrid-trace` disagreement (FR-450 "AnalysisSettlement").
    pub hybrid_disagreement: Option<serde_json::Value>,
    /// A bounded task-product stop's FSpec FR-331 `task_search` frontier
    /// evidence, without its `identity`.
    pub task_search: Option<serde_json::Value>,
    /// The `task_product` part of the FSpec FR-418 certificate the checker
    /// accepted, for a proved task-product item.
    pub task_certificate: Option<serde_json::Value>,
    /// FR-290: why an external provider's refutation had no usable
    /// counterexample, for the item's one `diagnostics` entry (FR-621).
    pub unusable_counterexample: Option<crate::provider::UnusableCounterexample>,
    /// The original first-admission diagnostic of a declined selected
    /// snapshot, carried as FR-621 item-level diagnostics.
    pub item_admission_diagnostic: Option<OutcomeDiagnostic>,
}

/// FR-941: what a `finite-replay` item reports of a protocol claim beyond its
/// terminal record.
#[derive(Debug)]
pub struct FiniteReplayDetail {
    /// The deciding required clause's reading over the replayed behaviour,
    /// which writes the item's `disposition.temporal` (FSpec FR-352).
    pub evaluation:
        Option<Result<fsl_eval::temporal::TemporalOutcome, fsl_eval::temporal::TemporalRefusal>>,
    /// The `where` of a protocol expression undefined at a replayed state:
    /// `{position, state_key, locus}`.
    pub undefined_where: Option<serde_json::Value>,
    /// The original cause of that protocol expression, without a substituted
    /// temporal evaluation or a reason parsed from diagnostic prose.
    pub undefined_cause: Option<fsl_eval::temporal::UndefinedCause>,
}

impl ItemDetail {
    #[implements("FR-621-AC-37", "FR-531-AC-30")]
    fn of(record: &mut AnalyzeRecord) -> Self {
        let model = record.model_check.as_deref();
        let protocol = record.protocol_check.as_deref();
        Self {
            refinement_replay: record.refinement_replay.take(),
            request_index: record.request_index,
            accounting: record.accounting.clone(),
            recording_identity: record.recording_identity.clone(),
            recording_refusal: record.recording_refusal.clone(),
            exploration: model
                .and_then(|model| model.exploration)
                .or_else(|| {
                    record
                        .hyper_check
                        .as_ref()
                        .and_then(|hyper| hyper.exploration)
                })
                .or_else(|| protocol.and_then(|protocol| protocol.exploration))
                .or_else(|| record.state_graph.as_ref().map(|graph| graph.exploration)),
            checker: model
                .and_then(|model| model.checker)
                .or_else(|| {
                    record
                        .task_product
                        .as_deref()
                        .and_then(|report| report.proof.as_ref())
                        .filter(|proof| {
                            matches!(
                                proof.verdict,
                                task_product_item::ProofVerdict::Checked(
                                    fsl_replay::ZoneCertificateVerdict::Accepted
                                )
                            )
                        })
                        .map(|_| fsl_replay::CertificateChecker::Zone)
                })
                .or_else(|| {
                    record.hyper_check.as_ref().and_then(|hyper| {
                        (!hyper.certificates.is_empty())
                            .then_some(fsl_replay::CertificateChecker::ProductClosure)
                    })
                })
                .or_else(|| record.state_graph.as_ref().and_then(|graph| graph.checker))
                .or_else(|| protocol.and_then(|protocol| protocol.checker)),
            replayed_steps: record.replayed_steps,
            non_zeno: record
                .non_zeno
                .or_else(|| record.zone_check.as_deref().and_then(|zone| zone.non_zeno)),
            memory_bound: protocol.and_then(|protocol| protocol.memory_bound),
            finite_replay: record.finite_replay.take(),
            unusable_counterexample: record.unusable_counterexample,
            item_admission_diagnostic: record.item_admission_diagnostic.clone(),
            hybrid_certificate: record.hybrid_certificate.clone(),
            hybrid_disagreement: record.hybrid_disagreement.clone(),
            task_search: record.task_product.as_deref().and_then(|report| {
                report
                    .backend_task_search
                    .as_ref()
                    .map(|wire| wire.form().clone())
                    .or_else(|| report.task_search.clone())
            }),
            task_certificate: record.task_product.as_deref().and_then(|report| {
                let proof = report.proof.as_ref()?;
                matches!(
                    proof.verdict,
                    task_product_item::ProofVerdict::Checked(
                        fsl_replay::ZoneCertificateVerdict::Accepted
                    )
                )
                .then_some(())?;
                report
                    .backend_certificate
                    .as_ref()
                    .map(|wire| wire.form())
                    .or(proof.certificate.as_ref())?
                    .get("task_product")
                    .cloned()
            }),
        }
    }
}

fn output_retention_document(
    operation: Operation,
    failure: &fsl_foundation::budget::OutputAdmissionFailure,
    message: String,
) -> OutcomeDocument {
    let (code, cause) = fsl_replay::output_admission_catalog(failure);
    OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category()).with_diagnostics(
        vec![
            OutcomeDiagnostic::new(Some(cause), code.as_str(), None, message)
                .with_output_admission_details(failure),
        ],
    )
}

fn retention_invariant_document(operation: Operation, message: String) -> OutcomeDocument {
    let code = fsl_foundation::Code::RuntimeInvariant;
    OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category()).with_diagnostics(
        vec![OutcomeDiagnostic::new(
            Some("established-invariant-broken"),
            code.as_str(),
            None,
            message,
        )],
    )
}

/// Why analyze could not admit a shared subject binding.
#[derive(Debug, thiserror::Error)]
pub enum AnalyzeRefusal {
    /// The originating request's output owner refused provider query, model,
    /// or result preparation; preserve the original funding fields.
    #[error("external provider output admission refused: {0:?}")]
    ProviderOutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// The canonical hyper constructor retained its original native report and refusal.
    #[error("hyper terminal retention refused: {0:?}")]
    HyperTerminalRetention(fsl_replay::HyperTerminalRetentionError),
    /// Replay byte materialization stopped with its original native denial.
    #[error(transparent)]
    ReplayMaterialization(fsl_replay::ReplayRefusal),
    /// Replacement native model metadata could not be admitted before consuming its original box.
    #[error("native model metadata retention refused: {failure:?}")]
    ModelMetadataRetention {
        original: Box<ModelCheckRecord>,
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// Replacement native protocol metadata could not be admitted before consuming its original box.
    #[error("native protocol metadata retention refused: {failure:?}")]
    ProtocolMetadataRetention {
        original: Box<ModelCheckRecord<ProtocolTransition>>,
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// The model's canonical retaining adapter returned its exact original record and failure.
    #[error("model terminal retention refused: {0:?}")]
    ModelTerminalRetention(fsl_replay::ModelCheckTerminalRetentionError<ModelTransition>),
    /// The protocol's canonical retaining adapter returned its exact original record and failure.
    #[error("protocol terminal retention refused: {0:?}")]
    ProtocolTerminalRetention(fsl_replay::ModelCheckTerminalRetentionError<ProtocolTransition>),
    /// The actual request owner refused retaining an original finite temporal cause.
    #[error("finite replay source retention refused: {failure:?}")]
    FiniteReplayRetention {
        /// Original claim in its original allocation, including reading and refutation.
        original: Box<crate::protocol_analysis::ClaimReport>,
        /// Original request-owner refusal.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// An owned finite claim reached its borrowed projection before source retention.
    #[error("finite replay family cause was not retained before terminal projection")]
    FiniteReplaySourcePhase(Box<crate::protocol_analysis::ClaimReport>),
    /// The actual request owner refused retaining the original closed-form stop.
    #[error("closed-form source retention refused: {failure:?}")]
    ClosedFormRetention {
        /// Original checked scheduling subject.
        subject: fsl_replay::ScheduleSubject,
        /// Original native outcome, restored before returning denial.
        original: fsl_replay::ClosedFormOutcome,
        /// Native miss projection established before source retention.
        miss: Option<serde_json::Value>,
        /// Native accounting retained without substituting a successful record.
        accounting: Result<
            fsl_replay::outcome::accounting::ItemAccounting,
            fsl_replay::outcome::accounting::AccountingError,
        >,
        /// Original request admission failure.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// A provider returned a shared proof before the trust policy's owning phase.
    #[error("hybrid trust certification encountered a prematurely shared proof")]
    HybridCertificationPhase(fsl_replay::HybridSettlement),
    /// A protocol proof was shared before unchecked-premise certification was applied.
    #[error("protocol premise certification encountered a prematurely shared proof")]
    ProtocolCertificationPhase(ModelCheckRecord<ProtocolTransition>),
    /// The actual owner denied certification-policy retention; all original records remain in request order.
    #[error("certification policy source retention refused: {failure:?}")]
    CertificationRetention {
        /// Original records, including the denied record's original terminal allocation.
        records: Vec<AnalyzeRecord>,
        /// The originating request's actual admission refusal.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// The original typed refusal of a request-funded protocol witness comparison.
    #[error(transparent)]
    ProtocolComparison(fsl_replay::ReplayRefusal),
    /// The request owner refused sharing a proof stop; the complete original report remains owned here.
    #[error("task-product stop retention refused: {failure:?}")]
    TaskProofRetention {
        /// The original request admission failure.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
        /// The original report, including its proof and all native certificate metadata.
        report: Box<task_product_item::TaskProductReport>,
        /// The original native accounting established before retention was requested.
        accounting: Result<
            fsl_replay::outcome::accounting::ItemAccounting,
            fsl_replay::outcome::accounting::AccountingError,
        >,
    },
    /// The original typed source-key refusal and its checker-selected classification.
    #[error("zone certificate source key refused ({code:?}): {original:?}")]
    ZoneSourceKey {
        /// The original native key refusal; no data is replaced by rendered text.
        original: fsl_eval::simulation::model::ModelKeyError,
        /// The classification supplied by the original checker.
        code: fsl_foundation::Code,
    },
    /// The request could not retain a graph value for both native and terminal output.
    #[error("state graph value retention refused: {failure:?}")]
    GraphValueRetention {
        /// The original report in its original allocation, including evidence and native metadata.
        original: Box<GraphReport>,
        /// The originating request's actual admission refusal.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// The request could not retain a zone value for both native and terminal output.
    #[error("zone value retention refused: {failure:?}")]
    ZoneValueRetention {
        /// The original native record, restored before returning the failure.
        original: Box<ZoneCheckRecord>,
        /// The actual originating request admission refusal.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// An original provider settlement refusal retained without changing its native source.
    #[error(transparent)]
    ModelSettlement(fsl_replay::ModelCheckSettlementError),
    /// The request owner refused retaining an original core certificate rejection.
    #[error("certificate rejection retention refused: {failure:?}")]
    CertificateRetention {
        /// The original native rule and locus, moved from the shared provider refusal.
        rejection: fsl_replay::CertificateRejection,
        /// The real cumulative request-owner denial.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// The request owner refused retaining an original hybrid certificate rejection.
    #[error("hybrid certificate rejection retention refused: {failure:?}")]
    HybridCertificateRetention {
        /// The original native rule and pointer, moved from the provider refusal.
        rejection: fsl_replay::HybridCertificateRejection,
        /// The real cumulative request-owner denial.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// A request owner refused state-graph settlement; the original native instance survives.
    #[error("state-graph admission refused: {refusal}")]
    StateGraphAdmission {
        /// The untouched failing native instance.
        original: fsl_replay::StateGraphInstanceOutcome,
        /// The complete original provider refusal, including its retained native source.
        refusal: fsl_replay::ModelCheckSettlementError,
    },
    /// A request owner refused retaining the original graph stop.
    #[error("graph stop retention refused: {failure:?}")]
    GraphStopRetention {
        /// The untouched native stop, including its original cause and named limit.
        original: fsl_replay::RunEnd,
        /// The actual originating request admission refusal.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// The caller-supplied invocation reference has an empty label.
    #[error("the caller-selected invocation document reference is malformed")]
    InvocationInvalid,
    /// A selected item can emit function-target replay but the caller did not
    /// supply its exact invocation document identity (FSL FR-620).
    #[error("function-target replay requires the caller-selected invocation document")]
    InvocationRequired,
    /// A selected item can emit function-target replay but the caller did not
    /// supply its independent source observation identity (FSL FR-620).
    #[error("function-target replay requires the caller-selected source observation identity")]
    SourceObservationRequired,
    /// The caller-supplied source observation reference has an empty label.
    #[error("the caller-selected source observation identity is malformed")]
    SourceObservationInvalid,
    /// A selected native diagnostic route has no explicit request grant.
    #[error("request {request_index:?} requires diagnostics.load_buffering")]
    DiagnosticGrantRequired {
        /// The first applicable item in actual dispatch order.
        request_index: RequestIndex,
    },
    /// FR-1046 canonical receipt admission refused the selected document.
    #[error(transparent)]
    EffectDecision(Box<document::effect_decision::ReceiptRefusal>),
    /// A document reader or encoder failed before subject binding.
    #[error("the analyze document could not be admitted: {0}")]
    Document(AdmissionFailure),
    /// FR-120 did not admit the subject binding.
    #[error("the analyze subject binding did not admit: {0:?}")]
    Binding(AdmissionFailure),
    /// Source bytes named by the package were not provided.
    #[error("the analyze source provision did not admit: {0}")]
    Provision(ProvisionRefusal),
    /// The strict reader refused the package the run compiled: the reader's
    /// own code, cause and pointer, never an internal failure.
    #[error("the package the run compiled is not admitted: {}", .0.label())]
    Package(fsl_package::PackageAdmissionRefusal),
    /// The host refused memory the package reader had admitted; this says
    /// nothing about the package.
    #[error(
        "host allocation failed during {:?}: requested {} bytes after {} bytes were admitted",
        .0.stage,
        .0.requested,
        .0.consumed
    )]
    HostAllocationFailed(filament_contract_model::CheckedPackageHostAllocationFailed),
    /// The package the run analyzes, or a dependency an item is analyzed
    /// over, has no admitted emission, so the result's node ids cannot be
    /// held (FSL FR-621 "Node ids in an item"): the run ends before any item
    /// runs.
    #[error("the result's node ids cannot be held: {0:?}")]
    Emission(GraphUnavailable),
    /// FR-255 "Caller limits and item limits": the item at `position` states
    /// in its own members a limit the caller also set, so no run depends on
    /// which of the two bounds wins; the run ends before any item runs.
    #[error(
        "items[{position}] states a limit the caller also set with `--limit {}`; give it once",
        .setting.name()
    )]
    EngineConflict {
        /// The request position of the item.
        position: usize,
        /// The setting both the item and the caller state.
        setting: Setting,
    },
    /// FR-255-AC-49: the caller's bound is one no item budget can carry; the
    /// run ends before any item runs.
    #[error("`--limit {}` must be from 1 to 9007199254740991", .setting.name())]
    CallerBound {
        /// The setting the caller set.
        setting: Setting,
        /// Why no budget carries it.
        refusal: fsl_replay::BudgetRefusal,
    },
}

/// Whether an admitted claim emits a function-target replay request.
/// `family` is the selected claim's declaration family, checked independently
/// of its caller-supplied routing disposition.
#[implements("FR-620-AC-17")]
#[implements("FR-620-AC-22")]
#[implements("FR-507-AC-1")]
pub fn claim_requires_function_invocation(
    model: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    binding: &SubjectBinding<'_>,
    item: &request::ClaimItem,
    family: Option<fsl_semantics::check::DeclarationFamily>,
) -> bool {
    let can_emit_function_target = (item.kind == Capability::FiniteReplay
        && family == Some(fsl_semantics::check::DeclarationFamily::Protocol))
        || (matches!(
            item.kind,
            Capability::TemporalSatisfaction | Capability::GlobalConformance
        ) && matches!(
            item.form.as_ref(),
            Some(request::ItemForm::Temporal(form))
                if form.protocol.is_some() && matches!(
                    form.item_kind,
                    fsl_route::request::ItemKind::DeadlockFreedom
                        | fsl_route::request::ItemKind::TimeLockFreedom
                        | fsl_route::request::ItemKind::RaceFreedom
                        | fsl_route::request::ItemKind::LoopInvariant
                        | fsl_route::request::ItemKind::LoopTermination
                )
        ));
    can_emit_function_target && !protocol_item::uses_model_subject_replay(model, binding, item)
}

/// The declaration family of a source-route claim item, using the same family
/// mapping as item settlement.
#[must_use]
#[implements("FR-507-AC-1")]
pub fn claim_item_family(
    package: &fsl_package::CheckedPackage,
    item: &request::ClaimItem,
) -> Option<fsl_semantics::check::DeclarationFamily> {
    let item_kind = match item.form.as_ref() {
        Some(request::ItemForm::Temporal(temporal)) => temporal.item_kind,
        _ => fsl_route::request::ItemKind::Formula,
    };
    crate::claim_family::claim_family(package, item_kind, &item.claim)
}

/// The deadline stated by the frontend, which owns its timer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeadlineSupply {
    /// No wall-clock deadline was requested.
    Unbounded,
    /// The frontend cancels the shared handle when these milliseconds elapse.
    Milliseconds(u64),
}

/// One replayed counterexample, associated with its original request item.
#[derive(Debug)]
pub struct ItemCounterexample {
    /// The item's request index.
    pub request_index: RequestIndex,
    /// The engine whose candidate was reproduced.
    pub backend: BackendId,
    /// The reproduced counterexample payload.
    pub counterexample: Counterexample,
    /// The counterexample in FR-286's wire spelling, written where the
    /// run's package is at hand.
    pub wire: Result<serde_json::Value, CounterexampleWireError>,
}

/// Two counterexamples are equal when they name the same item and engine and
/// spell the same wire (FR-286), the surface a comparison reads.
impl PartialEq for ItemCounterexample {
    fn eq(&self, other: &Self) -> bool {
        self.request_index == other.request_index
            && self.backend == other.backend
            && self.wire == other.wire
    }
}

/// The reproduced counterexample of a `refuted` item, one variant per kind
/// the in-process engines produce.
#[derive(Debug)]
pub enum Counterexample {
    /// A hyperproperty's reproduced tuple of model behaviours.
    Hyper(Box<fsl_replay::HyperCounterexample>),
    /// EN-1 and EN-6's temporal counterexample over a model subject, with
    /// the object its `over` parameter is bound to when the run named one.
    Temporal {
        /// The counterexample.
        counterexample: Box<TemporalCounterexample>,
        /// The object the clause's `over` parameter is bound to.
        over: Option<ObjectReference>,
    },
    /// EN-1's temporal counterexample over a protocol subject.
    Protocol {
        /// The counterexample.
        counterexample: Box<TemporalCounterexample<ProtocolTransition>>,
        /// The subject it was found over.
        subject: Box<fsl_replay::outcome::ProtocolWire>,
    },
    /// EN-5's replayed probabilistic witness.
    Probabilistic(Box<fsl_replay::ReproducedProbabilityWitness>),
    /// The value-validity arm's, or an external provider's, violating
    /// assignment.
    Assignments(Box<value_check::ValueCounterexample>),
    /// The operation-contract arm's counterexample.
    Contract(Box<fsl_replay::contract_check::ContractCounterexample>),
    /// A state-graph item's settled instance (FR-628): the record, its
    /// FSpec FR-393 refuting evidence when refuted and its witnesses when
    /// proved by one.
    StateGraph(Box<GraphReport>),
    /// A global-conformance recording prefix, already replayed in process.
    GlobalConformance(Box<serde_json::Value>),
    /// An EN-7 closed-form miss in FSpec FR-419's `schedulability-miss`
    /// spelling, typed and not replayed.
    ScheduleMiss(Box<serde_json::Value>),
    /// A composition's declared interface mismatch (FSpec FR-331), recomputed
    /// from the checked declaration, so it has no replay.
    InterfaceMismatch(Box<fsl_replay::planner::InterfaceMismatch>),
    /// A hybrid provider's trace, reproduced by exact replay (FR-450).
    Hybrid(Box<fsl_replay::HybridCounterexample>),
    /// A task-product model trace accepted by FR-237 and spelled by FR-364.
    TaskProduct(Box<serde_json::Value>),
    /// FR-898's reproduced trace tuple and joint position.
    FiniteHyper(Box<serde_json::Value>),
    /// The complete native refutation of a realizability or projection item.
    ProtocolAnalysis(Box<fsl_replay::protocol_analysis::ProtocolAnalysisCounterexample>),
}

/// What a state-graph engine run reports for one item (FR-628): the record of
/// the instance that decides it and the spelling of its evidence.
#[derive(Debug)]
pub struct GraphReport {
    /// Backend fields prepared while their original runtime was available.
    pub backend_instance: Option<fsl_replay::ReferenceOutput>,
    /// Backend spelling of a refuting graph evidence arm.
    pub backend_counterexample: Option<fsl_replay::ReferenceOutput>,
    /// Backend spelling of the graph's witness evidence.
    pub backend_evidence: Option<fsl_replay::ReferenceOutput>,
    /// The decisive instance's FR-169 record.
    pub record: fsl_replay::StateGraphRecord,
    /// The selected claim binding, including for a non-proved record without
    /// evidence.
    pub instance: Option<fsl_replay::StateGraphInstance>,
    /// The explored graph's counts (FR-621 `exploration`).
    pub exploration: fsl_replay::RunStats,
    /// A refuted record's evidence in FSpec FR-393's spelling.
    pub counterexample: Option<serde_json::Value>,
    /// A proved record's witnesses in FSpec FR-393's spelling, with the
    /// sampled ones.
    pub evidence: Option<serde_json::Value>,
    /// The accepted timed state-graph certificate's FR-712 document.
    pub certificate_document: Option<serde_json::Value>,
    /// The checker that accepted a timed state-graph proof.
    pub checker: Option<fsl_replay::CertificateChecker>,
}

/// A reproduced counterexample with its FR-286 spelling, written where the
/// engine's subject was at hand.
#[derive(Debug)]
pub struct Spelled<T> {
    /// The reproduced counterexample.
    pub found: Box<T>,
    /// Its wire spelling.
    pub wire: Result<serde_json::Value, CounterexampleWireError>,
}

impl<T> std::ops::Deref for Spelled<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.found
    }
}

impl AnalyzeRefusal {
    /// The FR-286 `analyze` document of a whole-request refusal: the
    /// admission failure's category, one diagnostic with its catalog code and
    /// cause, and no item, with the empty `aggregate` and `registry` FR-621
    /// requires of every `analyze` document.
    pub fn document(&self) -> OutcomeDocument {
        self.document_for(Operation::Analyze)
    }

    /// The typed whole-request refusal for the selected lifecycle operation.
    /// Prove shares the analyze preflight causes but writes its own operation
    /// identity and required empty aggregate/registry members.
    #[implements("FSpec-FR-833-AC-20")]
    #[implements("FR-286-AC-43")]
    pub fn document_for(&self, operation: Operation) -> OutcomeDocument {
        self.refusal_document(operation)
            .with_empty_lifecycle_members()
    }

    #[implements("FR-110-AC-16")]
    #[implements("FSpec-FR-520-AC-11")]
    #[implements("FSpec-FR-331-AC-87")]
    fn refusal_document(&self, operation: Operation) -> OutcomeDocument {
        match self {
            Self::ProtocolComparison(refusal) => {
                let native = OutcomeDocument::from_replay_refusal(refusal);
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), native.category())
                    .with_diagnostics(native.diagnostics().to_vec())
            }
            Self::ProviderOutputAdmission(failure) => {
                output_retention_document(operation, failure, self.to_string())
            }
            Self::HybridCertificateRetention { failure, .. } => {
                let (code, cause) = fsl_replay::output_admission_catalog(failure);
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        Some(cause),
                        code.as_str(),
                        None,
                        self.to_string(),
                    )
                    .with_output_admission_details(failure)])
            }
            Self::HybridCertificationPhase(_)
            | Self::ProtocolCertificationPhase(_)
            | Self::FiniteReplaySourcePhase(_) => {
                let code = fsl_foundation::Code::RuntimeInvariant;
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        Some("established-invariant-broken"),
                        code.as_str(),
                        None,
                        self.to_string(),
                    )])
            }
            Self::ModelMetadataRetention { failure, .. }
            | Self::ProtocolMetadataRetention { failure, .. }
            | Self::FiniteReplayRetention { failure, .. }
            | Self::ClosedFormRetention { failure, .. }
            | Self::CertificationRetention { failure, .. }
            | Self::TaskProofRetention { failure, .. }
            | Self::CertificateRetention { failure, .. }
            | Self::GraphStopRetention { failure, .. }
            | Self::ZoneValueRetention { failure, .. }
            | Self::GraphValueRetention { failure, .. } => {
                let (code, cause) = fsl_replay::output_admission_catalog(failure);
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        Some(cause),
                        code.as_str(),
                        None,
                        self.to_string(),
                    )])
            }
            Self::ReplayMaterialization(error) => match error {
                fsl_replay::ReplayRefusal::OutputAdmission(failure) => {
                    output_retention_document(operation, failure, error.to_string())
                }
                fsl_replay::ReplayRefusal::ReplayMaterializationHostAllocationFailed {
                    requested,
                } => OutcomeDocument::native_allocation(operation, *requested, None),
                original => OutcomeDocument::new(
                    operation,
                    Some(OutcomeStage::S6c),
                    original.code().category(),
                )
                .with_diagnostics(vec![OutcomeDiagnostic::new(
                    original.cause(),
                    original.code().as_str(),
                    None,
                    original.to_string(),
                )]),
            },
            Self::HyperTerminalRetention(error) => match error {
                fsl_replay::HyperTerminalRetentionError::OutputAdmission { failure, .. } => output_retention_document(operation, failure, self.to_string()),
                fsl_replay::HyperTerminalRetentionError::Terminal { .. } => retention_invariant_document(operation, self.to_string()),
            },
            Self::ModelTerminalRetention(error) => match error {
                fsl_replay::ModelCheckTerminalRetentionError::OutputAdmission {
                    failure, ..
                } => output_retention_document(operation, failure, self.to_string()),
                fsl_replay::ModelCheckTerminalRetentionError::Terminal { .. } => {
                    retention_invariant_document(operation, self.to_string())
                }
            },
            Self::ProtocolTerminalRetention(error) => match error {
                fsl_replay::ModelCheckTerminalRetentionError::OutputAdmission {
                    failure, ..
                } => output_retention_document(operation, failure, self.to_string()),
                fsl_replay::ModelCheckTerminalRetentionError::Terminal { .. } => {
                    retention_invariant_document(operation, self.to_string())
                }
            },
            Self::StateGraphAdmission { refusal, .. } | Self::ModelSettlement(refusal) => {
                match refusal {
                    fsl_replay::ModelCheckSettlementError::ReplayMaterialization(original) => {
                        match original {
                            fsl_replay::ReplayRefusal::OutputAdmission(failure) => output_retention_document(operation, failure, original.to_string()),
                            fsl_replay::ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested } => OutcomeDocument::native_allocation(operation, *requested, None),
                            original => OutcomeDocument::new(operation, Some(OutcomeStage::S6c), original.code().category()).with_diagnostics(vec![OutcomeDiagnostic::new(original.cause(), original.code().as_str(), None, original.to_string())]),
                        }
                    }
                    fsl_replay::ModelCheckSettlementError::OutputAdmission { failure, .. }
                    | fsl_replay::ModelCheckSettlementError::RunEndAdmission { failure }
                    | fsl_replay::ModelCheckSettlementError::ReplayRetention { failure, .. } => {
                        let (code, cause) = fsl_replay::output_admission_catalog(failure);
                        OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                            .with_diagnostics(vec![OutcomeDiagnostic::new(
                                Some(cause),
                                code.as_str(),
                                None,
                                self.to_string(),
                            )])
                    }
                    fsl_replay::ModelCheckSettlementError::NativeConstruction(stop) => {
                        let catalog = if stop.allocation_requested.is_some() {
                            fsl_foundation::diagnostic::ALLOCATION_FAILED
                        } else {
                            stop.cause
                        };
                        let category = fsl_foundation::Code::from_code(catalog.code())
                            .map_or(Category::InternalFailure, |code| code.category());
                        OutcomeDocument::new(operation, Some(OutcomeStage::S6c), category)
                            .with_diagnostics(vec![OutcomeDiagnostic::new(
                                Some(catalog.cause()),
                                catalog.code(),
                                None,
                                self.to_string(),
                            )])
                    }
                }
            }
            Self::ZoneSourceKey { original, code } => {
                use filament_semantic_value::{
                    model_transition::TransitionCause, semantic_node::IdentityRefusal,
                };
                use fsl_eval::simulation::model::ModelKeyError;
                use fsl_semantics::model::object_environment::ReferenceOriginProjectionError;
                let requested = match original {
                    ModelKeyError::Encoding(
                        fsl_eval::simulation::EncodingRefusal::Allocation { requested },
                    )
                    | ModelKeyError::Origins(ReferenceOriginProjectionError::Allocation {
                        requested,
                    })
                    | ModelKeyError::TransitionIdentity(IdentityRefusal::Allocation {
                        requested,
                    }) => Some(*requested),
                    ModelKeyError::Transition(original) => match original.cause() {
                        TransitionCause::Allocation { requested } => Some(*requested),
                        TransitionCause::NotCanonicalJson
                        | TransitionCause::NullReceiver
                        | TransitionCause::InputBytes { .. } => None,
                    },
                    ModelKeyError::Denied
                    | ModelKeyError::SizeOverflow
                    | ModelKeyError::Cancelled(_)
                    | ModelKeyError::Unsupported(_)
                    | ModelKeyError::Encoding(_)
                    | ModelKeyError::Origins(_)
                    | ModelKeyError::TransitionIdentity(_) => None,
                };
                if let Some(requested) = requested {
                    return OutcomeDocument::native_allocation(operation, requested, None);
                }
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        None::<&str>,
                        code.as_str(),
                        None,
                        self.to_string(),
                    )])
            }
            Self::EffectDecision(refusal) => {
                OutcomeDocument::new(operation, None, Category::Refusal)
                    .with_diagnostics(vec![refusal.diagnostic()])
            }
            Self::Document(failure) => {
                // A reader/encoder stop is a native command outcome, not an
                // O-17 evaluation refusal record. In particular allocation
                // failure is incomplete (22), even though category_of files
                // resource_exhausted refusal records under Refusal (20).
                let category = match failure {
                    AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
                        fsl_foundation::Code::from_code(record.catalog.code())
                            .map_or(Category::InternalFailure, |code| code.category())
                    }
                    AdmissionFailure::Fault(fault) => fault.category(),
                };
                let document = refusal_document(operation, failure, failure.to_string());
                OutcomeDocument::new(operation, None, category)
                    .with_diagnostics(document.diagnostics().to_vec())
            }
            Self::Binding(failure) => refusal_document(operation, failure, failure.to_string())
                .with_last_stage(Some(OutcomeStage::S4)),
            Self::Package(refusal) => {
                let mut diagnostic = OutcomeDiagnostic::new(
                    if refusal.code == fsl_foundation::Code::MissingImport {
                        Some(refusal.catalog_cause())
                    } else {
                        refusal.reader_cause()
                    },
                    refusal.code.as_str(),
                    None,
                    self.to_string(),
                )
                .with_selection(
                    (refusal.code == fsl_foundation::Code::MissingImport)
                        .then_some(fsl_replay::outcome::hint::MissingSelection::PackageReference),
                );
                if let Some(pointer) = &refusal.pointer {
                    diagnostic = diagnostic.with_details(Some(serde_json::Map::from_iter([(
                        "path".to_owned(),
                        serde_json::Value::String(pointer.clone()),
                    )])));
                }
                OutcomeDocument::new(operation, Some(OutcomeStage::S4), refusal.code.category())
                    .with_diagnostics(vec![diagnostic])
            }
            Self::HostAllocationFailed(_failure) => {
                OutcomeDocument::new(operation, Some(OutcomeStage::S4), Category::InternalFailure)
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        None,
                        fsl_foundation::Code::RuntimeInvariant.as_str(),
                        None,
                        self.to_string(),
                    )])
            }
            Self::Emission(cause) => {
                let code = cause.code();
                OutcomeDocument::new(operation, None, code.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(None, code.as_str(), None, self.to_string()),
                ])
            }
            Self::DiagnosticGrantRequired { .. }
            | Self::EngineConflict { .. }
            | Self::CallerBound { .. }
            | Self::InvocationInvalid
            | Self::InvocationRequired
            | Self::SourceObservationInvalid
            | Self::SourceObservationRequired => OutcomeDocument::new(
                operation,
                None,
                fsl_foundation::Code::InvalidRequest.category(),
            )
            .with_diagnostics(vec![OutcomeDiagnostic::new(
                None,
                fsl_foundation::Code::InvalidRequest.as_str(),
                None,
                self.to_string(),
            )]),
            Self::Provision(refusal) => {
                let catalog = refusal.catalog_code();
                let category = exit_category_of(&catalog).unwrap_or(Category::Refusal);
                OutcomeDocument::new(operation, Some(OutcomeStage::S4), category).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        Some(catalog.cause()),
                        catalog.code(),
                        None,
                        refusal.to_string(),
                    )
                    .with_selection(
                        (catalog == CatalogCode::new("missing_import", "missing-selection"))
                            .then_some(fsl_replay::outcome::hint::MissingSelection::Source),
                    )],
                )
            }
        }
    }
}

/// The FR-286 document of an `operation` refused by an admission `failure`:
/// the failure's category and one diagnostic with its catalog code and cause.
pub(crate) fn refusal_document(
    operation: Operation,
    failure: &AdmissionFailure,
    message: String,
) -> OutcomeDocument {
    let (catalog, category, details) = match failure {
        AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
            let details = (!record.fields.is_empty()).then(|| {
                record
                    .fields
                    .iter()
                    .map(|(name, value)| ((*name).to_owned(), serde_json::json!(value)))
                    .collect()
            });
            (
                record.catalog,
                exit_category_of(&record.catalog).unwrap_or(Category::Refusal),
                details,
            )
        }
        AdmissionFailure::Fault(fault) => (fault.catalog_code(), fault.category(), None),
    };
    OutcomeDocument::new(operation, None, category).with_diagnostics(vec![OutcomeDiagnostic::new(
        Some(catalog.cause()),
        catalog.code(),
        None,
        message,
    )
    .with_details(details)])
}

impl AnalyzeOutcome {
    /// The FR-286 `analyze` document of these records: one item per record in
    /// request order (FR-286-AC-3), a `refuted` item carrying its one
    /// counterexample.
    ///
    /// # Errors
    ///
    /// [`OutcomeItemError`] for a `refuted` record without its counterexample
    /// or whose counterexample has no wire spelling.
    #[implements("FR-621-AC-42")]
    pub fn document(&mut self) -> Result<OutcomeDocument, OutcomeItemError> {
        let mut output_admission = self.output_admission.borrow_mut();
        let conformance = std::mem::take(&mut self.protocol_conformance);
        analyze_document_routed_with_conformance(
            &mut self.records,
            &self.counterexamples,
            &std::collections::BTreeMap::new(),
            conformance,
            &self.shared_recording_outputs,
            &self.item_diagnostics,
            &mut output_admission,
        )
        .map(|document| {
            document.with_diagnostics(self.diagnostics.iter().map(|(_, d)| d.clone()).collect())
        })
    }
}

/// The FR-286 `analyze` document of `records`, one item per record in
/// request order, each `refuted` item carrying its counterexample from
/// `counterexamples`. Its category is the most severe item's (ADR-029 CB-4).
/// `provider::run`'s results build the same document through this function,
/// so the two serialize to equal bytes (FR-286-AC-14).
///
/// # Errors
///
/// [`OutcomeItemError::MissingCounterexample`] for a `refuted` record with
/// none in `counterexamples`, and [`OutcomeItemError::Unspelled`] for one
/// whose counterexample has no wire spelling.
pub fn analyze_document(
    records: &mut [TerminalRecord],
    counterexamples: &[ItemCounterexample],
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<OutcomeDocument, OutcomeItemError> {
    analyze_document_routed(
        records,
        counterexamples,
        &std::collections::BTreeMap::new(),
        output_admission,
    )
}

/// How negotiation routed one item, which FR-621 "Last stage" reads: an
/// item with no route settled before negotiation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ItemRoute {
    /// Negotiated to an FSL in-process engine (EN-1 to EN-7, the zone
    /// search), which settles it at `S6c`.
    InProcess,
    /// Settled at negotiation, `S6b`: negotiated to a registered provider
    /// outside FSL, or settled by its negotiation's own disposition.
    Negotiated,
}

/// [`analyze_document`] with each negotiated item's [`ItemRoute`] by
/// request index, so the document's `last_stage` (FR-621 "Last stage")
/// reads where each item was settled.
///
/// # Errors
///
/// As [`analyze_document`].
pub fn analyze_document_routed(
    records: &mut [TerminalRecord],
    counterexamples: &[ItemCounterexample],
    routes: &std::collections::BTreeMap<RequestIndex, ItemRoute>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<OutcomeDocument, OutcomeItemError> {
    analyze_document_routed_with_conformance(
        records,
        counterexamples,
        routes,
        std::collections::BTreeMap::new(),
        &std::collections::BTreeMap::new(),
        &std::collections::BTreeMap::new(),
        output_admission,
    )
}

#[implements("FR-621-AC-42")]
fn analyze_document_routed_with_conformance(
    records: &mut [TerminalRecord],
    counterexamples: &[ItemCounterexample],
    routes: &std::collections::BTreeMap<RequestIndex, ItemRoute>,
    mut conformance: std::collections::BTreeMap<
        RequestIndex,
        fsl_replay::outcome::ProtocolConformanceOutput,
    >,
    shared_recording_outputs: &std::collections::BTreeMap<
        RequestIndex,
        fsl_replay::outcome::SharedRecordingOutput,
    >,
    item_diagnostics: &std::collections::BTreeMap<RequestIndex, Vec<OutcomeDiagnostic>>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<OutcomeDocument, OutcomeItemError> {
    let items = records
        .iter_mut()
        .map(|record| {
            let item = analyze_item(record, counterexamples, output_admission)?;
            let item = match (
                shared_recording_outputs.get(&record.request_index()),
                conformance.remove(&record.request_index()),
            ) {
                (Some(output), _) => item.with_shared_recording_output(output.clone()),
                (None, Some(output)) => item.with_protocol_conformance(output),
                (None, None) => item,
            };
            Ok::<_, OutcomeItemError>(
                item.with_outcome_diagnostics(
                    item_diagnostics
                        .get(&record.request_index())
                        .cloned()
                        .unwrap_or_default(),
                ),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    // FR-286: a cancelled request names no stage.
    let cancelled = records.iter().any(|record| {
        matches!(
            record.value().incomplete_cause(),
            Some(IncompleteCause::Cancelled { .. })
        )
    });
    let stage = records
        .iter()
        .map(|record| {
            item_stage(
                record,
                counterexamples,
                routes.get(&record.request_index()).copied(),
            )
        })
        .max_by_key(|stage| stage_rank(*stage))
        .unwrap_or(OutcomeStage::S4);
    Ok(OutcomeDocument::settled(
        Operation::Analyze,
        (!cancelled).then_some(stage),
        items,
    ))
}

fn stage_rank(stage: OutcomeStage) -> u8 {
    match stage {
        OutcomeStage::S4 => 4,
        OutcomeStage::S6b => 6,
        OutcomeStage::S6c => 7,
        OutcomeStage::S7 => 8,
        _ => 9,
    }
}

/// FR-621 "Last stage": the stage that settled `record`, negotiated by
/// `route` (none when it settled before negotiation); the document takes the
/// greatest of `S4` and its items'.
fn item_stage(
    record: &TerminalRecord,
    counterexamples: &[ItemCounterexample],
    route: Option<ItemRoute>,
) -> OutcomeStage {
    // Replayed counterexamples reach S8; state graphs, schedule misses and
    // acting-instance projection decisions are direct typed witnesses at S7.
    if let Some(found) = counterexamples
        .iter()
        .find(|found| found.request_index == record.request_index())
    {
        let typed_witness = match &found.counterexample {
            Counterexample::StateGraph(_)
            | Counterexample::ScheduleMiss(_)
            | Counterexample::InterfaceMismatch(_) => true,
            Counterexample::ProtocolAnalysis(found) => {
                matches!(found.as_ref(), fsl_replay::protocol_analysis::ProtocolAnalysisCounterexample::Projection(found)
                    if matches!(found.decision, fsl_replay::protocol_analysis::ProjectionDecision::ActingInstance { .. }))
            }
            Counterexample::Hyper(_)
            | Counterexample::Temporal { .. }
            | Counterexample::Protocol { .. }
            | Counterexample::Probabilistic(_)
            | Counterexample::Assignments(_)
            | Counterexample::Contract(_)
            | Counterexample::GlobalConformance(_)
            | Counterexample::Hybrid(_)
            | Counterexample::TaskProduct(_)
            | Counterexample::FiniteHyper(_) => false,
        };
        return if typed_witness {
            OutcomeStage::S7
        } else {
            OutcomeStage::S8
        };
    }
    match route {
        // Negotiated to an outside provider, or settled by a disposition of
        // its negotiation (FSpec FR-331 `settled_by` `disposition`).
        Some(ItemRoute::Negotiated) => OutcomeStage::S6b,
        Some(ItemRoute::InProcess) if record.settled_by_disposition() => OutcomeStage::S6b,
        Some(ItemRoute::InProcess) => OutcomeStage::S6c,
        // A disposition before negotiation: an unknown claim, an
        // unregistered backend, a malformed member.
        None if record.settled_by_disposition() => OutcomeStage::S4,
        None => OutcomeStage::S6c,
    }
}

/// The FR-286 item of `record`, with its counterexample from
/// `counterexamples` when it is `refuted`: the one item `analyze` and
/// `prove` both write. A claim evaluation undefined at a state keeps its
/// `undefined-evaluation` cause beside the counterexample.
///
/// # Errors
///
/// As [`analyze_document`].
#[implements("FR-621-AC-24", "FR-628-AC-4")]
pub fn analyze_item(
    record: &mut TerminalRecord,
    counterexamples: &[ItemCounterexample],
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<OutcomeItem, OutcomeItemError> {
    let found = counterexamples
        .iter()
        .find(|found| found.request_index == record.request_index());
    if let Some(Counterexample::StateGraph(graph)) = found.map(|found| &found.counterexample) {
        let item = OutcomeItem::from_state_graph_using(record, &graph.record, output_admission)?;
        return Ok(
            if graph.backend_instance.is_some()
                || graph.backend_counterexample.is_some()
                || graph.backend_evidence.is_some()
            {
                item.with_backend_graph_output(
                    graph.backend_instance.clone(),
                    graph.backend_counterexample.clone(),
                    graph.backend_evidence.clone(),
                )
                .with_graph_certificate_document(graph.certificate_document.clone())
            } else {
                item.with_state_graph_instance(graph.instance.clone())
                    .with_graph_evidence(graph.counterexample.clone(), graph.evidence.clone())
                    .with_graph_certificate_document(graph.certificate_document.clone())
            },
        );
    }
    if let Some(found) = found {
        if let Counterexample::ProtocolAnalysis(native) = &found.counterexample {
            if record.backend() != Some(&found.backend)
                || record.protocol_analysis_key() != Some(native.key())
            {
                return Err(OutcomeItemError::CounterexampleAssociation);
            }
            let Some(root) = record.protocol_analysis_root() else {
                return Err(OutcomeItemError::CounterexampleAssociation);
            };
            if !fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
                root,
                &native.separating_witness().value_path,
                output_admission,
            )
            .map_err(OutcomeItemError::PathComparison)?
            {
                return Err(OutcomeItemError::CounterexampleAssociation);
            }
            if found.wire.as_ref().map_err(Clone::clone)? != &native.to_wire()? {
                return Err(OutcomeItemError::CounterexampleBodyMismatch);
            }
        }
    }
    let wire = found.map(|found| found.wire.clone()).transpose()?;
    let undefined = found.and_then(|found| found.counterexample.undefined_cause());
    OutcomeItem::from_analyze_using(record, wire, undefined, output_admission)
}

impl Engines {
    /// The layer-A engines `analyze` has an item adapter for: EN-1, EN-4,
    /// EN-5, EN-6, the value-validity and operation-contract arms, and the
    /// protocol analysis engine.
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse an engine's own
    /// manifest.
    pub fn fsl() -> Result<Self, RegistrationRefusal> {
        Ok(Self {
            options: ProviderOptions::default(),
            engines: vec![
                Engine::model_check()?,
                Engine::statistical()?,
                Engine::exact_probabilistic()?,
                Engine::zone_check()?,
                Engine::value_check()?,
                Engine::contract_check()?,
                Engine::protocol_analysis()?,
                Engine::schedulability()?,
            ],
        })
    }

    /// [`Engines::fsl`] with the reference hybrid provider added (FR-1019).
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse an engine's own
    /// manifest.
    pub fn fsl_with_reference_hybrid() -> Result<Self, RegistrationRefusal> {
        let mut engines = Self::fsl()?;
        engines.engines.push(Engine::hybrid_reference()?);
        Ok(engines)
    }

    /// [`Engines::fsl`] with the value checker and reference hybrid solver
    /// composed as one linked backend. The default engine set and
    /// [`Self::fsl_with_reference_hybrid`] keep their separate registrations.
    ///
    /// # Errors
    ///
    /// Only if the registry's admission rules refuse the combined descriptor.
    #[implements("FR-075-AC-1", "FR-075-AC-19")]
    pub fn fsl_with_combined_value_hybrid_reference() -> Result<Self, RegistrationRefusal> {
        let mut engines = Self::fsl()?;
        engines
            .engines
            .retain(|engine| engine.id().as_str() != value_check::manifest::BACKEND_ID);
        engines
            .engines
            .push(Engine::combined_value_hybrid_reference()?);
        Ok(engines)
    }

    /// These engines under the run's provider `options` (FR-964): the
    /// FSpec FR-462 limits every provider request of the run carries. A
    /// provider-routing entry sets them once for the run; no engine holds
    /// one of its own.
    #[must_use]
    pub fn under(mut self, options: ProviderOptions) -> Self {
        self.options = options;
        self
    }

    /// The registry snapshot a process request carries (FSpec FR-331): the
    /// FR-331 descriptor of every registered engine, ordered by backend.
    pub(crate) fn manifest_wire(&self) -> Vec<serde_json::Value> {
        let mut snapshot: Vec<_> = self
            .engines
            .iter()
            .map(|engine| (engine.descriptor.id().as_str(), engine))
            .collect();
        snapshot.sort_by_key(|(id, _)| *id);
        snapshot
            .into_iter()
            .map(|(_, engine)| hybrid_process::descriptor_wire(&engine.descriptor, &engine.tool))
            .collect()
    }

    /// The run's provider options.
    pub fn options(&self) -> &ProviderOptions {
        &self.options
    }

    /// The exact provider descriptors owned by these linked engines.
    ///
    /// The returned descriptors are borrowed from their engine instances;
    /// callers cannot substitute a capability-only registration.
    pub fn registrations(&self) -> impl ExactSizeIterator<Item = &BackendDescriptor> {
        self.engines.iter().map(|engine| &engine.descriptor)
    }

    /// Each registered descriptor with its FSpec FR-331 tool record.
    pub fn tools(&self) -> impl ExactSizeIterator<Item = (&BackendDescriptor, &BackendTool)> {
        self.engines
            .iter()
            .map(|engine| (&engine.descriptor, &engine.tool))
    }

    /// Add `engine`.
    ///
    /// # Errors
    ///
    /// [`DuplicateEngine`] when the set holds an engine of that `BackendId`;
    /// the set is unchanged.
    pub fn with(&mut self, engine: Engine) -> Result<(), DuplicateEngine> {
        if self.get(engine.id()).is_some() {
            return Err(DuplicateEngine {
                backend: engine.id().clone(),
            });
        }
        self.engines.push(engine);
        Ok(())
    }

    /// Ask the first registered in-process hybrid engine to validate one
    /// FR-819 plan candidate. Engines that only support ordinary hybrid
    /// claims are skipped until they implement the plan request.
    #[implements("FR-1021-AC-3")]
    pub fn solve_hybrid_plan(
        &self,
        request: &fsl_replay::HybridPlanSolveRequest<'_>,
        cancel: &Cancel,
    ) -> Option<fsl_replay::HybridPlanAnswer> {
        self.engines
            .iter()
            .find_map(|engine| engine.hybrid_provider())
            .map(|provider| provider.solve_plan(request, cancel))
    }

    pub(crate) fn get(&self, backend: &BackendId) -> Option<&Engine> {
        self.engines.iter().find(|engine| engine.id() == backend)
    }

    /// Whether any registered engine is a candidate for a hybrid item
    /// (FR-075): it advertises `temporal-satisfaction` and its `dynamics`
    /// holds `hybrid`. FR-750 reserves `HybridProviderAbsent` for the case
    /// where none is.
    fn has_hybrid_candidate(&self) -> bool {
        self.engines.iter().any(|engine| {
            engine
                .descriptor()
                .dynamics()
                .is_some_and(|kinds| kinds.contains(&fsl_route::DynamicsKind::Hybrid))
                && engine
                    .descriptor()
                    .advertises()
                    .any(|(kind, _)| kind == Capability::TemporalSatisfaction)
        })
    }
}

/// What a diagnostic's FR-272 payload names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Payload {
    /// The diagnostic carries no payload.
    None,
    /// The item's claim kind.
    Kind(Capability),
    /// A backend: the unknown candidate.
    Backend(BackendId),
    /// A `Supported` candidate whose manifest does not advertise the item's
    /// kind and mode.
    Inconsistent {
        /// The candidate.
        candidate: BackendId,
        /// The item's kind.
        kind: Capability,
        /// The item's mode.
        mode: Mode,
    },
    /// An unbounded extent (FSpec FR-272): the kind, the candidate and the
    /// modes its manifest advertises for that kind.
    Unbounded {
        /// The item's kind.
        kind: Capability,
        /// The engine that refused the unbounded extent.
        candidate: BackendId,
        /// The modes its manifest advertises for the kind.
        modes: Vec<Mode>,
    },
    /// The symbolic protocol capacities that need caller bindings.
    UnboundProtocolCapacities(Vec<fsl_eval::simulation::protocol::UnboundCapacity>),
    /// A finite trace population exceeds the bound declared by its hyper clause.
    FiniteHyperBound {
        /// The declared trace bound.
        bound: u64,
        /// The number of distinct traces supplied.
        found: usize,
    },
    /// A capability kind that does not apply to the checked claim family.
    Inapplicable {
        /// The request item's index.
        request_index: RequestIndex,
        /// The requested capability kind.
        capability: Capability,
        /// The claim's declaration family, absent for an unknown claim node.
        family: Option<DeclarationFamily>,
    },
    /// A published option whose value the provider refused (FSpec FR-779-AC-2):
    /// the item, the backend, the option and the value as the item wrote it.
    OptionValue {
        /// The request item's index.
        request_index: RequestIndex,
        /// The provider that refused the value.
        backend: BackendId,
        /// The option's name.
        option: String,
        /// The refused value.
        value: String,
    },
    /// A provider item whose checked package could not be emitted, so no
    /// request was sent (FSpec FR-331-AC-33): the kind and the backend.
    NotEmitted {
        /// The item's kind.
        kind: Capability,
        /// The provider the item was negotiated to.
        backend: BackendId,
    },
}

impl Payload {
    /// The payload as the FR-331 diagnostic `detail`, keyed by FR-272 payload
    /// names (`kind`, `candidate`, `modes`, `capacities`, `request_index`,
    /// `capability`, `family`).
    #[must_use]
    #[implements("FSpec-FR-785-AC-2")]
    pub fn detail(&self) -> serde_json::Map<String, serde_json::Value> {
        use serde_json::{json, Value};
        let entries: Vec<(&str, Value)> = match self {
            Self::None => Vec::new(),
            Self::Kind(kind) => vec![("kind", json!(kind.to_wire()))],
            Self::Backend(backend) => vec![("backend", json!(backend.as_str()))],
            Self::Inconsistent { candidate, .. } => {
                vec![("candidates", json!([candidate.as_str()]))]
            }
            Self::Unbounded {
                kind,
                candidate,
                modes,
            } => vec![
                ("kind", json!(kind.to_wire())),
                ("candidate", json!(candidate.as_str())),
                (
                    "modes",
                    Value::Array(modes.iter().map(|mode| json!(mode.to_wire())).collect()),
                ),
            ],
            Self::UnboundProtocolCapacities(capacities) => vec![(
                "capacities",
                Value::Array(
                    capacities
                        .iter()
                        .map(|capacity| {
                            json!({
                                "name": capacity.name,
                                "channels": capacity.channels,
                            })
                        })
                        .collect(),
                ),
            )],
            Self::OptionValue {
                request_index,
                backend,
                option,
                value,
            } => vec![
                ("request_index", json!(request_index.get())),
                ("backend", json!(backend.as_str())),
                ("option", json!(option)),
                ("value", json!(value)),
            ],
            Self::FiniteHyperBound { bound, found } => {
                vec![("bound", json!(bound)), ("found", json!(found))]
            }
            Self::NotEmitted { kind, backend } => vec![
                ("kind", json!(kind.to_wire())),
                ("backend", json!(backend.as_str())),
                ("reason", json!("package-not-emitted")),
            ],
            Self::Inapplicable {
                request_index,
                capability,
                family,
            } => {
                let mut entries = vec![
                    ("request_index", json!(request_index.get())),
                    ("capability", json!(capability.to_wire())),
                ];
                if let Some(family) = family {
                    entries.push(("family", json!(family_label(*family))));
                }
                entries
            }
        };
        entries
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value))
            .collect()
    }
}

/// The FR-290 declaration-family label.
const fn family_label(family: DeclarationFamily) -> &'static str {
    match family {
        DeclarationFamily::Value => "value",
        DeclarationFamily::StateModel => "state-model",
        DeclarationFamily::TemporalTrace => "temporal-trace",
        DeclarationFamily::RelationClaim => "relation-claim",
        DeclarationFamily::Protocol => "protocol",
        DeclarationFamily::Probabilistic => "probabilistic",
        DeclarationFamily::RealTime => "real-time",
    }
}

/// The FR-272 diagnostic of a record settled by a disposition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DispositionDiagnostic {
    /// The code and cause.
    pub code: CatalogCode,
    /// The payload.
    pub payload: Payload,
}

impl DispositionDiagnostic {
    /// A diagnostic with no payload.
    pub fn new(code: CatalogCode) -> Self {
        Self {
            code,
            payload: Payload::None,
        }
    }
}

/// A disposition other than `supported`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DispositionKind {
    /// `requires-bound`.
    RequiresBound,
    /// `unsupported`.
    Unsupported,
    /// `invalid-request`.
    InvalidRequest,
}

/// A record settled by a disposition (FSpec FR-331 `settled_by`
/// `disposition`): no result, the disposition and its diagnostic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Disposed {
    /// The disposition.
    pub kind: DispositionKind,
    /// The engine that refused the item, when one ran; none for an item that
    /// ran no engine.
    pub backend: Option<BackendId>,
    /// The disposition's diagnostic.
    pub diagnostic: Option<DispositionDiagnostic>,
}

/// What an engine reports for one item. Only the crate's item adapters
/// construct one, from the engine's own layer-6 settlement.
pub(crate) enum EngineReport {
    /// Actual route parameters captured before their original report is consumed.
    Accounted {
        original: Box<EngineReport>,
        accounting: Box<
            Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
    },
    /// Provenance admitted before a recording assessment's terminal result.
    RecordingIdentity {
        original: Box<EngineReport>,
        identity: fsl_replay::ConformanceRecordingIdentity,
    },
    /// One original native report with an exact consuming-use refusal.
    /// Only consuming_use constructs this, at most once per report.
    ConsumingUse {
        original: Box<EngineReport>,
        failure: Box<fsl_package::occurrence_source::UseSourceRefusal>,
        claim: OccurrenceKey,
    },
    /// EN-1's replay-gated hyperproperty settlement.
    Hyper(
        Box<fsl_replay::HyperRecord>,
        Option<fsl_replay::ReferenceOutput>,
    ),
    /// EN-1's record, settled by `settle_model_check`.
    Model(Box<ModelCheckRecord>),
    /// EN-1's record over an authored clause, with the object the clause's
    /// `over` parameter is bound to in its counterexample.
    Clause(
        Box<ModelCheckRecord>,
        Option<ObjectReference>,
        Option<fsl_replay::NonZeno>,
        Option<fsl_replay::ReferenceOutput>,
    ),
    /// EN-1's record over a refinement (FR-630), with the counterexample's
    /// per-position abstract images and FR-146 step records.
    Refinement(
        Box<ModelCheckRecord>,
        Option<serde_json::Value>,
        Option<fsl_replay::ReferenceOutput>,
        Option<fsl_replay::RetainedRefinementTraceSettlement>,
    ),
    /// EN-1's record over a protocol subject, settled by
    /// `settle_protocol_check`.
    Protocol(
        Box<ModelCheckRecord<ProtocolTransition>>,
        Option<Box<fsl_replay::outcome::ProtocolWire>>,
    ),
    /// EN-4's record, settled by FR-192's map.
    Statistical(Box<StatisticalRecord>, reference_output::StatisticalOutput),
    /// The value-validity arm's finding.
    Value(Box<value_check::ValueReport>),
    /// The operation-contract arm's finding.
    Contract(Box<contract_check::ContractReport>),
    /// An external provider's verdict, its counterexample replayed.
    Provider(Box<ProviderReport>),
    /// EN-1's state-graph record (FR-169) for the item's decisive instance.
    StateGraph(Box<GraphReport>),
    /// EN-6's record, settled by FR-235's map, or a timed refinement's by
    /// FR-144's rows over EN-6's causes.
    Zone(
        Box<ZoneCheckRecord>,
        Option<ObjectReference>,
        Option<fsl_replay::ReferenceOutput>,
    ),
    /// EN-5's report, settled by FR-203 and the exact certificate check.
    Exact(Box<exact::ExactReport>),
    /// EN-7's outcome, settled by FR-248's map once its evidence was
    /// recomputed.
    ClosedForm(Box<schedule_item::ClosedFormReport>),
    /// EN-6's bounded search over an FR-249 task-derived timed subject.
    TaskProduct(
        Box<task_product_item::TaskProductReport>,
        Option<TerminalValue>,
    ),
    /// The protocol analysis engine's report, settled by FR-573's map.
    ProtocolAnalysis(Box<crate::protocol_analysis::ProtocolAnalysisArtifact>),
    /// The protocol analysis engine's replay of a supplied finite trace.
    FiniteReplay(Box<crate::protocol_analysis::FiniteReplayReport>),
    /// FR-896's result with the typed FR-990 item output.
    GlobalConformance(Box<crate::protocol_analysis::conformance::ConformanceReport>),
    /// A hybrid provider's answer, settled by FR-250 and FR-450.
    Hybrid(Box<hybrid_item::HybridReport>),
    /// FR-898's finite trace-set verdict and reproduced tuple witness.
    FiniteHyper(Box<FiniteHyperReport>),
    /// The engine refused the item, and its settlement map gives the refusal
    /// no terminal record.
    Refused(Refusal),
}

/// A finite-hyperproperty result already checked against its request
/// population and checked body.
pub(crate) struct FiniteHyperReport {
    /// The evidence-backed terminal result.
    pub terminal: TerminalRecord,
    /// The FR-898 false-tuple witness, when refuted.
    pub counterexample: Option<serde_json::Value>,
}

impl EngineReport {
    /// Transform the retained report without dropping its original accounting.
    #[implements("FR-621-AC-37")]
    pub(crate) fn map_report(self, map: impl FnOnce(Self) -> Self) -> Self {
        match self {
            Self::Accounted {
                original,
                accounting,
            } => (*original).map_report(map).with_accounting(*accounting),
            report => map(report),
        }
    }

    /// Carry the shared accounting owner through the existing settlement path.
    #[implements("FR-621-AC-37")]
    pub(crate) fn with_accounting(
        self,
        accounting: Result<
            fsl_replay::outcome::accounting::ItemAccounting,
            fsl_replay::outcome::accounting::AccountingError,
        >,
    ) -> Self {
        Self::Accounted {
            original: Box::new(self),
            accounting: Box::new(accounting),
        }
    }

    /// Retain a provisioned recording identity after its header was admitted.
    pub(crate) fn with_recording_identity(
        self,
        identity: Option<&fsl_semantics::model::observation::DocumentRef>,
    ) -> Self {
        match identity {
            Some(identity) => Self::RecordingIdentity {
                original: Box::new(self),
                identity: fsl_replay::ConformanceRecordingIdentity {
                    authority: identity.authority.clone(),
                    identity: identity.identity.clone(),
                },
            },
            None => self,
        }
    }
}

/// The FR-281 "Engine refusals" table's rows.
pub(crate) enum Refusal {
    /// Transport an actual replay byte materialization failure without a terminal stand-in.
    ReplayMaterialization(fsl_replay::ReplayRefusal),
    /// Canonical identity resource refusal, preserved through provider settlement.
    Identity(fsl_eval::simulation::EncodingRefusal),
    /// The original recording owner's typed admission refusal and source chain.
    Recording(Box<crate::protocol_analysis::recording::RecordingRefusal>),
    /// Original typed catalog/codec output refusal, retained through settlement.
    ReferenceOutput(Box<fsl_replay::ReferenceOutputError>),
    /// The original owned or shared exact-product physical failure source.
    NativeExactBuild(fsl_replay::ExactProbBuildIssue),
    /// A graph stop whose original source survived refused request admission.
    GraphStopRetention {
        original: fsl_replay::RunEnd,
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// The original product reconstruction failure with physical allocation evidence.
    NativeProduct(fsl_replay::ProductClosureRefusal),
    /// The original physical predicate-construction source returned by statistical settlement.
    NativeStatistical(fsl_replay::statistical::UnsettledRefusal),
    /// A physical graph construction refusal and its original failing native instance.
    NativeGraphConstruction {
        original: fsl_replay::StateGraphInstanceOutcome,
        stop: fsl_eval::simulation::ExpansionStop,
    },
    /// A graph replay allocation diagnostic and its original failing native instance.
    NativeGraphAllocation {
        original: fsl_replay::StateGraphInstanceOutcome,
        record: Box<fsl_semantics::model::observation::AdmissionRecord>,
    },
    /// Original physical allocation evidence, with its producer-owned point when available.
    Allocation {
        /// Original physical request in bytes.
        requested: usize,
        /// Original native point, absent when its producer owned none.
        location: Option<filament_semantic_value::location::ExpressionLocation>,
    },
    /// `declined`, with the refusal's cause, `DeclineCode` and full
    /// diagnostic.
    Declined(ProofRefusalCause, DeclineCode, CatalogCode),
    /// A declined request with structured detail naming the missing input.
    DeclinedWithDetail(
        ProofRefusalCause,
        DeclineCode,
        CatalogCode,
        Box<serde_json::Map<String, serde_json::Value>>,
    ),
    /// A selected snapshot admission refusal with the original item-level
    /// diagnostic, in addition to the closed terminal-record diagnostic.
    DeclinedWithAdmissionDiagnostic(
        ProofRefusalCause,
        DeclineCode,
        CatalogCode,
        Box<serde_json::Map<String, serde_json::Value>>,
        OutcomeDiagnostic,
    ),
    /// A declined input with its canonical item diagnostic and source locus.
    DeclinedWithOutcomeDiagnostic(
        ProofRefusalCause,
        DeclineCode,
        CatalogCode,
        OutcomeDiagnostic,
    ),
    /// An unbounded extent: `unsupported` with `unbounded-extent`.
    RequiresBound,
    /// A protocol subject whose symbolic capacities are unbound.
    UnboundProtocolCapacities(Vec<fsl_eval::simulation::protocol::UnboundCapacity>),
    /// An operation-contract extent whose bound availability is request data.
    OperationContractRequiresBound { finite_bound_available: bool },
    /// A finite trace population exceeds the bound declared by its hyper clause.
    RequiresFiniteHyperBound { bound: u64, found: usize },
    /// EN-4 `NotStatistical`: `invalid-request` with `not-statistical`.
    NotStatistical,
    /// A published option's value outside its domain (FSpec FR-779-AC-2):
    /// `invalid-request` with `invalid-option-value`, naming the option and
    /// the value.
    InvalidOptionValue {
        /// The option's name.
        option: String,
        /// The refused value.
        value: String,
    },
    /// `incomplete`: the request's subject exhausted a resource bound before
    /// the engine ran.
    Incomplete(fsl_replay::IncompleteCause),
    /// `unsupported` with the refusal's own diagnostic.
    Unsupported(CatalogCode),
    /// `invalid-request` with the engine's typed request diagnostic.
    InvalidRequest(CatalogCode),
    /// `unsupported` with structured details naming the unavailable package fact.
    UnsupportedWithDetail(CatalogCode, Box<serde_json::Map<String, serde_json::Value>>),
    /// `failed` with the refusal's diagnostic.
    Failed(CatalogCode),
    /// `failed` with the refusal's diagnostic and its detail (FR-750
    /// "Replay refusals": the invariant a checked package broke).
    FailedWithDetail(CatalogCode, Box<serde_json::Map<String, serde_json::Value>>),
    /// FR-331 provider-defined EN-1 spill storage failure.
    SpillStorage(fsl_replay::SpillStorageFailure),
    /// FR-750: `unsupported`, `unsupported_construct`/`expression-form`, the
    /// detail of a hybrid provider's construct outside its class, which the
    /// record completes with the backend.
    UnsupportedConstruct(Box<serde_json::Map<String, serde_json::Value>>),
    /// `unsupported` `unsupported-requested-capability`: the package of a
    /// provider item could not be emitted, so no request was sent (FSpec
    /// FR-331-AC-33).
    NotEmitted,
}

impl Refusal {
    pub(crate) fn declined_with_detail(
        cause: ProofRefusalCause,
        decline: DeclineCode,
        code: CatalogCode,
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Self {
        Self::DeclinedWithDetail(cause, decline, code, Box::new(detail))
    }

    pub(crate) fn unsupported_with_detail(
        code: CatalogCode,
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Self {
        Self::UnsupportedWithDetail(code, Box::new(detail))
    }

    pub(crate) fn failed_with_detail(
        code: CatalogCode,
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Self {
        Self::FailedWithDetail(code, Box::new(detail))
    }

    pub(crate) fn unsupported_construct(
        detail: serde_json::Map<String, serde_json::Value>,
    ) -> Self {
        Self::UnsupportedConstruct(Box::new(detail))
    }
}

/// Borrowed authority from the one owner spanning a native request.
pub(crate) type DiagnosticExecution<'a> = (&'a DiagnosticBudget, &'a DiagnosticGrant);
/// The work an engine runs for one item.
type Work<'a> = Box<
    dyn for<'diagnostic> FnOnce(
            &Cancel,
            &Engine,
            Option<&OccurrenceKey>,
            Option<DiagnosticExecution<'diagnostic>>,
            &mut fsl_foundation::budget::OutputAdmission,
        ) -> Result<EngineReport, AnalyzeRefusal>
        + 'a,
>;

/// What settles one item: an engine's own work, or an external provider's
/// verdict, which [`analyze_items`] obtains for every provider item of a
/// backend in one FSpec FR-331 request after routing and negotiation, and
/// the item then replays (FR-281 "External provider arm", FR-635).
pub(crate) enum ItemWork<'a> {
    /// The work an in-process engine runs.
    Engine(Work<'a>),
    /// The members a provider request is built from.
    Provider(Box<crate::provider::ProviderWork<'a>>),
}

/// One item to analyze: its request index, its claim, its settled
/// disposition and the work an engine runs for it, when the claim kind has an
/// item adapter.
pub struct AnalyzeItem<'a> {
    index: RequestIndex,
    kind: Capability,
    /// The checked claim's declaration family, read from its admitted claim
    /// identity before an engine item is built.
    family: Option<DeclarationFamily>,
    mode: Mode,
    disposition: RouteDisposition,
    diagnostic: Option<DispositionDiagnostic>,
    work: Option<ItemWork<'a>>,
    /// The caller's requiredness for this request index (FR-507-AC-5).
    required: bool,
    /// The claim the item is read at, the locus of a counterexample that
    /// names an undefined evaluation.
    claim: Option<OccurrenceKey>,
    /// Whether the item is a hybrid item (FR-750), which settles
    /// `HybridProviderAbsent` or `tool-unavailable` where other items settle
    /// by their disposition.
    hybrid: bool,
    /// The operation-contract request's extent bit, when its extent is
    /// unbounded.
    operation_contract_finite_bound_available: Option<bool>,
    /// The built native work may generate RA load-buffering diagnostics.
    diagnostic_grant_required: bool,
}

impl<'a> AnalyzeItem<'a> {
    /// Mark only the actual native work built for the selected protocol.
    #[implements("FSpec-FR-520-AC-11")]
    pub(crate) fn with_diagnostic_grant_requirement(mut self, required: bool) -> Self {
        self.diagnostic_grant_required = required;
        self
    }

    /// Whether actual selected native work can dispatch this producer.
    #[implements("FSpec-FR-520-AC-11")]
    pub(crate) fn diagnostic_applicable(&self, engines: &Engines) -> bool {
        self.diagnostic_grant_required
            && self
                .family
                .is_some_and(|family| self.kind.applies_to_declaration(family))
            && matches!(&self.work, Some(ItemWork::Engine(_)))
            && match &self.disposition {
                RouteDisposition::Supported(candidate) => engines
                    .get(candidate.id())
                    .is_some_and(|engine| engine.modes(self.kind).contains(&self.mode)),
                _ => false,
            }
    }

    /// The provider work of an item that [`analyze_items`] will settle on
    /// the external engine its disposition names, with that engine: an item
    /// whose kind applies to its claim, that negotiation settled
    /// `Supported` on a registered engine advertising the item's kind and
    /// mode. Every other item settles without a provider request, as
    /// `run` states.
    pub(crate) fn provider_route<'e>(
        &self,
        engines: &'e Engines,
    ) -> Option<(&'e Engine, RequestIndex, &crate::provider::ProviderWork<'a>)> {
        let Some(ItemWork::Provider(work)) = &self.work else {
            return None;
        };
        if self
            .family
            .is_none_or(|family| !self.kind.applies_to_declaration(family))
        {
            return None;
        }
        let RouteDisposition::Supported(candidate) = &self.disposition else {
            return None;
        };
        let engine = engines.get(candidate.id())?;
        engine
            .modes(self.kind)
            .contains(&self.mode)
            .then_some((engine, self.index, work.as_ref()))
    }

    /// An item that an external provider settles: `work` holds the members
    /// its FSpec FR-331 request is built from (FR-281 "External provider
    /// arm").
    pub(crate) fn new_with_provider(
        index: RequestIndex,
        family: Option<DeclarationFamily>,
        kind: Capability,
        backend: &str,
        work: crate::provider::ProviderWork<'a>,
    ) -> Self {
        Self {
            index,
            kind,
            family,
            mode: Mode::Unbounded,
            disposition: RouteDisposition::Supported(Candidate::new(BackendId::new(backend))),
            diagnostic: None,
            work: Some(ItemWork::Provider(Box::new(work))),
            required: false,
            claim: None,
            hybrid: false,
            operation_contract_finite_bound_available: None,
            diagnostic_grant_required: false,
        }
    }

    /// An item of claim kind `kind` and mode `mode` that `backend` runs as
    /// `work`: `Supported(backend)` unless [`Self::disposed`] says otherwise.
    #[implements("FR-281-AC-1")]
    pub(crate) fn new(
        index: RequestIndex,
        kind: Capability,
        family: Option<DeclarationFamily>,
        mode: Mode,
        backend: &str,
        work: impl FnOnce(&Cancel) -> EngineReport + 'a,
    ) -> Self {
        Self::new_with_diagnostic_context(
            index,
            kind,
            family,
            mode,
            backend,
            move |cancel, _, _| work(cancel),
        )
    }

    /// Work that spells a carrier while its runtime and final claim coexist.
    pub(crate) fn new_with_claim(
        index: RequestIndex,
        kind: Capability,
        family: Option<DeclarationFamily>,
        mode: Mode,
        backend: &str,
        work: impl FnOnce(&Cancel, Option<&OccurrenceKey>) -> EngineReport + 'a,
    ) -> Self {
        Self {
            index,
            kind,
            family,
            mode,
            disposition: RouteDisposition::Supported(Candidate::new(BackendId::new(backend))),
            diagnostic: None,
            work: Some(ItemWork::Engine(Box::new(
                move |cancel, _, claim, _diagnostic, _output| Ok(work(cancel, claim)),
            ))),
            required: false,
            claim: None,
            hybrid: false,
            operation_contract_finite_bound_available: None,
            diagnostic_grant_required: false,
        }
    }

    /// As [`Self::new`], for work that reads the actual engine descriptor.
    #[implements("FR-281-AC-1")]
    pub(crate) fn new_with_engine(
        index: RequestIndex,
        kind: Capability,
        family: Option<DeclarationFamily>,
        mode: Mode,
        backend: &str,
        work: impl FnOnce(&Cancel, &Engine) -> EngineReport + 'a,
    ) -> Self {
        Self::new_with_output_admission(
            index,
            kind,
            family,
            mode,
            backend,
            move |cancel, engine, _claim, _diagnostic, _output_owner| Ok(work(cancel, engine)),
        )
    }

    /// Engine work borrowing the one actual request diagnostic owner.
    #[implements("FSpec-FR-520-AC-12")]
    pub(crate) fn new_with_diagnostic_context(
        index: RequestIndex,
        kind: Capability,
        family: Option<DeclarationFamily>,
        mode: Mode,
        backend: &str,
        work: impl for<'diagnostic> FnOnce(
                &Cancel,
                &Engine,
                Option<DiagnosticExecution<'diagnostic>>,
            ) -> EngineReport
            + 'a,
    ) -> Self {
        Self {
            index,
            kind,
            family,
            mode,
            disposition: RouteDisposition::Supported(Candidate::new(BackendId::new(backend))),
            diagnostic: None,
            work: Some(ItemWork::Engine(Box::new(
                move |cancel, engine, _claim, diagnostic, _output| {
                    Ok(work(cancel, engine, diagnostic))
                },
            ))),
            required: false,
            claim: None,
            hybrid: false,
            operation_contract_finite_bound_available: None,
            diagnostic_grant_required: false,
        }
    }

    /// Engine work that compares or materializes under the request's original owner.
    #[implements("FSpec-FR-331-AC-87")]
    pub(crate) fn new_with_output_admission(
        index: RequestIndex,
        kind: Capability,
        family: Option<DeclarationFamily>,
        mode: Mode,
        backend: &str,
        work: impl for<'diagnostic> FnOnce(
                &Cancel,
                &Engine,
                Option<&OccurrenceKey>,
                Option<DiagnosticExecution<'diagnostic>>,
                &mut fsl_foundation::budget::OutputAdmission,
            ) -> Result<EngineReport, AnalyzeRefusal>
            + 'a,
    ) -> Self {
        Self {
            index,
            kind,
            family,
            mode,
            disposition: RouteDisposition::Supported(Candidate::new(BackendId::new(backend))),
            diagnostic: None,
            work: Some(ItemWork::Engine(Box::new(
                move |cancel, engine, claim, diagnostic, owner| {
                    work(cancel, engine, claim, diagnostic, owner)
                },
            ))),
            required: false,
            claim: None,
            hybrid: false,
            operation_contract_finite_bound_available: None,
            diagnostic_grant_required: false,
        }
    }

    /// An item of claim kind `kind` that no item adapter builds: no engine
    /// is given work for it, so it settles `unsupported` with
    /// `unsupported-requested-capability`, naming the kind.
    pub fn unadapted(
        index: RequestIndex,
        kind: Capability,
        family: Option<DeclarationFamily>,
    ) -> Self {
        Self {
            index,
            kind,
            family,
            mode: Mode::Bounded,
            disposition: RouteDisposition::Unsupported,
            diagnostic: Some(unsupported_kind(kind)),
            work: None,
            required: false,
            claim: None,
            hybrid: false,
            operation_contract_finite_bound_available: None,
            diagnostic_grant_required: false,
        }
    }

    /// A probe item of kind `kind` for [`Engine::probe`]`(backend)`, in no
    /// family until [`Self::at_claim`] reads one. Its work sets `ran` and
    /// settles `failed`, so a test sees whether `analyze` ran it.
    #[cfg(feature = "test-support")]
    pub fn probe(
        index: RequestIndex,
        kind: Capability,
        backend: &str,
        ran: &'a std::cell::Cell<bool>,
    ) -> Self {
        Self::new(index, kind, None, Mode::Bounded, backend, move |_| {
            ran.set(true);
            EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            )))
        })
    }

    /// This item at the claim `claim` of `package`, in the family that
    /// claim is in (FR-507): the family replaces the one the adapter gave
    /// the item, so an item built from an engine run, which holds no claim
    /// occurrence, is read at its request item's `item_kind` and claim.
    #[must_use]
    pub fn at_claim(
        mut self,
        package: &CheckedPackage,
        item_kind: fsl_route::request::ItemKind,
        claim: &OccurrenceKey,
    ) -> Self {
        self.family = crate::claim_family::claim_family(package, item_kind, claim);
        self.claimed(claim.clone())
    }

    /// This item at the claim `claim`, the locus of a counterexample that
    /// names an undefined evaluation.
    #[must_use]
    pub(crate) fn claimed(mut self, claim: OccurrenceKey) -> Self {
        self.claim = Some(claim);
        self
    }

    /// This item with the caller's requiredness for its request index. The
    /// item's identity and position are unchanged; an item is optional until
    /// this says otherwise.
    #[must_use]
    pub fn required(mut self, required: bool) -> Self {
        self.required = required;
        self
    }

    /// The caller's requiredness for this item's request index, to be read
    /// before the item is consumed by [`analyze_items`] and joined to its
    /// records by [`aggregate`].
    pub fn requirement(&self) -> RequestRequirement {
        RequestRequirement {
            index: self.index,
            required: self.required,
        }
    }

    /// This item marked a hybrid item (FR-750).
    #[must_use]
    pub(crate) fn hybrid(mut self) -> Self {
        self.hybrid = true;
        self
    }

    /// Carry the operation-contract extent bit to the refusal settlement.
    #[must_use]
    pub(crate) fn operation_contract_extent(
        mut self,
        kind: Capability,
        extent: fsl_route::request::ExtentClassification,
    ) -> Self {
        self.operation_contract_finite_bound_available = match (kind, extent) {
            (
                Capability::OperationContract,
                fsl_route::request::ExtentClassification::Unbounded {
                    finite_bound_available,
                },
            ) => Some(finite_bound_available),
            _ => None,
        };
        self
    }

    /// This item with the disposition the caller's negotiation settled it
    /// (FR-281 "Negotiated items") and, for `Unsupported` and
    /// `InvalidRequest`, its diagnostic.
    #[must_use]
    pub fn disposed(
        mut self,
        disposition: RouteDisposition,
        diagnostic: Option<DispositionDiagnostic>,
    ) -> Self {
        self.disposition = disposition;
        self.diagnostic = diagnostic;
        self
    }
}

fn unsupported_kind(kind: Capability) -> DispositionDiagnostic {
    DispositionDiagnostic {
        code: NegotiationOutcome::UnsupportedRequestedCapability.code(),
        payload: Payload::Kind(kind),
    }
}

/// Coherent original admission + pre-funded accounting storage from native producer.
#[derive(Debug)]
pub(crate) struct RecordingReportOwner {
    pub(crate) withheld_global: Option<serde_json::Value>,
    pub(crate) withheld_prefix_label: Option<serde_json::Value>,
    pub(crate) counterexample_owner: Option<(
        Vec<usize>,
        Option<usize>,
        filament_exact::NodeKey,
        fsl_replay::SeparatingWitnessRecord,
        serde_json::Value,
    )>,
    pub(crate) native_counterexample: Option<Box<serde_json::Value>>,
    pub(crate) counterexample_wire: Option<(serde_json::Value, BackendId)>,
    pub(crate) native_prefixes:
        Option<Vec<std::sync::Arc<crate::protocol_analysis::recording::RecordingAssessment>>>,
    pub(crate) preparation_refusal: Option<crate::protocol_analysis::recording::RecordingRefusal>,
    pub(crate) payload: Option<serde_json::Value>,
    pub(crate) publication: fsl_replay::outcome::SharedRecordingOutput,
    pub(crate) assessment: std::sync::Arc<crate::protocol_analysis::recording::RecordingAssessment>,
    pub(crate) accounting: fsl_replay::outcome::accounting::RecordingAccountingStorage,
}

impl RecordingReportOwner {
    /// Move pre-funded alternate metadata; raw rows and summaries have one owner.
    #[implements("FR-1052-AC-9", "FR-895-AC-58")]
    fn withhold_proofs(&mut self) {
        self.publication.withhold_proofs();
        let Some(payload) = self.payload.as_mut() else {
            return;
        };
        if let Some(withheld) = self.withheld_global.take() {
            if let Some(global) = payload.get_mut("global") {
                *global = withheld;
            }
        }
        if let Some(withheld) = self.withheld_prefix_label.take() {
            if let Some(label) = payload
                .get_mut("prefixes")
                .and_then(serde_json::Value::as_array_mut)
                .and_then(|prefixes| prefixes.last_mut())
                .and_then(|prefix| prefix.get_mut("label"))
            {
                if label.as_str() == Some("proved") {
                    *label = withheld;
                }
            }
        }
    }
}

/// Original recording assessment and accounting moved before wire rendering.
/// Only engine settlement constructs this owner; candidate JSON supplies no facts.
#[derive(Debug)]
pub struct RecordingSettlement {
    counterexample_owner: Option<(
        Vec<usize>,
        Option<usize>,
        filament_exact::NodeKey,
        fsl_replay::SeparatingWitnessRecord,
        serde_json::Value,
    )>,
    native_prefixes:
        Option<Vec<std::sync::Arc<crate::protocol_analysis::recording::RecordingAssessment>>>,
    preparation_refusal: Option<crate::protocol_analysis::recording::RecordingRefusal>,
    payload: Option<serde_json::Value>,
    publication: fsl_replay::outcome::SharedRecordingOutput,
    request_index: RequestIndex,
    accounting: fsl_replay::outcome::accounting::RecordedRecordingAccounting,
    assessment: std::sync::Arc<crate::protocol_analysis::recording::RecordingAssessment>,
}
impl RecordingSettlement {
    #[implements("FR-621-AC-42")]
    pub(crate) fn take_preparation_refusal(
        &mut self,
    ) -> Option<crate::protocol_analysis::recording::RecordingRefusal> {
        self.preparation_refusal.take()
    }

    /// Borrow the original preparation source retained before any native factory
    /// call. No second error copy is manufactured for the writer failure.
    pub(crate) fn preparation_source(
        &self,
    ) -> Option<&crate::protocol_analysis::recording::RecordingRefusal> {
        self.assessment.native_facts()?.owner_refusal()
    }

    /// Move the original pre-prefix-funded payload into its single public item.
    #[implements("FR-621-AC-42")]
    pub(crate) fn take_payload(&mut self) -> Option<serde_json::Value> {
        self.payload.take()
    }

    #[implements("FR-621-AC-42")]
    pub fn request_index(&self) -> RequestIndex {
        self.request_index
    }
    #[implements("FR-621-AC-42")]
    pub fn accounting(
        &self,
    ) -> &Result<
        fsl_replay::outcome::accounting::ItemAccounting,
        fsl_replay::outcome::accounting::AccountingError,
    > {
        self.accounting.original()
    }
    #[implements("FR-621-AC-42")]
    pub fn assessment(&self) -> &crate::protocol_analysis::recording::RecordingAssessment {
        &self.assessment
    }
    /// The original pre-prefix raw publication, sharing its funded rows.
    #[implements("FR-621-AC-42")]
    pub fn safe_output(
        &self,
    ) -> Option<&std::sync::Arc<fsl_replay::outcome::ProtocolConformanceOutput>> {
        self.assessment.safe_output()
    }

    /// Share the original typed accounting handle without copying counters.
    #[implements("FR-621-AC-42")]
    pub fn accounting_owner(&self) -> fsl_replay::outcome::accounting::RecordedRecordingAccounting {
        self.accounting.clone()
    }
    /// Compare an admitted result entry with the original protected domain owner.
    #[implements("FR-621-AC-34", "FR-990-AC-17", "FR-990-AC-18")]
    pub fn validate_result_entry(
        &self,
        value: &serde_json::Value,
    ) -> Result<(), fsl_replay::OutcomeReadError> {
        crate::protocol_analysis::recording::read_original_result_entry(
            &self.assessment,
            &self.publication,
            self.native_prefixes.as_deref(),
            self.counterexample_owner.as_ref(),
            value,
        )
    }
}

/// One item's settlement.
#[derive(Debug)]
pub struct AnalyzeRecord<Record = Box<TerminalRecord>> {
    pub(crate) recording_owner: Option<RecordingReportOwner>,
    pub(crate) shared_recording_output: Option<fsl_replay::outcome::SharedRecordingOutput>,
    /// The actual route's accounting core, without a fabricated diagnostic stream.
    pub accounting: Result<
        fsl_replay::outcome::accounting::ItemAccounting,
        fsl_replay::outcome::accounting::AccountingError,
    >,
    /// The provisioned identity admitted before recording correspondence.
    pub recording_identity: Option<fsl_replay::ConformanceRecordingIdentity>,
    /// The original typed recording admission refusal, without inferred lifecycle authority.
    pub recording_refusal: Option<Box<crate::protocol_analysis::recording::RecordingRefusal>>,
    /// Backend counterexample spelling prepared against the actual runtime.
    pub(crate) backend_counterexample: Option<fsl_replay::ReferenceOutput>,
    /// The original typed backend output refusal, when conversion stopped.
    pub reference_output_error: Option<Box<fsl_replay::ReferenceOutputError>>,
    /// Actual native work dispatched with this diagnostic applicability.
    diagnostic_route: bool,
    /// EN-1's hyperproperty record, retaining a reproduced trace tuple.
    pub hyper_check: Option<Box<fsl_replay::HyperRecord>>,
    /// The item's request index.
    pub request_index: RequestIndex,
    /// The item's claim, when the request named one.
    pub claim: Option<OccurrenceKey>,
    /// The item's settlement.
    pub settlement: AnalysisSettlement<Record>,
    /// FR-235's digital-clock non-Zeno premise, when EN-1's SCC phase
    /// established one.
    pub non_zeno: Option<fsl_replay::NonZeno>,
    /// EN-1's full record, carrying the counterexample of a `refuted` item.
    pub model_check: Option<Box<ModelCheckRecord<ModelTransition, ProtocolDiagnosticSource>>>,
    /// EN-1's full record over a protocol subject, carrying the
    /// counterexample of a `refuted` item.
    pub protocol_check: Option<Box<ModelCheckRecord<ProtocolTransition, ProtocolDiagnosticSource>>>,
    /// EN-6's full record, carrying the counterexample of a `refuted` item.
    pub zone_check: Option<Box<ZoneCheckRecord>>,
    /// The value-validity arm's counterexample, carried by a `refuted` item.
    pub value_check: Option<Box<value_check::ValueCounterexample>>,
    /// The operation-contract arm's counterexample, carried by a `refuted`
    /// item.
    pub contract_check: Option<Spelled<fsl_replay::contract_check::ContractCounterexample>>,
    /// The certificate EN-5's checker accepted, carried by a `proved` item
    /// (FR-281-AC-1).
    pub exact_probabilistic: Option<Box<ExactProbabilityEvidence>>,
    /// The independently replayed EN-5 probabilistic counterexample.
    pub probabilistic_counterexample: Option<Spelled<fsl_replay::ReproducedProbabilityWitness>>,
    /// Why an `incomplete` EN-5 item left digital clocks: the region process
    /// it needs is not built (ADR-038 RL-3).
    pub region_cause: Option<fsl_eval::simulation::model::RegionCause>,
    /// The object an EN-1 clause counterexample's `over` parameter is bound
    /// to, which only the run's subject can name (FSpec FR-364).
    pub over_reference: Option<ObjectReference>,
    /// A refinement counterexample's added members (FR-630 "Outputs"):
    /// `steps`, the abstract image of each position, and `step_simulations`,
    /// the FR-146 step records.
    pub refinement_steps: Option<serde_json::Value>,
    /// The settlement returned by this invocation's actual refinement replay.
    pub refinement_replay: Option<fsl_replay::RetainedRefinementTraceSettlement>,
    /// The protocol subject an EN-1 protocol counterexample was found over
    /// (FSpec FR-433's `subject`).
    pub protocol_subject: Option<fsl_replay::outcome::ProtocolWire>,
    /// The protocol analysis result: its key, and the witness or the
    /// counterexample with its FR-351 record (ADR-036 PA-24, PA-25).
    pub protocol_analysis: Option<Box<crate::protocol_analysis::ProtocolAnalysisArtifact>>,
    /// The FR-990 per-obligation, closure and global conformance result.
    pub protocol_conformance: Option<fsl_replay::outcome::ProtocolConformanceOutput>,
    /// FR-991's replayed protocol or recording counterexample spelling.
    pub protocol_conformance_counterexample: Option<serde_json::Value>,
    /// The state-graph engine's report (FR-628).
    pub state_graph: Option<Box<GraphReport>>,
    /// EN-7's closed-form outcome with its evidence (FR-247): the miss of a
    /// `refuted` item, the fixpoints or demand points of a `proved` one.
    pub closed_form: Option<Box<fsl_replay::ClosedFormOutcome>>,
    /// FSpec FR-419's `schedulability-miss` counterexample of a refuted
    /// EN-7 item (FSL FR-621): recomputed by the closed-form check, so it has
    /// no replay.
    pub schedule_miss: Option<Box<serde_json::Value>>,
    /// The `interface-mismatch` counterexample of a refuted composition
    /// (FSpec FR-331): recomputed from the checked declaration, so it has no
    /// replay.
    pub interface_mismatch: Option<Box<fsl_replay::planner::InterfaceMismatch>>,
    /// The replayed hybrid counterexample of a `refuted` hybrid item
    /// (FR-750), with its FR-286 spelling.
    pub hybrid_counterexample: Option<Spelled<fsl_replay::HybridCounterexample>>,
    /// The certificate of a hybrid provider's entry and what FR-751 did
    /// with it (FSpec FR-652).
    pub hybrid_certificate: Option<fsl_replay::CertificateRecord>,
    /// The FR-286 spelling of the provider's complete counterexample in a
    /// `hybrid-trace` disagreement (FR-450 "AnalysisSettlement").
    pub hybrid_disagreement: Option<serde_json::Value>,
    /// FR-249's task-product search outcome, retained for FR-621 settlement.
    pub task_product: Option<Box<TaskProductReport>>,
    /// FR-364 task-product model trace, already replayed by the rebuilt plan.
    pub(crate) task_product_counterexample: Option<Box<serde_json::Value>>,
    /// FR-898's reproduced false-tuple witness.
    pub finite_hyper_counterexample: Option<serde_json::Value>,
    /// The number of steps of a supplied trace a `finite-replay` item
    /// replayed to its proof (FR-941).
    pub replayed_steps: Option<u64>,
    /// FR-941: what a `finite-replay` item reports of a protocol claim.
    pub finite_replay: Option<FiniteReplayDetail>,
    /// Why an external provider's refutation had no usable counterexample
    /// (FR-290): the item is `inconclusive`/`replay-parity` and writes one
    /// item diagnostic with this reason (FR-621 `diagnostics`).
    pub unusable_counterexample: Option<crate::provider::UnusableCounterexample>,
    /// The original first-admission diagnostic for a declined selected
    /// snapshot, carried beside the terminal record in FR-621 `diagnostics`.
    pub item_admission_diagnostic: Option<OutcomeDiagnostic>,
    /// Canonical source diagnostics owned by this item, separate from the
    /// terminal record's disposition diagnostic.
    pub item_diagnostics: Vec<OutcomeDiagnostic>,
    /// Item-associated provider diagnostic retained for the outcome document.
    pub provider_diagnostic: Option<fsl_replay::OutcomeDiagnostic>,
}

/// The diagnostic storage belonging to a protocol record in its analyze parent.
#[derive(Debug)]
pub enum ProtocolDiagnosticSource {
    /// An independently supplied original diagnostic stream.
    Owned(fsl_replay::RecordedDiagnosticStream),
    /// The canonical stream owned by this same analyze record's terminal.
    Terminal,
}

/// A protocol record names terminal diagnostic storage its parent does not hold.
#[derive(Debug, thiserror::Error)]
#[error("request {request_index:?} names missing terminal diagnostic storage")]
pub struct MissingTerminalDiagnostic {
    /// The request whose protocol source link could not resolve.
    pub request_index: RequestIndex,
}

/// How an item settled.
#[derive(Debug)]
pub enum AnalysisSettlement<Record = Box<TerminalRecord>> {
    /// An FR-331 terminal record.
    Terminal(Record),
    /// A record settled by a disposition.
    Disposed(Disposed),
}

impl<Record> AnalyzeRecord<Record> {
    /// Borrow the terminal storage actually owned by this record. The default
    /// storage remains the original boxed projected terminal; a native consuming
    /// route can retain its original terminal inline without a new allocation.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    pub fn terminal_holder(&self) -> Option<&Record> {
        match &self.settlement {
            AnalysisSettlement::Terminal(record) => Some(record),
            AnalysisSettlement::Disposed(_) => None,
        }
    }

    /// Convert only this record's terminal storage, moving every other original
    /// field unchanged. A disposition invokes no converter. On refusal, return
    /// this entire original record and the original conversion failure by move.
    /// This transfer allocates nothing and supplies no new settlement authority.
    ///
    /// # Errors
    /// The converter returns the original terminal storage and its failure.
    #[allow(
        clippy::result_large_err,
        reason = "Keep the entire original native record without a new allocation after denial"
    )]
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    #[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
    pub fn try_map_terminal<E, F>(
        self,
        convert: impl FnOnce(Record) -> Result<E, (Record, F)>,
    ) -> Result<AnalyzeRecord<E>, (Self, F)> {
        let Self {
            recording_owner,
            shared_recording_output,
            recording_refusal,
            accounting,
            recording_identity,
            backend_counterexample,
            reference_output_error,
            diagnostic_route,
            hyper_check,
            request_index,
            claim,
            settlement,
            non_zeno,
            model_check,
            protocol_check,
            zone_check,
            value_check,
            contract_check,
            exact_probabilistic,
            probabilistic_counterexample,
            region_cause,
            over_reference,
            refinement_steps,
            refinement_replay,
            protocol_subject,
            protocol_analysis,
            protocol_conformance,
            protocol_conformance_counterexample,
            state_graph,
            closed_form,
            schedule_miss,
            interface_mismatch,
            hybrid_counterexample,
            hybrid_certificate,
            hybrid_disagreement,
            task_product,
            task_product_counterexample,
            finite_hyper_counterexample,
            replayed_steps,
            finite_replay,
            unusable_counterexample,
            item_admission_diagnostic,
            item_diagnostics,
            provider_diagnostic,
        } = self;
        let settlement = match settlement {
            AnalysisSettlement::Terminal(original) => match convert(original) {
                Ok(record) => AnalysisSettlement::Terminal(record),
                Err((original, error)) => {
                    let settlement = AnalysisSettlement::Terminal(original);
                    return Err((
                        Self {
                            recording_owner,
                            shared_recording_output,
                            recording_refusal,
                            accounting,
                            recording_identity,
                            backend_counterexample,
                            reference_output_error,
                            diagnostic_route,
                            hyper_check,
                            request_index,
                            claim,
                            settlement,
                            non_zeno,
                            model_check,
                            protocol_check,
                            zone_check,
                            value_check,
                            contract_check,
                            exact_probabilistic,
                            probabilistic_counterexample,
                            region_cause,
                            over_reference,
                            refinement_steps,
                            refinement_replay,
                            protocol_subject,
                            protocol_analysis,
                            protocol_conformance,
                            protocol_conformance_counterexample,
                            state_graph,
                            closed_form,
                            schedule_miss,
                            interface_mismatch,
                            hybrid_counterexample,
                            hybrid_certificate,
                            hybrid_disagreement,
                            task_product,
                            task_product_counterexample,
                            finite_hyper_counterexample,
                            replayed_steps,
                            finite_replay,
                            unusable_counterexample,
                            item_admission_diagnostic,
                            item_diagnostics,
                            provider_diagnostic,
                        },
                        error,
                    ));
                }
            },
            AnalysisSettlement::Disposed(original) => AnalysisSettlement::Disposed(original),
        };
        Ok(AnalyzeRecord {
            recording_owner,
            shared_recording_output,
            recording_refusal,
            accounting,
            recording_identity,
            backend_counterexample,
            reference_output_error,
            diagnostic_route,
            hyper_check,
            request_index,
            claim,
            settlement,
            non_zeno,
            model_check,
            protocol_check,
            zone_check,
            value_check,
            contract_check,
            exact_probabilistic,
            probabilistic_counterexample,
            region_cause,
            over_reference,
            refinement_steps,
            refinement_replay,
            protocol_subject,
            protocol_analysis,
            protocol_conformance,
            protocol_conformance_counterexample,
            state_graph,
            closed_form,
            schedule_miss,
            interface_mismatch,
            hybrid_counterexample,
            hybrid_certificate,
            hybrid_disagreement,
            task_product,
            task_product_counterexample,
            finite_hyper_counterexample,
            replayed_steps,
            finite_replay,
            unusable_counterexample,
            item_admission_diagnostic,
            item_diagnostics,
            provider_diagnostic,
        })
    }
}

impl AnalyzeRecord {
    /// A record of `settlement` that holds no engine record.
    #[implements("FSpec-FR-331-AC-81")]
    #[implements("FR-621-AC-37")]
    fn of(request_index: RequestIndex, settlement: AnalysisSettlement) -> Self {
        let settled_by = match &settlement {
            AnalysisSettlement::Disposed(_) => {
                fsl_replay::outcome::accounting::AccountingSettlement::Disposition
            }
            AnalysisSettlement::Terminal(record) if record.settled_by_disposition() => {
                fsl_replay::outcome::accounting::AccountingSettlement::Disposition
            }
            AnalysisSettlement::Terminal(_) => {
                fsl_replay::outcome::accounting::AccountingSettlement::Result
            }
        };
        Self {
            diagnostic_route: false,
            request_index,
            accounting: fsl_replay::outcome::accounting::ItemAccounting::new(
                request_index,
                settled_by,
            ),
            recording_owner: None,
            recording_identity: None,
            recording_refusal: None,
            backend_counterexample: None,
            reference_output_error: None,
            hyper_check: None,
            claim: None,
            settlement,
            non_zeno: None,
            model_check: None,
            protocol_check: None,
            zone_check: None,
            value_check: None,
            contract_check: None,
            exact_probabilistic: None,
            probabilistic_counterexample: None,
            region_cause: None,
            over_reference: None,
            refinement_steps: None,
            refinement_replay: None,
            protocol_subject: None,
            replayed_steps: None,
            finite_replay: None,
            protocol_analysis: None,
            shared_recording_output: None,
            protocol_conformance: None,
            protocol_conformance_counterexample: None,
            closed_form: None,
            schedule_miss: None,
            interface_mismatch: None,
            hybrid_counterexample: None,
            hybrid_certificate: None,
            hybrid_disagreement: None,
            task_product: None,
            task_product_counterexample: None,
            finite_hyper_counterexample: None,
            state_graph: None,
            unusable_counterexample: None,
            item_admission_diagnostic: None,
            item_diagnostics: Vec::new(),
            provider_diagnostic: None,
        }
    }

    /// Apply [`CertificationPolicy::RequireCertified`] to the settled item:
    /// its terminal record and, unless that record is a certified proof, the
    /// conformance labels it writes beside it.
    fn require_certified(
        mut self,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self, (Self, fsl_foundation::budget::OutputAdmissionFailure)> {
        let certified = match self.settlement {
            AnalysisSettlement::Terminal(record) => {
                let record = match record.require_certified(output_owner) {
                    Ok(record) => record,
                    Err((original, failure)) => {
                        self.settlement = AnalysisSettlement::Terminal(original);
                        return Err((self, failure));
                    }
                };
                let certified = matches!(
                    record.value(),
                    TerminalValue::Proved {
                        certification: fsl_replay::Certification::Certified,
                        ..
                    }
                );
                self.settlement = AnalysisSettlement::Terminal(record);
                certified
            }
            AnalysisSettlement::Disposed(disposition) => {
                self.settlement = AnalysisSettlement::Disposed(disposition);
                false
            }
        };
        if !certified {
            if let Some(owner) = &mut self.recording_owner {
                owner.withhold_proofs();
            }
            if let Some(output) = &mut self.protocol_conformance {
                output.withhold_proofs();
            }
        }
        Ok(self)
    }

    /// The counterexample's FR-286 spelling, written where the run's
    /// `package` is at hand; `None` when the record holds none.
    #[implements("FR-531-AC-69")]
    fn spell(
        &self,
        package: Option<&CheckedPackage>,
    ) -> Option<Result<serde_json::Value, CounterexampleWireError>> {
        // Keep the native report for audit, but an attribution/output refusal
        // cannot publish a partially located counterexample as completed output.
        if self.reference_output_error.is_some() {
            return None;
        }
        if let Some(wire) = &self.backend_counterexample {
            return Some(Ok(wire.form().clone()));
        }
        let claim = self.claim.as_ref();
        if let Some(wire) = self
            .protocol_analysis
            .as_ref()
            .and_then(|artifact| artifact.counterexample_wire())
        {
            return Some(wire);
        }
        if let Some(found) = self
            .hyper_check
            .as_ref()
            .and_then(|record| record.counterexample.as_ref())
        {
            return Some(fsl_replay::hyper_counterexample_wire(found, claim));
        }
        if let Some(found) = self
            .model_check
            .as_ref()
            .and_then(|record| record.counterexample.as_deref())
            .or_else(|| {
                self.zone_check
                    .as_ref()
                    .and_then(|record| record.counterexample.as_ref())
            })
        {
            return Some(
                fsl_replay::temporal_wire(found, self.over_reference.as_ref(), claim).map(
                    |mut wire| {
                        if let (Some(serde_json::Value::Object(steps)), Some(members)) =
                            (&self.refinement_steps, wire.as_object_mut())
                        {
                            members.extend(steps.clone());
                        }
                        wire
                    },
                ),
            );
        }
        if let Some(found) = self.protocol_counterexample() {
            return Some(match &self.protocol_subject {
                Some(subject) => fsl_replay::protocol_temporal_wire(found, subject, claim),
                None => Err(CounterexampleWireError::Unspelled("protocol subject")),
            });
        }
        if let Some(found) = &self.protocol_conformance_counterexample {
            return Some(Ok(found.clone()));
        }
        if let Some(found) = &self.value_check {
            if let Some(wire) = found.reproduced.package_wire() {
                return Some(wire.clone());
            }
            let Some(package) = package else {
                // The package route (FR-850) holds no checked graph; a
                // Boolean or integer assignment needs no declared type to
                // be spelled, and any other value stays unspelled.
                let plain = found.reproduced.assignment().iter().all(|value| {
                    matches!(
                        value,
                        filament_exact::Value::Boolean(_) | filament_exact::Value::Integer(_)
                    )
                });
                return Some(if plain {
                    fsl_replay::assignments_wire(
                        &found.parameters,
                        found.reproduced.assignment(),
                        &filament_semantic_value::declaration::TypeEnvironment::default(),
                        &[],
                    )
                } else {
                    Err(CounterexampleWireError::Unspelled("value-check scope"))
                });
            };
            let scope = package.graph().scope();
            return Some(fsl_replay::assignments_wire_with_enum_members(
                &found.parameters,
                found.reproduced.assignment(),
                scope.types(),
                scope.variant_types(),
                scope.enum_member_index(),
            ));
        }
        if let Some(found) = &self.contract_check {
            return Some(found.wire.clone());
        }
        if let Some(found) = &self.schedule_miss {
            // FSpec FR-331's counterexample entry around FR-419's miss object.
            let backend = self.terminal().and_then(|terminal| terminal.backend());
            return Some(Ok(serde_json::json!({
                "request_index": self.request_index.get(),
                "backend": backend.map(BackendId::as_str),
                "counterexample": (**found).clone(),
            })));
        }
        if let Some(found) = &self.interface_mismatch {
            // FSpec FR-331's counterexample entry around the typed mismatch.
            let backend = self.terminal().and_then(|terminal| terminal.backend());
            return Some(match found.to_wire() {
                Ok(wire) => Ok(serde_json::json!({
                    "request_index": self.request_index.get(),
                    "backend": backend.map(BackendId::as_str),
                    "counterexample": wire,
                })),
                Err(_) => Err(CounterexampleWireError::Unspelled("interface mismatch")),
            });
        }
        if let Some(found) = &self.hybrid_counterexample {
            return Some(found.wire.clone());
        }
        if let Some(found) = &self.task_product_counterexample {
            return Some(Ok(serde_json::json!({
                "request_index": self.request_index.get(),
                "backend": self.terminal().and_then(|terminal| terminal.backend()).map(BackendId::as_str),
                "counterexample": (**found).clone(),
            })));
        }
        if let Some(found) = &self.finite_hyper_counterexample {
            return Some(Ok(found.clone()));
        }
        self.probabilistic_counterexample
            .as_ref()
            .map(|found| found.wire.clone())
    }

    /// Move out the counterexample the engine that settled this record
    /// holds.
    fn take_counterexample(&mut self) -> Option<Counterexample> {
        if let Some(owner) = &mut self.recording_owner {
            if owner.preparation_refusal.is_none() {
                if let Some(found) = owner.native_counterexample.take() {
                    return Some(Counterexample::GlobalConformance(found));
                }
            }
        }
        if let Some(found) = self
            .protocol_analysis
            .take()
            .and_then(|artifact| artifact.into_counterexample())
        {
            return Some(Counterexample::ProtocolAnalysis(Box::new(found)));
        }
        if let Some(found) = self
            .hyper_check
            .as_mut()
            .and_then(|record| record.counterexample.take())
        {
            return Some(Counterexample::Hyper(Box::new(found)));
        }
        if let Some(found) = self
            .model_check
            .as_mut()
            .and_then(|record| record.counterexample.take())
        {
            return Some(Counterexample::Temporal {
                counterexample: found,
                over: self.over_reference.take(),
            });
        }
        if let Some(found) = self
            .zone_check
            .as_mut()
            .and_then(|record| record.counterexample.take())
        {
            return Some(Counterexample::Temporal {
                counterexample: Box::new(found),
                over: self.over_reference.take(),
            });
        }
        if let Some(found) = self.protocol_conformance_counterexample.take() {
            return Some(Counterexample::GlobalConformance(Box::new(found)));
        }
        if let Some(found) = self
            .protocol_check
            .as_mut()
            .and_then(|record| record.counterexample.take())
        {
            // Without a subject the item has no spelling; `spell` reports
            // that, and `split_records` settles the item `failed`.
            let subject = self.protocol_subject.take()?;
            return Some(Counterexample::Protocol {
                counterexample: found,
                subject: Box::new(subject),
            });
        }
        if let Some(found) = self.value_check.take() {
            return Some(Counterexample::Assignments(found));
        }
        if let Some(found) = self.contract_check.take() {
            return Some(Counterexample::Contract(found.found));
        }
        if let Some(found) = self.schedule_miss.take() {
            return Some(Counterexample::ScheduleMiss(found));
        }
        if let Some(found) = self.interface_mismatch.take() {
            return Some(Counterexample::InterfaceMismatch(found));
        }
        if let Some(found) = self.hybrid_counterexample.take() {
            return Some(Counterexample::Hybrid(found.found));
        }
        if let Some(found) = self.task_product_counterexample.take() {
            return Some(Counterexample::TaskProduct(found));
        }
        if let Some(found) = self.finite_hyper_counterexample.take() {
            return Some(Counterexample::FiniteHyper(Box::new(found)));
        }
        self.probabilistic_counterexample
            .take()
            .map(|found| Counterexample::Probabilistic(found.found))
    }

    /// Read context from the actual settled record, in the caller's record order.
    #[implements("FSpec-FR-331-AC-81")]
    pub fn diagnostic_context(&self) -> fsl_foundation::budget::DiagnosticItemContext {
        let disposition_settled = matches!(&self.settlement, AnalysisSettlement::Disposed(_));
        fsl_foundation::budget::DiagnosticItemContext {
            request_index: self.request_index,
            applicable: self.diagnostic_route && !disposition_settled,
            disposition_settled,
        }
    }

    /// The terminal record, when the item settled one.
    pub fn terminal(&self) -> Option<&TerminalRecord> {
        match &self.settlement {
            AnalysisSettlement::Terminal(terminal) => Some(terminal.as_ref()),
            AnalysisSettlement::Disposed(_) => None,
        }
    }

    /// The counterexample a `refuted` item carries, from whichever engine
    /// settled it.
    pub fn counterexample(&self) -> Option<&TemporalCounterexample> {
        self.model_check
            .as_ref()
            .and_then(|record| record.counterexample.as_deref())
            .or_else(|| {
                self.zone_check
                    .as_ref()
                    .and_then(|record| record.counterexample.as_ref())
            })
    }

    /// The counterexample a `refuted` item over a protocol subject carries.
    pub fn protocol_counterexample(&self) -> Option<&TemporalCounterexample<ProtocolTransition>> {
        self.protocol_check
            .as_ref()
            .and_then(|record| record.counterexample.as_deref())
    }

    /// The outcome item (FR-286) this record writes, with its counterexample
    /// spelled over `package`: the item [`analyze_item`] writes for the same
    /// record, so `analyze` and `prove` agree. `None` for a record settled by
    /// a disposition, which the driver writes from its own disposition and
    /// diagnostic. Consumes the parent so a protocol source link cannot outlive
    /// the terminal diagnostic storage moved into the item.
    #[implements("FR-286-AC-14", "FSpec-FR-331-AC-87")]
    #[implements("FR-621-AC-42")]
    pub fn outcome_item(
        mut self,
        package: &CheckedPackage,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Option<Result<OutcomeItem, OutcomeItemError>> {
        self.outcome_item_using(Some(package), output_owner)
    }

    #[implements("FR-286-AC-14", "FSpec-FR-331-AC-87")]
    fn outcome_item_using(
        &mut self,
        package: Option<&CheckedPackage>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Option<Result<OutcomeItem, OutcomeItemError>> {
        let kind = self
            .counterexample()
            .map(|counterexample| &counterexample.kind)
            .or_else(|| {
                self.protocol_counterexample()
                    .map(|counterexample| &counterexample.kind)
            });
        let undefined = undefined_cause(kind, self.value_check.as_deref());
        let wire = self.spell(package).transpose();
        let terminal = match &mut self.settlement {
            AnalysisSettlement::Terminal(terminal) => terminal.as_mut(),
            AnalysisSettlement::Disposed(_) => return None,
        };
        Some(
            wire.map_err(OutcomeItemError::from)
                .and_then(|wire| {
                    OutcomeItem::from_analyze_using(terminal, wire, undefined, output_owner)
                })
                .map(|item| {
                    if let Some(owner) = &self.recording_owner {
                        item.with_shared_recording_output(owner.publication.clone())
                    } else {
                        if let Some(output) = &self.shared_recording_output {
                            item.with_shared_recording_output(output.clone())
                        } else if let Some(output) = self.protocol_conformance.take() {
                            item.with_protocol_conformance(output)
                        } else {
                            item
                        }
                    }
                })
                .map(|item| item.with_outcome_diagnostics(self.item_diagnostics.clone())),
        )
    }
}

impl<Record: std::borrow::Borrow<TerminalRecord>> AnalyzeRecord<Record> {
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    fn resolve_diagnostic_source<'a>(
        &'a self,
        source: Option<&'a ProtocolDiagnosticSource>,
    ) -> Result<Option<&'a fsl_replay::RecordedDiagnosticStream>, MissingTerminalDiagnostic> {
        match source {
            None => Ok(None),
            Some(ProtocolDiagnosticSource::Owned(stream)) => Ok(Some(stream)),
            Some(ProtocolDiagnosticSource::Terminal) => self
                .terminal_holder()
                .map(|terminal| -> &TerminalRecord { terminal.borrow() })
                .filter(|terminal| terminal.request_index() == self.request_index)
                .and_then(TerminalRecord::load_buffering_diagnostics)
                .map(Some)
                .ok_or(MissingTerminalDiagnostic {
                    request_index: self.request_index,
                }),
        }
    }
    /// Borrow the model's original diagnostic stream from its canonical owning terminal.
    ///
    /// # Errors
    /// An absent or differently indexed terminal cannot satisfy a source link.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    pub fn model_load_buffering_diagnostics(
        &self,
    ) -> Result<Option<&fsl_replay::RecordedDiagnosticStream>, MissingTerminalDiagnostic> {
        self.resolve_diagnostic_source(
            self.model_check
                .as_ref()
                .and_then(|model| model.load_buffering_diagnostics.as_ref()),
        )
    }
    /// Borrow the protocol's original diagnostic stream from its canonical owning terminal.
    ///
    /// # Errors
    /// An absent or differently indexed terminal cannot satisfy a source link.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    pub fn protocol_load_buffering_diagnostics(
        &self,
    ) -> Result<Option<&fsl_replay::RecordedDiagnosticStream>, MissingTerminalDiagnostic> {
        self.resolve_diagnostic_source(
            self.protocol_check
                .as_ref()
                .and_then(|model| model.load_buffering_diagnostics.as_ref()),
        )
    }
}

/// The cause of a claim evaluation undefined at a state: where and why. An
/// item so refuted is `refuted`, category violation, with cause
/// `undefined-evaluation`, never the `undefined` label (FR-281).
fn undefined_cause(
    kind: Option<&CounterexampleKind>,
    value: Option<&value_check::ValueCounterexample>,
) -> Option<(String, String)> {
    if let Some(undefined) = value.and_then(|found| found.reproduced.violation().undefined.as_ref())
    {
        return Some((
            format!(
                "node {}, occurrence {}/{}",
                undefined.locus.node(),
                undefined.locus.origin().role().as_str(),
                undefined.locus.origin().ordinal()
            ),
            undefined.reason.to_owned(),
        ));
    }
    match kind? {
        CounterexampleKind::UndefinedEvaluation(evaluation) => Some((
            format!(
                "position {}, state {}",
                evaluation.site.position,
                evaluation.site.state_key.hex()
            ),
            fsl_replay::undefined_reason(&evaluation.cause).to_owned(),
        )),
        CounterexampleKind::Formula
        | CounterexampleKind::Deadlock
        | CounterexampleKind::Race(_)
        | CounterexampleKind::TimeLock
        | CounterexampleKind::LoopProof(_) => None,
    }
}

impl Counterexample {
    /// Where and why this counterexample's claim evaluation was undefined,
    /// when it was.
    fn undefined_cause(&self) -> Option<(String, String)> {
        match self {
            Self::Temporal { counterexample, .. } => {
                undefined_cause(Some(&counterexample.kind), None)
            }
            Self::Protocol { counterexample, .. } => {
                undefined_cause(Some(&counterexample.kind), None)
            }
            Self::Assignments(found) => undefined_cause(None, Some(found)),
            Self::Probabilistic(_)
            | Self::Hyper(_)
            | Self::Contract(_)
            | Self::StateGraph(_)
            | Self::GlobalConformance(_)
            | Self::ScheduleMiss(_)
            | Self::InterfaceMismatch(_)
            | Self::Hybrid(_)
            | Self::TaskProduct(_)
            | Self::ProtocolAnalysis(_)
            | Self::FiniteHyper(_) => None,
        }
    }
}

/// FR-281: run `items` on `engines` and settle each as one record, in
/// request order. Every item has a record: an item settled by a disposition
/// other than `supported` runs no engine, and an item whose `Supported`
/// candidate `engines` does not hold, or holds without advertising the
/// item's kind and mode, settles `invalid-request`.
/// This grantless entry refuses the whole group before dispatch if an item
/// requires diagnostic policy; its records then state `invalid-request`.
/// Such requests use [`analyze_items_with_diagnostics`] with an explicit grant.
#[implements("FR-1052-AC-15")]
#[implements("FSpec-FR-520-AC-11")]
pub fn analyze_items(
    engines: &Engines,
    items: Vec<AnalyzeItem<'_>>,
    cancel: &Cancel,
    certification: CertificationPolicy,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Vec<AnalyzeRecord>, AnalyzeRefusal> {
    // This entry has no diagnostic grant. A missing required policy invalidates
    // the whole group before even unrelated item or provider work dispatches.
    // FR-281's Rust API still returns one disposition record for each item.
    if diagnostics::required_grant_at(engines, &items).is_some() {
        return Ok(items
            .into_iter()
            .map(|item| {
                AnalyzeRecord::of(
                    item.index,
                    AnalysisSettlement::Disposed(Disposed {
                        kind: DispositionKind::InvalidRequest,
                        backend: None,
                        diagnostic: Some(DispositionDiagnostic {
                            code: CatalogCode::new("invalid_runtime_input", "missing-member"),
                            payload: Payload::None,
                        }),
                    }),
                )
            })
            .collect());
    }
    analyze_items_with_context(
        engines,
        items,
        cancel,
        certification,
        None,
        output_admission,
    )
}

/// Admit explicit diagnostic policy before dispatching any native request item.
/// The one owner spans all ordinary and component items of this invocation.
///
/// # Errors
/// Refuses a missing grant before any applicable native item dispatches.
#[implements("FSpec-FR-520-AC-11", "FSpec-FR-520-AC-12")]
pub fn analyze_items_with_diagnostics(
    engines: &Engines,
    items: Vec<AnalyzeItem<'_>>,
    cancel: &Cancel,
    certification: CertificationPolicy,
    grant: Option<DiagnosticGrant>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Vec<AnalyzeRecord>, AnalyzeRefusal> {
    diagnostics::admit_request(engines, &items, grant.as_ref())?;
    let owned = grant.map(|grant| (grant.budget(cancel), grant));
    let context = owned.as_ref().map(|(budget, grant)| (budget, grant));
    analyze_items_with_context(
        engines,
        items,
        cancel,
        certification,
        context,
        output_admission,
    )
}

#[implements("FSpec-FR-520-AC-12", "FSpec-FR-331-AC-81", "FR-1065-AC-9")]
fn analyze_items_with_context(
    engines: &Engines,
    items: Vec<AnalyzeItem<'_>>,
    cancel: &Cancel,
    certification: CertificationPolicy,
    diagnostic: Option<DiagnosticExecution<'_>>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Vec<AnalyzeRecord>, AnalyzeRefusal> {
    let mut settled = crate::provider::settle_items(engines, &items, cancel, output_admission)
        .map_err(AnalyzeRefusal::ProviderOutputAdmission)?;
    let records: Vec<AnalyzeRecord> = items
        .into_iter()
        .map(|item| {
            run(
                engines,
                item,
                cancel,
                &mut settled,
                diagnostic,
                output_admission,
            )
        })
        .collect::<Result<_, _>>()?;
    apply_certification_policy(certification, records, output_admission)
}

/// The occurrence, request index, temporal form and method of one state-graph
/// item built through [`test_support_state_graph_item`].
#[cfg(feature = "test-support")]
#[derive(Clone, Copy)]
pub struct StateGraphItemTarget<'a> {
    /// The occurrence the item checks.
    pub key: &'a OccurrenceKey,
    /// The request index of the item.
    pub index: RequestIndex,
    /// The temporal form requested.
    pub form: &'a TemporalItem,
    /// The requested method, if any.
    pub method: Option<&'a str>,
}

/// Run one state-graph item through the real analyze settlement path.
///
/// This adapter is available only to integration tests that exercise the
/// package-backed state-graph item constructor directly.
#[cfg(feature = "test-support")]
pub fn test_support_state_graph_item<'a>(
    engines: &Engines,
    analysis: &RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    target: &StateGraphItemTarget<'_>,
    cancel: &Cancel,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Option<AnalyzeRecord>, AnalyzeRefusal> {
    let Some(item) = state_graph_item::state_graph_item(
        analysis,
        binding,
        limits,
        provision,
        target.key,
        target.index,
        target.form,
        target.method,
    ) else {
        return Ok(None);
    };
    Ok(analyze_items(
        engines,
        vec![item],
        cancel,
        fsl_replay::CertificationPolicy::AdmitAny,
        output_admission,
    )?
    .into_iter()
    .next())
}

/// The caller's requiredness for one request index.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RequestRequirement {
    /// The request index.
    pub index: RequestIndex,
    /// Whether complete aggregate success needs this item.
    pub required: bool,
}

/// Whether complete aggregate success remains attainable (FR-507-AC-5).
/// Complete success itself is a downstream result and is never granted here.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Aggregate {
    /// Every required request index settled an FR-331 terminal record.
    Attainable,
    /// A required request index settled no terminal record (it was refused by
    /// a disposition, for example `invalid_capability`/`inapplicable-kind`),
    /// so complete success is out of reach. Names the first such index.
    Unavailable {
        /// The first required request index with no terminal record.
        request_index: RequestIndex,
    },
}

/// A request index the join of records to requirements cannot account for.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum AggregateGap {
    /// The same request index appears twice, among requirements or records.
    #[error("request index {0:?} appears more than once")]
    Duplicate(RequestIndex),
    /// A requirement has no record.
    #[error("request index {0:?} has no record")]
    Missing(RequestIndex),
    /// A record has no requirement.
    #[error("request index {0:?} was not requested")]
    Unexpected(RequestIndex),
}

/// Join `records` to the caller's `requirements` by request index and derive
/// aggregate availability from the settled records, not from any
/// pre-analysis disposition (FR-507-AC-5). An optional item never makes the
/// aggregate unavailable. A duplicate, missing or unexpected index yields no
/// aggregate.
pub fn aggregate(
    requirements: &[RequestRequirement],
    records: &[AnalyzeRecord],
) -> Result<Aggregate, AggregateGap> {
    let mut required = std::collections::BTreeMap::new();
    for requirement in requirements {
        if required
            .insert(requirement.index, requirement.required)
            .is_some()
        {
            return Err(AggregateGap::Duplicate(requirement.index));
        }
    }
    let mut settled = std::collections::BTreeMap::new();
    for record in records {
        if !required.contains_key(&record.request_index) {
            return Err(AggregateGap::Unexpected(record.request_index));
        }
        if settled
            .insert(record.request_index, record.terminal().is_some())
            .is_some()
        {
            return Err(AggregateGap::Duplicate(record.request_index));
        }
    }
    if let Some(index) = required.keys().find(|index| !settled.contains_key(index)) {
        return Err(AggregateGap::Missing(*index));
    }
    Ok(required
        .iter()
        .find(|(index, needed)| **needed && !settled[*index])
        .map_or(Aggregate::Attainable, |(index, _)| Aggregate::Unavailable {
            request_index: *index,
        }))
}

/// Analyze the negotiated items over one admitted checked-package subject
/// (FR-281). The binding is admitted before any engine item runs.
/// The FR-331 terminal record each of `records` settles, in request order: a
/// record settled by a disposition is written from that disposition and its
/// diagnostic, as FR-281 states.
pub fn terminal_records(records: Vec<AnalyzeRecord>) -> Vec<TerminalRecord> {
    records.into_iter().map(into_terminal).collect()
}

/// The terminal records of `records` and, for each `refuted` one, its one
/// counterexample (FR-281). A counterexample with no wire spelling is no
/// reproduced evidence of FR-286's form, so its item settles `failed`, an
/// engine fault, and the rest of the document is unaffected.
pub fn split_records(
    records: Vec<AnalyzeRecord>,
    package: &CheckedPackage,
) -> (Vec<TerminalRecord>, Vec<ItemCounterexample>) {
    split_records_over(records, Some(package))
}

/// [`split_records`] over the checked package `package` of the source route,
/// or over none on the package route (FR-850), whose value-validity
/// counterexample over Boolean and integer parameters is spelled without a
/// checked graph and any other fails unspelled.
pub(crate) fn split_records_over(
    records: Vec<AnalyzeRecord>,
    package: Option<&CheckedPackage>,
) -> (Vec<TerminalRecord>, Vec<ItemCounterexample>) {
    let (records, counterexamples, _) = split_records_over_retaining(records, package);
    (records, counterexamples)
}

#[implements("FR-621-AC-42")]
pub(crate) fn split_records_retaining(
    records: Vec<AnalyzeRecord>,
    package: &CheckedPackage,
) -> (
    Vec<TerminalRecord>,
    Vec<ItemCounterexample>,
    Vec<RecordingSettlement>,
) {
    split_records_over_retaining(records, Some(package))
}

#[implements("FR-621-AC-42")]
pub(crate) fn split_records_over_retaining(
    records: Vec<AnalyzeRecord>,
    package: Option<&CheckedPackage>,
) -> (
    Vec<TerminalRecord>,
    Vec<ItemCounterexample>,
    Vec<RecordingSettlement>,
) {
    let mut terminals = Vec::with_capacity(records.len());
    let mut counterexamples = Vec::new();
    let mut recording_settlements = Vec::new();
    for mut record in records {
        if let Some(graph) = record.state_graph.take() {
            let (terminal, retained) = into_terminal_with_recording(record);
            recording_settlements.extend(retained);
            if let Some(backend) = terminal.backend().cloned() {
                counterexamples.push(ItemCounterexample {
                    request_index: terminal.request_index(),
                    backend,
                    wire: Ok(graph
                        .counterexample
                        .clone()
                        .unwrap_or(serde_json::Value::Null)),
                    counterexample: Counterexample::StateGraph(graph),
                });
            }
            terminals.push(terminal);
            continue;
        }
        let prepared_wire = record.recording_owner.as_mut().and_then(|owner| {
            if owner.preparation_refusal.is_some() {
                None
            } else {
                owner.counterexample_wire.take()
            }
        });
        let (wire, native_backend) = match prepared_wire {
            Some((wire, backend)) => (Some(Ok(wire)), Some(backend)),
            None => (record.spell(package), None),
        };
        let counterexample = record.take_counterexample();
        let (mut terminal, retained) = into_terminal_with_recording(record);
        recording_settlements.extend(retained);
        if matches!(terminal.value(), TerminalValue::Refuted) {
            if let (Some(Err(_)), Some(backend)) = (&wire, terminal.backend()) {
                terminal = TerminalRecord::failed(terminal.request_index(), backend.clone());
            } else if let (Some(counterexample), Some(wire), Some(backend)) =
                (counterexample, wire, terminal.backend())
            {
                counterexamples.push(ItemCounterexample {
                    request_index: terminal.request_index(),
                    backend: native_backend.unwrap_or_else(|| backend.clone()),
                    wire,
                    counterexample,
                });
            }
        }
        terminals.push(terminal);
    }
    (terminals, counterexamples, recording_settlements)
}

fn into_terminal(record: AnalyzeRecord) -> TerminalRecord {
    terminal_from_settlement(record.request_index, record.settlement)
}

#[implements("FR-621-AC-42")]
fn into_terminal_with_recording(
    record: AnalyzeRecord,
) -> (TerminalRecord, Option<RecordingSettlement>) {
    let AnalyzeRecord {
        request_index,
        settlement,
        accounting,
        recording_owner,
        ..
    } = record;
    let terminal = terminal_from_settlement(request_index, settlement);
    let retained = recording_owner.map(|owner| RecordingSettlement {
        native_prefixes: owner.native_prefixes,
        counterexample_owner: owner.counterexample_owner,
        preparation_refusal: owner.preparation_refusal,
        payload: owner.payload,
        request_index,
        accounting: owner.accounting.record(accounting),
        assessment: owner.assessment,
        publication: owner.publication,
    });
    (terminal, retained)
}

#[implements("FR-621-AC-10")]
fn terminal_from_settlement(
    request_index: RequestIndex,
    settlement: AnalysisSettlement,
) -> TerminalRecord {
    match settlement {
        AnalysisSettlement::Terminal(terminal) => *terminal,
        AnalysisSettlement::Disposed(disposed) => {
            let detail = disposed
                .diagnostic
                .as_ref()
                .map(|diagnostic| diagnostic.payload.detail())
                .unwrap_or_default();
            let diagnostic = disposed
                .diagnostic
                .map(|diagnostic| diagnostic.code)
                .unwrap_or(CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                ));
            match disposed.kind {
                DispositionKind::RequiresBound | DispositionKind::Unsupported => {
                    TerminalRecord::disposition_unsupported_by(
                        request_index,
                        disposed.backend,
                        diagnostic,
                        detail,
                    )
                }
                DispositionKind::InvalidRequest => TerminalRecord::disposition_invalid_request_by(
                    request_index,
                    disposed.backend,
                    diagnostic,
                    detail,
                ),
            }
        }
    }
}

#[cfg(test)]
mod terminal_from_settlement_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-621-AC-10")]
    fn disposition_projection_preserves_the_deciding_backend_only_when_present() {
        let backend = BackendId::new("engine-that-refused");
        let diagnostic = || {
            Some(DispositionDiagnostic {
                code: CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                payload: Payload::None,
            })
        };
        let refusal = into_terminal(AnalyzeRecord::of(
            RequestIndex::new(0),
            AnalysisSettlement::Disposed(Disposed {
                kind: DispositionKind::Unsupported,
                backend: Some(backend.clone()),
                diagnostic: diagnostic(),
            }),
        ));
        assert_eq!(refusal.backend(), Some(&backend));
        assert!(refusal.settled_by_disposition());

        let (admission, retained) = into_terminal_with_recording(AnalyzeRecord::of(
            RequestIndex::new(1),
            AnalysisSettlement::Disposed(Disposed {
                kind: DispositionKind::InvalidRequest,
                backend: None,
                diagnostic: diagnostic(),
            }),
        ));
        assert_eq!(admission.backend(), None);
        assert!(admission.settled_by_disposition());
        assert!(retained.is_none());
    }
}

#[implements("FR-281-AC-1")]
#[implements("FR-226-AC-13", "FR-276-AC-4")]
#[implements("FSpec-FR-331-AC-81")]
#[implements("FSpec-FR-520-AC-12")]
#[implements("FR-621-AC-37")]
#[implements("FR-895-AC-58", "FR-621-AC-42")]
fn run(
    engines: &Engines,
    item: AnalyzeItem<'_>,
    cancel: &Cancel,
    settled: &mut crate::provider::Settled,
    diagnostic_execution: Option<DiagnosticExecution<'_>>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<AnalyzeRecord, AnalyzeRefusal> {
    let diagnostic_route = item.diagnostic_applicable(engines);
    let AnalyzeItem {
        index,
        kind,
        family,
        mode,
        disposition,
        diagnostic,
        work,
        required: _,
        claim,
        hybrid,
        operation_contract_finite_bound_available,
        diagnostic_grant_required: _,
    } = item;
    let record = |settlement| Ok::<_, AnalyzeRefusal>(AnalyzeRecord::of(index, settlement));
    let disposed = |kind, diagnostic| {
        record(AnalysisSettlement::Disposed(Disposed {
            kind,
            backend: None,
            diagnostic,
        }))
    };
    if family.is_none_or(|family| !kind.applies_to_declaration(family)) {
        let diagnostic = DispositionDiagnostic {
            code: CatalogCode::new("invalid_capability", "inapplicable-kind"),
            payload: Payload::Inapplicable {
                request_index: index,
                capability: kind,
                family,
            },
        };
        return disposed(DispositionKind::InvalidRequest, Some(diagnostic));
    }
    if hybrid {
        match &disposition {
            RouteDisposition::Unsupported if !engines.has_hybrid_candidate() => {
                return record(terminal(TerminalRecord::hybrid_provider_absent(index)));
            }
            RouteDisposition::Supported(candidate)
                if engines.get(candidate.id()).is_none_or(|engine| {
                    engine.hybrid_provider().is_none() && engine.hybrid_exchange().is_none()
                }) =>
            {
                return record(terminal(TerminalRecord::hybrid_tool_unavailable(
                    index,
                    candidate.id().clone(),
                )));
            }
            _ => {}
        }
    }
    let candidate = match disposition {
        RouteDisposition::Supported(candidate) => candidate,
        RouteDisposition::RequiresBound => {
            return disposed(DispositionKind::RequiresBound, diagnostic)
        }
        RouteDisposition::Unsupported => return disposed(DispositionKind::Unsupported, diagnostic),
        RouteDisposition::InvalidRequest => {
            return disposed(DispositionKind::InvalidRequest, diagnostic);
        }
    };
    let backend = candidate.id().clone();
    let Some(engine) = engines.get(&backend) else {
        return disposed(
            DispositionKind::InvalidRequest,
            Some(DispositionDiagnostic {
                code: NegotiationCause::UnknownBackend(backend.clone()).code(),
                payload: Payload::Backend(backend),
            }),
        );
    };
    if !engine.modes(kind).contains(&mode) {
        return disposed(
            DispositionKind::InvalidRequest,
            Some(DispositionDiagnostic {
                code: CatalogCode::new("invalid_capability", "inconsistent-candidates"),
                payload: Payload::Inconsistent {
                    candidate: backend,
                    kind,
                    mode,
                },
            }),
        );
    }
    // A supported item with no work is one whose item adapter built no
    // evaluator for its target. On the package route that includes the
    // operation-contract items `document::package_run`'s documentation lists
    // as settling `unsupported` (QSL-2934).
    let Some(work) = work else {
        return disposed(DispositionKind::Unsupported, Some(unsupported_kind(kind)));
    };
    if let Some(source) = cancel.cause() {
        return record(terminal(TerminalRecord::incomplete(
            index,
            backend,
            IncompleteCause::Cancelled { source },
        )));
    }
    let report = match work {
        ItemWork::Engine(work) => work(
            cancel,
            engine,
            claim.as_ref(),
            diagnostic_execution.filter(|_| diagnostic_route),
            output_admission,
        )?,
        ItemWork::Provider(work) => {
            crate::provider::finish(*work, settled.remove(&index), cancel, engine)
        }
    };
    let report = match (report, kind, operation_contract_finite_bound_available) {
        (
            EngineReport::Refused(Refusal::RequiresBound),
            Capability::OperationContract,
            Some(finite_bound_available),
        ) => EngineReport::Refused(Refusal::OperationContractRequiresBound {
            finite_bound_available,
        }),
        (report, _, _) => report,
    };
    settle_finished_report(
        index,
        kind,
        engine,
        report,
        cancel,
        claim,
        diagnostic_route,
        backend,
        output_admission,
    )
}

pub(crate) fn is_replay_materialization_failure(error: &fsl_replay::ReplayRefusal) -> bool {
    matches!(
        error,
        fsl_replay::ReplayRefusal::OutputAdmission(_)
            | fsl_replay::ReplayRefusal::ReplayMaterializationHostAllocationFailed { .. }
            | fsl_replay::ReplayRefusal::ReplayMaterializationReservationSizeOverflow
    )
}

fn has_replay_materialization_failure(report: &EngineReport) -> bool {
    match report {
        EngineReport::Refused(Refusal::ReplayMaterialization(_)) => true,
        EngineReport::Accounted { original, .. }
        | EngineReport::RecordingIdentity { original, .. }
        | EngineReport::ConsumingUse { original, .. } => {
            has_replay_materialization_failure(original)
        }
        _ => false,
    }
}

/// The original final verdict/cancellation and shared main-record settlement.
/// Native scoped settlement calls this BEFORE H; ordinary run immediately uses
/// this same policy after engine work. No diagnostic stop becomes a verdict.
#[allow(
    clippy::too_many_arguments,
    reason = "Move the original routing, claim and backend metadata without a second context holder"
)]
#[implements("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-785-AC-2")]
fn settle_finished_report(
    index: RequestIndex,
    kind: Capability,
    engine: &Engine,
    report: EngineReport,
    cancel: &Cancel,
    claim: Option<OccurrenceKey>,
    diagnostic_route: bool,
    backend: BackendId,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<AnalyzeRecord, AnalyzeRefusal> {
    if has_replay_materialization_failure(&report) {
        return settle(index, kind, engine, report, output_admission);
    }
    let record = |settlement| AnalyzeRecord::of(index, settlement);
    // Protocol settlement captures genuine request cancellation before its
    // diagnostic phase. Later diagnostic work cannot acquire authority over
    // that settled verdict (FR-226). Other engines keep FR-276's request-trip
    // rule; a genuine verdict-phase cancellation remains authoritative.
    let verdict_cancel = match &report {
        // The native recording owner already settled its original cancellation,
        // resource stop or result. Preserve that terminal and its admitted rows;
        // later cancellation belongs to contextual result acquisition.
        EngineReport::GlobalConformance(report) if report.recording_owner.is_some() => None,
        _ => verdict_cancellation(&report)
            .map_or_else(|| cancel.tripped(), |settled| settled.cause()),
    };
    if let Some(source) = verdict_cancel {
        // The engine ran: keep its accounting owner so the incomplete item
        // still reports its limits, warnings and tool (FR-621-AC-37).
        let (terminal_record, owner) = if matches!(report, EngineReport::Provider(_)) {
            let ran = settle(index, kind, engine, report, output_admission)?;
            (
                TerminalRecord::incomplete(index, backend, IncompleteCause::Cancelled { source }),
                Some(ran.accounting),
            )
        } else {
            let owner = retained_accounting(&report).cloned();
            (cancelled_terminal(report, index, backend, source), owner)
        };
        let mut cancelled = record(terminal(terminal_record));
        cancelled.diagnostic_route = diagnostic_route;
        // Only a result-settled owner carries over: a report `settle` turned
        // into a disposition holds disposition identity, which the cancelled
        // (result-settled) item must not inherit.
        if let Some(Ok(owner)) = owner {
            if owner.settled_by() == fsl_replay::outcome::accounting::AccountingSettlement::Result {
                cancelled.accounting = Ok(owner);
            }
        }
        accounting::finish(&mut cancelled, engine, output_admission);
        return Ok(cancelled);
    }
    let mut record = AnalyzeRecord {
        claim,
        diagnostic_route,
        ..settle(index, kind, engine, report, output_admission)?
    };
    accounting::finish(&mut record, engine, output_admission);
    Ok(record)
}

/// The native verdict boundary, before independently owned diagnostics.
/// Finite replay and behavior conformance carry the same original native
/// settlement as a direct protocol item; their adapters do not gain a later
/// cancellation authority merely by wrapping that settlement.
#[implements("FR-226-AC-13", "FR-276-AC-4")]
fn verdict_cancellation(
    report: &EngineReport,
) -> Option<fsl_foundation::budget::VerdictCancellation> {
    let mut report = report;
    while let EngineReport::Accounted { original, .. }
    | EngineReport::RecordingIdentity { original, .. }
    | EngineReport::ConsumingUse { original, .. } = report
    {
        report = original;
    }
    match report {
        EngineReport::Protocol(record, _) => record.verdict_cancellation(),
        EngineReport::FiniteReplay(report) => {
            use crate::protocol_analysis::FiniteReplayReport;
            match report.as_ref() {
                FiniteReplayReport::Claim(claim) => claim
                    .refuted
                    .as_ref()
                    .and_then(|refuted| refuted.record.verdict_cancellation()),
                FiniteReplayReport::UndefinedStep { refuted, .. } => {
                    refuted.record.verdict_cancellation()
                }
                FiniteReplayReport::Replayed(_) | FiniteReplayReport::Declined { .. } => None,
            }
        }
        EngineReport::GlobalConformance(report) => report.terminal.verdict_cancellation(),
        _ => None,
    }
}

/// The accounting owner a report already carries, outermost first.
#[implements("FR-621-AC-37")]
fn retained_accounting(
    report: &EngineReport,
) -> Option<
    &Result<
        fsl_replay::outcome::accounting::ItemAccounting,
        fsl_replay::outcome::accounting::AccountingError,
    >,
> {
    match report {
        EngineReport::Accounted { accounting, .. } => Some(accounting),
        EngineReport::RecordingIdentity { original, .. }
        | EngineReport::ConsumingUse { original, .. } => retained_accounting(original),
        _ => None,
    }
}

/// Preserve the independently owned stream when genuine verdict cancellation
/// replaces semantic evidence. Native model records are consumed directly,
/// avoiding their ordinary terminal projection after a stop.
#[implements("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-82")]
fn cancelled_terminal(
    report: EngineReport,
    index: RequestIndex,
    backend: BackendId,
    source: filament_exact::CancelCause,
) -> TerminalRecord {
    match report {
        EngineReport::Accounted { original, .. }
        | EngineReport::RecordingIdentity { original, .. }
        | EngineReport::ConsumingUse { original, .. } => {
            cancelled_terminal(*original, index, backend, source)
        }
        EngineReport::Protocol(record, _) => record.into_cancelled_terminal(index, backend, source),
        EngineReport::FiniteReplay(report) => {
            use crate::protocol_analysis::FiniteReplayReport;
            match *report {
                FiniteReplayReport::Claim(claim) => match claim.refuted {
                    Some(refuted) => refuted
                        .record
                        .into_cancelled_terminal(index, backend, source),
                    None => TerminalRecord::incomplete(
                        index,
                        backend,
                        IncompleteCause::Cancelled { source },
                    ),
                },
                FiniteReplayReport::UndefinedStep { refuted, .. } => refuted
                    .record
                    .into_cancelled_terminal(index, backend, source),
                FiniteReplayReport::Replayed(_) | FiniteReplayReport::Declined { .. } => {
                    TerminalRecord::incomplete(
                        index,
                        backend,
                        IncompleteCause::Cancelled { source },
                    )
                }
            }
        }
        EngineReport::GlobalConformance(report) => report.terminal.into_cancelled(source),
        _ => TerminalRecord::incomplete(index, backend, IncompleteCause::Cancelled { source }),
    }
}

fn terminal(record: TerminalRecord) -> AnalysisSettlement {
    AnalysisSettlement::Terminal(Box::new(record))
}

#[implements("FR-281-AC-11")]
fn settle_reference_output_error(
    index: RequestIndex,
    backend: BackendId,
    error: Box<fsl_replay::ReferenceOutputError>,
) -> AnalyzeRecord {
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_replay::{ReferenceCodecError, ReferenceOutputError};

    let code = error.catalog_code();
    let classified = if let Some(source) = error.cancellation() {
        TerminalRecord::incomplete(index, backend, IncompleteCause::Cancelled { source })
    } else if let ReferenceOutputError::Codec(ReferenceCodecError::Key {
        source: ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Limit(limit)),
        ..
    }) = error.as_ref()
    {
        TerminalRecord::incomplete(
            index,
            backend,
            IncompleteCause::LimitReached {
                limit: fsl_replay::ModelCheckLimit::IdentityInputBytes,
                value: limit.configured_bound(),
                required: None,
            },
        )
    } else {
        match fsl_foundation::Code::from_code(code.code()).map(|code| code.category()) {
            Some(filament_semantic_value::catalog::Category::Incomplete) => {
                TerminalRecord::incomplete(index, backend, IncompleteCause::ResourceExhausted)
            }
            Some(filament_semantic_value::catalog::Category::InternalFailure) => {
                TerminalRecord::failed(index, backend)
            }
            _ => TerminalRecord::declined_with(
                index,
                backend,
                ProofRefusalCause::InvalidInput,
                DeclineCode::Fsl(
                    fsl_foundation::Code::from_code(code.code())
                        .unwrap_or(fsl_foundation::Code::InvalidRuntimeInput),
                ),
                code,
            ),
        }
    }
    .with_reference_output_error(&error);
    let mut settled = AnalyzeRecord::of(index, terminal(classified));
    settled.reference_output_error = Some(error);
    settled
}

enum NativeModelRetention<T: fsl_eval::simulation::SubjectTransition> {
    Metadata {
        original: Box<ModelCheckRecord<T>>,
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    Terminal(fsl_replay::ModelCheckTerminalRetentionError<T>),
}

/// Settle a model-check record without re-entering the large report dispatcher.
#[implements("FR-531-AC-30")]
fn settle_model_record(
    model: Box<ModelCheckRecord<ModelTransition>>,
    index: RequestIndex,
    backend: BackendId,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<AnalyzeRecord, AnalyzeRefusal> {
    let (terminal_record, model) =
        retain_model_record(model, index, backend, owner).map_err(model_retention_refusal)?;
    Ok(AnalyzeRecord {
        model_check: Some(model),
        ..AnalyzeRecord::of(index, terminal(terminal_record))
    })
}

#[implements("FR-226-AC-6", "FR-226-AC-16")]
fn retain_model_record<T: fsl_eval::simulation::SubjectTransition>(
    model: Box<ModelCheckRecord<T>>,
    index: RequestIndex,
    backend: BackendId,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<
    (
        TerminalRecord,
        Box<ModelCheckRecord<T, ProtocolDiagnosticSource>>,
    ),
    NativeModelRetention<T>,
> {
    // Preserve the canonical evidence-validation precedence over materialization.
    if matches!(model.value.native_value(), TerminalValue::Refuted)
        && model.counterexample.is_none()
    {
        return Err(NativeModelRetention::Terminal(
            fsl_replay::ModelCheckTerminalRetentionError::Terminal {
                original: *model,
                refusal: fsl_replay::TerminalRecordRefusal::RefutedWithoutCounterexample,
            },
        ));
    }
    if let Err(failure) = owner.admit_output_materialization(std::mem::size_of::<
        ModelCheckRecord<T, ProtocolDiagnosticSource>,
    >()) {
        return Err(NativeModelRetention::Metadata {
            original: model,
            failure,
        });
    }
    let (terminal, original) = (*model)
        .into_terminal_retaining(index, backend, owner, |stream| {
            stream.map(|_| ProtocolDiagnosticSource::Terminal)
        })
        .map_err(NativeModelRetention::Terminal)?;
    Ok((terminal, Box::new(original)))
}

fn model_retention_refusal(error: NativeModelRetention<ModelTransition>) -> AnalyzeRefusal {
    match error {
        NativeModelRetention::Metadata { original, failure } => {
            AnalyzeRefusal::ModelMetadataRetention { original, failure }
        }
        NativeModelRetention::Terminal(error) => AnalyzeRefusal::ModelTerminalRetention(error),
    }
}

fn protocol_retention_refusal(error: NativeModelRetention<ProtocolTransition>) -> AnalyzeRefusal {
    match error {
        NativeModelRetention::Metadata { original, failure } => {
            AnalyzeRefusal::ProtocolMetadataRetention { original, failure }
        }
        NativeModelRetention::Terminal(error) => AnalyzeRefusal::ProtocolTerminalRetention(error),
    }
}

/// FR-941 "Formula claims": the terminal record the deciding required
/// clause's reading `evaluation` settles when it refutes nothing. A reading
/// that refutes carries its counterexample and settles through EN-1's record.
#[derive(Debug)]
enum ClaimTerminalRefusal {
    UnretainedFamilyIncomplete,
}

#[implements("FR-941-AC-8")]
fn claim_terminal(
    evaluation: &Result<fsl_eval::temporal::TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
    index: RequestIndex,
    backend: BackendId,
    steps: u64,
) -> Result<TerminalRecord, ClaimTerminalRefusal> {
    use fsl_eval::temporal::TemporalOutcome as Outcome;
    use fsl_replay::{InconclusiveCause, ModelCheckLimit, UnavailabilityCause};
    Ok(match evaluation {
        Ok(Outcome::Holds) => TerminalRecord::proved_by_replay(index, backend, steps),
        Ok(Outcome::Pending) => {
            TerminalRecord::inconclusive(index, backend, InconclusiveCause::TemporalPending)
        }
        Ok(Outcome::InsufficientData(short)) => TerminalRecord::inconclusive(
            index,
            backend,
            InconclusiveCause::InsufficientData {
                count: short.data.count,
                min_count: short.data.min_count,
            },
        ),
        Ok(Outcome::MissingFairnessPremise { constraint }) => TerminalRecord::unsupported(
            index,
            backend,
            UnavailabilityCause::MissingFairnessPremise {
                constraint: constraint.clone(),
            },
        ),
        Ok(Outcome::Incomplete(incomplete)) => TerminalRecord::incomplete(
            index,
            backend,
            IncompleteCause::LimitReached {
                limit: ModelCheckLimit::EvaluationMeter {
                    counter: incomplete.limit_kind,
                },
                value: incomplete.limit,
                required: None,
            },
        ),
        Ok(Outcome::WindowLimitReached(reached)) => TerminalRecord::incomplete(
            index,
            backend,
            IncompleteCause::LimitReached {
                limit: ModelCheckLimit::MaxWindowValues,
                value: reached.limit,
                required: None,
            },
        ),
        Ok(Outcome::FamilyIncomplete(_)) => {
            return Err(ClaimTerminalRefusal::UnretainedFamilyIncomplete)
        }
        Ok(Outcome::FamilyIncompleteShared(cause)) => TerminalRecord::incomplete(
            index,
            backend,
            IncompleteCause::SharedFamilySemanticIncomplete(std::sync::Arc::clone(cause)),
        ),
        Err(refusal) => TerminalRecord::declined_with(
            index,
            backend,
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            refusal.catalog_code(),
        ),
        // A violated or undefined reading carries its counterexample, which
        // settles through EN-1's record; one without it broke an invariant.
        Ok(Outcome::Violated { .. } | Outcome::Undefined(_)) => {
            TerminalRecord::failed(index, backend)
        }
    })
}

/// The record names `engine`, the one `Engines` holds for the item's
/// candidate. An item's adapter and that candidate agree by construction
/// (`AnalyzeItem::new` takes the adapter's own `BackendId`); a future
/// `Engine` trait must report the backend from the engine that ran, not from
/// the item.
#[implements("FR-286-AC-43")]
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
#[implements("FR-281-AC-27")]
#[implements("FR-941-AC-8")]
#[implements("FSpec-FR-331-AC-87")]
#[implements("FR-531-AC-30")]
#[implements("FR-621-AC-42")]
fn settle(
    index: RequestIndex,
    kind: Capability,
    engine: &Engine,
    report: EngineReport,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<AnalyzeRecord, AnalyzeRefusal> {
    enum Overlay {
        Accounting(
            Box<
                Result<
                    fsl_replay::outcome::accounting::ItemAccounting,
                    fsl_replay::outcome::accounting::AccountingError,
                >,
            >,
        ),
        RecordingIdentity(fsl_replay::ConformanceRecordingIdentity),
        Clause(
            Option<ObjectReference>,
            Option<fsl_replay::NonZeno>,
            Option<fsl_replay::ReferenceOutput>,
        ),
        ConsumingUse(
            Box<fsl_package::occurrence_source::UseSourceRefusal>,
            OccurrenceKey,
        ),
        Refinement(
            Option<serde_json::Value>,
            Option<fsl_replay::ReferenceOutput>,
            Option<fsl_replay::RetainedRefinementTraceSettlement>,
        ),
    }

    // Unwrap report decorators iteratively to avoid one large stack frame per
    // adapter layer.
    let mut overlays = Vec::new();
    let mut pending_report = report;
    let report = loop {
        match pending_report {
            EngineReport::Accounted {
                original,
                accounting,
            } => {
                overlays.push(Overlay::Accounting(accounting));
                pending_report = *original;
            }
            EngineReport::RecordingIdentity { original, identity } => {
                overlays.push(Overlay::RecordingIdentity(identity));
                pending_report = *original;
            }
            EngineReport::ConsumingUse {
                original,
                failure,
                claim,
            } => {
                overlays.push(Overlay::ConsumingUse(failure, claim));
                pending_report = *original;
            }
            EngineReport::Clause(model, over, non_zeno, wire) => {
                overlays.push(Overlay::Clause(over, non_zeno, wire));
                pending_report = EngineReport::Model(model);
            }
            EngineReport::Refinement(model, steps, wire, replay) => {
                overlays.push(Overlay::Refinement(steps, wire, replay));
                pending_report = EngineReport::Model(model);
            }
            other => break other,
        }
    };
    let backend = engine.id().clone();
    let record = |settlement, model_check| AnalyzeRecord {
        model_check,
        ..AnalyzeRecord::of(index, settlement)
    };
    let disposed = |kind, diagnostic: DispositionDiagnostic, backend| {
        record(
            AnalysisSettlement::Disposed(Disposed {
                kind,
                backend: Some(backend),
                diagnostic: Some(diagnostic),
            }),
            None,
        )
    };
    let overlay_backend = backend.clone();
    let mut settled = match report {
        EngineReport::Accounted { .. }
        | EngineReport::RecordingIdentity { .. }
        | EngineReport::Clause(..)
        | EngineReport::Refinement(..) => {
            unreachable!("report decorators are unwrapped before settlement")
        }
        EngineReport::ConsumingUse { .. } => {
            unreachable!("consuming-use reports are unwrapped before settlement")
        }
        EngineReport::Hyper(hyper, wire) => {
            let (terminal_record, hyper) =
                TerminalRecord::of_hyper(index, backend, hyper, output_admission)
                    .map_err(AnalyzeRefusal::HyperTerminalRetention)?;
            AnalyzeRecord {
                hyper_check: Some(hyper),
                backend_counterexample: wire,
                ..AnalyzeRecord::of(index, terminal(terminal_record))
            }
        }
        EngineReport::Model(model) => settle_model_record(model, index, backend, output_admission)?,
        EngineReport::Value(report) => {
            let (settled_record, counterexample) = value_check::settle(*report, index, backend);
            let mut settled = record(terminal(settled_record), None);
            settled.value_check = counterexample.map(Box::new);
            settled
        }
        EngineReport::Provider(report) => {
            let provider =
                crate::provider::settle_report(*report, index, backend, engine.descriptor.origin());
            let mut settled = record(terminal(provider.record), None);
            settled.provider_diagnostic = provider.diagnostic;
            if let Some(accounting) = provider.accounting {
                settled.accounting = Ok(accounting);
            }
            match provider.counterexample {
                Some(crate::provider::ProviderCounterexample::Assignments(found)) => {
                    settled.value_check = Some(found)
                }
                Some(crate::provider::ProviderCounterexample::Contract(found)) => {
                    settled.contract_check = Some(found)
                }
                Some(crate::provider::ProviderCounterexample::Mismatch(found)) => {
                    settled.interface_mismatch = Some(found)
                }
                Some(crate::provider::ProviderCounterexample::Unusable(reason)) => {
                    settled.unusable_counterexample = Some(reason)
                }
                None => {}
            }
            settled
        }
        EngineReport::Contract(report) => {
            let (settled_record, counterexample) = contract_check::settle(*report, index, backend);
            let mut settled = record(terminal(settled_record), None);
            settled.contract_check = counterexample.map(|(found, wire)| Spelled {
                found: Box::new(found),
                wire,
            });
            settled
        }
        EngineReport::Protocol(protocol, subject) => {
            let (settled, protocol) =
                retain_model_record(protocol, index, backend, output_admission)
                    .map_err(protocol_retention_refusal)?;
            AnalyzeRecord {
                protocol_check: Some(protocol),
                protocol_subject: subject.map(|subject| *subject),
                ..AnalyzeRecord::of(index, terminal(settled))
            }
        }
        EngineReport::Statistical(statistical, output) => {
            let mut terminal_record = statistical.into_terminal(index, backend);
            if let Some(transition) = output.transition {
                terminal_record = terminal_record.with_backend_transition(transition);
            }
            if let Some(verdict) = output.verdict {
                terminal_record = terminal_record.with_backend_verdict(verdict);
            }
            record(terminal(terminal_record), None)
        }
        EngineReport::FiniteReplay(report) => {
            use crate::protocol_analysis::FiniteReplayReport;
            let mut replayed = None;
            let mut protocol_check = None;
            let mut protocol_subject = None;
            let mut finite_replay = None;
            let settled_record = match *report {
                FiniteReplayReport::Replayed(steps) => {
                    replayed = Some(steps);
                    TerminalRecord::proved_by_replay(index, backend, steps)
                }
                FiniteReplayReport::Declined {
                    cause,
                    position,
                    path,
                } => {
                    let declined = TerminalRecord::declined_with(
                        index,
                        backend,
                        ProofRefusalCause::InvalidInput,
                        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                        CatalogCode::new("invalid_runtime_input", cause),
                    );
                    let detail: serde_json::Map<String, serde_json::Value> = position
                        .map(|position| ("position".to_owned(), serde_json::json!(position)))
                        .into_iter()
                        .chain(path.map(|path| ("path".to_owned(), serde_json::json!(path))))
                        .collect();
                    if detail.is_empty() {
                        declined
                    } else {
                        declined.with_diagnostic_detail(detail)
                    }
                }
                FiniteReplayReport::Claim(mut claim) => {
                    if claim.refuted.is_none() {
                        claim.evaluation = match claim.evaluation {
                            Ok(outcome) => match outcome.try_share_family(output_admission) {
                                Ok(outcome) => Ok(outcome),
                                Err((original, failure)) => {
                                    claim.evaluation = Ok(original);
                                    return Err(AnalyzeRefusal::FiniteReplayRetention {
                                        original: claim,
                                        failure,
                                    });
                                }
                            },
                            Err(refusal) => Err(refusal),
                        };
                    }
                    let terminal = match claim.refuted.take() {
                        Some(refuted) => {
                            let (terminal, native) = retain_model_record(
                                refuted.record,
                                index,
                                backend,
                                output_admission,
                            )
                            .map_err(protocol_retention_refusal)?;
                            protocol_check = Some(native);
                            protocol_subject = refuted.subject;
                            terminal
                        }
                        None => {
                            if matches!(
                                &claim.evaluation,
                                Ok(fsl_eval::temporal::TemporalOutcome::Holds)
                            ) {
                                replayed = Some(claim.steps);
                            }
                            match claim_terminal(&claim.evaluation, index, backend, claim.steps) {
                                Ok(terminal) => terminal,
                                Err(ClaimTerminalRefusal::UnretainedFamilyIncomplete) => {
                                    return Err(AnalyzeRefusal::FiniteReplaySourcePhase(claim))
                                }
                            }
                        }
                    };
                    finite_replay = Some(FiniteReplayDetail {
                        evaluation: Some(claim.evaluation),
                        undefined_where: None,
                        undefined_cause: None,
                    });
                    terminal
                }
                FiniteReplayReport::UndefinedStep { refuted, at } => {
                    let undefined_cause =
                        refuted.record.counterexample.as_ref().and_then(|found| {
                            match &found.kind {
                                CounterexampleKind::UndefinedEvaluation(evaluation) => {
                                    Some(evaluation.cause.clone())
                                }
                                _ => None,
                            }
                        });
                    let (terminal, native) =
                        retain_model_record(refuted.record, index, backend, output_admission)
                            .map_err(protocol_retention_refusal)?;
                    protocol_check = Some(native);
                    protocol_subject = refuted.subject;
                    finite_replay = Some(FiniteReplayDetail {
                        evaluation: None,
                        undefined_where: Some(at),
                        undefined_cause,
                    });
                    terminal
                }
            };
            AnalyzeRecord {
                replayed_steps: replayed,
                protocol_check,
                protocol_subject,
                finite_replay,
                ..record(terminal(settled_record), None)
            }
        }
        EngineReport::ProtocolAnalysis(report) => {
            let (settled_record, artifact) =
                crate::protocol_analysis::settle(*report, index, backend);
            let mut settled = record(terminal(settled_record), None);
            settled.protocol_analysis = Some(Box::new(artifact));
            settled
        }
        EngineReport::GlobalConformance(report) => {
            if report.output.is_some() && report.shared_recording_output.is_some() {
                return Ok(record(
                    terminal(TerminalRecord::failed_with(
                        index,
                        backend,
                        CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                    )),
                    None,
                ));
            }
            AnalyzeRecord {
                recording_owner: report.recording_owner,
                shared_recording_output: report.shared_recording_output,
                protocol_conformance: report.output,
                protocol_conformance_counterexample: report.counterexample,
                ..record(terminal(report.terminal), None)
            }
        }
        EngineReport::FiniteHyper(report) => AnalyzeRecord {
            finite_hyper_counterexample: report.counterexample,
            ..record(terminal(report.terminal), None)
        },
        EngineReport::Exact(exact) => {
            let region_cause = match exact.as_ref() {
                exact::ExactReport::Settled(stop) => stop.region_cause(),
                _ => None,
            };
            let (settled_record, evidence, counterexample) =
                exact.settle(index, backend, output_admission)?;
            let mut settled = record(terminal(settled_record), None);
            settled.region_cause = region_cause;
            settled.exact_probabilistic = evidence;
            settled.probabilistic_counterexample = counterexample.map(|(found, wire, output)| {
                settled.backend_counterexample = output;
                Spelled { found, wire }
            });
            settled
        }
        EngineReport::ClosedForm(report) => {
            let schedule_item::ClosedFormReport {
                value,
                outcome,
                miss,
            } = *report;
            // A refuted value without its miss evidence is an engine fault,
            // never a verdict.
            let settlement = terminal(
                TerminalRecord::of_closed_form(index, backend.clone(), value, &outcome)
                    .unwrap_or_else(|_| TerminalRecord::failed(index, backend)),
            );
            AnalyzeRecord {
                closed_form: Some(Box::new(outcome)),
                schedule_miss: miss.map(Box::new),
                ..AnalyzeRecord::of(index, settlement)
            }
        }
        EngineReport::Hybrid(report) => {
            let hybrid_item::HybridReport {
                value,
                counterexample,
                wire,
                certificate,
                disagreement,
            } = *report;
            // A refuted value without its replayed counterexample is an
            // engine fault, never a verdict.
            let settlement = terminal(
                TerminalRecord::of_hybrid(index, backend.clone(), value, counterexample.as_deref())
                    .unwrap_or_else(|_| TerminalRecord::failed(index, backend)),
            );
            AnalyzeRecord {
                hybrid_counterexample: counterexample.map(|found| Spelled { found, wire }),
                hybrid_certificate: certificate,
                hybrid_disagreement: disagreement,
                ..AnalyzeRecord::of(index, settlement)
            }
        }
        EngineReport::TaskProduct(report, proof_value) => {
            let settlement = if report.counterexample.is_some() {
                TerminalRecord::of_model_settlement(
                    index,
                    backend.clone(),
                    TerminalValue::Refuted,
                    report.temporal_counterexample.as_deref(),
                )
                .unwrap_or_else(|_| TerminalRecord::failed(index, backend.clone()))
            } else if let Some(value) = proof_value {
                TerminalRecord::of_model_settlement(
                    index,
                    backend.clone(),
                    value,
                    report.temporal_counterexample.as_deref(),
                )
                .unwrap_or_else(|_| TerminalRecord::failed(index, backend.clone()))
            } else {
                // FSpec FR-235 V-7, FR-331: a work-budget stop is `limit-reached`
                // for `max_task_product_work`; an open choice with its frontier
                // evidence is `unresolved-dynamics`; a closed search with no
                // accepted FR-418 certificate is `certificate-unchecked`. A stop
                // that fits none of them is an engine fault, never a limit.
                let cause = match &report.outcome {
                    crate::zone_check::TaskProductSearchOutcome::Stopped {
                        cause: crate::zone_check::TaskProductSearchStop::WorkLimit(value),
                        ..
                    } => Some(fsl_replay::IncompleteCause::LimitReached {
                        limit: fsl_replay::ModelCheckLimit::TaskProductWork,
                        value: *value,
                        required: None,
                    }),
                    // FSpec FR-331: unresolved dynamics with its frontier
                    // evidence is `bounded-search-incomplete`.
                    crate::zone_check::TaskProductSearchOutcome::Stopped {
                        cause:
                            crate::zone_check::TaskProductSearchStop::UnresolvedChoice
                            | crate::zone_check::TaskProductSearchStop::QueueOverflow,
                        ..
                    } if report.task_search.is_some() => {
                        Some(fsl_replay::IncompleteCause::UnresolvedDynamics)
                    }
                    crate::zone_check::TaskProductSearchOutcome::Stopped {
                        cause: crate::zone_check::TaskProductSearchStop::RegionClosureRequired,
                        ..
                    } => Some(fsl_replay::IncompleteCause::CertificateUnchecked),
                    crate::zone_check::TaskProductSearchOutcome::Stopped {
                        cause: crate::zone_check::TaskProductSearchStop::Cancelled(source),
                        ..
                    } => Some(fsl_replay::IncompleteCause::Cancelled { source: *source }),
                    // Missing evidence, or a refutation whose counterexample did
                    // not reproduce.
                    crate::zone_check::TaskProductSearchOutcome::Stopped {
                        cause:
                            crate::zone_check::TaskProductSearchStop::UnresolvedChoice
                            | crate::zone_check::TaskProductSearchStop::QueueOverflow,
                        ..
                    }
                    | crate::zone_check::TaskProductSearchOutcome::Refuted(_) => None,
                };
                cause.map_or_else(
                    || TerminalRecord::failed(index, backend.clone()),
                    |cause| TerminalRecord::incomplete(index, backend.clone(), cause),
                )
            };
            AnalyzeRecord {
                task_product_counterexample: report.counterexample.clone().map(Box::new),
                backend_counterexample: report.backend_counterexample.clone(),
                task_product: Some(report),
                ..AnalyzeRecord::of(index, terminal(settlement))
            }
        }
        EngineReport::StateGraph(mut graph) => {
            let terminal_record = match TerminalRecord::of_state_graph(
                index,
                backend,
                graph.record,
                output_admission,
            ) {
                Ok((terminal_record, original)) => {
                    graph.record = original;
                    terminal_record
                }
                Err((original, failure)) => {
                    graph.record = original;
                    return Err(AnalyzeRefusal::GraphValueRetention {
                        original: graph,
                        failure,
                    });
                }
            };
            AnalyzeRecord {
                state_graph: Some(graph),
                ..AnalyzeRecord::of(index, terminal(terminal_record))
            }
        }
        EngineReport::Zone(mut zone, zone_over, output) => {
            let terminal_value = match zone.value.try_split_for_retention(output_admission) {
                Ok((native, terminal)) => {
                    zone.value = native;
                    terminal
                }
                Err((original, failure)) => {
                    zone.value = original;
                    return Err(AnalyzeRefusal::ZoneValueRetention {
                        original: zone,
                        failure,
                    });
                }
            };
            // A refuted value without its reproduced counterexample is an
            // engine fault, never a verdict.
            let settlement = terminal(
                TerminalRecord::of_model_settlement(
                    index,
                    backend.clone(),
                    terminal_value,
                    zone.counterexample.as_ref(),
                )
                .unwrap_or_else(|_| TerminalRecord::failed(index, backend)),
            );
            AnalyzeRecord {
                zone_check: Some(zone),
                over_reference: zone_over,
                backend_counterexample: output,
                ..AnalyzeRecord::of(index, settlement)
            }
        }
        EngineReport::Refused(Refusal::Declined(cause, code, diagnostic)) => record(
            terminal(TerminalRecord::declined_with(
                index, backend, cause, code, diagnostic,
            )),
            None,
        ),
        EngineReport::Refused(Refusal::DeclinedWithDetail(cause, code, diagnostic, detail)) => {
            record(
                terminal(
                    TerminalRecord::declined_with(index, backend, cause, code, diagnostic)
                        .with_diagnostic_detail(*detail),
                ),
                None,
            )
        }
        EngineReport::Refused(Refusal::DeclinedWithAdmissionDiagnostic(
            cause,
            code,
            diagnostic,
            detail,
            item_admission_diagnostic,
        )) => AnalyzeRecord {
            item_admission_diagnostic: Some(item_admission_diagnostic),
            ..AnalyzeRecord::of(
                index,
                terminal(
                    TerminalRecord::declined_with(index, backend, cause, code, diagnostic)
                        .with_diagnostic_detail(*detail),
                ),
            )
        },
        EngineReport::Refused(Refusal::Identity(error)) => {
            use filament_semantic_value::catalog::CatalogCoded;
            use fsl_eval::simulation::EncodingRefusal;
            let terminal_record = match error {
                EncodingRefusal::Limit(limit) => {
                    let detail = limit
                        .catalog_fields()
                        .unwrap_or_default()
                        .into_iter()
                        .map(|(name, value)| (name.to_owned(), serde_json::json!(value)))
                        .collect();
                    TerminalRecord::incomplete(
                        index,
                        backend,
                        IncompleteCause::LimitReached {
                            limit: fsl_replay::ModelCheckLimit::IdentityInputBytes,
                            value: limit.configured_bound(),
                            required: None,
                        },
                    )
                    .with_diagnostic_detail(detail)
                }
                EncodingRefusal::Allocation { requested } => {
                    TerminalRecord::allocation_failed(index, backend, requested)
                }
                EncodingRefusal::NoEncoding(_) => TerminalRecord::failed(index, backend),
            };
            record(terminal(terminal_record), None)
        }
        EngineReport::Refused(Refusal::DeclinedWithOutcomeDiagnostic(
            cause,
            code,
            catalog,
            diagnostic,
        )) => {
            let mut record = record(
                terminal(TerminalRecord::declined_with(
                    index, backend, cause, code, catalog,
                )),
                None,
            );
            record.item_diagnostics.push(diagnostic);
            record
        }
        EngineReport::Refused(Refusal::Recording(error)) => {
            use filament_semantic_value::catalog::CatalogCoded;
            let terminal_record = match error.native_join().and_then(|failure| failure.limit()) {
                Some(limit) => {
                    let detail = limit
                        .catalog_fields()
                        .unwrap_or_default()
                        .into_iter()
                        .map(|(name, value)| (name.to_owned(), serde_json::json!(value)))
                        .collect();
                    TerminalRecord::declined_with(
                        index,
                        backend,
                        ProofRefusalCause::Refused,
                        DeclineCode::Fsl(fsl_foundation::Code::StageLimitExceeded),
                        limit.catalog_code(),
                    )
                    .with_diagnostic_detail(detail)
                }
                None => TerminalRecord::failed_with(
                    index,
                    backend,
                    CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                ),
            };
            let mut settled = record(terminal(terminal_record), None);
            settled.recording_refusal = Some(error);
            settled
        }
        EngineReport::Refused(Refusal::ReferenceOutput(error)) => {
            settle_reference_output_error(index, backend, error)
        }
        EngineReport::Refused(Refusal::ReplayMaterialization(original)) => {
            return Err(AnalyzeRefusal::ReplayMaterialization(original))
        }
        EngineReport::Refused(Refusal::Incomplete(cause)) => record(
            terminal(TerminalRecord::incomplete(index, backend, cause)),
            None,
        ),
        EngineReport::Refused(Refusal::Allocation {
            requested,
            location,
        }) => record(
            terminal(TerminalRecord::allocation_failed_with_location(
                index,
                backend,
                requested,
                location.as_ref(),
            )),
            None,
        ),
        EngineReport::Refused(Refusal::NativeExactBuild(issue)) => match issue.allocation() {
            Some((requested, location)) => record(
                terminal(TerminalRecord::allocation_failed_with_location(
                    index, backend, requested, location,
                )),
                None,
            ),
            None => record(
                terminal(TerminalRecord::failed_with(index, backend, items::BROKEN)),
                None,
            ),
        },
        EngineReport::Refused(Refusal::GraphStopRetention { original, failure }) => {
            return Err(AnalyzeRefusal::GraphStopRetention { original, failure });
        }
        EngineReport::Refused(Refusal::NativeGraphConstruction {
            original: _original,
            stop,
        }) => settle(
            index,
            kind,
            engine,
            EngineReport::Refused(items::native_construction(stop)),
            output_admission,
        )?,
        EngineReport::Refused(Refusal::NativeGraphAllocation {
            original: _original,
            record: allocation,
        }) => {
            let refusal = document::effect_decision::allocation_refusal(&allocation);
            settle(
                index,
                kind,
                engine,
                EngineReport::Refused(refusal),
                output_admission,
            )?
        }
        EngineReport::Refused(Refusal::NativeProduct(original)) => {
            let refusal = match original {
                fsl_replay::ProductClosureRefusal::NativeConstruction(stop) => {
                    items::native_construction(stop)
                }
                fsl_replay::ProductClosureRefusal::Admission(failure) => match failure.as_ref() {
                    AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
                        document::effect_decision::allocation_refusal(record)
                    }
                    AdmissionFailure::Fault(fault) => Refusal::Failed(fault.catalog_code()),
                },
                _ => Refusal::Failed(items::BROKEN),
            };
            settle(
                index,
                kind,
                engine,
                EngineReport::Refused(refusal),
                output_admission,
            )?
        }
        EngineReport::Refused(Refusal::NativeStatistical(issue)) => match issue.allocation() {
            Some((requested, location)) => record(
                terminal(TerminalRecord::allocation_failed_with_location(
                    index, backend, requested, location,
                )),
                None,
            ),
            None => record(
                terminal(TerminalRecord::failed_with(index, backend, items::BROKEN)),
                None,
            ),
        },
        EngineReport::Refused(Refusal::Failed(code)) => record(
            terminal(TerminalRecord::failed_with(index, backend, code)),
            None,
        ),
        EngineReport::Refused(Refusal::SpillStorage(cause)) => record(
            terminal(TerminalRecord::spill_storage_failed(index, backend, cause)),
            None,
        ),
        EngineReport::Refused(Refusal::FailedWithDetail(code, detail)) => record(
            terminal(
                TerminalRecord::failed_with(index, backend, code).with_diagnostic_detail(*detail),
            ),
            None,
        ),
        EngineReport::Refused(Refusal::UnsupportedConstruct(mut detail)) => {
            // FSpec FR-272: the provider whose class excludes the construct
            // stands where the profile would.
            detail.insert("backend".to_owned(), backend.as_str().into());
            record(
                terminal(TerminalRecord::hybrid_unsupported_construct(
                    index, backend, *detail,
                )),
                None,
            )
        }
        EngineReport::Refused(Refusal::Unsupported(code)) => disposed(
            DispositionKind::Unsupported,
            DispositionDiagnostic::new(code),
            backend,
        ),
        EngineReport::Refused(Refusal::InvalidRequest(code)) => disposed(
            DispositionKind::InvalidRequest,
            DispositionDiagnostic::new(code),
            backend,
        ),
        EngineReport::Refused(Refusal::UnsupportedWithDetail(code, mut detail)) => {
            // FSL FR-281 "Engine refusals": the record names the engine that
            // decided the refusal, as the detail-less `Unsupported` does.
            // An engine-set `backend` member (FSpec FR-272 names the provider that
            // excludes the construct) is kept; the record field names the engine.
            detail
                .entry("backend".to_owned())
                .or_insert_with(|| backend.as_str().into());
            record(
                terminal(TerminalRecord::disposition_unsupported_by(
                    index,
                    Some(backend),
                    code,
                    *detail,
                )),
                None,
            )
        }
        EngineReport::Refused(Refusal::NotEmitted) => {
            let diagnostic = DispositionDiagnostic {
                code: CatalogCode::new(
                    "unsupported_projection",
                    "unsupported-requested-capability",
                ),
                payload: Payload::NotEmitted {
                    kind,
                    backend: backend.clone(),
                },
            };
            disposed(DispositionKind::Unsupported, diagnostic, backend)
        }
        EngineReport::Refused(Refusal::InvalidOptionValue { option, value }) => disposed(
            DispositionKind::InvalidRequest,
            DispositionDiagnostic {
                code: CatalogCode::new("invalid_capability", "invalid-option-value"),
                payload: Payload::OptionValue {
                    request_index: index,
                    backend: backend.clone(),
                    option,
                    value,
                },
            },
            backend,
        ),
        EngineReport::Refused(Refusal::NotStatistical) => disposed(
            DispositionKind::InvalidRequest,
            DispositionDiagnostic::new(CatalogCode::new("invalid_capability", "not-statistical")),
            backend,
        ),
        EngineReport::Refused(Refusal::UnboundProtocolCapacities(capacities)) => disposed(
            DispositionKind::RequiresBound,
            DispositionDiagnostic {
                code: CatalogCode::new("requires_bound", "requires-bound"),
                payload: Payload::UnboundProtocolCapacities(capacities),
            },
            backend,
        ),
        EngineReport::Refused(Refusal::RequiresBound)
        | EngineReport::Refused(Refusal::OperationContractRequiresBound {
            finite_bound_available: false,
        }) => {
            let diagnostic = DispositionDiagnostic {
                code: CatalogCode::new("unsupported_projection", "unbounded-extent"),
                payload: Payload::Unbounded {
                    kind,
                    candidate: backend.clone(),
                    modes: engine.modes(kind),
                },
            };
            disposed(DispositionKind::Unsupported, diagnostic, backend)
        }
        EngineReport::Refused(Refusal::OperationContractRequiresBound {
            finite_bound_available: true,
        }) => disposed(
            DispositionKind::RequiresBound,
            DispositionDiagnostic::new(CatalogCode::new("requires_bound", "requires-bound")),
            backend,
        ),
        EngineReport::Refused(Refusal::RequiresFiniteHyperBound { bound, found }) => disposed(
            DispositionKind::RequiresBound,
            DispositionDiagnostic {
                code: CatalogCode::new("requires_bound", "requires-bound"),
                payload: Payload::FiniteHyperBound { bound, found },
            },
            backend,
        ),
    };
    for overlay in overlays.into_iter().rev() {
        match overlay {
            Overlay::Accounting(accounting) => settled.accounting = *accounting,
            Overlay::RecordingIdentity(identity) => {
                if !matches!(&settled.settlement, AnalysisSettlement::Disposed(_)) {
                    settled.recording_identity = Some(identity);
                }
            }
            Overlay::ConsumingUse(failure, claim) => {
                let error = Box::new(fsl_replay::ReferenceOutputError::UseSource(failure));
                let refusal = settle_reference_output_error(index, overlay_backend.clone(), error);
                settled.settlement = refusal.settlement;
                settled.reference_output_error = refusal.reference_output_error;
                settled.backend_counterexample = None;
                settled.claim = Some(claim);
            }
            Overlay::Clause(over, non_zeno, wire) => {
                settled.over_reference = over;
                settled.non_zeno = non_zeno;
                settled.backend_counterexample = wire;
            }
            Overlay::Refinement(steps, wire, replay) => {
                settled.refinement_steps = steps;
                settled.refinement_replay = replay;
                settled.backend_counterexample = wire;
            }
        }
    }
    Ok(settled)
}

#[cfg(test)]
mod tests {

    use filament_exact::CancelCause;
    use fsl_foundation::bound::DomainKind;
    use fsl_route::descriptor_from_manifest;
    use ix_trace_rs::trace;

    use super::*;

    fn output_admission(limits: AnalyzeLimits) -> fsl_foundation::budget::OutputAdmission {
        fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: limits.accounting.work_units,
                output_bytes: limits.emit.output_bytes,
            },
        )
    }

    /// FR-620 preflight selects the node-less model-subject route even when
    /// its checked model-root occurrence is unavailable; replay reports that
    /// missing root at the model-subject boundary.
    #[trace("FR-507-AC-1", "FR-627-AC-4")]
    #[trace("FR-620-AC-17", "FR-620-AC-22")]
    #[test]
    fn missing_model_subject_root_does_not_require_function_documents() {
        let checked = crate::native_allocation_location_fixture::checked(
            "function marker using v(): Boolean pure { true }",
        );
        let packages = checked.packages;
        let package = fsl_package::CheckedPackage::link(checked.graph);
        let mut model = fsl_eval::simulation::model::ModelCheckInput::source(&package);
        model.model_selections = &[];

        let snapshots = fsl_semantics::model::observation::DocumentProvision::default();
        let binding = SubjectBinding {
            packages: &packages,
            snapshots: &snapshots,
            initial: Vec::new(),
            universes: Vec::new(),
        };
        let protocol = request::ProtocolBinding {
            protocol: "P".to_owned(),
            over: None,
            roles: Vec::new(),
            quire_assignments: Vec::new(),
            capacities: Vec::new(),
            memory: Vec::new(),
            effective: Vec::new(),
        };
        let claim = filament_semantic_value::provenance::OccurrenceKey::declaration(
            package
                .graph()
                .function_identity("marker")
                .expect("fixture function identity"),
        );
        let mut temporal = request::TemporalItem::default();
        temporal.item_kind = fsl_route::request::ItemKind::RaceFreedom;
        temporal.protocol = Some(protocol.clone());
        let item = request::ClaimItem {
            request_index: fsl_foundation::RequestIndex::new(0),
            claim,
            kind: fsl_semantics::check::Capability::TemporalSatisfaction,
            extent: fsl_route::request::ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            backend: None,
            candidates: Vec::new(),
            options: request::ItemOptions::default(),
            form: Some(request::ItemForm::Temporal(temporal)),
        };

        assert!(matches!(
            protocol_item::model_subject_replay_route(
                &model,
                &binding,
                fsl_route::request::ItemKind::RaceFreedom,
                Some(&protocol),
            ),
            Some(None)
        ));
        assert!(!claim_requires_function_invocation(
            &model,
            &binding,
            &item,
            claim_item_family(&package, &item),
        ));
        let finite_replay = request::ClaimItem {
            kind: Capability::FiniteReplay,
            form: None,
            ..item
        };
        assert!(!claim_requires_function_invocation(
            &model,
            &binding,
            &finite_replay,
            Some(fsl_semantics::check::DeclarationFamily::TemporalTrace),
        ));
        assert!(claim_requires_function_invocation(
            &model,
            &binding,
            &finite_replay,
            Some(fsl_semantics::check::DeclarationFamily::Protocol),
        ));
    }

    #[trace("FR-255-AC-49", "FSpec-FR-461-AC-16")]
    #[test]
    #[trace("FR-128-AC-20")]
    fn replay_document_copies_preserve_bytes_and_the_cumulative_admitted_prefix() {
        use fsl_foundation::budget::{
            OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits,
        };
        let documents = [
            b"a\0b".as_slice(),
            b"\xff\x01".as_slice(),
            b"last".as_slice(),
        ];
        let first = std::mem::size_of::<Vec<u8>>() + 3;
        let second = std::mem::size_of::<Vec<u8>>() + 2;
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 7,
            output_bytes: (first + second) as u64,
        });
        let copied = copy_replay_documents(documents[..2].iter().copied(), &mut owner)
            .expect("exact initialized storage and copy work admit");
        assert_eq!(copied.len(), 2);
        for (actual, original) in copied.iter().zip(&documents[..2]) {
            assert_eq!(actual.as_slice(), *original);
        }
        assert_ne!(copied[0].as_ptr(), documents[0].as_ptr());
        assert_eq!(owner.work_units(), 7);
        assert_eq!(owner.output_bytes(), (first + second) as u64);
        let repeated = copy_replay_documents([b"".as_slice()], &mut owner)
            .expect_err("the same request owner is already spent");
        assert!(matches!(
            repeated,
            fsl_replay::ReplayRefusal::OutputAdmission(OutputAdmissionFailure::Work {
                limit: 7,
                consumed: 7,
                requested: 1
            })
        ));
        assert_eq!(owner.output_bytes(), (first + second) as u64);
        let mut prefix_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100,
            output_bytes: first as u64,
        });
        let visited = std::cell::Cell::new(0);
        let error = copy_replay_documents(
            documents.iter().map(|bytes| {
                visited.set(visited.get() + 1);
                *bytes
            }),
            &mut prefix_owner,
        )
        .expect_err("the second document exceeds the exact admitted prefix");
        assert!(
            matches!(error, fsl_replay::ReplayRefusal::OutputAdmission(OutputAdmissionFailure::OutputBytes { limit, consumed, requested }) if limit == first as u64 && consumed == first as u64 && requested == second as u64)
        );
        assert_eq!(visited.get(), 2);
        assert_eq!(
            (prefix_owner.work_units(), prefix_owner.output_bytes()),
            (7, first as u64)
        );
        assert_eq!(
            documents,
            [
                b"a\0b".as_slice(),
                b"\xff\x01".as_slice(),
                b"last".as_slice()
            ]
        );
    }

    #[test]
    fn zone_certificate_replay_carries_only_its_caller_certificate_bounds() {
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Milliseconds(1));
        for (setting, bound) in [
            (Setting::CertificateCheckMaxCertificateEdges, 11),
            (Setting::CertificateCheckMaxCertificateBytes, 12),
            (Setting::ZoneCheckMaxCheckWork, 13),
        ] {
            assert!(limits.engines.set(setting, bound));
        }

        let without_certificate = limits.replay_stage_limits_with_zone_certificate(false);
        let with_certificate = limits.replay_stage_limits_with_zone_certificate(true);
        for setting in [
            Setting::CertificateCheckMaxCertificateEdges,
            Setting::CertificateCheckMaxCertificateBytes,
            Setting::ZoneCheckMaxCheckWork,
        ] {
            assert!(!without_certificate.contains_key(setting.name()));
        }
        assert_eq!(
            with_certificate.get("certificate_check.max_certificate_edges"),
            Some(&11)
        );
        assert_eq!(
            with_certificate.get("certificate_check.max_certificate_bytes"),
            Some(&12)
        );
        assert_eq!(with_certificate.get("zone_check.max_check_work"), Some(&13));
    }

    /// Routed supplied-record regression: the point comes from the real checked
    /// graph; this is not an injected allocator or full CLI execution control.
    #[trace("FR-286-AC-43")]
    #[test]
    fn native_item_allocation_keeps_the_original_expression_location_through_outcome() {
        use fsl_eval::simulation::model::ClauseOutcome;

        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);

        let checked = crate::native_allocation_location_fixture::checked(
            "function marker using v(): Boolean pure { true }",
        );
        let graph = &checked.graph;
        let function = graph
            .function_by_identity(
                graph
                    .function_identity("marker")
                    .expect("original function identity"),
            )
            .expect("the original checked function");
        let point = function.body.evaluator_node().location().clone();
        let path = serde_json::to_value(point.path()).expect("native point path");
        let engine = Engine::model_check().expect("the original EN-1 manifest registers");
        for atom in [false, true] {
            for location in [None, Some(point.clone())] {
                let located = location.is_some();
                let original = ClauseOutcome::Allocation {
                    requested: 9191,
                    location,
                };
                let refusal = if atom {
                    items::model_refusal(crate::model_check::ModelCheckRefusal::AtomRefused(
                        original,
                    ))
                } else {
                    items::native_evaluation(original)
                };
                let mut record = settle(
                    RequestIndex::new(0),
                    Capability::TemporalSatisfaction,
                    &engine,
                    EngineReport::Refused(refusal),
                    &mut output_admission,
                )
                .expect("the original allocation source is only forwarded");
                let terminal = match &mut record.settlement {
                    AnalysisSettlement::Terminal(terminal) => terminal.as_mut(),
                    AnalysisSettlement::Disposed(_) => {
                        panic!("allocation must settle its actual item")
                    }
                };
                assert!(matches!(
                    terminal.value(),
                    fsl_replay::TerminalValue::Incomplete(IncompleteCause::ResourceExhausted)
                ));
                let document = fsl_replay::OutcomeDocument::new(
                    Operation::Analyze,
                    None,
                    Category::Incomplete,
                )
                .with_items(vec![fsl_replay::OutcomeItem::from_terminal_using(
                    terminal,
                    &mut output_admission,
                )
                .expect("the declared owner admits the original native point")]);
                let wire: serde_json::Value = serde_json::from_slice(
                    &document
                        .to_bytes()
                        .expect("the original outcome writer serializes"),
                )
                .expect("actual outcome JSON");
                let diagnostic = &wire["items"][0]["diagnostic"];
                assert_eq!(diagnostic["code"], "resource_exhausted");
                assert_eq!(diagnostic["cause"], "allocation-failed");
                let detail = diagnostic["detail"]
                    .as_object()
                    .expect("native allocation details");
                assert_eq!(detail["requested"], "9191");
                assert!(!detail.contains_key("setting"));
                assert!(!detail.contains_key("bound"));
                if located {
                    assert_eq!(detail["location"]["declaration"]["kind"], "body");
                    assert_eq!(detail["location"]["declaration"]["function"], "marker");
                    assert_eq!(detail["location"]["path"], path);
                } else {
                    assert!(!detail.contains_key("location"));
                }
            }
        }
    }

    /// FR-285-AC-1: an admission refusal carrying an unsupported code
    /// (`unknown_required_feature`, `unsupported_construct`) is category
    /// `unsupported`, exit 21, never the record map's `Refusal` (20).
    #[trace("TC-769", "FR-285-AC-1")]
    #[test]
    fn an_unsupported_admission_refusal_is_category_unsupported_exit_21() {
        for (code, cause) in [
            ("unknown_required_feature", "unsupported-feature"),
            ("unsupported_construct", "not-yet-implemented"),
        ] {
            let record = filament_semantic_value::admission::AdmissionRecord {
                catalog: CatalogCode::new(code, cause),
                fields: std::collections::BTreeMap::new(),
                path: Vec::new(),
                kernel: None,
            };
            let failure = AdmissionFailure::Refused(Box::new(record));
            let document = refusal_document(Operation::Analyze, &failure, String::new());
            assert_eq!(document.category(), Category::Unsupported, "{code}");
            assert_eq!(document.category().exit_code(), 21, "{code}");
        }
    }

    /// FR-255-AC-25: a non-timed item that states an engine limit in its own
    /// member, with the caller's bound for the same setting, is a conflict at
    /// the item's request position; the item silent, or the caller silent, is
    /// none.
    #[trace("FR-255-AC-25")]
    #[test]
    fn an_item_limit_and_the_callers_bound_conflict_at_the_items_position() {
        let item = |value: serde_json::Value| -> document::ItemSelection {
            serde_json::from_value(value).expect("a well-formed item")
        };
        let silent =
            item(serde_json::json!({"kind": "simulation", "simulation": {"mode": "enumerate"}}));
        let stating = item(
            serde_json::json!({"kind": "simulation", "simulation": {"mode": "enumerate", "max_steps": 5}}),
        );
        let mut bounds = EngineBounds::default();
        assert!(bounds.set(Setting::SimulationMaxSteps, 2));
        let items = [silent, stating];
        assert_eq!(
            bounds.conflict(&items),
            Some((1, Setting::SimulationMaxSteps))
        );
        assert_eq!(bounds.conflict(&items[..1]), None);
        assert_eq!(EngineBounds::default().conflict(&items), None);
    }

    fn engine(id: &str, kind: Capability) -> Engine {
        Engine::new(
            descriptor_from_manifest(
                Candidate::new(BackendId::new(id)),
                ProviderOrigin::Linked,
                [(Some(kind.to_wire()), Some(Mode::Bounded.to_wire()))],
                fsl_route::ManifestMembers {
                    domains: Some(&[DomainKind::Population.to_wire()]),
                    fairness_kinds: Some(fsl_route::FairnessKindsMember::List(&[])),
                    evidence_kinds: None,
                    memory_models: None,
                    reductions: None,
                },
            )
            .expect("a well-formed test engine"),
        )
    }

    fn engine_all(id: &str) -> Engine {
        let advertisements = Capability::ALL
            .iter()
            .map(|kind| (Some(kind.to_wire()), Some(Mode::Bounded.to_wire())))
            .collect::<Vec<_>>();
        Engine::new(
            descriptor_from_manifest(
                Candidate::new(BackendId::new(id)),
                ProviderOrigin::Linked,
                advertisements,
                fsl_route::ManifestMembers {
                    domains: Some(&[DomainKind::Population.to_wire()]),
                    fairness_kinds: Some(fsl_route::FairnessKindsMember::List(&[])),
                    evidence_kinds: Some(&["statistical", "exact"]),
                    memory_models: None,
                    reductions: None,
                },
            )
            .expect("a well-formed test engine that advertises every capability"),
        )
    }

    #[trace("FR-226-AC-13", "FSpec-FR-520-AC-12")]
    #[test]
    fn diagnostic_request_execution_shares_the_actual_owner_across_items() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let request = Cancel::new();
        let _counting = request.count_charges();
        let grant = DiagnosticGrant {
            retained_bytes: 0,
            scalar_limits: ScalarLimits {
                integer_bits: 0,
                decimal_digits: 0,
                scale_expansion: 0,
                text_input_bytes: 0,
                text_scalars: 0,
                normalized_scalars: 0,
                unit_edges: 0,
                value_occurrences: 0,
                work_units: 2,
                result_units: 0,
                projection_bytes: 0,
            },
            max_candidates: 0,
        };
        let observations = std::cell::RefCell::new(Vec::new());
        let items = [9, 1, 7]
            .into_iter()
            .map(|index| {
                let observations = &observations;
                AnalyzeItem::new_with_diagnostic_context(
                    RequestIndex::new(index),
                    Capability::TemporalSatisfaction,
                    Some(DeclarationFamily::TemporalTrace),
                    Mode::Bounded,
                    "native",
                    move |_, _, context| {
                        let (owner, actual_grant) = context.expect("the actual request owner");
                        assert_eq!(*actual_grant, grant);
                        let result = owner.charge(
                            filament_exact::Charge::new(
                                filament_exact::ChargePoint::CollectionVisit,
                            )
                            .work(filament_exact::Integer::one()),
                        );
                        observations.borrow_mut().push((owner.usage(), result));
                        EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        )))
                    },
                )
                .with_diagnostic_grant_requirement(true)
            })
            .collect();
        let mut engines = Engines::default();
        engines
            .with(engine_all("native"))
            .expect("one registered engine");
        let records = analyze_items_with_diagnostics(
            &engines,
            items,
            &request,
            CertificationPolicy::AdmitAny,
            Some(grant),
            &mut output_admission,
        )
        .expect("the authored request grant admits before dispatch");
        let observations = observations.into_inner();
        assert_eq!(observations.len(), 3);
        assert!(observations[0].1.is_ok() && observations[1].1.is_ok());
        assert_eq!(observations[0].0.work_units, 1);
        assert_eq!(observations[1].0.work_units, 2);
        assert_eq!(observations[2].0.work_units, 2);
        assert!(matches!(&observations[2].1,
            Err(fsl_foundation::budget::BudgetStop::Accounting(denied))
                if denied.limit_kind == filament_exact::LimitKind::WorkUnits
                && denied.limit == 2 && denied.consumed == 2
        ));
        assert!(observations
            .iter()
            .all(|(usage, _)| usage.retained_bytes == 0));
        assert_eq!(
            records
                .iter()
                .map(|record| record.request_index)
                .collect::<Vec<_>>(),
            [
                RequestIndex::new(9),
                RequestIndex::new(1),
                RequestIndex::new(7)
            ]
        );
        assert_eq!(request.tripped(), None);
        assert_eq!(request.charges(), 0);
    }

    #[trace("FSpec-FR-520-AC-11", "FSpec-FR-331-AC-81")]
    #[test]
    fn diagnostic_request_preflight_uses_actual_dispatch_and_accepts_an_explicit_zero_grant() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let ran = std::cell::Cell::new(false);
        let mut engines = Engines::default();
        engines
            .with(engine_all("native"))
            .expect("registered engine");
        let required = |index, backend: &str| {
            let mut item = item(
                backend,
                Capability::TemporalSatisfaction,
                DeclarationFamily::TemporalTrace,
                &ran,
            )
            .with_diagnostic_grant_requirement(true);
            item.index = RequestIndex::new(index);
            item
        };
        let disposed = required(8, "native").disposed(RouteDisposition::Unsupported, None);
        let absent = required(4, "missing-engine");
        let mut inapplicable = required(6, "native");
        inapplicable.family = None;
        let mut wrong_mode = required(2, "native");
        wrong_mode.mode = Mode::Unbounded;
        let mut wrong_family = required(12, "native");
        wrong_family.family = Some(DeclarationFamily::Protocol);
        let inactive = vec![disposed, absent, inapplicable, wrong_mode, wrong_family];
        diagnostics::admit_request(&engines, &inactive, None)
            .expect("none of these items can dispatch diagnostic work");
        let contexts: Vec<_> = inactive
            .iter()
            .map(|item| item.diagnostic_applicable(&engines))
            .collect();
        let records = analyze_items(
            &engines,
            inactive,
            &Cancel::new(),
            CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        assert!(contexts.iter().all(|applicable| !applicable));
        for record in &records {
            let context = record.diagnostic_context();
            assert!(!context.applicable);
            assert!(context.disposition_settled);
        }
        assert!(!ran.get());

        let mut quiet = required(1, "native");
        quiet.diagnostic_grant_required = false;
        let active = vec![required(9, "native"), quiet];
        let refusal = diagnostics::admit_request(&engines, &active, None)
            .expect_err("a routed native diagnostic item needs an explicit grant");
        assert!(
            matches!(refusal, AnalyzeRefusal::DiagnosticGrantRequired { request_index } if request_index == RequestIndex::new(9))
        );
        assert_eq!(refusal.document().category().exit_code(), 20);
        assert!(!ran.get(), "preflight runs before any item work");
        let denied = analyze_items(
            &engines,
            active,
            &Cancel::new(),
            CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        assert_eq!(denied.len(), 2);
        assert!(denied.iter().all(|record| matches!(&record.settlement,
            AnalysisSettlement::Disposed(disposed) if disposed.kind == DispositionKind::InvalidRequest
                && disposed.diagnostic.as_ref().is_some_and(|diagnostic|
                    diagnostic.code == CatalogCode::new("invalid_runtime_input", "missing-member")))));
        assert!(
            !ran.get(),
            "grantless direct dispatch cannot bypass whole-request admission"
        );
        let mut quiet = required(1, "native");
        quiet.diagnostic_grant_required = false;
        let active = vec![required(9, "native"), quiet];
        let zero = fsl_foundation::budget::DiagnosticGrant {
            retained_bytes: 0,
            scalar_limits: ScalarLimits {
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
            max_candidates: 0,
        };
        diagnostics::admit_request(&engines, &active, Some(&zero))
            .expect("zero is an explicit grant, not absence");
        let records = analyze_items_with_diagnostics(
            &engines,
            active,
            &Cancel::new(),
            CertificationPolicy::AdmitAny,
            Some(zero),
            &mut output_admission,
        )
        .expect("the direct native request supplies its explicit grant");
        assert!(ran.get());
        let contexts: Vec<_> = records
            .iter()
            .map(AnalyzeRecord::diagnostic_context)
            .collect();
        assert_eq!(
            contexts
                .iter()
                .map(|context| context.request_index)
                .collect::<Vec<_>>(),
            [RequestIndex::new(9), RequestIndex::new(1)]
        );
        assert!(contexts[0].applicable && !contexts[1].applicable);
        assert!(contexts.iter().all(|context| !context.disposition_settled));
    }

    #[test]
    #[trace("FR-621-AC-42", "FR-990-AC-16", "FR-990-AC-17")]
    fn shared_recording_output_moves_through_report_record_and_document_without_row_clone() {
        let index = RequestIndex::new(0);
        let terminal = TerminalRecord::declined_with(
            index,
            BackendId::new("conformance"),
            ProofRefusalCause::IncompleteInput,
            DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "missing-member"),
        );
        let original = std::sync::Arc::new(fsl_replay::outcome::ProtocolConformanceOutput {
            obligations: vec![fsl_replay::ConformanceObligationOutput {
                obligation: serde_json::json!({"kind":"compensation","node":"P::Refund"}),
                verdict: "violated".to_owned(),
                cause: Some("missing".to_owned()),
                basis: "observed".to_owned(),
                witness: Some(serde_json::json!([])),
                attempt_outcomes: Some(Vec::new()),
                violations: Vec::new(),
                awaiting: Vec::new(),
            }],
            closure: fsl_replay::ConformanceClosureOutput {
                state: "closed".to_owned(),
                premises: Vec::new(),
                producer: "recording".to_owned(),
            },
            global: None,
            instance_recovery: None,
            max_messages: None,
            projections: None,
            recording: Some(fsl_replay::ConformanceRecordingIdentity {
                authority: "test".to_owned(),
                identity: "recording".to_owned(),
            }),
            replay: None,
            prefixes: None,
        });
        let shared = fsl_replay::outcome::SharedRecordingOutput::try_new(original.clone()).unwrap();
        let engine = engine("conformance", Capability::GlobalConformance);
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(limits);
        let record = settle(
            index,
            Capability::GlobalConformance,
            &engine,
            EngineReport::GlobalConformance(Box::new(
                crate::protocol_analysis::conformance::ConformanceReport {
                    recording_owner: None,
                    terminal,
                    output: None,
                    shared_recording_output: Some(shared),
                    counterexample: None,
                    stats: None,
                },
            )),
            &mut output_admission,
        )
        .expect("the conformance report settles");
        assert!(record.protocol_conformance.is_none());
        assert!(std::ptr::eq(
            original.as_ref(),
            record.shared_recording_output.as_ref().unwrap().output()
        ));
        let shared = [(
            index,
            record.shared_recording_output.as_ref().unwrap().clone(),
        )]
        .into_iter()
        .collect();
        assert_eq!(
            std::sync::Arc::strong_count(&original),
            4,
            "every owner shares the original row allocation"
        );
        let mut records = [into_terminal(record)];
        let document = analyze_document_routed_with_conformance(
            &mut records,
            &[],
            &std::collections::BTreeMap::new(),
            std::collections::BTreeMap::new(),
            &shared,
            &std::collections::BTreeMap::new(),
            &mut output_admission,
        )
        .unwrap();
        let wire = serde_json::to_value(document).unwrap();
        assert_eq!(
            wire["items"][0]["obligations"][0]["witness"],
            serde_json::json!([])
        );
        assert_eq!(
            wire["items"][0]["obligations"][0]["attempt_outcomes"],
            serde_json::json!([])
        );
        assert_eq!(
            wire["items"][0]["recording"],
            serde_json::json!({"authority":"test","identity":"recording"})
        );
        assert!(wire["items"][0].get("global").is_none());
        assert!(wire["items"][0].get("instance_recovery").is_none());
    }

    #[trace("TC-2801", "FR-990-AC-1")]
    #[test]
    fn global_conformance_survives_analyze_document_settlement() {
        let index = RequestIndex::new(0);
        let terminal = TerminalRecord::proved(index, BackendId::new("conformance"), 1);
        let output = fsl_replay::outcome::ProtocolConformanceOutput {
            obligations: vec![fsl_replay::ConformanceObligationOutput {
                obligation: serde_json::json!({"kind": "closure"}),
                verdict: "satisfied".to_owned(),
                cause: None,
                basis: "explored".to_owned(),
                witness: None,
                attempt_outcomes: None,
                violations: Vec::new(),
                awaiting: Vec::new(),
            }],
            closure: fsl_replay::ConformanceClosureOutput {
                state: "closed".to_owned(),
                premises: vec![serde_json::json!({"kind": "execution"})],
                producer: "engine".to_owned(),
            },
            global: Some(fsl_replay::ConformanceGlobalOutput {
                label: "proved".to_owned(),
                basis: "closed-scope".to_owned(),
                complete: true,
                cause: None,
            }),
            instance_recovery: None,
            max_messages: None,
            projections: Some(vec![fsl_replay::ConformanceProjectionOutput {
                role: "Buyer".to_owned(),
                label: "proved".to_owned(),
                counterexample: None,
            }]),
            recording: None,
            replay: None,
            prefixes: None,
        };
        let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 10_000,
                output_bytes: 1_000_000,
            },
        );
        let document = analyze_document_routed_with_conformance(
            &mut [terminal],
            &[],
            &std::collections::BTreeMap::new(),
            [(index, output)].into_iter().collect(),
            &std::collections::BTreeMap::new(),
            &std::collections::BTreeMap::new(),
            &mut output_admission,
        )
        .expect("the settled item serializes");
        let wire: serde_json::Value =
            serde_json::from_slice(&document.to_bytes().expect("the document encodes"))
                .expect("the document is JSON");

        assert_eq!(wire["items"][0]["result"], "proved");
        assert_eq!(wire["items"][0]["obligations"][0]["verdict"], "satisfied");
        assert_eq!(wire["items"][0]["closure"]["state"], "closed");
        assert_eq!(wire["items"][0]["global"]["complete"], true);
        assert_eq!(wire["items"][0]["projections"][0]["role"], "Buyer");
    }

    #[trace("FR-621-AC-42", "FR-990-AC-20")]
    #[test]
    fn analyze_document_preserves_disposition_diagnostic_in_record() {
        let index = RequestIndex::new(0);
        let pointer = "/request/items/0/recording/selection";
        let terminal = TerminalRecord::disposition_invalid_request_by(
            index,
            Some(BackendId::new("conformance")),
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
            [("member".to_owned(), serde_json::json!(pointer))]
                .into_iter()
                .collect(),
        );
        let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 10_000,
                output_bytes: 1_000_000,
            },
        );
        let document = analyze_document_routed_with_conformance(
            &mut [terminal],
            &[],
            &std::collections::BTreeMap::new(),
            std::collections::BTreeMap::new(),
            &std::collections::BTreeMap::new(),
            &std::collections::BTreeMap::new(),
            &mut output_admission,
        )
        .expect("the declined item serializes");
        let wire: serde_json::Value =
            serde_json::from_slice(&document.to_bytes().expect("the document encodes"))
                .expect("the document is JSON");
        let item = &wire["items"][0];

        assert_eq!(item["record"]["settled_by"], "disposition");
        assert_eq!(
            item["record"]["diagnostic"]["code"],
            "invalid_runtime_input"
        );
        assert_eq!(item["record"]["diagnostic"]["cause"], "invalid-value");
        assert_eq!(item["record"]["diagnostic"]["detail"]["member"], pointer);
    }

    fn item<'a>(
        backend: &str,
        kind: Capability,
        family: DeclarationFamily,
        ran: &'a std::cell::Cell<bool>,
    ) -> AnalyzeItem<'a> {
        AnalyzeItem::new(
            RequestIndex::new(0),
            kind,
            Some(family),
            Mode::Bounded,
            backend,
            move |_| {
                ran.set(true);
                EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                )))
            },
        )
    }

    #[trace("TC-1302", "FR-507-AC-10")]
    #[test]
    fn inapplicable_claim_kind_overrides_the_handed_disposition_without_running() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let dispositions = [
            (
                RouteDisposition::Supported(Candidate::new(BackendId::new("test-all"))),
                None,
            ),
            (
                RouteDisposition::Supported(Candidate::new(BackendId::new("test-missing"))),
                None,
            ),
            (
                RouteDisposition::Supported(Candidate::new(BackendId::new("test-vv"))),
                None,
            ),
            (RouteDisposition::RequiresBound, None),
            (RouteDisposition::Unsupported, None),
            (
                RouteDisposition::InvalidRequest,
                Some(DispositionDiagnostic::new(CatalogCode::new(
                    "invalid_capability",
                    "absent-extent",
                ))),
            ),
            (
                RouteDisposition::InvalidRequest,
                Some(DispositionDiagnostic::new(
                    NegotiationOutcome::AmbiguousBackend.code(),
                )),
            ),
        ];

        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("test-all");
        engines
            .with(engine("test-vv", Capability::ValueValidity))
            .expect("test-vv");
        for (disposition, handed_diagnostic) in dispositions {
            let ran = std::cell::Cell::new(false);
            let item = item(
                "test-all",
                Capability::FiniteReplay,
                DeclarationFamily::StateModel,
                &ran,
            )
            .disposed(disposition, handed_diagnostic);
            let record = analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits")
            .into_iter()
            .next()
            .expect("one requested item has one result");
            let AnalysisSettlement::Disposed(disposed) = record.settlement else {
                panic!("inapplicable item must settle by disposition");
            };
            assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
            let diagnostic = disposed.diagnostic.expect("inapplicable-kind diagnostic");
            assert_eq!(
                diagnostic.code,
                CatalogCode::new("invalid_capability", "inapplicable-kind")
            );
            assert_eq!(
                diagnostic.payload,
                Payload::Inapplicable {
                    request_index: RequestIndex::new(0),
                    capability: Capability::FiniteReplay,
                    family: Some(DeclarationFamily::StateModel),
                }
            );
            assert!(!ran.get(), "an inapplicable item must not run an engine");
        }
    }

    #[trace("TC-1302", "FR-507-AC-1", "FR-057-AC-11")]
    #[test]
    fn every_capability_family_pair_is_admitted_or_refused_before_engine_work() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let families = [
            DeclarationFamily::Value,
            DeclarationFamily::StateModel,
            DeclarationFamily::TemporalTrace,
            DeclarationFamily::RelationClaim,
            DeclarationFamily::Protocol,
            DeclarationFamily::Probabilistic,
            DeclarationFamily::RealTime,
        ];
        let mut expected_runs = 0;
        let ran = std::cell::Cell::new(0);
        let mut index = 0;
        let items = Capability::ALL
            .iter()
            .copied()
            .flat_map(|kind| families.into_iter().map(move |family| (kind, family)))
            .map(|(kind, family)| {
                let request_index = RequestIndex::new(index);
                index += 1;
                if kind.applies_to_declaration(family) {
                    expected_runs += 1;
                }
                AnalyzeItem::new(
                    request_index,
                    kind,
                    Some(family),
                    Mode::Bounded,
                    "test-all",
                    |_| {
                        ran.set(ran.get() + 1);
                        EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        )))
                    },
                )
            })
            .collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(records.len(), 12 * 7);
        assert_eq!(ran.get(), expected_runs);
        assert_eq!(expected_runs, 14);
        for record in &records {
            let AnalysisSettlement::Disposed(disposed) = &record.settlement else {
                continue;
            };
            assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
            let Some(DispositionDiagnostic {
                code,
                payload:
                    Payload::Inapplicable {
                        request_index,
                        capability,
                        family,
                    },
            }) = disposed.diagnostic.as_ref()
            else {
                panic!("inapplicable pair has its typed family diagnostic");
            };
            assert_eq!(*request_index, record.request_index);
            assert!(!capability
                .applies_to_declaration(family.expect("this matrix row has a known family")));
            assert_eq!(code.cause(), "inapplicable-kind");
        }
    }

    /// Items 0 (`operation-contract`, supported) and 1 (`finite-replay`,
    /// inapplicable to a state claim), with item 1's requiredness set.
    fn aggregate_pair<'a>(
        calls: &'a std::cell::Cell<u32>,
        second_required: bool,
    ) -> Vec<AnalyzeItem<'a>> {
        let work = move |_: &Cancel| {
            calls.set(calls.get() + 1);
            EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            )))
        };
        vec![
            AnalyzeItem::new(
                RequestIndex::new(0),
                Capability::OperationContract,
                Some(DeclarationFamily::StateModel),
                Mode::Bounded,
                "test-all",
                work,
            )
            .required(true),
            AnalyzeItem::new(
                RequestIndex::new(1),
                Capability::FiniteReplay,
                Some(DeclarationFamily::StateModel),
                Mode::Bounded,
                "test-all",
                work,
            )
            .required(second_required),
        ]
    }

    #[trace("TC-1302", "FR-507-AC-5")]
    #[test]
    fn an_inapplicable_required_item_keeps_its_position_and_skips_engine_work() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let calls = std::cell::Cell::new(0);
        let items = aggregate_pair(&calls, true);
        let requirements: Vec<_> = items.iter().map(AnalyzeItem::requirement).collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");

        let records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(records.len(), 2);
        assert_eq!(records[0].request_index, RequestIndex::new(0));
        assert!(matches!(
            &records[0].settlement,
            AnalysisSettlement::Terminal(_)
        ));
        assert_eq!(records[1].request_index, RequestIndex::new(1));
        let AnalysisSettlement::Disposed(disposed) = &records[1].settlement else {
            panic!("the required inapplicable item is declined");
        };
        assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
        assert_eq!(
            disposed
                .diagnostic
                .as_ref()
                .map(|diagnostic| diagnostic.code),
            Some(CatalogCode::new("invalid_capability", "inapplicable-kind"))
        );
        assert_eq!(calls.get(), 1);
        assert_eq!(
            aggregate(&requirements, &records),
            Ok(Aggregate::Unavailable {
                request_index: RequestIndex::new(1)
            })
        );
    }

    #[trace("TC-1302", "FR-507-AC-5")]
    #[test]
    fn an_inapplicable_optional_item_leaves_the_aggregate_attainable() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let calls = std::cell::Cell::new(0);
        let items = aggregate_pair(&calls, false);
        let requirements: Vec<_> = items.iter().map(AnalyzeItem::requirement).collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");

        let records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(calls.get(), 1);
        assert_eq!(
            aggregate(&requirements, &records),
            Ok(Aggregate::Attainable)
        );
    }

    #[trace("TC-1302", "FR-507-AC-5")]
    #[test]
    fn the_aggregate_rejects_duplicate_missing_and_unexpected_indices() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let calls = std::cell::Cell::new(0);
        let items = aggregate_pair(&calls, false);
        let requirements: Vec<_> = items.iter().map(AnalyzeItem::requirement).collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let mut records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        let last = records.pop().expect("two records");

        assert_eq!(
            aggregate(&requirements, &records),
            Err(AggregateGap::Missing(RequestIndex::new(1)))
        );
        assert_eq!(
            aggregate(&requirements[..1], &[records.remove(0), last]),
            Err(AggregateGap::Unexpected(RequestIndex::new(1)))
        );
        let doubled = [requirements[0], requirements[0]];
        assert_eq!(
            aggregate(&doubled, &[]),
            Err(AggregateGap::Duplicate(RequestIndex::new(0)))
        );
    }

    #[trace("TC-1302", "FR-507-AC-3")]
    #[test]
    fn protocol_kinds_apply_only_to_protocol_claims() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let protocol_kinds = [
            Capability::FiniteReplay,
            Capability::GlobalConformance,
            Capability::Monitorability,
            Capability::LocalProjection,
            Capability::Refinement,
            Capability::Realizability,
            Capability::Composition,
        ];
        let families = [
            DeclarationFamily::Protocol,
            DeclarationFamily::StateModel,
            DeclarationFamily::Value,
            DeclarationFamily::TemporalTrace,
        ];
        let calls = std::cell::Cell::new(0);
        let mut request_index = 0;
        let items = protocol_kinds
            .into_iter()
            .flat_map(|kind| families.map(move |family| (kind, family)))
            .map(|(kind, family)| {
                let index = RequestIndex::new(request_index);
                request_index += 1;
                AnalyzeItem::new(index, kind, Some(family), Mode::Bounded, "test-all", |_| {
                    calls.set(calls.get() + 1);
                    EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    )))
                })
            })
            .collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");

        let records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(records.len(), 7 * 4);
        assert_eq!(calls.get(), 7);
        for record in &records {
            let AnalysisSettlement::Disposed(disposed) = &record.settlement else {
                continue;
            };
            assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
            assert_eq!(
                disposed
                    .diagnostic
                    .as_ref()
                    .map(|diagnostic| diagnostic.code),
                Some(CatalogCode::new("invalid_capability", "inapplicable-kind"))
            );
        }
    }

    #[trace("TC-1302", "TC-115", "FR-507-AC-4", "FR-057-AC-11")]
    #[test]
    fn probabilistic_and_schedulability_kinds_apply_only_to_their_claim_families() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let cases = [
            (
                Capability::ProbabilisticSatisfaction,
                DeclarationFamily::Probabilistic,
            ),
            (
                Capability::ProbabilisticSatisfaction,
                DeclarationFamily::StateModel,
            ),
            (Capability::Schedulability, DeclarationFamily::RealTime),
            (Capability::Schedulability, DeclarationFamily::StateModel),
        ];
        let calls = std::cell::Cell::new(0);
        let items = cases
            .into_iter()
            .enumerate()
            .map(|(position, (kind, family))| {
                AnalyzeItem::new(
                    RequestIndex::new(position),
                    kind,
                    Some(family),
                    Mode::Bounded,
                    "test-all",
                    |_| {
                        calls.set(calls.get() + 1);
                        EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        )))
                    },
                )
            })
            .collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");

        let records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(records.len(), cases.len());
        assert_eq!(calls.get(), 2);
        assert!(matches!(
            &records[0].settlement,
            AnalysisSettlement::Terminal(_)
        ));
        assert!(matches!(
            &records[2].settlement,
            AnalysisSettlement::Terminal(_)
        ));
        for index in [1, 3] {
            let AnalysisSettlement::Disposed(disposed) = &records[index].settlement else {
                panic!("a state-model claim rejects this capability kind");
            };
            assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
            assert_eq!(
                disposed
                    .diagnostic
                    .as_ref()
                    .map(|diagnostic| diagnostic.code),
                Some(CatalogCode::new("invalid_capability", "inapplicable-kind"))
            );
        }
    }

    #[trace("TC-1302", "FR-507-AC-9")]
    #[test]
    fn an_unresolved_claim_family_is_inapplicable_for_every_kind() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        for kind in Capability::ALL.iter().copied() {
            let record = analyze_items(
                &Engines::default(),
                vec![AnalyzeItem::unadapted(RequestIndex::new(7), kind, None)],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits")
            .remove(0);
            let AnalysisSettlement::Disposed(disposed) = record.settlement else {
                panic!("a claim with no resolved family cannot run");
            };
            assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
            assert_eq!(
                disposed.diagnostic.expect("typed refusal").payload,
                Payload::Inapplicable {
                    request_index: RequestIndex::new(7),
                    capability: kind,
                    family: None,
                }
            );
        }
    }

    fn disposed(records: &[AnalyzeRecord]) -> &Disposed {
        match &records[0].settlement {
            AnalysisSettlement::Disposed(disposed) => disposed,
            AnalysisSettlement::Terminal(terminal) => {
                panic!("expected a disposition: {terminal:?}")
            }
        }
    }

    /// FR-489-AC-5: linked registrations contain exactly the descriptors
    /// owned by EN-1, EN-4, EN-5, EN-6, EN-7, value-checker,
    /// contract-checker and protocol-analysis, with each engine's identity
    /// and advertised kinds intact.
    #[trace("TC-1272", "FR-489-AC-5")]
    #[test]
    fn linked_engine_registrations_expose_the_owned_descriptors() {
        let engines = Engines::fsl().expect("FSL's linked engine descriptors are admitted");
        let registrations: Vec<_> = engines.registrations().collect();

        assert_eq!(
            registrations
                .iter()
                .map(|descriptor| descriptor.id().as_str())
                .collect::<Vec<_>>(),
            [
                "en-1",
                "en-4",
                "en-5",
                "en-6",
                "value-checker",
                "contract-checker",
                "protocol-analysis",
                "en-7"
            ]
        );
        let [en1, en4, en5, _en6, value, contract, protocol, en7] = registrations.as_slice() else {
            panic!("the linked engine set contains the eight FR-489-AC-5 descriptors");
        };
        assert_eq!(
            en7.advertises().collect::<Vec<_>>(),
            [(Capability::Schedulability, Mode::Unbounded)]
        );
        assert!(registrations
            .iter()
            .all(|descriptor| descriptor.origin() == ProviderOrigin::Linked));
        assert!(en1
            .advertises()
            .any(|(kind, _)| kind == Capability::TemporalSatisfaction));
        assert!(en4
            .advertises()
            .any(|(kind, _)| kind == Capability::ProbabilisticSatisfaction));
        assert!(en5
            .advertises()
            .any(|(kind, _)| kind == Capability::ProbabilisticSatisfaction));
        assert!(value
            .advertises()
            .any(|(kind, _)| kind == Capability::ValueValidity));
        assert!(contract
            .advertises()
            .any(|(kind, _)| kind == Capability::OperationContract));
        let mut kinds: Vec<_> = protocol.advertises().map(|(kind, _)| kind).collect();
        kinds.sort_by_key(|kind| kind.to_wire());
        assert_eq!(
            kinds,
            [
                Capability::FiniteReplay,
                Capability::GlobalConformance,
                Capability::LocalProjection,
                Capability::Realizability,
            ]
        );
    }

    /// FR-281-AC-10: a second engine of one `BackendId` is refused as
    /// `duplicate-backend` and the set still runs the first.
    #[trace("TC-762", "FR-281-AC-10")]
    #[test]
    fn a_duplicate_backend_is_refused_and_the_set_is_unchanged() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let refusal = engines
            .with(engine("test-a", Capability::ValueValidity))
            .expect_err("a duplicate");
        assert_eq!(refusal.backend, BackendId::new("test-a"));
        assert_eq!(refusal.catalog_code().cause(), "duplicate-backend");
        let ran = std::cell::Cell::new(false);
        let records = analyze_items(
            &engines,
            vec![item(
                "test-a",
                Capability::OperationContract,
                DeclarationFamily::StateModel,
                &ran,
            )],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        assert!(ran.get());
        assert!(records[0].terminal().is_some());
    }

    #[test]
    #[ix_trace_rs::trace("FR-1052-AC-15")]
    fn certification_retention_denial_preserves_the_original_record_vector() {
        let mut records = Vec::with_capacity(7);
        for index in 0..3 {
            let index = RequestIndex::new(index);
            let terminal = if index == RequestIndex::new(1) {
                TerminalRecord::proved_by_provider(
                    index,
                    BackendId::new("original"),
                    fsl_replay::Certification::Uncertified,
                )
            } else {
                TerminalRecord::failed(index, BackendId::new("original"))
            };
            records.push(AnalyzeRecord::of(
                index,
                AnalysisSettlement::Terminal(Box::new(terminal)),
            ));
        }
        let storage = records.as_ptr();
        let capacity = records.capacity();
        let denied_terminal =
            records[1].terminal().expect("original terminal") as *const TerminalRecord;
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 32,
                output_bytes: 0,
            },
        );
        let error =
            apply_certification_policy(CertificationPolicy::RequireCertified, records, &mut owner)
                .expect_err("the actual owner denies retaining the original uncertified proof");
        let AnalyzeRefusal::CertificationRetention { records, failure } = error else {
            panic!("policy admission must retain the original request records");
        };
        assert_eq!(records.as_ptr(), storage);
        assert_eq!(records.capacity(), capacity);
        assert_eq!(records.len(), 3);
        for (index, record) in records.iter().enumerate() {
            assert_eq!(record.request_index, RequestIndex::new(index));
        }
        let original = records[1].terminal().expect("denied original terminal");
        assert!(std::ptr::eq(original, denied_terminal));
        assert!(matches!(
            original.value(),
            TerminalValue::Proved {
                certification: fsl_replay::Certification::Uncertified,
                ..
            }
        ));
        assert!(matches!(
            records[0].terminal().expect("first record").value(),
            TerminalValue::Failed
        ));
        assert!(matches!(
            records[2].terminal().expect("last record").value(),
            TerminalValue::Failed
        ));
        assert!(
            matches!(failure, fsl_foundation::budget::OutputAdmissionFailure::OutputBytes { limit: 0, consumed: 0, requested } if requested > 0)
        );
    }

    /// FR-1052 (TC-3240): the library batch entry settles an uncertified
    /// proof as its policy says.
    #[ix_trace_rs::trace("TC-3240", "FR-1052-AC-15")]
    #[test]
    fn analyze_items_settles_an_uncertified_proof_under_its_policy() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("one engine");
        for (certification, proved) in [
            (fsl_replay::CertificationPolicy::AdmitAny, true),
            (fsl_replay::CertificationPolicy::RequireCertified, false),
        ] {
            let item = AnalyzeItem::new(
                RequestIndex::new(0),
                Capability::OperationContract,
                Some(DeclarationFamily::StateModel),
                Mode::Bounded,
                "test-a",
                |_| {
                    EngineReport::FiniteHyper(Box::new(FiniteHyperReport {
                        terminal: TerminalRecord::proved_by_provider(
                            RequestIndex::new(0),
                            fsl_foundation::BackendId::new("test-a"),
                            fsl_replay::Certification::Uncertified,
                        ),
                        counterexample: None,
                    }))
                },
            );
            let records = analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
                certification,
                &mut output_admission,
            )
            .expect("the declared fixture request admits");
            let value = records[0].terminal().expect("a terminal record").value();
            match (proved, value) {
                (
                    true,
                    TerminalValue::Proved {
                        basis: fsl_replay::ProofBasis::Inductive { depth: 0 },
                        certification: fsl_replay::Certification::Uncertified,
                    },
                ) => {}
                (
                    false,
                    TerminalValue::Inconclusive(
                        fsl_replay::InconclusiveCause::RetainedProofNotCertified(original),
                    ),
                ) => {
                    assert!(matches!(
                        original.basis(),
                        fsl_replay::ProofBasis::Inductive { depth: 0 }
                    ));
                    assert_eq!(
                        original.certification(),
                        fsl_replay::Certification::Uncertified
                    );
                }
                _ => panic!("the policy must preserve the complete original proof: {value:?}"),
            }
        }
    }

    /// FR-281-AC-10: a `Supported` candidate that does not advertise the
    /// item's kind and mode settles `inconsistent-candidates` and does not
    /// run; one the set does not hold settles `unknown-backend`.
    #[trace("TC-762", "FR-281-AC-10")]
    #[test]
    fn an_inconsistent_or_unknown_candidate_settles_invalid_request_and_runs_nothing() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::ValueValidity))
            .expect("first");
        let ran = std::cell::Cell::new(false);
        let records = analyze_items(
            &engines,
            vec![item(
                "test-a",
                Capability::TemporalSatisfaction,
                DeclarationFamily::TemporalTrace,
                &ran,
            )],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        let settled = disposed(&records);
        assert_eq!(settled.kind, DispositionKind::InvalidRequest);
        let diagnostic = settled.diagnostic.as_ref().expect("a diagnostic");
        assert_eq!(diagnostic.code.cause(), "inconsistent-candidates");
        assert_eq!(
            diagnostic.payload,
            Payload::Inconsistent {
                candidate: BackendId::new("test-a"),
                kind: Capability::TemporalSatisfaction,
                mode: Mode::Bounded,
            }
        );
        let records = analyze_items(
            &engines,
            vec![item(
                "test-c",
                Capability::ValueValidity,
                DeclarationFamily::Value,
                &ran,
            )],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        let diagnostic = disposed(&records).diagnostic.clone().expect("a diagnostic");
        assert_eq!(diagnostic.code.cause(), "unknown-backend");
        assert_eq!(
            diagnostic.payload,
            Payload::Backend(BackendId::new("test-c"))
        );
        assert!(!ran.get());
    }

    /// FR-281-AC-8: an item settled `InvalidRequest` (an ambiguous route, for
    /// one) keeps its caller-given diagnostic and runs no engine; its
    /// neighbours still settle.
    #[trace("TC-762", "FR-281-AC-8")]
    #[test]
    fn a_disposition_settles_its_item_alone_and_runs_nothing() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::ValueValidity))
            .expect("first");
        let ran = std::cell::Cell::new(false);
        let ambiguous = DispositionDiagnostic::new(NegotiationOutcome::AmbiguousBackend.code());
        let records = analyze_items(
            &engines,
            vec![
                item(
                    "test-a",
                    Capability::ValueValidity,
                    DeclarationFamily::Value,
                    &ran,
                )
                .disposed(RouteDisposition::InvalidRequest, Some(ambiguous.clone())),
                item(
                    "test-a",
                    Capability::ValueValidity,
                    DeclarationFamily::Value,
                    &ran,
                ),
            ],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        let settled = disposed(&records);
        assert_eq!(settled.kind, DispositionKind::InvalidRequest);
        assert_eq!(settled.diagnostic.as_ref(), Some(&ambiguous));
        assert!(records[1].terminal().is_some());
    }

    /// FR-286 and FSpec FR-331: an item a disposition settles carries its
    /// diagnostic as `{code, cause, detail}`, `detail` keyed by FR-272 payload
    /// names. An `unsupported` item has no `cause`; an `invalid-request` item
    /// has no `result` and no `cause` (FR-286, FR-621).
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn dispositions_write_their_diagnostic_detail_into_the_item() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        use serde_json::json;
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let ran = std::cell::Cell::new(false);
        let mut written = |item: AnalyzeItem<'_>| {
            let records = analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits");
            let records = terminal_records(records);
            OutcomeItem::wire_from_terminal_using(&records[0], &mut output_admission)
                .expect("the declared output owner admits the original terminal")
        };

        let unbounded = written(refusing(|| Refusal::RequiresBound));
        assert_eq!(unbounded["result"], "unsupported");
        assert!(unbounded.get("cause").is_none(), "{unbounded}");
        assert_eq!(
            unbounded["diagnostic"],
            json!({
                "code": "unsupported_projection",
                "cause": "unbounded-extent",
                "detail": {
                    "kind": "operation-contract",
                    "candidate": "test-a",
                    "modes": ["bounded"],
                },
            })
        );

        let inapplicable = written(item(
            "test-a",
            Capability::FiniteReplay,
            DeclarationFamily::StateModel,
            &ran,
        ));
        assert!(inapplicable.get("result").is_none(), "{inapplicable}");
        assert!(inapplicable.get("cause").is_none(), "{inapplicable}");
        assert_eq!(
            inapplicable["diagnostic"],
            json!({
                "code": "invalid_capability",
                "cause": "inapplicable-kind",
                "detail": {
                    "request_index": 0,
                    "capability": "finite-replay",
                    "family": "state-model",
                },
            })
        );

        let inconsistent = written(item(
            "test-a",
            Capability::TemporalSatisfaction,
            DeclarationFamily::TemporalTrace,
            &ran,
        ));
        assert!(inconsistent.get("result").is_none(), "{inconsistent}");
        assert!(inconsistent.get("cause").is_none(), "{inconsistent}");
        assert_eq!(
            inconsistent["diagnostic"]["detail"],
            json!({ "candidates": ["test-a"] })
        );

        let unknown = written(item(
            "test-c",
            Capability::OperationContract,
            DeclarationFamily::StateModel,
            &ran,
        ));
        assert_eq!(
            unknown["diagnostic"]["detail"],
            json!({ "backend": "test-c" })
        );
        assert!(!ran.get());
    }

    /// FSpec FR-290-AC-14: an operation-contract refusal preserves the
    /// request's finite-bound availability, while a prior capability
    /// disposition remains unsupported-requested-capability.
    #[trace("FSpec-TC-950", "FSpec-FR-290-AC-14", "TC-845", "FR-335-AC-2")]
    #[test]
    fn operation_contract_requires_bound_uses_finite_bound_availability() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        use serde_json::json;

        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let mut write = |available| {
            let item = refusing(|| Refusal::RequiresBound).operation_contract_extent(
                Capability::OperationContract,
                fsl_route::request::ExtentClassification::Unbounded {
                    finite_bound_available: available,
                },
            );
            let mut records = terminal_records(
                analyze_items(
                    &engines,
                    vec![item],
                    &Cancel::new(),
                    fsl_replay::CertificationPolicy::AdmitAny,
                    &mut output_admission,
                )
                .expect("the declared fixture request admits"),
            );
            let mut record = records.remove(0);
            let document = analyze_document(
                std::slice::from_mut(&mut record),
                &[],
                &mut output_admission,
            )
            .expect("the disposed analyzer record serializes");
            let wire: serde_json::Value =
                serde_json::from_slice(&document.to_bytes().expect("the document encodes"))
                    .expect("the document is JSON");
            (record, wire["items"][0].clone())
        };

        let (record, item) = write(true);
        let written = item["diagnostic"].clone();
        assert!(record.settled_by_disposition());
        assert!(record.backend().is_none());
        assert_eq!(item["category"], "unsupported");
        assert_eq!(
            written,
            json!({"code": "requires_bound", "cause": "requires-bound", "detail": {}})
        );
        assert_eq!(item["result"], "unsupported");
        assert_eq!(item["record"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["request_index"], 0);
        assert_eq!(item["request_index"], 0);
        let mut members: Vec<&str> = item
            .as_object()
            .expect("an item object")
            .keys()
            .map(String::as_str)
            .collect();
        members.sort_unstable();
        assert_eq!(
            members,
            [
                "accounting",
                "category",
                "diagnostic",
                "record",
                "request_index",
                "result",
            ],
            "a disposition carries no verdict, certificate or evidence: {item}"
        );

        let (record, item) = write(false);
        let written = item["diagnostic"].clone();
        assert!(record.settled_by_disposition());
        assert!(record.backend().is_none());
        assert_eq!(item["category"], "unsupported");
        assert_eq!(
            written,
            json!({
                "code": "unsupported_projection",
                "cause": "unbounded-extent",
                "detail": {
                    "kind": "operation-contract",
                    "candidate": "test-a",
                    "modes": ["bounded"],
                },
            })
        );
        assert_eq!(item["result"], "unsupported");
        assert_eq!(item["record"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["request_index"], 0);
        assert_eq!(item["request_index"], 0);
        let mut members: Vec<&str> = item
            .as_object()
            .expect("an item object")
            .keys()
            .map(String::as_str)
            .collect();
        members.sort_unstable();
        assert_eq!(
            members,
            [
                "accounting",
                "category",
                "diagnostic",
                "record",
                "request_index",
                "result",
            ],
            "a disposition carries no verdict, certificate or evidence: {item}"
        );
    }

    /// FSpec FR-290-AC-14: preserve the pre-negotiated missing-population
    /// disposition through the analyzer request and output path. Candidate
    /// domain negotiation itself belongs to the driver.
    #[trace("FSpec-TC-950", "FSpec-FR-290-AC-14")]
    #[test]
    fn operation_contract_preserves_missing_population_disposition() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        use serde_json::json;

        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let diagnostic = unsupported_kind(Capability::OperationContract);
        let item = refusing(|| {
            Refusal::Failed(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            ))
        })
        .disposed(RouteDisposition::Unsupported, Some(diagnostic));
        let mut records = terminal_records(
            analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits"),
        );
        let mut record = records.remove(0);
        let document = analyze_document(
            std::slice::from_mut(&mut record),
            &[],
            &mut output_admission,
        )
        .expect("the negotiated disposition serializes");
        let wire: serde_json::Value =
            serde_json::from_slice(&document.to_bytes().expect("the document encodes"))
                .expect("the document is JSON");
        let item = wire["items"][0].clone();
        let written = item["diagnostic"].clone();

        assert!(record.settled_by_disposition());
        assert!(record.backend().is_none());
        assert_eq!(item["category"], "unsupported");
        assert_eq!(
            written,
            json!({
                "code": "unsupported_projection",
                "cause": "unsupported-requested-capability",
                "detail": {"kind": "operation-contract"},
            })
        );
        assert_eq!(item["result"], "unsupported");
        assert_eq!(item["record"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["request_index"], 0);
        assert_eq!(item["request_index"], 0);
        let mut members: Vec<&str> = item
            .as_object()
            .expect("an item object")
            .keys()
            .map(String::as_str)
            .collect();
        members.sort_unstable();
        assert_eq!(
            members,
            [
                "accounting",
                "category",
                "diagnostic",
                "record",
                "request_index",
                "result",
            ],
            "a disposition carries no verdict, certificate or evidence: {item}"
        );
    }

    fn refusing<'a>(refusal: impl Fn() -> Refusal + 'a) -> AnalyzeItem<'a> {
        AnalyzeItem::new(
            RequestIndex::new(0),
            Capability::OperationContract,
            Some(DeclarationFamily::StateModel),
            Mode::Bounded,
            "test-a",
            move |_| EngineReport::Refused(refusal()),
        )
    }

    /// QSL-2850 FR-281 "Engine refusals": an `unsupported` refusal that carries
    /// detail settles a record naming the engine that decided it, as the
    /// detail-less refusal does.
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn an_unsupported_refusal_with_detail_names_its_engine() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let item = refusing(|| {
            let mut detail = serde_json::Map::new();
            detail.insert("fact".to_owned(), "package-fact".into());
            Refusal::unsupported_with_detail(
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                detail,
            )
        });
        let records = terminal_records(
            analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits"),
        );
        let record = &records[0];
        assert_eq!(record.backend(), Some(&BackendId::new("test-a")));
        let detail = record.disposition_detail().expect("the refusal's detail");
        assert_eq!(detail["fact"], "package-fact");
        assert_eq!(detail["backend"], "test-a");
    }

    /// FSpec FR-272: a `backend` member the engine set (the provider whose class
    /// excludes the construct) is not overwritten by the deciding engine.
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn an_engine_set_backend_member_in_the_detail_is_kept() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let item = refusing(|| {
            let mut detail = serde_json::Map::new();
            detail.insert("backend".to_owned(), "provider-x".into());
            Refusal::unsupported_with_detail(
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                detail,
            )
        });
        let records = terminal_records(
            analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits"),
        );
        assert_eq!(records[0].backend(), Some(&BackendId::new("test-a")));
        let detail = records[0].disposition_detail().expect("the detail");
        assert_eq!(detail["backend"], "provider-x");
    }

    /// FR-281-AC-11: each engine refusal row settles its record naming the
    /// engine; an unbounded extent carries FSpec FR-272's payload (kind,
    /// candidate, advertised modes).
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn engine_refusals_settle_by_the_refusal_table() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let mut run = |refusal: fn() -> Refusal| {
            analyze_items(
                &engines,
                vec![refusing(refusal)],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits")
        };

        let records = run(|| Refusal::RequiresBound);
        let settled = disposed(&records);
        assert_eq!(settled.kind, DispositionKind::Unsupported);
        assert_eq!(settled.backend, Some(BackendId::new("test-a")));
        let diagnostic = settled.diagnostic.as_ref().expect("a diagnostic");
        assert_eq!(
            diagnostic.code.to_string(),
            "unsupported_projection/unbounded-extent"
        );
        assert_eq!(
            diagnostic.payload,
            Payload::Unbounded {
                kind: Capability::OperationContract,
                candidate: BackendId::new("test-a"),
                modes: vec![Mode::Bounded],
            }
        );

        let records = run(|| Refusal::NotStatistical);
        assert_eq!(disposed(&records).kind, DispositionKind::InvalidRequest);
        assert_eq!(
            disposed(&records)
                .diagnostic
                .as_ref()
                .map(|d| d.code.to_string()),
            Some("invalid_capability/not-statistical".to_owned())
        );

        let records = run(|| {
            Refusal::InvalidRequest(CatalogCode::new(
                "invalid_runtime_input",
                "conflicting-identity",
            ))
        });
        let invalid = disposed(&records);
        assert_eq!(invalid.kind, DispositionKind::InvalidRequest);
        assert_eq!(invalid.backend, Some(BackendId::new("test-a")));
        assert_eq!(
            invalid
                .diagnostic
                .as_ref()
                .map(|diagnostic| diagnostic.code.to_string()),
            Some("invalid_runtime_input/conflicting-identity".to_owned())
        );

        let records = run(|| {
            Refusal::Unsupported(CatalogCode::new(
                "unsupported_construct",
                "not-yet-implemented",
            ))
        });
        assert_eq!(disposed(&records).kind, DispositionKind::Unsupported);

        let records = run(|| {
            Refusal::Unsupported(CatalogCode::new("unsupported_construct", "not-stochastic"))
        });
        assert_eq!(
            disposed(&records)
                .diagnostic
                .as_ref()
                .map(|diagnostic| diagnostic.code.to_string()),
            Some("unsupported_construct/not-stochastic".to_owned())
        );

        let records = run(|| {
            Refusal::Declined(
                ProofRefusalCause::IncompleteInput,
                DeclineCode::Fsl(fsl_foundation::Code::UnavailableObservation),
                CatalogCode::new("unavailable_observation", "missing-required-artifact"),
            )
        });
        assert!(matches!(
            records[0].terminal().map(TerminalRecord::value),
            Some(TerminalValue::Declined {
                cause: ProofRefusalCause::IncompleteInput,
                ..
            })
        ));

        let wrong = CatalogCode::new("invalid_runtime_input", "wrong-value-kind");
        let records = analyze_items(
            &engines,
            vec![refusing(move || Refusal::Failed(wrong))],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        let terminal = records[0].terminal().expect("a terminal record");
        assert!(matches!(terminal.value(), TerminalValue::Failed));
        assert_eq!(terminal.diagnostic(), Some(wrong));
        assert_eq!(terminal.backend(), Some(&BackendId::new("test-a")));
    }
    /// FR-276-AC-4: the test engine settles the first item, then blocks on
    /// the second until the handle is cancelled from another thread. The
    /// first record is unchanged, the item still open settles `incomplete`
    /// with the cancellation cause, and a later item runs no work.
    #[trace("TC-757", "FR-276-AC-4")]
    #[test]
    fn a_cancel_settles_the_item_still_open_incomplete_and_keeps_the_settled_one() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        fn failed() -> EngineReport {
            EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            )))
        }
        fn item<'a>(
            index: usize,
            work: impl FnOnce(&Cancel) -> EngineReport + 'a,
        ) -> AnalyzeItem<'a> {
            AnalyzeItem::new(
                RequestIndex::new(index),
                Capability::OperationContract,
                Some(DeclarationFamily::StateModel),
                Mode::Bounded,
                "test-all",
                work,
            )
        }
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let uncancelled = analyze_items(
            &engines,
            vec![item(0, |_| failed())],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        let cancel = Cancel::new();
        let (blocked, wait_for_block) = std::sync::mpsc::channel();
        let canceller = {
            let cancel = cancel.clone();
            std::thread::spawn(move || {
                wait_for_block
                    .recv_timeout(std::time::Duration::from_secs(10))
                    .expect("the second item blocked");
                cancel.cancel(CancelCause::Requested);
            })
        };
        let third_ran = std::cell::Cell::new(false);
        let items = vec![
            item(0, |_| failed()),
            item(1, move |cancel| {
                blocked.send(()).expect("the canceller waits");
                let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
                while !cancel.poll() {
                    assert!(
                        std::time::Instant::now() < deadline,
                        "the handle was never cancelled"
                    );
                    std::thread::yield_now();
                }
                failed()
            }),
            item(2, |_| {
                third_ran.set(true);
                failed()
            }),
        ];
        let records = analyze_items(
            &engines,
            items,
            &cancel,
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        canceller.join().expect("the canceller finished");

        assert_eq!(records.len(), 3);
        assert_eq!(
            OutcomeItem::wire_from_terminal_using(
                records[0].terminal().expect("the actual item is terminal"),
                &mut output_admission,
            )
            .expect("the actual full terminal wire is admitted"),
            OutcomeItem::wire_from_terminal_using(
                uncancelled[0]
                    .terminal()
                    .expect("the control item is terminal"),
                &mut output_admission,
            )
            .expect("the control full terminal wire is admitted"),
        );
        for record in &records[1..] {
            assert!(matches!(
                record.terminal().map(TerminalRecord::value),
                Some(TerminalValue::Incomplete(IncompleteCause::Cancelled {
                    source: CancelCause::Requested,
                }))
            ));
        }
        assert!(!third_ran.get());
    }
    /// FR-621-AC-37: an engine refusal that settles as a disposition, followed
    /// by a verdict-phase cancel, still yields a valid result-settled accounting.
    #[trace("FR-621-AC-37")]
    #[test]
    fn a_verdict_phase_cancel_after_a_disposition_refusal_keeps_result_accounting() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let item = AnalyzeItem::new(
            RequestIndex::new(0),
            Capability::OperationContract,
            Some(DeclarationFamily::StateModel),
            Mode::Bounded,
            "test-all",
            |cancel: &Cancel| {
                cancel.cancel(CancelCause::Requested);
                assert!(cancel.poll(), "the item's last charge sees the cancel");
                EngineReport::Refused(Refusal::Unsupported(CatalogCode::new(
                    "unsupported_construct",
                    "not-yet-implemented",
                )))
            },
        );
        let records = analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert!(matches!(
            records[0].terminal().map(TerminalRecord::value),
            Some(TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested,
            }))
        ));
        let accounting = records[0].accounting.as_ref().expect("valid accounting");
        assert_eq!(
            accounting.settled_by(),
            fsl_replay::outcome::accounting::AccountingSettlement::Result
        );
        assert!(accounting.tool().is_some());
    }
    /// FR-621-AC-37: a cancellation observed after the engine ran settles the
    /// item incomplete but keeps the engine's limits and tool in its accounting.
    #[trace("FR-621-AC-37")]
    #[test]
    fn a_verdict_phase_cancel_keeps_the_engine_accounting() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let item = AnalyzeItem::new(
            RequestIndex::new(0),
            Capability::OperationContract,
            Some(DeclarationFamily::StateModel),
            Mode::Bounded,
            "test-all",
            |cancel: &Cancel| {
                cancel.cancel(CancelCause::Requested);
                assert!(cancel.poll(), "the item's last charge sees the cancel");
                let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
                    RequestIndex::new(0),
                    fsl_replay::outcome::accounting::AccountingSettlement::Result,
                );
                if let Ok(owner) = accounting.as_mut() {
                    owner.set_limit("max_states", 7).expect("a valid limit");
                }
                EngineReport::Accounted {
                    original: Box::new(EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    )))),
                    accounting: Box::new(accounting),
                }
            },
        );
        let records = analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert!(matches!(
            records[0].terminal().map(TerminalRecord::value),
            Some(TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested,
            }))
        ));
        let accounting = records[0].accounting.as_ref().expect("accounting");
        assert_eq!(accounting.configured_limit("max_states"), Some(7));
        assert!(accounting.tool().is_some());
    }

    #[trace("FR-226-AC-13", "FR-276-AC-4")]
    #[test]
    fn protocol_report_wrappers_preserve_the_verdict_cancellation_snapshot() {
        use filament_semantic_value::checking::{CheckMode, CheckingLimits};
        use fsl_model_intake::package_input;
        use fsl_replay::{
            CheckedSubject, ModelCheckOutcome, OwnedCheckItem, ProtocolCertificateRequest,
            ProtocolCheckSubject, SubjectPackage, SubjectRunLimits,
        };
        use fsl_semantics::model::intake::admit_unit;

        let packages = package_input(std::iter::empty::<&[u8]>()).expect("empty domain input");
        let snapshots = fsl_semantics::model::observation::DocumentProvision::new();
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("test", "wrapped-verdict"),
            "wrapped-verdict.native",
            b"language \"ix:native\" edition \"1-draft\";
              profile v = \"filament.value.complete/v1\";
              function noop using v(): Boolean pure { true }",
            fsl_cst::Limits::default(),
        )
        .expect("fixture parses");
        let unit = fsl_forms::build_unit(&parsed).expect("fixture builds");
        let models = admit_unit(&unit.selections().models, &packages, limits.normalization)
            .expect("fixture declares no model imports");
        let graph = fsl_semantics::check::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "wrapped-verdict".to_owned(),
            unit,
            models,
            Vec::new(),
        )
        .expect("fixture assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("fixture checks");
        let package = fsl_package::CheckedPackage::link(graph);
        let certificate = ProtocolCertificateRequest {
            subject: ProtocolCheckSubject {
                model: CheckedSubject {
                    package: SubjectPackage::Source {
                        package: &package,
                        read: None,
                    },
                    binding: fsl_replay::SubjectBinding {
                        packages: &packages,
                        snapshots: &snapshots,
                        initial: Vec::new(),
                        universes: Vec::new(),
                    },
                    limits: SubjectRunLimits {
                        normalization: limits.normalization,
                        observation: limits.observation,
                        expansion: limits.expansion,
                        meter: limits.accounting,
                        emit: limits.emit,
                    },
                    proof_bounds: Vec::new(),
                    reference_budget: None,
                },
                protocol: "unentered".to_owned(),
                over: fsl_eval::model_subject::ModelInstance {
                    population: filament_checked::key::DeclarationKey {
                        package: "wrapped-verdict".to_owned(),
                        node: "unused".to_owned(),
                    },
                    key: "unused".to_owned(),
                },
                roles: Vec::new(),
                capacities: Vec::new(),
                memory: Default::default(),
            },
            temporal_clock_selections: &[],
            item: OwnedCheckItem::DeadlockFreedom,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
        };
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: limits.accounting.work_units,
                output_bytes: limits.emit.output_bytes,
            },
        );
        let request = Cancel::new();
        let record = fsl_replay::settle_protocol_verdict_before_diagnostics(
            ModelCheckOutcome::Stopped {
                cause: IncompleteCause::ResourceExhausted,
                limit: None,
                stats: fsl_replay::RunStats::default(),
            },
            &fsl_replay::ModelCheckLimits::default(),
            &certificate,
            &mut output_owner,
            &request,
            |_, _| panic!("the stopped outcome has no replay"),
        )
        .expect("the original verdict settles");
        let snapshot = record
            .verdict_cancellation()
            .expect("captured verdict snapshot");
        assert_eq!(snapshot.cause(), None);
        let report = EngineReport::Protocol(Box::new(record), None).with_accounting(
            fsl_replay::outcome::accounting::ItemAccounting::new(
                RequestIndex::new(0),
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            ),
        );
        let identity = fsl_semantics::model::observation::DocumentRef {
            authority: "test".to_owned(),
            identity: "recording".to_owned(),
        };
        let report = report.with_recording_identity(Some(&identity));
        let report = reference_output::consuming_use(
            report,
            fsl_package::occurrence_source::UseSourceRefusal::SizeOverflow,
            &OccurrenceKey::new(
                crate::test_ids::node_key(b"claim"),
                filament_exact::Origin::new(filament_exact::Role::new("claim"), 0),
            ),
        );
        request.cancel(CancelCause::Deadline);
        assert!(request.poll());
        assert_eq!(request.tripped(), Some(CancelCause::Deadline));
        assert_eq!(verdict_cancellation(&report), Some(snapshot));
    }

    /// FR-276 Behavior: the operation reads the handle's `tripped()` cause. A
    /// handle cancelled after an item's last charge is not tripped, so that
    /// item's verdict stands.
    #[trace("TC-757", "FR-276-AC-4")]
    #[test]
    fn a_cancel_after_the_last_charge_leaves_the_verdict_standing() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let failed = || {
            EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            )))
        };
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let cancel = Cancel::new();
        let item = AnalyzeItem::new(
            RequestIndex::new(0),
            Capability::OperationContract,
            Some(DeclarationFamily::StateModel),
            Mode::Bounded,
            "test-all",
            |cancel: &Cancel| {
                assert!(!cancel.poll(), "the item's last charge sees no cancel");
                cancel.cancel(CancelCause::Requested);
                failed()
            },
        );
        let records = analyze_items(
            &engines,
            vec![item],
            &cancel,
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(cancel.cause(), Some(CancelCause::Requested));
        assert_eq!(cancel.tripped(), None);
        let expected = analyze_items(
            &engines,
            vec![AnalyzeItem::new(
                RequestIndex::new(0),
                Capability::OperationContract,
                Some(DeclarationFamily::StateModel),
                Mode::Bounded,
                "test-all",
                |_| failed(),
            )],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        assert_eq!(
            OutcomeItem::wire_from_terminal_using(
                records[0].terminal().expect("the actual item is terminal"),
                &mut output_admission,
            )
            .expect("the actual full terminal wire is admitted"),
            OutcomeItem::wire_from_terminal_using(
                expected[0]
                    .terminal()
                    .expect("the control item is terminal"),
                &mut output_admission,
            )
            .expect("the control full terminal wire is admitted"),
        );
    }
}

/// FR-418 and FR-235: the terminal value a task-product proof attempt
/// settles. `proved` only when the checker accepted the emitted certificate.
#[cfg(test)]
mod proof_value_tests {
    use super::task_product_item::{ProofVerdict, TaskProof};
    use super::{AnalyzeLimits, DeadlineSupply, TerminalValue};
    use crate::zone_check::{TaskProductSearchOutcome, TaskProductSearchStop};
    use filament_exact::CancelCause;
    use fsl_replay::{
        CertificateLocus, CertificateRejection, CertificateRule, IncompleteCause,
        InconclusiveCause, ModelCheckLimit, ZoneCertificateVerdict,
    };
    use ix_trace_rs::trace;

    fn proof_value(
        proof: TaskProof,
        outcome: &TaskProductSearchOutcome,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Option<TerminalValue> {
        proof
            .into_settlement(outcome, owner)
            .expect("the declared owner admits this proof fixture")
            .1
    }

    fn proof(verdict: ProofVerdict) -> TaskProof {
        TaskProof::without_certificate(verdict)
    }

    /// The concrete search's outcome: closed (`RegionClosureRequired`), or
    /// stopped at its work limit.
    fn outcome(closed: bool) -> TaskProductSearchOutcome {
        TaskProductSearchOutcome::Stopped {
            cause: if closed {
                TaskProductSearchStop::RegionClosureRequired
            } else {
                TaskProductSearchStop::WorkLimit(5)
            },
            frontier: Vec::new(),
            expanded: 0,
            transitions: 0,
        }
    }

    fn limit() -> IncompleteCause {
        IncompleteCause::LimitReached {
            limit: ModelCheckLimit::ZoneMaxCheckWork,
            value: 7,
            required: None,
        }
    }

    #[trace("FR-235-AC-1", "FR-226-AC-16", "FSpec-FR-331-AC-87")]
    #[test]
    fn retained_proof_stops_preserve_one_source_and_the_original_admission_refusal() {
        use super::task_product_item::ProofVerdict;
        use fsl_foundation::budget::{
            OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits,
        };
        use std::sync::Arc;

        let declared = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        for checked in [false, true] {
            let make = || {
                let verdict = if checked {
                    ProofVerdict::Checked(ZoneCertificateVerdict::Stopped(limit()))
                } else {
                    ProofVerdict::Stopped(limit())
                };
                let mut proof = proof(verdict);
                proof.certificate = Some(serde_json::Value::String(
                    "retained-certificate-metadata".into(),
                ));
                proof
            };
            let original = make();
            let certificate_pointer = original
                .certificate
                .as_ref()
                .unwrap()
                .as_str()
                .unwrap()
                .as_ptr();
            let mut admitted = OutputAdmission::new(OutputAdmissionLimits {
                work_units: declared.accounting.work_units,
                output_bytes: declared.emit.output_bytes,
            });
            let (retained, value) = original
                .into_settlement(&outcome(!checked), &mut admitted)
                .expect("the declared finite request admits one retained stop");
            let Some(TerminalValue::IncompleteShared(terminal_source)) = value else {
                panic!("both deciding stop routes retain their original incomplete cause");
            };
            let proof_source = match &retained.verdict {
                ProofVerdict::CheckedStoppedShared(source) if checked => source,
                ProofVerdict::StoppedShared(source) if !checked => source,
                other => panic!("the checked/pass stop distinction changed: {other:?}"),
            };
            assert!(Arc::ptr_eq(proof_source, &terminal_source));
            assert!(matches!(
                proof_source.as_ref(),
                IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::ZoneMaxCheckWork,
                    value: 7,
                    required: None,
                }
            ));
            assert_eq!(
                retained
                    .certificate
                    .as_ref()
                    .unwrap()
                    .as_str()
                    .unwrap()
                    .as_ptr(),
                certificate_pointer
            );
            assert_eq!(admitted.work_units(), 1);
            let bytes = admitted.output_bytes();
            assert!(bytes > 0);
            let (retained, value) = retained
                .into_settlement(&outcome(!checked), &mut admitted)
                .expect("the same request admits one additional source reference");
            let Some(TerminalValue::IncompleteShared(additional_source)) = value else {
                panic!("reusing a retained proof must preserve its incomplete value");
            };
            assert!(Arc::ptr_eq(&terminal_source, &additional_source));
            assert!(matches!(
                &retained.verdict,
                ProofVerdict::CheckedStoppedShared(source) | ProofVerdict::StoppedShared(source)
                    if Arc::ptr_eq(source, &terminal_source)
            ));
            assert_eq!(admitted.work_units(), 2);
            assert_eq!(
                admitted.output_bytes(),
                bytes
                    + u64::try_from(std::mem::size_of::<Arc<IncompleteCause>>())
                        .expect("a source handle fits output accounting"),
                "the original source is reused and the actual new reference is cumulatively funded"
            );

            let original = make();
            let certificate_pointer = original
                .certificate
                .as_ref()
                .unwrap()
                .as_str()
                .unwrap()
                .as_ptr();
            let mut refused = OutputAdmission::new(OutputAdmissionLimits {
                work_units: 1,
                output_bytes: bytes - 1,
            });
            let (original, failure) = original
                .into_settlement(&outcome(!checked), &mut refused)
                .expect_err("one fewer byte refuses before allocating shared custody");
            assert!(
                matches!(failure, OutputAdmissionFailure::OutputBytes { limit, consumed: 0, requested }
                if limit == bytes - 1 && requested == bytes)
            );
            assert_eq!(
                refused.work_units(),
                1,
                "the prior admitted work debit is retained"
            );
            assert_eq!(refused.output_bytes(), 0);
            assert_eq!(
                original
                    .certificate
                    .as_ref()
                    .unwrap()
                    .as_str()
                    .unwrap()
                    .as_ptr(),
                certificate_pointer
            );
            match original.verdict {
                ProofVerdict::Checked(ZoneCertificateVerdict::Stopped(
                    IncompleteCause::LimitReached {
                        limit: ModelCheckLimit::ZoneMaxCheckWork,
                        value: 7,
                        required: None,
                    },
                )) if checked => {}
                ProofVerdict::Stopped(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::ZoneMaxCheckWork,
                    value: 7,
                    required: None,
                }) if !checked => {}
                other => panic!("admission changed the original native stop: {other:?}"),
            }
        }
        let mut unused = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        let (original, value) = proof(ProofVerdict::Stopped(limit()))
            .into_settlement(&outcome(false), &mut unused)
            .expect("an unused pass stop needs no duplicate storage");
        assert!(value.is_none());
        assert!(matches!(
            original.verdict,
            ProofVerdict::Stopped(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::ZoneMaxCheckWork,
                value: 7,
                required: None
            })
        ));
        assert_eq!((unused.work_units(), unused.output_bytes()), (0, 0));
    }

    /// FR-418: `proved` only for an accepted certificate, whatever the
    /// concrete search did.
    #[trace("FR-235-AC-1")]
    #[test]
    fn an_accepted_certificate_settles_proved() {
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: limits.accounting.work_units,
                output_bytes: limits.emit.output_bytes,
            },
        );
        for closed in [true, false] {
            assert!(matches!(
                proof_value(
                    proof(ProofVerdict::Checked(ZoneCertificateVerdict::Accepted)),
                    &outcome(closed),
                    &mut output_admission
                ),
                Some(TerminalValue::Proved { .. })
            ));
        }
    }

    /// A rejected certificate settles `inconclusive` with the checker's rule
    /// and locus; the checker's own stop settles `incomplete` with its cause.
    #[trace("FR-235-AC-1")]
    #[test]
    fn a_rejection_and_a_checker_stop_settle_with_the_checkers_cause() {
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: limits.accounting.work_units,
                output_bytes: limits.emit.output_bytes,
            },
        );
        for closed in [true, false] {
            let rejected = ZoneCertificateVerdict::Rejected(CertificateRejection {
                rule: CertificateRule::SuccessorMissing,
                at: CertificateLocus::ZoneNode { node: 3 },
            });
            let value = proof_value(
                proof(ProofVerdict::Checked(rejected)),
                &outcome(closed),
                &mut output_admission,
            )
            .expect("a rejected checker verdict settles");
            let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
                value
            else {
                panic!("the original checker rejection must settle");
            };
            assert_eq!(rule, CertificateRule::SuccessorMissing);
            assert!(matches!(
                at.as_locus(),
                CertificateLocus::ZoneNode { node: 3 }
            ));
            let value = proof_value(
                proof(ProofVerdict::Checked(ZoneCertificateVerdict::Stopped(
                    limit(),
                ))),
                &outcome(closed),
                &mut output_admission,
            )
            .expect("a checker stop settles at either search extent");
            assert!(matches!(
                value.incomplete_cause(),
                Some(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::ZoneMaxCheckWork,
                    value: 7,
                    required: None,
                })
            ));
        }
    }

    /// The symbolic pass's own stop (a work limit or a cancel) and its fault
    /// settle only once the concrete search has closed; before that the
    /// concrete search's own result stands.
    #[trace("FR-235-AC-1")]
    #[test]
    fn a_pass_stop_or_fault_settles_only_when_the_search_closed() {
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: limits.accounting.work_units,
                output_bytes: limits.emit.output_bytes,
            },
        );
        let causes: [fn() -> IncompleteCause; 2] = [limit, || IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        }];
        for make in causes {
            let settled = proof_value(
                proof(ProofVerdict::Stopped(make())),
                &outcome(true),
                &mut output_admission,
            )
            .expect("a pass stop settles only after closure");
            match make() {
                IncompleteCause::LimitReached { .. } => assert!(matches!(
                    settled.incomplete_cause(),
                    Some(IncompleteCause::LimitReached {
                        limit: ModelCheckLimit::ZoneMaxCheckWork,
                        value: 7,
                        required: None
                    })
                )),
                IncompleteCause::Cancelled { .. } => assert!(matches!(
                    settled.incomplete_cause(),
                    Some(IncompleteCause::Cancelled {
                        source: CancelCause::Requested
                    })
                )),
                other => panic!("unexpected fixture stop: {other:?}"),
            }
            assert!(proof_value(
                proof(ProofVerdict::Stopped(make())),
                &outcome(false),
                &mut output_admission
            )
            .is_none());
        }
        assert!(matches!(
            proof_value(
                proof(ProofVerdict::Fault),
                &outcome(true),
                &mut output_admission
            ),
            Some(TerminalValue::Failed)
        ));
        assert!(proof_value(
            proof(ProofVerdict::Fault),
            &outcome(false),
            &mut output_admission
        )
        .is_none());
    }

    /// A set no certificate covers leaves the concrete search's result (the
    /// closed gate settles `certificate-unchecked` elsewhere).
    #[trace("FR-235-AC-1")]
    #[test]
    fn an_uncertified_set_leaves_the_concrete_result() {
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: limits.accounting.work_units,
                output_bytes: limits.emit.output_bytes,
            },
        );
        for closed in [true, false] {
            assert!(proof_value(
                proof(ProofVerdict::Uncertified),
                &outcome(closed),
                &mut output_admission
            )
            .is_none());
        }
    }
}

#[cfg(test)]
mod host_allocation_tests {
    use super::{AnalyzeRefusal, EngineBounds, Setting};
    use filament_contract_model::{
        CheckedPackageHostAllocationFailed, NativeJoinLocus, NativeJoinLocusSource,
    };
    use filament_semantic_value::catalog::Category;
    use ix_trace_rs::trace;

    /// FR-096-AC-24: package reader host allocation failures stay internal,
    /// carry stage and requested size, and do not name a package location.
    #[trace("FR-096-AC-24")]
    #[test]
    fn host_allocation_failure_is_an_internal_analyze_outcome() {
        // Supplied native payloads: transport controls, not allocator injection.
        for (stage, ordinal, form, requested, consumed, stage_name) in [
            (
                filament_contract_model::PackageReadStage::Envelope,
                0,
                "package_bytes",
                32,
                64,
                "Envelope",
            ),
            (
                filament_contract_model::PackageReadStage::Graph,
                7,
                "model_correspondence_node_ref_order",
                128,
                512,
                "Graph",
            ),
        ] {
            let refusal =
                AnalyzeRefusal::HostAllocationFailed(CheckedPackageHostAllocationFailed {
                    stage,
                    locus: NativeJoinLocus {
                        source: NativeJoinLocusSource::PackageRead(stage, ordinal),
                        form,
                    },
                    requested,
                    consumed,
                });

            let document = refusal.document();
            assert_eq!(document.category(), Category::InternalFailure);
            let diagnostic = &document.diagnostics()[0];
            assert_eq!(diagnostic.code(), "runtime_invariant");
            assert!(diagnostic.message().contains(stage_name));
            assert!(diagnostic.message().contains(&format!("{requested} bytes")));
            assert_eq!(diagnostic.locus(), None);
        }
    }
    #[trace("FR-259-AC-6", "FR-259-AC-7")]
    #[test]
    fn provider_temporal_identity_setting_is_forwarded_without_clamping() {
        let mut bounds = EngineBounds::default();
        assert_eq!(
            bounds.temporal_item().limits.identity.input_bytes,
            16_777_216
        );
        for bound in [0, 1, 16_777_217, u64::MAX] {
            assert!(bounds.set(Setting::IdentityInputBytes, bound));
            assert_eq!(bounds.temporal_item().limits.identity.input_bytes, bound);
        }
    }
}

#[cfg(test)]
mod terminal_storage_tests;
